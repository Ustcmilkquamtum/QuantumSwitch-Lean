"""Negative controls for the record validators, independent of proof checking.

Work on copies only. No changed input can reach the published evidence.
Run with --full after replay and both Comparator checks.
"""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import audits
from targets import NOTE_PROOFS, ROOT, reports
from receipts import read, comparator
from replay.validate import validate


def rejected(test, label, reason):
    try:
        test()
    except ValueError as exc:
        if reason not in str(exc):
            raise
        print("Rejected " + label)
        return
    raise RuntimeError("unexpectedly accepted " + label)


def audit_controls():
    original = json.loads(read(ROOT / "evidence/targets.json"))
    rows = list(original.values())

    def parse(xs):
        return reports("\n".join("QS_TARGET " + json.dumps(rec) for rec in xs))

    if parse(rows) != original:
        raise ValueError("invalid original proof records")
    for rec in rows:
        for dep in rec["uses"]:
            child = original[dep]
            if (not set(child["uses"]).issubset(rec["uses"])
                    or not set(child["axioms"]).issubset(rec["axioms"])
                    or child["modules"] > rec["modules"]
                    or child["declarations"] >= rec["declarations"]):
                raise ValueError(f"inconsistent transitive closure at {dep}")
    print(f"Matched {len(rows)} records and their transitive relations")

    first, *others = rows
    rejected(lambda: parse(others), "a missing theorem", "missing or extra declarations")
    rejected(lambda: parse(rows + [dict(first, modules=0)]),
             "conflicting duplicate records", "inconsistent results")
    for label, entry, reason in (
        ("an unexpected source module", dict(module="Unknown"), "unexpected module or axiom"),
        ("an extra axiom", dict(axioms=first["axioms"] + ["Unapproved"]), "unexpected module or axiom"),
        ("an invalid closure size", dict(modules=0), "invalid closure size"),
        ("a circular witness reference", dict(uses=[first["name"]]), "invalid dependency"),
    ):
        rejected(lambda: parse([dict(first, **entry), *others]), label, reason)

    for spec, (_, required) in NOTE_PROOFS.items():
        target = original["QuantumSwitch.Specifications." + spec]
        for dep in required:
            uses = [n for n in target["uses"] if n != "QuantumSwitch.Accuracy." + dep]
            modified = [dict(r, uses=uses) if r is target else r for r in rows]
            rejected(lambda: parse(modified), f"missing {dep} in {spec}", "missing proof dependency")


def named_controls(log):
    targets = reports(log)
    counts, table = audits.extract(log, targets)
    print("Matched {checks} named checks on {distinctTheorems} distinct theorems".format(**counts))
    rows = table.splitlines(keepends=True)

    def check(lines):
        return audits.summarize("".join(lines), targets)

    rejected(lambda: check([r for r in rows if not r.startswith("ScoreDensity\t")]),
             "an omitted audit file", "incomplete set of named audit files")
    rejected(lambda: check([rows[0], rows[1], *rows[1:]]),
             "a duplicate named check", "repeated named check")
    rejected(lambda: check([rows[0], rows[1].replace("\n", ",unapproved\n"), *rows[2:]]),
             "an altered named axiom list", "unexpected axiom in named check")
    rejected(lambda: audits.extract(audits.PHYSICAL.sub("", log), targets),
             "a missing A.S2.1 comparison", "A.S2.1 type and dependency comparison")


def replay_controls(temp, replay):
    data = validate(replay)
    text = read(replay / "modules.txt")
    (temp / "modules.txt").write_text(text, encoding="utf-8")
    timing = "ReplayAudit:thmDecl Example: lean4lean took "
    for label, lines, reason in (
        ("an incomplete replay", data[1:], "incomplete replay log"),
        ("an unknown replay message", ["unexpected message", *data], "incomplete replay log"),
        ("a spurious timing diagnostic", [timing + "20", *data], "invalid replay timing"),
        ("impossible declaration time", [timing + "999999999", *data], "impossible replay time"),
        ("a reordered replay", [data[1], data[0], *data[2:]], "missing replay of"),
        ("a changed replay count", [*data[:-1], data[-1].replace("DONE ", "DONE 9", 1)],
         "invalid totals"),
    ):
        (temp / "log.txt").write_text("\n".join(lines) + "\n", encoding="utf-8")
        rejected(lambda: validate(temp), label, reason)


def comparison_controls(temp, reports_dir):
    for group in ("letter", "note"):
        comparator(reports_dir, group)
        file = "comparator-" + group + ".log"
        log = read(reports_dir / file)
        (temp / file).write_text(log.replace("Your solution is okay!", ""), encoding="utf-8")
        rejected(lambda: comparator(temp, group), "missing Comparator acceptance for " + group,
                 "comparator did not accept")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--reports", type=Path)
    parser.add_argument("--replay", type=Path)
    args = parser.parse_args()
    if (args.reports or args.replay) and not args.full:
        parser.error("custom logs require --full")
    audit_controls()
    if args.full:
        reports_dir = args.reports or ROOT / ".lake/reports"
        named_controls(read(reports_dir / "verification.log"))
        with TemporaryDirectory() as folder:
            replay_controls(Path(folder), args.replay or ROOT / ".lake/replay")
            comparison_controls(Path(folder), reports_dir)


if __name__ == "__main__":
    main()
