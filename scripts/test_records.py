"""Negative controls for the record validators, independent of proof checking.

Work on copies only. No changed input can reach the published evidence.
Run with --full after replay and both Comparator checks.
"""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from targets import ROOT, reports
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


def replay_controls(temp):
    replay = ROOT / ".lake/replay"
    validate(replay)
    text = read(replay / "modules.txt")
    (temp / "modules.txt").write_text(text, encoding="utf-8")
    data = read(replay / "log.txt").splitlines()
    for label, lines, reason in (
        ("an incomplete replay", data[1:], "incomplete replay log"),
        ("a reordered replay", [data[1], data[0], *data[2:]], "missing replay of"),
        ("a changed replay count", [*data[:-1], data[-1].replace("DONE ", "DONE 9", 1)],
         "invalid totals"),
    ):
        (temp / "log.txt").write_text("\n".join(lines) + "\n", encoding="utf-8")
        rejected(lambda: validate(temp), label, reason)


def comparison_controls(temp):
    reports_dir = ROOT / ".lake/reports"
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
    args = parser.parse_args()
    audit_controls()
    if args.full:
        with TemporaryDirectory() as folder:
            replay_controls(Path(folder))
            comparison_controls(Path(folder))


if __name__ == "__main__":
    main()
