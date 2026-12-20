"""Compare fresh kernel, replay and Comparator data with the checked sources.

Usage after the clean verification sequence:
  python3 scripts/receipts.py --reports .lake/reports --replay .lake/replay
  python3 scripts/receipts.py --check-sources

The records exclude clocks, usernames, machine paths and execution order.
They are comparisons against saved data, not cryptographic attestations.
"""
from pathlib import Path
import re
import hashlib
import json
import argparse
from modules import ROOT, files, read_graph, entry_points, closure
from targets import reports, TARGETS, MODELS, ALLOWED
from report import items, sync
from replay.validate import validate as validate_replay

BASE = ROOT / "evidence"


def read(path):
    return path.read_text(encoding="utf-8")


def sources():
    paths = [p for _, p in files()]
    paths += list(ROOT.glob("*.lean"))
    for name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml",
                 "Blueprint/sources.json", "Blueprint/targets.json",
                 "ComparatorChallenges/letter.json", "ComparatorChallenges/note.json",
                 "ComparatorChallenges/model.json", "scripts/replay/Driver.lean",
                 "scripts/replay/lean-toolchain", "scripts/replay/lakefile.toml",
                 "scripts/replay/lake-manifest.json"):
        paths.append(ROOT / name)
    names = sorted({p.relative_to(ROOT).as_posix() for p in paths})
    h = hashlib.sha256()
    for file in names:
        content = read(ROOT / file).encode("utf-8")
        line = hashlib.sha256(content).hexdigest() + "  " + file + "\n"
        h.update(line.encode("utf-8"))
    return {"files": len(names), "sha256LF": h.hexdigest()}


def unique(pattern, log):
    matches = re.findall(pattern, log)
    if not matches or len(set(matches)) != 1:
        raise ValueError("absent or inconsistent result for " + pattern)
    return matches[0]


def build(file):
    log = read(file)
    if not re.search(r"Build completed successfully \(\d+ jobs?\)\.", log):
        raise ValueError(f"incomplete build of {file.name}")
    if re.search(r"^(?:error:|✖ |warning: .*uses 'sorry')", log, re.M):
        raise ValueError(f"build error in {file.name}")
    return log


def comparator(logdir, group):
    config = json.loads(read(ROOT / "ComparatorChallenges" / (group + ".json")))
    log = read(logdir / ("comparator-" + group + ".log"))
    if not all(msg in log.splitlines() for msg in ["Lean default kernel accepts the solution",
                                                     "Your solution is okay!"]):
        raise ValueError("comparator did not accept " + group)
    for role in ("challenge", "solution"):
        module = config[role + "_module"]
        exports = [s for s in log.splitlines()
                   if s.startswith("Exporting ") and s.endswith(" from " + module)]
        if len(exports) != 1:
            raise ValueError("expected one export of " + module)
        identifiers = set(re.findall(r"QuantumSwitch\.Specifications\.\w+", exports[0]))
        if identifiers != set(config["theorem_names"]):
            raise ValueError("unexpected targets in " + module)
    return config["theorem_names"]


def assemble(logdir, replay):
    graph = read_graph()
    graph.update(entry_points(graph))
    modules = {m for m in graph if m.split(".")[0] != "Verification"}
    for group in ("paper", "accuracy"):
        build(logdir / (group + ".log"))
    log = build(logdir / "verification.log")
    targets = reports(log)
    if targets != json.loads(read(BASE / "targets.json")):
        raise ValueError("target reports changed")
    count, logical, theorems = map(int, unique(
        r"Verified (\d+) modules, (\d+) logical declarations, (\d+) theorem declarations", log))
    companions = int(unique(r"axiom lists of (\d+) compiler companions", log))
    deps, ax = unique(r"Transitive closure of (\d+) kernel declarations uses \[([^\]]+)\]", log)
    if set(ax.split(", ")) != ALLOWED or count != len(modules):
        raise ValueError("unexpected axiom set or module count")

    validate_replay(replay)
    table = ["module\tlogical_constants\tkernel_declarations"]
    checked = read(replay / "log.txt").splitlines()
    order = []
    for line in checked[:-1]:
        _, module, constants, added, _ = line.split()
        table.append("\t".join((module, constants, added)))
        order.append(module)
    if len(order) != count or set(order) != modules:
        raise ValueError("replay omits a mathematical module")
    replay_count, safe, decl, aux, repeat = map(int, re.findall(r"\d+", checked[-1]))
    if replay_count != count or logical != safe + repeat or companions != aux:
        raise ValueError("replay and kernel totals disagree")
    compared = {k: comparator(logdir, k) for k in ["letter", "note"]}
    if compared["letter"] + compared["note"] != MODELS:
        raise ValueError("public statement list has changed")
    groups = {}
    for code, group in (("P", "Paper"), ("A", "Accuracy")):
        keys = [k for k in TARGETS if k.startswith(code + ".")]
        indices = {w["name"] for k in keys for w in items(k)}
        groups[group] = {"entries": len(keys), "witnesses": len(indices),
                         "importedProjectModules": len(closure(graph, [group]))}
    data = {
        "sources": sources(), "toolchain": read(ROOT / "lean-toolchain").strip(),
        "results": groups, "witnesses": len(targets), "modules": count,
        "logicalConstants": logical, "theoremDeclarations": theorems,
        "compilerCompanions": companions, "transitiveDeclarations": int(deps),
        "axioms": sorted(ALLOWED),
        "lean4lean": {"modules": replay_count, "logicalConstants": safe,
                      "declarations": decl, "identicalRepeats": repeat,
                      "compilerCompanions": aux},
        "comparator": compared,
    }
    return data, "\n".join([table[0]] + sorted(table[1:])) + "\n"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--reports", type=Path, default=ROOT / ".lake/reports")
    p.add_argument("--replay", type=Path, default=ROOT / ".lake/replay")
    p.add_argument("--write", action="store_true")
    p.add_argument("--check-sources", action="store_true")
    args = p.parse_args()
    if args.check_sources:
        if args.write:
            p.error("source check is read-only")
        if json.loads(read(BASE / "checks.json"))["sources"] != sources():
            raise ValueError("source digest differs from the recorded run")
        print("Matched the verification source digest")
        return
    data, table = assemble(args.reports, args.replay)
    sync(BASE / "checks.json", json.dumps(data, indent=2, ensure_ascii=False) + "\n", args.write)
    sync(BASE / "replay.tsv", table, args.write)
    print("Matched the kernel audit, per-module replay and both Comparator checks")


if __name__ == "__main__":
    main()
