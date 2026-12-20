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
import audits
from modules import ROOT, files, read_graph, entry_points, closure
from targets import reports, TARGETS, MODELS, ALLOWED
from report import items, sync
from replay.validate import validate as validate_replay

BASE = ROOT / "evidence"
REPLAY_HEADER = "module\tlogical_constants\tkernel_declarations"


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


def group_counts(graph):
    groups = {}
    for code, group in (("P", "Paper"), ("A", "Accuracy")):
        keys = [k for k in TARGETS if k.startswith(code + ".")]
        indices = {w["name"] for k in keys for w in items(k)}
        groups[group] = {"entries": len(keys), "witnesses": len(indices),
                         "importedProjectModules": len(closure(graph, [group]))}
    return groups


def validate_saved():
    """Cross-check all saved tables without a build. Fresh logs are checked by assemble."""
    data = json.loads(read(BASE / "checks.json"))
    if data["sources"] != sources() or data["toolchain"] != read(ROOT / "lean-toolchain").strip():
        raise ValueError("verification sources differ from the recorded run")
    targets = json.loads(read(BASE / "targets.json"))
    if (data["witnesses"] != len(targets) or data["axioms"] != sorted(ALLOWED) or
            data["namedChecks"] != audits.summarize(read(BASE / "audits.tsv"), targets)):
        raise ValueError("inconsistent witness or named-check records")
    graph = read_graph()
    graph.update(entry_points(graph))
    expected = sorted(m for m in graph if m.split(".")[0] != "Verification")
    if data["results"] != group_counts(graph) or data["modules"] != len(expected):
        raise ValueError("saved inventory differs from the module graph")
    for group, names in [("letter", MODELS[:4]), ("note", MODELS[4:])]:
        if data["comparator"][group] != names:
            raise ValueError("unexpected public statements in " + group)
    rows = read(BASE / "replay.tsv").splitlines()
    if not rows or rows[0] != REPLAY_HEADER:
        raise ValueError("missing replay table header")
    constants = declarations = 0
    if len(rows) - 1 != len(expected):
        raise ValueError("wrong number of replay records")
    for name, line in zip(expected, rows[1:], strict=True):
        module, cs, ds = line.split("\t")
        if module != name or not cs.isdecimal() or not ds.isdecimal():
            raise ValueError("invalid replay record for " + name)
        constants += int(cs)
        declarations += int(ds)
    replay = data["lean4lean"]
    for name, links in data["libraryMatches"].items():
        if (not links or len(links) != len({tuple(pair) for pair in links})
                or any(local not in graph or lib in graph for local, lib in links)):
            raise ValueError("invalid overlap with external libraries for " + name)
    if (data["identicalRepeats"] != data["projectRepeats"] + len(data["libraryMatches"]) or
            replay["modules"] != len(expected) or replay["logicalConstants"] != constants or
            replay["declarations"] != declarations or
            replay["compilerCompanions"] != data["compilerCompanions"] or
            replay["identicalRepeats"] != data["identicalRepeats"] or
            constants + replay["identicalRepeats"] != data["logicalConstants"]):
        raise ValueError("inconsistent replay totals")
    return data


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
    project_repeats = int(unique(r"Matched (\d+) identical repeated theorem declarations", log))
    shared = int(unique(r"Matched (\d+) project theorem names already present", log))
    library_matches = {}
    for name, local, library in sorted(re.findall(r"Library match (\S+) in (\S+) and (\S+)", log)):
        library_matches.setdefault(name, []).append([local, library])
    if len(library_matches) != shared:
        raise ValueError("inconsistent library theorem count")
    kernel_repeats = project_repeats + shared
    deps, ax = unique(r"Transitive closure of (\d+) kernel declarations uses \[([^\]]+)\]", log)
    if set(ax.split(", ")) != ALLOWED or count != len(modules):
        raise ValueError("unexpected axiom set or module count")

    checked = validate_replay(replay)
    table = [REPLAY_HEADER]
    order = []
    for line in checked[:-1]:
        _, module, constants, added, _ = line.split()
        table.append("\t".join((module, constants, added)))
        order.append(module)
    if len(order) != count or set(order) != modules:
        raise ValueError("replay omits a mathematical module")
    replay_count, safe, decl, aux, repeat = map(int, re.findall(r"\d+", checked[-1]))
    if (replay_count != count or logical != safe + repeat or companions != aux or
            kernel_repeats != repeat):
        raise ValueError("replay and kernel totals disagree")
    compared = {k: comparator(logdir, k) for k in ["letter", "note"]}
    if compared["letter"] + compared["note"] != MODELS:
        raise ValueError("public statement list has changed")
    counts, named_table = audits.extract(log, targets)
    data = {
        "sources": sources(), "toolchain": read(ROOT / "lean-toolchain").strip(),
        "results": group_counts(graph), "witnesses": len(targets), "modules": count,
        "namedChecks": counts,
        "logicalConstants": logical, "theoremDeclarations": theorems,
        "compilerCompanions": companions, "transitiveDeclarations": int(deps),
        "identicalRepeats": kernel_repeats, "projectRepeats": project_repeats,
        "libraryMatches": library_matches,
        "axioms": sorted(ALLOWED),
        "lean4lean": {"modules": replay_count, "logicalConstants": safe,
                      "declarations": decl, "identicalRepeats": repeat,
                      "compilerCompanions": aux},
        "comparator": compared,
    }
    return data, "\n".join([table[0]] + sorted(table[1:])) + "\n", named_table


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
        validate_saved()
        print("Matched the verification source digest and saved evidence tables")
        return
    data, table, named_table = assemble(args.reports, args.replay)
    sync(BASE / "checks.json", json.dumps(data, indent=2, ensure_ascii=False) + "\n", args.write)
    sync(BASE / "replay.tsv", table, args.write)
    sync(BASE / "audits.tsv", named_table, args.write)
    validate_saved()
    print("Matched the kernel audit, per-module replay and both Comparator checks")


if __name__ == "__main__":
    main()
