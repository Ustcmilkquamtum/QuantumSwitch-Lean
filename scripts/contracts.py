"""Check the public statement modules and the transitive source of their model.

Each pair of Comparator modules imports the same model. A tracked content
lock identifies that model independently of the comparison. When a model
changes, review each diff against the source before running --write.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
from modules import CHALLENGES, ROOT, closure, code, read_graph, IMPORT, VENDOR


FOLDER = ROOT / "ComparatorChallenges"
LOCK = FOLDER / "model.json"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]


def path_for(module):
    base = ROOT / VENDOR if module.startswith("LeanHaar.") else ROOT
    return base / Path(*module.split(".")).with_suffix(".lean")


def sha(path):
    source = path.read_text(encoding="utf-8")
    return hashlib.sha256(source.encode("utf-8")).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--tracked", action="store_true")
    args = parser.parse_args()
    graph = read_graph(args.tracked)
    inputs, targets = set(), []
    for mod in CHALLENGES:
        name = mod.split(".")[1]
        statement = "Specifications." + name
        proof = "Specifications.Proved" + name
        model = closure(graph, [statement])
        for item in model:
            if item.startswith("Paper.") or item.startswith("Specifications.Proved"):
                raise ValueError(f"statement imports result module {item}")
        inputs.update(model)
        source = code(path_for(mod).read_text(encoding="utf-8"))
        if any(dep.startswith("Specifications.Proved")
               for dep in closure(graph, IMPORT.findall(source))):
            raise ValueError(f"{mod} depends on a solution witness")
        if statement not in IMPORT.findall(source) or statement not in graph[proof]:
            raise ValueError(f"missing model {statement}")
        pattern = r"^theorem (\w+) : " + name + r"\.(\w+) :="
        declarations = re.findall(pattern, source, re.M)
        solution = code(path_for(proof).read_text(encoding="utf-8"))
        if declarations != re.findall(pattern, solution, re.M) or not declarations:
            raise ValueError(f"mismatched witnesses in {mod}")
        if any(x != y for x, y in declarations):
            raise ValueError(f"statement names disagree in {mod}")
        names = ["QuantumSwitch.Specifications." + k for k, _ in declarations]
        targets.extend(names)
        config = {"challenge_module": mod, "solution_module": proof,
                  "theorem_names": names, "permitted_axioms": AXIOMS}
        if config != json.loads((FOLDER / (name.lower() + ".json")).read_text(encoding="utf-8")):
            raise ValueError(f"incorrect comparator configuration for {mod}")
    paths = [path_for(item) for item in inputs]
    paths += [ROOT / file for file in ["lean-toolchain", "lake-manifest.json", "lakefile.toml"]]
    lock = {"targets": targets, "sha256LF": {
        p.relative_to(ROOT).as_posix(): sha(p) for p in sorted(paths, key=Path.as_posix)}}
    if args.write:
        LOCK.write_text(json.dumps(lock, indent=2) + "\n", encoding="utf-8", newline="\n")
    if lock != json.loads(LOCK.read_text(encoding="utf-8")):
        raise ValueError("statement or model changed. Review the source correspondence")
    print(f"Matched {len(targets)} public statements with {len(inputs)} local model modules")


if __name__ == "__main__":
    main()
