"""Prepare a topological list and the external-only import environment."""
from graphlib import TopologicalSorter
from pathlib import Path
import argparse
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from modules import closure, entry_points, read_graph


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    graph = read_graph()
    graph.update(entry_points(graph))
    math = {key: val for key, val in graph.items() if key.split(".")[0] != "Verification"}
    if set(math) != closure(math, math):
        raise ValueError("unexpected closure")
    deps = set().union(*math.values()) - math.keys()
    if not deps or not math:
        raise ValueError("empty graph")
    if any(dep.split(".")[0] in {"Lean4Lean", "Verification"} for dep in deps):
        raise ValueError("mathematical modules must not depend on the verifier")
    graph_order = TopologicalSorter({k: sorted(v) for k, v in sorted(math.items())})
    order = [m for m in graph_order.static_order() if m in math]
    if set(order) != set(math):
        raise ValueError("incomplete replay order")
    args.directory.mkdir(parents=True, exist_ok=True)
    for file, rows in [("deps.txt", sorted(deps)), ("modules.txt", order)]:
        (args.directory / file).write_text("".join(m + "\n" for m in rows), encoding="utf-8")
    print(f"Prepared {len(order)} local modules with {len(deps)} direct external imports")


if __name__ == "__main__":
    main()
