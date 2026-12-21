"""Verify manuscript fingerprints and recover exact statement blocks locally.

Usage: python scripts/sources.py path/to/arxiv/v5/sources path/to/accuracy-note.tex
The directory must be the flat arXiv source tree. No network or Lean needed.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
LOCK = ROOT / "Blueprint" / "sources.json"
BLOCK = re.compile(r"\\begin\{(theorem|corollary|lemma|proposition|haarlemma)\}.*?\\end\{\1\}", re.S)
LABEL = re.compile(r"\\label\{((?:thm|cor|lem|prop):[^}]+)\}")
SOURCES = {
    "paper": {"url": "https://arxiv.org/src/2611.10615v5",
              "archiveSHA256": "678af72bcf8bc6b56a4fde0f330fbe7142f3ce485c1ef8180854d7fb88e7592b"},
    "note": {"url": "https://github.com/Ustcmilkquamtum/dilation-catalogue/blob/946f6d573e9d7e7892cde3c307066fe906d14ffe/docs/accuracy/draft-3/accuracy-note.tex",
             "gitBlob": "b920ae660d6c09fa58d92abfd35885bb46e42ea9"},
}
# Stable internal identifiers, independent of the order of files on disk.
IDS = {
    "exact.tex": ["P.T1", "P.C1"],
    "approx.tex": ["P.T2", "P.C2"],
    "supp.tex": [f"P.S2.{i}" for i in range(1, 9)],
    "s4-approximate-simulation.tex": [f"P.S3.{i}" for i in range(1, 11)],
    "s4-applications.tex": ["P.S4.1"],
    "accuracy-note.tex": [f"A.S{s}.{i}" for s in [2, 3, 4] for i in range(1, (4 if s==4 else 2)+1)] +
                         ["A.S5.1", "A.S5.2", "A.S5.3", "A.S5.Haar"] +
                         [f"A.S5.{i}" for i in range(4, 15)] + ["A.S6.1"],
}
def digest(s):
    return hashlib.sha256(s.encode("utf-8")).hexdigest()

def index(paper, note):
    papers = {f.name: f for f in sorted(paper.glob("*.tex"))}
    files = {**papers, "accuracy-note.tex": note}
    if len(papers) != 19 or not IDS.keys() <= files.keys():
        raise ValueError("Expected all 19 TeX files in the flat v5 archive and the single-file note")
    refs, blocks, hashes = {}, {}, {}
    for name, path in files.items():
        # UTF-8 universal newline mode normalizes only the line endings.
        data = path.read_text(encoding="utf-8")
        hashes[name] = digest(data)
        for key, m in zip(IDS.get(name, ()), BLOCK.finditer(data), strict=True):
            tex = m.group()
            label = LABEL.search(tex)
            refs[key] = {"file":name, "line":1+data.count("\n",0,m.start()),
                         "kind":m[1],"label":label[1] if label else None,
                         "sha256":digest(tex)}
            blocks[key] = tex
    return {"sources":SOURCES, "texSha256LF":hashes, "statements":refs}, blocks

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("paper", type=Path)
    p.add_argument("note", type=Path)
    p.add_argument("--show", help="Print an exact theorem statement by ID after verification.")
    a = p.parse_args()
    expected = json.loads(LOCK.read_text(encoding="utf-8"))
    actual, blocks = index(a.paper,a.note)
    if actual != expected:
        for part in expected:
            for k,v in expected[part].items():
                if actual[part].get(k) != v:
                    print(f"Changed {part} / {k}", file=sys.stderr)
        raise SystemExit("Mismatch. Review changes against the pinned manuscripts.")
    print(f"Matched {len(actual['texSha256LF'])} TeX files and {len(blocks)} source statements.")
    if a.show:
        print(blocks[a.show])
if __name__ == "__main__":
    main()
