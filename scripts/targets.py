"""Check the source index and generate a Lean audit of the listed declarations."""
import argparse
import hashlib
import json
from pathlib import Path
import re
from modules import ROOT, STAMP


def load(name):
    return json.loads((ROOT / name).read_text(encoding="utf-8"))


SOURCES = load("Blueprint/sources.json")
CATALOGUE = load("Blueprint/targets.json")
TARGETS = CATALOGUE["targets"]
MODELS = load("ComparatorChallenges/model.json")["targets"]
AUDIT = ROOT / "Verification" / "TargetMap.lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def declaration(witness):
    path = Path(*witness["module"].split(".")).with_suffix(".lean")
    name = witness["name"].split(".")[-1]
    pattern = re.compile(r"^(?:@\[[^]]+\]\s*)?(?:protected )?theorem\s+(?:[\w.]+\.)?"
                         + re.escape(name) + r"(?=\s|$)", re.M)
    source = (ROOT / path).read_text(encoding="utf-8")
    found = list(pattern.finditer(source))
    if len(found) != 1:
        raise ValueError(f"cannot uniquely locate {name} in {path}")
    return path.as_posix(), 1 + source.count("\n", 0, found[0].start())


def witnesses():
    result = {}
    for row in TARGETS.values():
        for item in row["witnesses"]:
            if result.setdefault(item["name"], item["module"]) != item["module"]:
                raise ValueError(f"inconsistent assignment of {item['name']}")
    for name in MODELS:
        group = "Letter" if name in MODELS[:4] else "Note"
        result[name] = "Specifications.Proved" + group
    return result


def validate():
    if set(SOURCES["statements"]) != set(TARGETS) or len(TARGETS) != 37:
        raise ValueError("source and result inventories disagree")
    if sum(r["kind"] != "haarlemma" for r in SOURCES["statements"].values()) != 36:
        raise ValueError("numbering changed")
    models = []
    for key, row in TARGETS.items():
        if not re.fullmatch(r"[PA]\.(?:[TC][12]|S\d+\.(?:\d+|Haar))", key):
            raise ValueError(f"unexpected source ID {key}")
        if not (1 <= row["page"] <= CATALOGUE["documents"][key[0]]["pages"]):
            raise ValueError(f"bad page for {key}")
        if any(not row[field] for field in ["title", "claim", "route", "witnesses", "audits"]):
            raise ValueError(f"incomplete entry {key}")
        if key in row["related"] or set(row["related"]) - TARGETS.keys():
            raise ValueError(f"invalid reference in {key}")
        if not (ROOT / "Blueprint" / (row["review"] + ".md")).is_file():
            raise ValueError(f"missing proof guide for {key}")
        for mod in row["audits"]:
            if not (ROOT / "Verification" / (mod + ".lean")).is_file():
                raise ValueError(f"missing audit {mod} for {key}")
        if spec := row.get("specification"):
            models.append("QuantumSwitch.Specifications." + spec)
    if set(models) != set(MODELS) or len(models) != len(MODELS):
        raise ValueError("public statement is missing or repeated")
    for name, module in witnesses().items():
        if not re.fullmatch(r"[\w.]+", name) or not re.fullmatch(r"[\w.]+", module):
            raise ValueError(f"invalid identifier {name} or {module}")
        declaration({"name": name, "module": module})


def generated():
    result = witnesses()
    deps = {"Verification.TargetAudit", *result.values()}
    text = [STAMP, *(f"import {dep}" for dep in sorted(deps)), "",
            "set_option maxHeartbeats 0 in", "run_cmd Verification.checkTargets #["]
    tick = chr(96)
    text.append(",\n".join(f"  ⟨{tick}{tick}{n}, {tick}{mod}⟩" for n, mod in result.items()))
    return "\n".join(text) + "]\n"


def reports(log):
    result = {}
    for line in log.splitlines():
        if "QS_TARGET {" not in line:
            continue
        rec, _ = json.JSONDecoder().raw_decode(line.split("QS_TARGET ", 1)[1])
        if rec["name"] in result and result[rec["name"]] != rec:
            raise ValueError(f"inconsistent results for {rec['name']}")
        result[rec["name"]] = rec
    expected = witnesses()
    if set(result) != set(expected):
        raise ValueError(f"missing or extra declarations {set(result) ^ set(expected)}")
    for name, rec in result.items():
        if rec["module"] != expected[name] or set(rec["axioms"]) - ALLOWED:
            raise ValueError(f"unexpected module or axiom in {name}")
        if not 0 < rec["modules"] <= rec["declarations"]:
            raise ValueError(f"invalid closure size for {name}")
        if name in rec["uses"] or set(rec["uses"]) - expected.keys():
            raise ValueError(f"invalid dependency in {name}")
    return dict(sorted(result.items()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--log", type=Path)
    parser.add_argument("--paper-pdf", type=Path)
    parser.add_argument("--note-pdf", type=Path)
    args = parser.parse_args()
    validate()
    body = generated()
    if args.write:
        if AUDIT.exists() and not AUDIT.read_text(encoding="utf-8").startswith(STAMP):
            raise ValueError("refusing to overwrite handwritten Lean")
        AUDIT.write_text(body, encoding="utf-8", newline="\n")
    if AUDIT.read_text(encoding="utf-8") != body:
        raise ValueError("outdated TargetMap.lean. Run python scripts/targets.py --write")
    print(f"Matched {len(TARGETS)} source statements, {len(witnesses())} Lean witnesses")
    for key, pdf in [("P", args.paper_pdf), ("A", args.note_pdf)]:
        if pdf:
            if hashlib.sha256(pdf.read_bytes()).hexdigest() != CATALOGUE["documents"][key]["sha256"]:
                raise ValueError(f"incorrect PDF revision for {key}")
            print(f"Matched PDF for {key}")
    if args.log:
        data = reports(args.log.read_text(encoding="utf-8"))
        print(f"Checked {len(data)} Lean dependency records")


if __name__ == "__main__":
    main()
