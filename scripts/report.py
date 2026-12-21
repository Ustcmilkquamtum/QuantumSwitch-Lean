"""Publish checked declaration traces and render a navigable source concordance."""
from pathlib import Path
import argparse
import json

from targets import ROOT, validate, declaration, reports, TARGETS, SOURCES, CATALOGUE


def anchor(key):
    return key.lower().replace(".", "-")


def source(key):
    row = TARGETS[key]
    return CATALOGUE["documents"][key[0]]["pdf"] + "#page=" + str(row["page"])


def reference(key):
    info = SOURCES["statements"][key]
    loc = info["file"] + " L" + str(info["line"])
    if key[0] == "A":
        link = SOURCES["sources"]["note"]["url"] + "#L" + str(info["line"])
        return f"[{loc}]({link})"
    return f"[{loc}]({SOURCES['sources']['paper']['url']})"


def items(key):
    row = TARGETS[key]
    result = list(row["witnesses"])
    for spec in reversed(row.get("specifications", [])):
        result.insert(0, {"name": "QuantumSwitch.Specifications." + spec,
                          "module": "Specifications.Proved" + ("Letter" if key[0] == "P" else "Note")})
    return result


def link(item, base=""):
    path, line = declaration(item)
    short = item["name"].removeprefix("QuantumSwitch.")
    return f"[{chr(96)}{short}{chr(96)}]({base}{path}#L{line})"


def group_title(key):
    return "P · Letter and Supplement" if key == "P" else "A · Accuracy note, Draft 3"


def index():
    out = ["# Theorem index", "",
        "P identifies the Letter and Supplement in arXiv v5. A identifies Draft 3 of the accuracy note. "
        "The 46 numbered results and the unnumbered Haar lemma have individual entries. "
        "The descriptions below are short reading aids. Follow a PDF link for the complete statement.", "",
        "Each entry links the original page, a Lean declaration and its verification record. "
        "The [source inventory](Blueprint/sources.json) gives the source file, line and SHA-256 digest. "
        "The [proof guides](Blueprint/README.md) document the derivations. "
        "See [scope and differences](CORRECTIONS.md) before interpreting a route check.", ""]
    for group in "PA":
        out.extend(["## " + group_title(group), "",
            "| ID and PDF | Claim | Main declaration | Proof and dependencies |",
            "| --- | --- | --- | --- |"])
        for key, row in TARGETS.items():
            if key[0] != group:
                continue
            out.append(f"| [{key}]({source(key)}) | {row['claim']} | {link(row['witnesses'][0])} | "
                       f"[Guide](Blueprint/{row['review']}.md) · [Record](evidence/targets.md#{anchor(key)}) |")
        out.append("")
    out.extend(["## Other results and shared interfaces", "",
        "* [Named calls and exactness](Blueprint/Exact.md) and the [dilation interface](Verification/JointReference.lean).",
        "* [Named schedules, stopping and zero-mass branches](Blueprint/ReviewModel.md).",
        "* [Ordinary ABA, shared dilation and the explicit error bound](Blueprint/Upper.md).",
        "* [Complete trace distance and the induced norm](Verification/InducedDiamond.lean).",
        "* [The threshold at error one half](Verification/Threshold.lean).",
        "* [Applications in S4.A–E](Blueprint/Applications.md) and their [checks](Verification/Applications.lean).",
        "* [Allocation tests](Blueprint/AllocationTests.md), the [separation crossover](Verification/Separation.lean) "
        "and the [known-budget comparison](Verification/Encoded.lean)."])
    return "\n".join(out) + "\n"


def traces(records):
    out = ["# Per-result verification records", "",
        "The [machine-readable records](targets.json) come from the "
        "[Lean traversal](../Verification/TargetAudit.lean). Every named declaration was checked to be a "
        "theorem in the module linked here. For each witness, the two counts give the size of its "
        "transitive project closure, including the witness. The axiom traversal continues through "
        "external imports as well. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.", "",
        "The list of indexed dependencies includes only other named witnesses reached through types "
        "or proof terms. Two results can share an underlying lemma without either theorem calling the other. "
        "Source cross-references serve as a separate reading guide.", ""]
    for key, row in TARGETS.items():
        out.extend([f'<a id="{anchor(key)}"></a>', "", "## " + key + " · " + row["title"], "",
                    f"[PDF p. {row['page']}]({source(key)}) · {reference(key)} · "
                    f"[Proof guide](../Blueprint/{row['review']}.md)", "",
                    row["claim"], "", row["route"], ""])
        if row.get("specifications"):
            mod = "Letter" if key.startswith("P.") else "Note"
            out.extend([f"[Public statements](../Specifications/{mod}.lean) · "
                        f"[Comparator configuration](../ComparatorChallenges/{mod.lower()}.json)", ""])
        out.extend(["| Checked witness | Modules | Declarations | Axioms |", "| --- | ---: | ---: | --- |"])
        used = set()
        for item in items(key):
            rec = records[item["name"]]
            used.update(rec["uses"])
            ax = ", ".join(f"`{ax}`" for ax in rec["axioms"]) or "none"
            out.append(f"| {link(item, '../')} | {rec['modules']:,} | {rec['declarations']:,} | {ax} |")
        out.append("")
        out.extend(["**Audit modules**  " + " · ".join(
            f"[{a}](../Verification/{a}.lean)" for a in row["audits"]), ""])
        used.difference_update(item["name"] for item in items(key))
        if used:
            out.extend(["**Other indexed dependencies reached in Lean**  " + ", ".join(
                link(records[n], "../") for n in sorted(used)), ""])
        if row["related"]:
            out.extend(["**Related manuscript results**  " + " · ".join(
                f"[{k}](#{anchor(k)})" for k in row["related"]), ""])
    return "\n".join(out).rstrip() + "\n"


def sync(path, text, write):
    if write:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8", newline="\n")
    if path.read_text(encoding="utf-8") != text:
        raise ValueError(f"stale {path.relative_to(ROOT)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--log", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    validate()
    data = ROOT / "evidence/targets.json"
    if args.log:
        records = reports(args.log.read_text(encoding="utf-8"))
    else:
        records = json.loads(data.read_text(encoding="utf-8"))
        records = reports("\n".join("QS_TARGET " + json.dumps(r) for r in records.values()))
    sync(data, json.dumps(records, indent=2, ensure_ascii=False) + "\n", args.write)
    sync(ROOT / "THEOREMS.md", index(), args.write)
    sync(ROOT / "evidence/targets.md", traces(records), args.write)
    print(f"Verified all {len(records)} witness records for {len(TARGETS)} source entries")


if __name__ == "__main__":
    main()
