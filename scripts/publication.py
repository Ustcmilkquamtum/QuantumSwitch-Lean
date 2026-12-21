"""Check the repository manifest, reader inputs and relative documentation links."""
import argparse
import json
import re
from urllib.parse import unquote, urlsplit

from targets import ROOT, SOURCES, TARGETS, ALLOWED, validate
from report import anchor


def read(path):
    return path.read_text(encoding="utf-8")


def check_manifest():
    # formalization.yaml uses the JSON subset of YAML for a dependency-free check.
    m = json.loads(read(ROOT / "formalization.yaml"))
    if m["toolchain"] != read(ROOT / "lean-toolchain").strip():
        raise ValueError("manifest toolchain differs from lean-toolchain")
    if set(m["permitted_axioms"]) != ALLOWED:
        raise ValueError("unexpected manifest axioms")
    paths = {"inventory": "Blueprint/sources.json", "correspondence": "Blueprint/targets.json",
             "model": "ComparatorChallenges/model.json", "targets": "evidence/targets.json",
             "workflow": ".github/workflows/verify.yml", "instructions": "VERIFICATION.md",
             "summary": "evidence/checks.json", "replay": "evidence/replay.tsv",
             "named_checks": "evidence/audits.tsv"}
    for name, path in paths.items():
        if m[name] != path or not (ROOT / path).is_file():
            raise ValueError(f"missing or unexpected manifest path for {name}")
    if m["audit"] != "Verification" or [s["id"] for s in m["manuscripts"]] != ["P", "A"]:
        raise ValueError("unexpected entry points")
    for src, (key, group, module) in zip(m["manuscripts"], [
            ("paper", "Paper", "Letter"), ("note", "Accuracy", "Note")], strict=True):
        code = src["id"] + "."
        if (src["source"] != SOURCES["sources"][key]["url"] or src["build"] != group
                or src["statements"] != f"Specifications/{module}.lean"
                or src["proofs"] != f"Specifications/Proved{module}.lean"
                or src["comparison"] != f"ComparatorChallenges/{module.lower()}.json"
                or src["results"] != sum(k.startswith(code) for k in TARGETS)):
            raise ValueError(f"inconsistent manuscript inventory for {group}")
        for path in (group + ".lean", src["statements"], src["proofs"], src["comparison"]):
            if not (ROOT / path).is_file():
                raise ValueError(f"missing entry point {path}")
    print("Matched the project manifest and the two manuscript inventories")


def check_docs():
    docs = sorted([*ROOT.glob("*.md"), *(ROOT / "Blueprint").glob("*.md"),
                   *(ROOT / "Accuracy/Optimal").rglob("*.md"),
                   *(ROOT / "vendor").rglob("*.md"), *(ROOT / "evidence").glob("*.md")])
    evidence = ROOT / "evidence/targets.md"
    ids = re.findall(r'<a id="([^"]+)"', read(evidence))
    if ids != [anchor(k) for k in TARGETS]:
        raise ValueError("result anchors differ from source order")
    links = 0
    for source in docs:
        for link in re.findall(r"\]\(([^)]+)\)", read(source)):
            url = urlsplit(link)
            if url.scheme == "https" and url.netloc:
                continue
            if url.scheme or url.netloc or url.query:
                raise ValueError(f"unexpected local URL in {source.name}: {link}")
            path = (source.parent / unquote(url.path)).resolve() if url.path else source
            if not path.is_relative_to(ROOT) or not path.exists():
                raise ValueError(f"broken link in {source.name}: {link}")
            if frag := url.fragment:
                if re.fullmatch("L[1-9][0-9]*", frag):
                    if int(frag[1:]) > len(read(path).splitlines()):
                        raise ValueError(f"missing line {link}")
                elif path != evidence or frag not in ids:
                    raise ValueError(f"missing anchor {link}")
            links += 1
    print(f"Checked {links} internal links in {len(docs)} Markdown documents")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.parse_args()
    validate()
    check_manifest()
    check_docs()


if __name__ == "__main__":
    main()
