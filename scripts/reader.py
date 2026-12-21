"""Build the self-contained reader pages for dilation-catalogue/docs/lean."""
import argparse
import json
from html import escape
from html.parser import HTMLParser
from pathlib import Path
import re
import subprocess
from urllib.request import Request, urlopen
from report import anchor, items, source
from targets import ROOT, TARGETS, SOURCES, declaration, validate, reports

REPO = "https://github.com/Ustcmilkquamtum/QuantumSwitch-Lean"
CAT = "https://ustcmilkquamtum.github.io/dilation-catalogue/"
ASSETS = ROOT / "website"


def checked_id(rev):
    if not re.fullmatch("[0-9a-f]{40}", rev):
        raise ValueError("Expected a full Git commit")
    return rev


def check_run(data, revision, run):
    expected = {"id": run, "head_sha": revision, "status": "completed",
                "conclusion": "success", "path": ".github/workflows/verify.yml",
                "html_url": f"{REPO}/actions/runs/{run}"}
    for key, value in expected.items():
        if data.get(key) != value:
            raise ValueError(f"GitHub run {run} has unexpected {key}: {data.get(key)!r}")
    for repo in ("repository", "head_repository"):
        if (data.get(repo) or {}).get("html_url") != REPO:
            raise ValueError(f"GitHub run {run} belongs to a different repository")
    if data.get("event") not in ("push", "workflow_dispatch") or data.get("head_branch") != "main":
        raise ValueError(f"GitHub run {run} is not a verification of main")


def verify_run(revision, run):
    """Only the published success badge needs a network request."""
    endpoint = REPO.replace("https://github.com/", "https://api.github.com/repos/")
    request = Request(f"{endpoint}/actions/runs/{run}",
                      headers={"Accept": "application/vnd.github+json",
                               "User-Agent": "QuantumSwitch-Lean-reader"})
    with urlopen(request, timeout=30) as response:
        data = json.load(response)
    check_run(data, revision, run)
    print(f"Verified GitHub Actions run {run} for {revision}")


def href(url, label):
    return f'<a href="{escape(url, quote=True)}">{escape(label)}</a>'


def number(key):
    return "A · Haar lemma" if key.endswith(".Haar") else key.replace(".T", " · T").replace(
        ".C", " · C").replace(".S", " · S")


def row_html(key, row, records, blob, group, checks):
    statement = SOURCES["statements"][key]
    tex = SOURCES["sources"]["paper"]["url"] if key.startswith("P.") else (
        SOURCES["sources"]["note"]["url"] + "#L" + str(statement["line"]))
    label = "Source archive" if key.startswith("P.") else "Original TeX"
    links = [href(source(key), f"PDF p. {row['page']} ↗"), href(tex, label),
             href(blob + f"Blueprint/{row['review']}.md", "Proof guide")]
    nodes = []
    for w in items(key):
        path, line = declaration(w)
        name = escape(w["name"].removeprefix("QuantumSwitch."))
        rec = records[w["name"]]
        modules, declarations = rec['modules'], rec['declarations']
        count = (f"{modules:,} local module{'s' if modules != 1 else ''} · "
                 f"{declarations:,} declaration{'s' if declarations != 1 else ''}")
        nodes.append(f'<li><a href="{blob}{path}#L{line}"><code>{name}</code></a>'
                     f'<span class="footnote">{count}</span></li>')
    src = f'{statement["file"]}, line {statement["line"]}'
    related = ""
    if row["related"]:
        related = '<p class="jump">See also &nbsp;' + "".join(
            href(("" if not group or k[0] == group else "../index.html") + "#" + anchor(k), k) for k in row["related"]) + "</p>"
    audits = [href(blob + "evidence/targets.md#" + anchor(key), "Dependencies and axioms")]
    counts = checks["namedChecks"]["byFile"] if checks else {}
    tests = [href(blob + f"Verification/{m}.lean", f"{m} · {counts[m]}" if counts else m)
             for m in row["audits"]]
    used = sorted({ax for w in items(key) for ax in records[w["name"]]["axioms"]})
    labels = [f"<code>{escape(ax)}</code>" for ax in used]
    axiom_list = (", ".join(labels[:-1]) + " and " + labels[-1]
                  if len(labels) > 1 else "".join(labels))
    depends = ("These proofs use " + axiom_list + "." if labels
               else "These proofs use no axioms.")
    specs = row.get("specifications", [])
    for spec in reversed(specs):
        module = "Letter" if key.startswith("P.") else "Note"
        path = f"Specifications/{module}.lean"
        file = (ROOT / path).read_text(encoding="utf-8")
        line = file.count("\n", 0, file.index("def " + spec + " : Prop")) + 1
        caption = "Compared statement" if len(specs) == 1 else "Compared · " + spec
        audits.insert(0, href(blob + path + "#L" + str(line), caption))
    return f"""<details class="result" id="{anchor(key)}" data-key="{key}">
  <summary><span class="key">{number(key)}</span><span class="name">{escape(row['title'])}</span><span class="check"><span aria-hidden="true">✓</span> Lean checked</span></summary>
  <div class="detail-body">
    <div>
      <p>{escape(row['claim'])}</p>
      <p class="route">{escape(row['route'])}</p>
      <p class="jump">{''.join(links)}</p>
      <p class="footnote">{escape(src)}</p>
      {related}
      <div class="audit-files">
        <span class="caps">{"Named checks per file" if counts else "Audit files"}</span>
        <p class="jump">{''.join(tests)}</p>
        <p class="footnote">Each file can check several related results.</p>
      </div>
    </div>
    <div>
      <span class="caps">Lean declarations</span>
      <ul>{''.join(nodes)}</ul>
      <p class="jump">{''.join(audits)}</p>
      <p class="footnote">Each count includes the named theorem and its local dependencies. {depends}</p>
      <p class="jump">{href('#' + anchor(key), 'Link to this result')}</p>
    </div>
  </div>
</details>"""


class Check(HTMLParser):
    def __init__(self):
        super().__init__()
        self.ids = set()
        self.links = []
        self.rows = []

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if ident := attrs.get("id"):
            if ident in self.ids:
                raise ValueError("repeated id " + ident)
            self.ids.add(ident)
        if tag == "details":
            self.rows.append(attrs["data-key"])
        if url := attrs.get("href"):
            self.links.append(url)


GROUPS = {
    "P": ("P · Letter and Supplement", "https://arxiv.org/abs/2611.10615v5", "arXiv v5 ↗"),
    "A": ("A · Accuracy note", CAT + "accuracy/", "Draft 3 ↗")
}
PAGES = {
    "": ("all", "Quantum switch proofs in Lean", "Formal verification",
         "How many calls to two unknown quantum channels does a circuit need to simulate their "
         "quantum switch? Explore the exact obstruction, the cost of approximation and the role of "
         "shared Stinespring dilations.",
         "P refers to the Letter and Supplement. A refers to Draft 3."),
    "P": ("paper", "The paper in Lean", "Letter and Supplemental Material · arXiv v5",
          "A circuit can approximate the quantum switch to any positive tolerance. "
          "Why is an exact simulation impossible, and how many queries does approximation cost?",
          "P identifies the Letter and Supplement. T and C denote the Letter’s theorems and corollaries."),
    "A": ("accuracy", "The accuracy note in Lean", "AI-generated research note · Draft 3",
          "What is the joint cost of increasing the dimension and reducing the error? "
          "A new lower bound matches the three-batch switch circuit for every dimension "
          "and allows adaptive choices of the next channel.",
          "A identifies Draft 3, including the unnumbered Haar lemma in Section S5.")
}


def test_text(group, keys, checks, blob):
    total = len(keys)
    witnesses = {w["name"] for k in keys for w in items(k)}
    compared = sum(len(TARGETS[k].get("specifications", [])) for k in keys)
    matched = f"The index covers {total} results."
    if group == "A":
        matched = f"The index covers {total - 1} numbered results and one unnumbered lemma."
    accounting = ""
    if not group:
        per_source = [{w["name"] for k in keys if k.startswith(c + ".") for w in items(k)}
                      for c in ("P", "A")]
        shared = per_source[0] & per_source[1]
        if shared == {"QuantumSwitch.Haar.Dual.vector_residual_bound"}:
            accounting = (f"The paper lists {len(per_source[0])} and the note lists {len(per_source[1])}. "
                          'The Haar bound shared by <a href="#p-s3-6">P.S3.6</a> and '
                          '<a href="#a-s5-haar">A.S5.Haar</a> counts once.')
        elif shared:
            accounting = "The total counts proofs used in both sources only once."
    if checks:
        if checks["witnesses"] != len({w["name"] for k in TARGETS for w in items(k)}):
            raise ValueError("unexpected witness total")
        for code in GROUPS:
            if group and code != group:
                continue
            label = "Paper" if code == "P" else "Accuracy"
            tests = checks["results"][label]
            project = [k for k in keys if k.startswith(code)]
            if tests["entries"] != len(project) or tests["witnesses"] != len({
                    w["name"] for k in project for w in items(k)}):
                raise ValueError("check the reader totals for " + label)
        replay = (f"Lean4Lean rechecked the mathematical declarations of all "
                  f"{checks['lean4lean']['modules']:,} local proof modules across both sources. "
                  "It starts with the imported external libraries. Both checkers also verified that "
                  f"{checks['identicalRepeats']:,} repeated declarations had identical proof terms.")
        named = checks["namedChecks"]
        named_link = href(blob + "evidence/audits.tsv",
                          f"{named['checks']:,} named checks on {named['distinctTheorems']:,} distinct theorems")
        audit_detail = (f"Across both sources, {len(named['byFile'])} files record " + named_link
                        + ". The same theorem can appear in several files.")
        replay_link = href(blob + "evidence/replay.tsv", "Per-module results")
        receipt = href(blob + "evidence/checks.json",
                       f"Project totals · {checks['theoremDeclarations']:,} theorem declarations"
                       f" · {checks['transitiveDeclarations']:,} declarations in the dependency closure")
    else:
        replay = ("Lean4Lean starts from the external libraries and checks each local proof "
                  "module in dependency order. See the verification guide for the scope of replay.")
        replay_link = href(blob + "scripts/replay/Driver.lean", "Replay code")
        audit_detail = ""
        receipt = "Local preview · replay data not attached"
    return {"WITNESSES": str(len(witnesses)), "TOTAL": str(total), "MATCHED": matched,
            "ACCOUNTING": accounting,
            "COMPARED": str(compared), "REPLAY": replay, "REPLAY_LINK": replay_link,
            "NAMED_CHECKS": audit_detail, "RECEIPT": receipt}


def render(revision, records, group, checks, run):
    blob = REPO + "/blob/" + checked_id(revision) + "/"
    key, title, edition, lead, hint = PAGES[group]
    selected = [k for k in TARGETS if not group or k.startswith(group + ".")]
    groups = []
    for code, (heading, url, link) in GROUPS.items():
        if group and code != group:
            continue
        entries = [row_html(k, TARGETS[k], records, blob, group, checks) for k in selected if k.startswith(code)]
        groups.append(f'<section class="group" aria-labelledby="heading-{code}">\n'
                      f'<div class="group-title"><h3 id="heading-{code}">{heading}</h3>'
                      f'{href(url, link)}</div>\n' + "\n".join(entries) + "\n</section>")
    template = (ASSETS / "template.html").read_text(encoding="utf-8")
    counts = {c: sum(k.startswith(c + ".") for k in TARGETS) for c in GROUPS}
    options = [("all", "All"), ("P", f"Paper · {counts['P']}"), ("A", f"Note · {counts['A']}")]
    filters = '<div class="tabs" role="group" aria-label="Filter by source">' + "".join(
        f'<button type="button" data-filter="{k}" aria-pressed="{str(k == "all").lower()}">{text}</button>'
        for k, text in options) + "</div>"
    siblings = (href("../index.html", "All Lean results") +
                (href("../paper/index.html", "Paper →") if group == "A"
                 else href("../accuracy/index.html", "Accuracy note →"))) if group else ""
    if group:
        filters = '<span class="hint">Search these results</span>'
    statements = " · ".join(href(blob + f"Specifications/{name}.lean", label)
        for code, name, label in [("P", "Letter", "Paper statements"), ("A", "Note", "Note statements")]
        if not group or code == group)
    if run is not None and (not checks or run < 1):
        raise ValueError("a run link requires the checked release records and a positive run ID")
    examples = "".join((ASSETS / (code + "-check.html")).read_text(encoding="utf-8")
                       for code in ("paper", "accuracy") if not group or key == code)
    subs = {"INTRO": (ASSETS / (key + ".html")).read_text(encoding="utf-8"),
            "EXAMPLES": examples, "P_TOTAL": str(counts["P"]), "A_TOTAL": str(counts["A"]),
            "STATEMENTS": statements,
            "STYLE": (ASSETS / "reader.css").read_text(encoding="utf-8"),
            "SCRIPT": (ASSETS / "reader.js").read_text(encoding="utf-8"),
            "GROUPS": "\n".join(groups), "BLOB": blob, "CAT": CAT, "REPO": REPO,
            "REV": revision, "SHORT": revision[:8], "TITLE": title, "EDITION": edition,
            "CANONICAL": CAT + "lean/" + (key + "/" if group else ""),
            "LEAD": lead, "HINT": hint, "SIBLINGS": siblings, "FILTERS": filters,
            "DESCRIPTION": escape(lead, quote=True),
            "RUN": REPO + (f"/actions/runs/{run}" if run else "/actions/workflows/verify.yml"),
            "RUN_LABEL": ('<span class="passed">✓ Passed</span> · GitHub Actions' if run
                          else "GitHub Actions"),
            **test_text(group, selected, checks, blob)}
    page = template
    for marker, content in subs.items():
        page = page.replace("%%" + marker + "%%", content.rstrip())
    if "%%" in page:
        raise ValueError("unresolved template variable")
    checker = Check()
    checker.feed(page)
    checker.close()
    if checker.rows != selected:
        raise ValueError("incomplete result index")
    return page, checker


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("revision", type=checked_id)
    parser.add_argument("--output", type=Path, default=ROOT / ".lake/reader/index.html")
    parser.add_argument("--run", type=int, help="successful GitHub Actions run for the given revision")
    parser.add_argument("--release", action="store_true", help="require complete evidence and all linked files")
    args = parser.parse_args()
    if args.run is not None:
        if not args.release or args.run < 1:
            parser.error("--run requires --release and a positive run ID")
        subprocess.run(["git", "diff", "--exit-code", "--quiet", args.revision, "--"],
                       check=True, cwd=ROOT)
    validate()
    stored = json.loads((ROOT / "evidence/targets.json").read_text(encoding="utf-8"))
    records = reports("\n".join("QS_TARGET " + json.dumps(r) for r in stored.values()))
    path = ROOT / "evidence/checks.json"
    checks = json.loads(path.read_text(encoding="utf-8")) if path.exists() else None
    if args.release:
        from receipts import validate_saved
        checks = validate_saved()
    if args.run is not None:
        verify_run(args.revision, args.run)
    out = args.output.resolve()
    if out.name != "index.html":
        parser.error("the output must be named index.html")
    result = {}
    for group, (name, *_) in PAGES.items():
        file = out.parent / name / "index.html" if group else out
        result[file] = render(args.revision, records, group, checks, args.run)
    blob = REPO + "/blob/" + args.revision + "/"
    for file, (_, checker) in result.items():
        for url in checker.links:
            route, _, fragment = url.partition("#")
            if route.startswith("https://"):
                if args.release and route.startswith(blob):
                    target = ROOT / route[len(blob):]
                    if not target.is_file():
                        raise ValueError(f"broken source link {url}")
                    if re.fullmatch("L[0-9]+", fragment):
                        if int(fragment[1:]) > len(target.read_text(encoding="utf-8").splitlines()):
                            raise ValueError(f"invalid source line {url}")
                continue
            target = (file.parent / route).resolve() if route else file
            if target not in result or (fragment and fragment not in result[target][1].ids):
                raise ValueError(f"bad link from {file} to {url}")
    for file, (page, checker) in result.items():
        file.parent.mkdir(exist_ok=True, parents=True)
        file.write_text(page, encoding="utf-8", newline="\n")
        print(f"Checked {len(checker.rows)} entries and {len(checker.links)} links in {file.relative_to(out.parent)}")


if __name__ == "__main__":
    main()
