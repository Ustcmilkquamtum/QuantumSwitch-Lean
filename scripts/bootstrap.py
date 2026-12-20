"""Fetch pinned source trees without their histories and identify cache inputs.

Running without --fetch only checks an existing installation. The cache
list covers the actual project, vendored LeanHaar modules and transitive
QIT imports. No project .olean is downloaded.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import time

from modules import ROOT, read_graph


def git(path, *args):
    return subprocess.check_output(["git", "-C", path, *args], text=True).strip()


def dependency(base, item, fetch):
    name, url, sha = (item[key] for key in ("name", "url", "rev"))
    if (item["type"] != "git" or not re.fullmatch("[A-Za-z0-9_-]+", name)
            or not re.fullmatch(r"https://github\.com/[\w.-]+/[\w.-]+", url)
            or not re.fullmatch("[a-f0-9]{40}", sha)):
        raise ValueError(f"invalid pinned source {name}")
    path = base / name
    if not path.exists() and fetch:
        path.mkdir(parents=True)
        git(path, "init", "--quiet")
        git(path, "remote", "add", "origin", url)
    if not (path / ".git").exists() or git(path, "remote", "get-url", "origin") != url:
        raise ValueError(f"missing source or incorrect origin for {name}")
    head = subprocess.run(["git", "-C", path, "rev-parse", "--verify", "--quiet", "HEAD"],
                          text=True, stdout=subprocess.PIPE, check=False)
    if head.returncode and fetch:
        if any(p.name != ".git" for p in path.iterdir()):
            raise ValueError(f"expected an empty working tree in {name}")
        for attempt in range(3):
            try:
                git(path, "fetch", "--quiet", "--depth=1", "--no-tags", "origin", sha)
                break
            except subprocess.CalledProcessError:
                if attempt == 2:
                    raise
                time.sleep(2 ** (attempt + 1))
        git(path, "checkout", "--quiet", "--detach", sha)
    if git(path, "rev-parse", "HEAD") != sha or git(path, "status", "--porcelain",
                                                     "--untracked-files=no"):
        raise ValueError(f"modified tracked sources or wrong revision in {name}")
    print(f"Verified {name} {sha}", file=sys.stderr, flush=True)


def mathlib_imports(base):
    seen, math = set(), set()

    def visit(mod):
        if mod in seen:
            return
        seen.add(mod)
        if mod == "Mathlib" or mod.startswith("Mathlib."):
            math.add(mod)
        elif mod.startswith("QIT."):
            path = base / "QIT" / Path(*mod.split(".")).with_suffix(".lean")
            for imp in re.findall(r"^(?:(?:public|private|meta) )*import\s+(?:all\s+)?([\w.]+)",
                                  path.read_text(encoding="utf-8"), re.M):
                visit(imp)

    for imports in read_graph().values():
        for mod in imports:
            visit(mod)
    if len(math) < 1 or "Mathlib" in math:
        raise ValueError("expected a nonempty list of selective Mathlib imports")
    return sorted(math)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true")
    parser.add_argument("--cache", action="store_true", help="retrieve the selected Mathlib cache")
    parser.add_argument("--replay", action="store_true", help="use the replay driver manifest")
    args = parser.parse_args()
    if args.replay and args.cache:
        parser.error("the replay driver has no Mathlib dependency")
    checkout = ROOT / "scripts/replay" if args.replay else ROOT
    manifest = json.loads((checkout / "lake-manifest.json").read_text(encoding="utf-8"))
    base = checkout / ".lake/packages"
    for item in manifest["packages"]:
        dependency(base, item, args.fetch)
    if args.replay:
        return
    math = mathlib_imports(base)
    print(f"Found {len(math)} direct Mathlib imports", flush=True)
    if args.cache:
        subprocess.run(["lake", "--no-cache", "exe", "cache", "get", *math],
                       cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
