"""Require a result for every module in order and check the totals."""
from pathlib import Path
import re
import sys


# Lean4Lean.Replay.addDeclAt emits one diagnostic after a successful
# declaration that took over one second. The driver uses compare=false.
TIMING = re.compile(
    r"ReplayAudit:(?:(?:thmDecl|defnDecl|opaqueDecl) \S+|"
    r"(?:inductDecl|mutualDefnDecl) \[[^\n]+\]): lean4lean took ([1-9]\d*)")


def validate(base):
    modules = (base / "modules.txt").read_text(encoding="utf-8").splitlines()
    raw = (base / "log.txt").read_text(encoding="utf-8").splitlines()
    log = []
    slow = {}
    for line in raw:
        if note := TIMING.fullmatch(line):
            elapsed = int(note[1])
            if elapsed <= 1000 or len(log) >= len(modules):
                raise ValueError("invalid replay timing diagnostic")
            slow[len(log)] = slow.get(len(log), 0) + elapsed
        else:
            log.append(line)
    if not modules or len(log) != len(modules) + 1:
        raise ValueError("incomplete replay log")
    constants = declarations = 0
    for i, (name, line) in enumerate(zip(modules, log[:-1], strict=True)):
        result = re.fullmatch(r"OK (\S+) (\d+) (\d+) (\d+)", line)
        if not result or result[1] != name:
            raise ValueError(f"missing replay of {name}")
        if slow.get(i, 0) > int(result[4]):
            raise ValueError(f"impossible replay time for {name}")
        constants += int(result[2])
        declarations += int(result[3])
    summary = re.fullmatch(
        r"DONE (\d+) modules (\d+) safe constants (\d+) declarations "
        r"(\d+) unsafe or partial companions (\d+) identical repeats", log[-1])
    if not summary or tuple(map(int, summary.groups()[:3])) != (len(modules), constants, declarations):
        raise ValueError("invalid totals")
    if not (constants > 0 and declarations > 0):
        raise ValueError("no checked definitions")
    print(f"Matched the full replay log for {len(modules)} modules")
    return log


if __name__ == "__main__":
    validate(Path(sys.argv[1]))
