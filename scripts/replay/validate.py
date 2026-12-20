"""Require a result for every module in order and check the totals."""
from pathlib import Path
import re
import sys


def validate(base):
    modules = (base / "modules.txt").read_text(encoding="utf-8").splitlines()
    log = (base / "log.txt").read_text(encoding="utf-8").splitlines()
    if not modules or len(log) != len(modules) + 1:
        raise ValueError("incomplete replay log")
    constants = declarations = 0
    for name, line in zip(modules, log[:-1], strict=True):
        result = re.fullmatch(r"OK (\S+) (\d+) (\d+) (\d+)", line)
        if not result or result[1] != name:
            raise ValueError(f"missing replay of {name}")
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


if __name__ == "__main__":
    validate(Path(sys.argv[1]))
