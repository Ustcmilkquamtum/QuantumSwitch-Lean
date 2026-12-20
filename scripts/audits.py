"""Record named checks from Verification.checkTheorem, including repeated uses across files."""
from collections import Counter
import re

from targets import ROOT, ALLOWED, MODELS, TARGETS


HEADER = "audit\ttheorem\taxioms"
CHECK = re.compile(r"^info: (?:\./)?Verification/(\w+)\.lean:\d+:\d+: "
                   r"(\S+) uses \[([^\]\n]*)\]$", re.M)
PHYSICAL = re.compile(r"^info: (?:\./)?Verification/ScorePhysical\.lean:\d+:\d+: "
                      r"A\.S2\.1 has matching physical statements and a separate density derivation$", re.M)


def summarize(table, targets):
    lines = table.splitlines()
    if not lines or lines[0] != HEADER or lines[1:] != sorted(lines[1:]):
        raise ValueError("invalid named-check table")
    checks = {}
    by_name = {}
    for line in lines[1:]:
        audit, theorem, names = line.split("\t")
        axioms = tuple(names.split(",")) if names else ()
        if not theorem.startswith("QuantumSwitch.") or (audit, theorem) in checks:
            raise ValueError("invalid or repeated named check")
        if tuple(sorted(set(axioms))) != axioms or not set(axioms).issubset(ALLOWED):
            raise ValueError("unexpected axiom in named check")
        if by_name.setdefault(theorem, axioms) != axioms:
            raise ValueError("inconsistent axioms across named checks")
        checks[audit, theorem] = axioms

    counts = Counter(module for module, _ in checks)
    expected = {p.stem for p in (ROOT / "Verification").glob("*.lean")}
    expected -= {"Audit", "TargetAudit", "FullAudit"}
    if set(counts) != expected or any(not set(row["audits"]).issubset(counts)
                                      for row in TARGETS.values()):
        raise ValueError("incomplete set of named audit files")
    for module, wanted in (("TargetMap", set(targets)), ("Specifications", set(MODELS))):
        if {t for m, t in checks if m == module} != wanted:
            raise ValueError("unexpected list of named checks in " + module)
    for name, row in targets.items():
        if checks["TargetMap", name] != tuple(sorted(row["axioms"])):
            raise ValueError("named check disagrees with the target record for " + name)
    return {"checks": len(checks), "distinctTheorems": len(by_name),
            "byFile": dict(sorted(counts.items()))}


def extract(log, targets):
    if len(PHYSICAL.findall(log)) != 1:
        raise ValueError("missing or repeated A.S2.1 type and dependency comparison")
    lines = []
    for audit, name, axioms in CHECK.findall(log):
        names = ",".join(sorted(axioms.split(", ")))
        lines.append(f"{audit}\t{name}\t{names}")
    table = "\n".join([HEADER, *sorted(lines)]) + "\n"
    return summarize(table, targets), table
