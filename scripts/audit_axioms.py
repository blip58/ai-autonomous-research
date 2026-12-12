"""Check Lean's #print axioms output for Experiment 001's top-level theorems."""

import re
import sys
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(
    r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
    re.MULTILINE,
)


def audit(source, output):
    # The experiment uses unqualified top-level names. Fail if Lean's reports
    # and the declarations in this convention stop matching one-to-one.
    names = re.findall(r"^\s*(?:theorem|lemma)\s+(\S+)", source, re.MULTILINE)
    if not names or len(set(names)) != len(names):
        raise ValueError("expected unique top-level theorem names")
    seen = set()
    for name, axioms in REPORT.findall(output):
        if name in seen or name not in names:
            raise ValueError(f"unexpected or duplicate report for {name}")
        extra = {a.strip() for a in axioms.split(",") if a.strip()} - ALLOWED
        if extra:
            raise ValueError(f"{name} depends on {sorted(extra)}")
        seen.add(name)
    if seen != set(names):
        raise ValueError(f"missing axiom reports for {sorted(set(names) - seen)}")
    return len(seen)


if __name__ == "__main__":
    source, log = (Path(p).read_text(encoding="utf-8") for p in sys.argv[1:])
    print(f"Axiom audit passed for {audit(source, log)} theorems.")
