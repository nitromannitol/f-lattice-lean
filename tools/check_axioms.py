#!/usr/bin/env python3
"""Check the output of `lake env lean checks/HeadlineAxiomReport.lean`.

Every requested declaration must have exactly one report and depend only on the
three standard axioms. Any error or warning line fails the check.
"""

import re
import sys
from collections import Counter
from pathlib import Path

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
AUDIT_SOURCE = Path(__file__).resolve().parents[1] / "checks" / "HeadlineAxiomReport.lean"
REQUEST = re.compile(r"^[ \t]*#print[ \t]+axioms[ \t]+(\S+)", re.MULTILINE)
REPORT = re.compile(
    r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)[ \t]*$",
    re.MULTILINE,
)


def main(path):
    text = Path(path).read_text(encoding="utf-8")
    expected = Counter(REQUEST.findall(AUDIT_SOURCE.read_text(encoding="utf-8")))
    reports = REPORT.findall(text)
    actual = Counter(name for name, _ in reports)
    problems = []
    if not expected:
        problems.append(f"no axiom report requests found in {AUDIT_SOURCE.name}")
    if re.search(r"^(error|warning):", text, re.MULTILINE):
        problems.append("the axiom report build emitted an error or a warning")
    for name in sorted((expected - actual).elements()):
        problems.append(f"missing axiom report for {name}")
    for name in sorted((actual - expected).elements()):
        problems.append(f"unexpected or duplicate axiom report for {name}")
    for name, axioms in reports:
        used = {a.strip() for a in axioms.split(",") if a.strip()}
        extra = used - STANDARD
        if extra:
            problems.append(f"{name} depends on {sorted(extra)}")
        print(f"{name}: {', '.join(sorted(used))}")
    if problems:
        for problem in problems:
            print("FAIL:", problem)
        return 1
    print("OK: every headline declaration depends only on propext, Classical.choice and Quot.sound")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
