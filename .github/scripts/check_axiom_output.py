#!/usr/bin/env python3
"""Check the output of a Lean file of `#print axioms` lines.

Usage: check_axiom_output.py <output file>
Pass: at least one `depends on axioms` line, each one parsed, each axiom one of
`propext`, `Classical.choice`, `Quot.sound`, and no `sorryAx` and no `error` in the output.
"""
import re
import sys

text = open(sys.argv[1]).read()
if "sorryAx" in text:
    print("sorryAx found")
    sys.exit(1)
if re.search(r"\berror\b", text):
    print("error line found")
    sys.exit(1)
pat = re.compile(r"^'([^\n]+)' depends on axioms: \[([^\]]*)\]$", re.M | re.S)
matches = pat.findall(text)
if not matches:
    print("no axiom lines found")
    sys.exit(1)
allowed = {"propext", "Classical.choice", "Quot.sound"}
bad = []
for name, body in matches:
    axs = [a.strip() for a in body.split(",") if a.strip()]
    if any(a not in allowed for a in axs):
        bad.append((name, axs))
if bad:
    print("unexpected axioms:", bad)
    sys.exit(1)
if len(matches) != text.count("depends on axioms:"):
    print("unparsed axiom line")
    sys.exit(1)
none = text.count("does not depend on any axioms")
print(f"Axiom audit PASS: {len(matches)} declarations with standard axioms only, {none} with no axioms.")
