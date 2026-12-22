"""Check the output of lean Audit.lean against the standard Lean axiom set."""
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
source = root / (sys.argv[2] if len(sys.argv) > 2 else "Audit.lean")
expected = set(re.findall(r"^#print axioms (\S+)", source.read_text(encoding="utf8"), re.M))
report = Path(sys.argv[1]).read_text(encoding="utf8")
if "error:" in report or "sorryAx" in report:
    raise SystemExit("Audit output contains an error or a proof hole")
allowed = {"Classical.choice", "propext", "Quot.sound"}
seen = set()
for name, deps in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", report):
    extra = {s.strip() for s in deps.split(",") if s.strip()} - allowed
    if extra:
        raise SystemExit(f"Unexpected dependencies on {name} {sorted(extra)}")
    seen.add(name)
seen.update(re.findall(r"'([^']+)' does not depend on any axioms", report))
if not expected or seen != expected:
    raise SystemExit(f"Check audit output for {sorted(seen ^ expected)}")
print(f"Checked axiom dependencies of {len(seen)} declarations")
