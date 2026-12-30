"""Cross-check Lean's printed dependencies against the declarations in the two gates."""
import re
import sys
from pathlib import Path

expected = re.findall(r"^\s*--theorem (\S+)", Path("verify.sh").read_text(), re.M)
output = Path(sys.argv[1]).read_text()
matches = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", output)
if len(set(expected)) != 21 or [name for name, _ in matches] != expected:
    raise SystemExit("Missing or unexpected #print axioms result")
for name, deps in matches:
    extra = set(deps.replace(",", " ").split()) - {"propext", "Classical.choice", "Quot.sound"}
    if extra:
        raise SystemExit(f"{name} uses unexpected axioms {extra}")
print("PASS #print axioms for all 21 headline and bridge declarations")
