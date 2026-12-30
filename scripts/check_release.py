"""Require a complete tracked manifest and scan the public tree for private identifiers."""
import re
import subprocess
from pathlib import Path

names = subprocess.check_output(["git", "ls-files", "-z"]).decode().split("\0")[:-1]
manifest = Path("SHA256SUMS").read_text().splitlines()
if [line[66:] for line in manifest] != [p for p in names if p != "SHA256SUMS"]:
    raise SystemExit("Unexpected or missing manifest entries")
blocked = re.compile(
    r"\bbot" r"farm\b|\bmac[- ]" r"studio\b|\bmi" r"ni\b|/(?:Users|home)/"
    r"|orca[_-]session[_-]id|(?:seat|dispatch)[_ -]id\s*[:=]|\b(?:ctx|task|seat|dispatch)_[a-f0-9]{8,}",
    re.I,
)
for name in names:
    if blocked.search(name) or blocked.search(Path(name).read_text()):
        raise SystemExit(f"Privacy check failed in {name}")
print(f"PASS manifest and privacy scan of {len(names)} files")
