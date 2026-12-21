#!/usr/bin/env python3
"""Run `scripts/lean_gate.py` for the upstream bridge, accepting exactly one kind of flagged line.

The gate's source scan flags «quoted» names because it cannot read them reliably. The pinned
upstream problem files carry numeric module names (`FormalConjectures.ErdosProblems.«39»`), so the
bridge module must use one quoted name, in its import line. This wrapper first runs the scan alone
(`--no-build --json`) and accepts nothing; it checks that nothing is banned, that the flagged list
holds exactly one «quoted» entry per file listed in QUOTED_IMPORTS, and that every quoted name in
those files sits on an `import <prefix>«<digits>»` line. Only then does it rerun the full gate with
`--accept-flagged`, and it exits with the gate's code. Any other flagged construct fails.

    python3 scripts/gate_upstream.py -- <lean_gate.py arguments>
"""
import json
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
GATE = ROOT / "scripts" / "lean_gate.py"
# bridge file -> the module prefix whose numeric last component is the only quoted name allowed
QUOTED_IMPORTS = {"Erdos203/UpstreamCheck.lean": "FormalConjectures.ErdosProblems."}
QUOTED_LINE = re.compile(r"^\s*import\s+(?P<prefix>[\w.]+)«(?P<num>\d+)»\s*$")
FLAGGED_QUOTED = re.compile(r"^(?P<file>[^:]+):(?P<line>\d+): «quoted» name")
REASON = ("quoted numeric component of a pinned upstream module name, on an import line "
          "(checked by scripts/gate_upstream.py)")


def scan_only(args):
    scan_args, skip = [], False
    for arg in args:
        if skip:
            skip = False
            continue
        if arg == "--theorem":
            skip = True
            continue
        scan_args.append(arg)
    proc = subprocess.run([sys.executable, str(GATE), "--no-build", "--json"] + scan_args,
                          cwd=str(ROOT), capture_output=True, text=True)
    try:
        return json.loads(proc.stdout)
    except ValueError:
        print(proc.stdout[-2000:])
        print(proc.stderr[-2000:])
        raise RuntimeError("lean_gate.py --no-build --json produced no result")


def check_flagged(result):
    """Problems with the source scan: anything banned, or any flagged item beyond the quoted import lines."""
    scan = result["source_scan"]
    problems = ["banned: " + text for text in scan["banned"]]
    scanned = [f.replace("\\", "/") for f in scan["files"]]
    seen = {}
    for text in scan["flagged"]:
        match = FLAGGED_QUOTED.match(text)
        if match and match.group("file") in QUOTED_IMPORTS and match.group("file") not in seen:
            seen[match.group("file")] = int(match.group("line"))
        else:
            problems.append("flagged, not accepted: " + text)
    for rel, prefix in QUOTED_IMPORTS.items():
        if rel not in scanned:
            continue  # this gate run does not reach the file
        path = ROOT / rel
        if not path.is_file():
            problems.append("%s: missing bridge file" % rel)
            continue
        quoted = [(i + 1, text) for i, text in enumerate(path.read_text(encoding="utf-8").splitlines())
                  if "«" in text]
        for number, text in quoted:
            match = QUOTED_LINE.match(text)
            if not match or match.group("prefix") != prefix:
                problems.append("%s:%d: quoted name outside an `import %s«<digits>»` line" % (rel, number, prefix))
        if quoted and seen.get(rel) != quoted[0][0]:
            problems.append("%s: the gate flagged line %s, the quoted import is at line %d"
                            % (rel, seen.get(rel), quoted[0][0]))
        if not quoted and rel in seen:
            problems.append("%s: flagged by the gate, but holds no quoted name" % rel)
    return problems


def main():
    if "--" not in sys.argv:
        print(__doc__)
        return 2
    args = sys.argv[sys.argv.index("--") + 1:]
    scan = scan_only(args)
    problems = check_flagged(scan)
    for problem in problems:
        print("FAIL source scan: " + problem, flush=True)
    if problems:
        print("RESULT: FAIL", flush=True)
        return 1
    flagged = len(scan["source_scan"]["flagged"])
    print("PASS source scan: %s" % ("the only flagged construct (%d) is the quoted numeric upstream module name on the "
                                   "import line" % flagged if flagged else "nothing is flagged in this run"), flush=True)
    return subprocess.run([sys.executable, str(GATE), "--accept-flagged", REASON] + args, cwd=str(ROOT)).returncode


if __name__ == "__main__":
    sys.exit(main())
