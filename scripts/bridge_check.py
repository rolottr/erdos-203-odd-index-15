#!/usr/bin/env python3
"""Bridge controls for the pinned Formal Conjectures link (see Erdos203/UpstreamCheck.lean).

`checks/bridge/Negative.lean` holds statements that must NOT compile. Each block starts with a
`-- PLANTED` marker line and states an over-claim, or a wrong transcription of the upstream
statement, together with a plausible proof. The kernel must report an error inside every block,
and that error must be a failed proof (a type mismatch, an unsolved goal, a failed decision):
a name that cannot be resolved, a missing import or a syntax error would fail for the wrong
reason and is rejected here. `checks/bridge/Positive.lean` holds the corrected twins and must
compile.

    python3 scripts/bridge_check.py [--self-test]

`--self-test` plants five harness failures in temporary files and requires the harness to
reject each one: a planted block that compiles, a block that fails only through an unknown
identifier, a block with a syntax error, and a positive file that fails. Checks are explicit
`if ...: raise` tests, so `python3 -O` changes nothing. Exit 0 when everything is as expected.
"""
import argparse
import pathlib
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
NEGATIVE = ROOT / "checks" / "bridge" / "Negative.lean"
POSITIVE = ROOT / "checks" / "bridge" / "Positive.lean"
MARKER = re.compile(r"^\s*--\s*PLANTED\b")
# `path:line:col: error: message` or `path:line:col: error(lean.code): message`
ERROR = re.compile(r"^(?P<file>[^:\n]+):(?P<line>\d+):(?P<col>\d+): error(?:\([\w.]+\))?: (?P<msg>.*)$", re.M)
# a failed proof, which is what a planted over-claim must produce
FAILED_PROOF = ("type mismatch", "unsolved goals", "failed to reduce to true/false",
                "tactic '", "could not prove the goal", "failed to find contradiction", "failed to unify",
                "exact tactic failed", "not a definitional equality")
# a failure that says nothing about the claim
WRONG_REASON = ("unknown identifier", "unknown constant", "unknown import", "unknown declaration",
                "failed to resolve", "no such file", "could not find", "unexpected",
                "expected token", "bad import", "declaration has metavariables",
                "failed to synthesize", "elaboration error", "unresolved", "failed to compile",
                "cannot find", "invalid `⟨")


def compile_lean(path):
    """`lake env lean -DautoImplicit=false path`: (exit code, output). Auto-bound implicit variables are
    switched off so that an unknown name is an error instead of a silently bound variable; a timeout or
    a missing `lake` is a harness failure."""
    try:
        proc = subprocess.run(["lake", "env", "lean", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                               str(path)], cwd=str(ROOT), capture_output=True, text=True, timeout=1800)
    except (OSError, subprocess.SubprocessError) as exc:
        raise RuntimeError("could not run `lake env lean %s`: %r" % (path, exc))
    return proc.returncode, proc.stdout + proc.stderr


def blocks(lines):
    """Line ranges (1-based, inclusive) of the `-- PLANTED` blocks, in file order."""
    starts = [i + 1 for i, text in enumerate(lines) if MARKER.match(text)]
    if not starts:
        raise RuntimeError("%s: no `-- PLANTED` marker" % NEGATIVE.name)
    return [(start, (starts[k + 1] - 1 if k + 1 < len(starts) else len(lines)))
            for k, start in enumerate(starts)]


def check_negative(path, code, output):
    """Problems of a must-fail file: every planted block must fail with a failed proof, nothing else."""
    problems = []
    src = path.read_text(encoding="utf-8").splitlines()
    ranges = blocks(src)
    errors = [(int(m.group("line")), m.group("msg")) for m in ERROR.finditer(output)
              if m.group("file").replace("\\", "/").endswith(path.name)]
    for line, msg in errors:
        if any(w in msg.lower() for w in WRONG_REASON):
            problems.append("failed for the wrong reason (line %d): %s" % (line, msg[:160]))
    if code == 0:
        problems.append("compiled although every planted block is false")
    if not errors:
        problems.append("no error reported in %s" % path.name)
    for k, (lo, hi) in enumerate(ranges, 1):
        hits = [msg for line, msg in errors if lo <= line <= hi]
        if not hits:
            problems.append("planted block %d (lines %d-%d) produced no error" % (k, lo, hi))
        elif not any(any(p in msg.lower() for p in FAILED_PROOF) for msg in hits):
            problems.append("planted block %d (lines %d-%d) failed without a failed proof: %s"
                            % (k, lo, hi, hits[0][:160]))
    covered = set()
    for lo, hi in ranges:
        covered.update(range(lo, hi + 1))
    for line, msg in errors:
        if line not in covered:
            problems.append("error outside every planted block (line %d): %s" % (line, msg[:160]))
    return problems


def check_positive(path, code, output):
    """Problems of a must-pass file."""
    problems = []
    if code != 0:
        problems.append("did not compile (exit %d): %s" % (code, output.strip().splitlines()[-1][:160]
                                                         if output.strip() else "no output"))
    if ERROR.search(output):
        problems.append("Lean reported an error")
    body = [text for text in path.read_text(encoding="utf-8").splitlines()
            if re.match(r"^\s*(theorem|lemma)\s", text)]
    if not body:
        problems.append("no theorem to check")
    return problems


def report(label, problems):
    print("%s %s" % ("FAIL" if problems else "PASS", label))
    for problem in problems:
        print("    " + problem)
    return not problems


def self_test():
    """The harness must reject each planted harness failure (temporary files, imports of nothing)."""
    ok = True
    cases = [
        ("planted block that compiles", "negative", "-- PLANTED\ntheorem a : True := trivial\n"),
        ("unknown identifier", "negative", "-- PLANTED\ntheorem b : False := by exact nope\n"),
        ("syntax error", "negative", "-- PLANTED\ntheorem c : False := by\n  trivial)\n"),
        ("positive file that fails", "positive", "theorem d : False := by decide\n"),
        ("planted block shadowed by a later error", "negative",
         "-- PLANTED\ntheorem e : True := trivial\n-- PLANTED\ntheorem f : False := by\n  have : False := by exact h\n"),
    ]
    with tempfile.TemporaryDirectory() as tmp:
        for name, kind, text in cases:
            path = pathlib.Path(tmp) / (re.sub(r"\W+", "_", name) + ".lean")
            path.write_text(text, encoding="utf-8")
            code, output = compile_lean(path)
            problems = check_negative(path, code, output) if kind == "negative" else check_positive(path, code, output)
            rejected = bool(problems)
            print("%s self-test %-40s %s" % ("PASS" if rejected else "FAIL", name,
                                             "rejected: " + problems[0][:110] if rejected else "NOT rejected"))
            ok &= rejected
    return ok


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--self-test", action="store_true", help="only run the harness self-test")
    args = parser.parse_args()
    ok = True
    if args.self_test:
        return 0 if self_test() else 1
    for path in (NEGATIVE, POSITIVE):
        if not path.is_file():
            print("FAIL missing control file %s" % path)
            ok = False
    if ok:
        code, output = compile_lean(NEGATIVE)
        ok &= report("checks/bridge/Negative.lean: %d planted over-claims and mis-transcriptions are rejected by the kernel"
                     % len(blocks(NEGATIVE.read_text(encoding="utf-8").splitlines())),
                     check_negative(NEGATIVE, code, output))
        code, output = compile_lean(POSITIVE)
        ok &= report("checks/bridge/Positive.lean: corrected twins compile", check_positive(POSITIVE, code, output))
    print("BRIDGE CONTROLS:", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
