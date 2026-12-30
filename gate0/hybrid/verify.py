"""Recompute the finite hybrid obstruction, including the complete layer certificate."""
import hashlib
import json
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
UNIT = 10**15
SOURCE = "a06de2ef160093466a6302a7d92ff3ebb139bc1cbc10eb921a152e354841099b"
CERT = "66d05995b62d9aecfc601f1c27c30156f994876df3576b80814c77247479d876"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def recompute():
    source = HERE / "layers.c"
    if digest(source.read_bytes()) != SOURCE:
        raise ValueError("unrecognized layer code")
    with tempfile.TemporaryDirectory() as work:
        binary = Path(work) / "layers"
        subprocess.run(["cc", "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror",
                        "-ftrapv", str(source), "-o", str(binary)], check=True)
        return subprocess.check_output([str(binary)])


def require_margins(core, charge):
    standard = min(core[0], core[3]) - charge
    translated = core[2] - charge
    if 8 * standard <= UNIT:
        print("VIOLATION: standard residual does not exceed 1/8")
        raise SystemExit(10)
    if 10000 * translated <= 98 * UNIT:
        print("VIOLATION: translated residual does not exceed 0.0098")
        raise SystemExit(10)
    return standard, translated


def check_table(data, inject=False):
    lines = [row.split() for row in data.decode("ascii").splitlines()]
    if lines[0][0] != "core" or lines[-1][0] != "total":
        raise ValueError("incomplete certificate")
    cases, tail, *core = map(int, lines[0][1:])
    count, charge = map(int, lines[-1][1:])
    layers = [tuple(map(int, row)) for row in lines[1:-1] if row[0] != "base"]
    base = {int(row[1]): int(row[2]) for row in lines if row[0] == "base"}
    if cases != 48 or len(core) != 4 or len(base) != tail + 5 or count != 78496:
        raise ValueError("inventory size")
    if any((pow(2, d, p), pow(3, d, p)) != (1, 1) for p, d in base.items()):
        raise ValueError("base exponent")
    if charge != sum(x for q, m, x in layers) or len(layers) != 82:
        raise ValueError("layer sum")
    if any(5*(q*m+1) <= 2*q*q or x < 0 for q, m, x in layers):
        raise ValueError("invalid charged layer")
    for p in (5, 7, 13, 19):
        for y in range(1, p):
            if p == 5 and (1 + y**4 * 4) % p:
                raise ValueError("fourth power")
            if p != 5 and pow(-pow(y, -3, p), (p-1)//3, p) != 1:
                raise ValueError("cube filter")
    standard, translated = require_margins(core, charge + (UNIT//1000 if inject else 0))
    return dict(primes=count, cases=cases, tail=tail, layers=len(layers),
                plain=core[0], extra3=core[1], extra34=core[2], cube=core[3],
                charge=charge, standard=standard, translated=translated)


def main():
    args = sys.argv[1:]
    if args not in ([], ["--self-test"], ["--control"]):
        raise SystemExit("use --self-test, --control or no arguments")
    data = (HERE / "certificate.txt").read_bytes()
    if digest(data) != CERT:
        raise ValueError("certificate changed")
    if not args and recompute() != data:
        raise ValueError("replay differs from the independent Python certificate")
    values = check_table(data, args == ["--self-test"])
    if args:
        print("CONTROL_OK")
        return
    constants = {key: str(val) if key in ("primes", "cases", "tail", "layers")
                 else f"{val//UNIT}.{val%UNIT:015d}" for key, val in values.items()}
    manifest = dict(script="verify.py", script_sha256=digest(Path(__file__).read_bytes()),
                    constants=constants)
    path = HERE / "constants.json"
    payload = json.dumps(manifest, sort_keys=True, indent=2) + "\n"
    if path.exists() and path.read_text() != payload:
        raise ValueError("constants differ from computed values")
    if not path.exists():
        path.write_text(payload)
    print("C and Python certificate SHA256", digest(data))
    print(json.dumps(values, sort_keys=True))
    for key in ("charge", "standard", "translated"):
        print(f"{key} = {values[key]}/{UNIT} = {constants[key]}")
    print("Margins above 1/8 and 0.0098 respectively",
          f"{(values['standard'] - UNIT//8)/UNIT:.15f}",
          f"{(values['translated'] - 98*UNIT//10000)/UNIT:.15f}")


if __name__ == "__main__":
    main()
