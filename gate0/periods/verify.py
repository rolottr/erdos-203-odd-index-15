"""Finite conditional union bounds and a 360-square partial assignment."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, lcm
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parent
PERIODS = (5040, 10080, 15120, 20160, 30240, 55440, 60480, 110880)
TARGETS = {5:1, 7:1, 11:1, 13:2, 19:8, 31:3, 37:13, 73:12, 41:24, 61:9, 241:161, 181:128}


def require(ok, message):
    if not ok:
        print("VIOLATION:", message)
        raise SystemExit(10)


def order(b, p):
    x = 1
    for n in range(1, p):
        x = b*x % p
        if x == 1:
            return n
    raise ValueError("nonunit")


def pool(period, drop):
    n = gcd(2**period-1, 3**period-1)
    result = {}
    for p in range(5, 10_000_001, 2):
        if n == 1:
            break
        if n % p:
            continue
        while n % p == 0:
            n //= p
        d = lcm(order(2,p), order(3,p))
        require(period % d == 0, "order does not divide period")
        result[p] = d
    require(n == 1, "unresolved cofactor")
    if drop:
        del result[13]
    residual = gcd(2**period-1, 3**period-1)
    for p in result:
        while residual % p == 0:
            residual //= p
    require(residual == 1, "incomplete pool")
    return result


def value(p, x, y):
    return pow(2,x,p)*pow(3,y,p) % p


def conditional(rows):
    box = list(product(range(12), repeat=2))
    require(len({(value(5,x,y),value(7,x,y)) for x,y in box}) == 24, "translation")
    bounds = []
    for t in range(1,13):
        free = [(x,y) for x,y in box if value(5,x,y)!=1 and value(7,x,y)!=1 and value(13,x,y)!=t]
        require(len(free) in (82,83), "anchor count")
        total = Fraction()
        for p,d in rows.items():
            if p in (5,7,13):
                continue
            e = d//gcd(d,12)
            hist = Counter(pow(value(p,x,y),e,p) for x,y in free)
            total += Fraction(max(hist.values()),e*len(free))
        bounds.append(total)
    return max(bounds)


def main():
    args = sys.argv[1:]
    if args not in ([], ["--drop"], ["--bound"], ["--hits"], ["--sum"], ["--emit"]):
        raise SystemExit(2)
    result = {}
    for period in PERIODS:
        rows = pool(period, args == ["--drop"])
        cap = conditional(rows)
        require(cap < (Fraction(1,2) if args == ["--bound"] else 1), "conditional bound")
        result[str(period)] = [len(rows),str(sum(Fraction(1,d) for d in rows.values())),str(cap)]
    require(set(pool(360,False)) == set(TARGETS), "360 pool")
    hits = sum(any(value(p,x,y)==r for p,r in TARGETS.items()) for x,y in product(range(360),repeat=2))
    require(hits == (79595 if args == ["--hits"] else 79594), "360 hits")
    result["hits360"] = hits
    # Arithmetic identity only. No average-order estimate is assumed.
    s = sum((Fraction(65,48), Fraction(1,8), Fraction(1,32), Fraction(1,64), Fraction(1,96)))
    require(s == Fraction(294 if args == ["--sum"] else 295,192), "rational sum")
    if args == ["--emit"]:
        print(json.dumps(result,indent=2))
    else:
        require(result == json.loads((ROOT/'constants.json').read_text()), "period constants")
        print("PASS conditional bounds and 360 assignment", result)


if __name__ == "__main__":
    main()
