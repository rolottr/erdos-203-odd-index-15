"""Independent, slower replay of the finite arithmetic. Run on a bounded compute host."""
import itertools
import math
import sys
from collections import defaultdict

U = 10**15
N = 10**6
CORE = [5, 7, 13, 17, 19]


def inventory():
    factors = [[] for _ in range(N + 1)]
    layers = defaultdict(list)
    for p in range(2, N + 1):
        if factors[p]:
            continue
        for j in range(p, N + 1, p):
            factors[j].append(p)
        if p > 3:
            orders = []
            for a in (2, 3):
                n = p - 1
                for r in factors[p - 1]:
                    while n % r == 0 and pow(a, n // r, p) == 1:
                        n //= r
                orders.append(n)
            d = math.lcm(*orders)
            layers[max(factors[d])].append((p, d))
    return layers, factors


def characters(p, d, factors):
    g = next(x for x in range(2, p) if all(pow(x, (p-1)//r, p) != 1 for r in factors[p-1]))
    a = pow(g, (p-1)//d, p)
    h = math.isqrt(d) + 1
    baby = {pow(a, j, p): j for j in range(h)}
    step = pow(a, -h, p)
    def log(b):
        for i in range(h):
            if b in baby:
                return i * h + baby[b]
            b = b * step % p
        raise ArithmeticError("missing character")
    x, y = log(2), log(3)
    if math.gcd(d, x, y) != 1:
        raise ArithmeticError("not primitive")
    return x, y


def layer(q, data, factors):
    def coeff(t):
        return max(0, max(-(-(U*(5*(q*n + 1 - t*(n-1)) - 2*q*q)) // (3*n*(n-1)))
                          for n in range(2, len(data)+1)))
    A, B = coeff(0), coeff(1)
    items = []
    for p, d in data:
        k = d
        while k % q == 0:
            k //= q
        a, b = characters(p, d, factors)
        z = set(factors[k]) - {2, 3}
        items.append((d, k, a, b, z, 4*k//math.gcd(4, k, a+b)))
    total = 0
    for (d, k, a, b, z, X), (e, l, c, f, w, Y) in itertools.combinations(items, 2):
        delta = a*f - b*c
        I = k*l//math.gcd(delta, k, l)
        eta = 3 if math.lcm(I, X, Y) == 4*I else 4
        rate = B if d == q*k and e == q*l and delta % q else A
        j = len(z | w)
        total -= (-rate * 5**j * eta) // (2 * 3**j * I * (d//k) * (e//l))
    return total


def baseline(data):
    L = 144
    box = list(itertools.product(range(L), repeat=2))
    def img(p, x, y):
        return pow(2, x, p) * pow(3, y, p) % p
    values = [tuple(img(p, x, y) for p in CORE) for x, y in box]
    orb = {v[2:] for v in values if v[:2] == (1, 1)}
    todo = set(itertools.product(*(range(1, p) for p in CORE[2:])))
    shifts = []
    while todo:
        r = min(todo)
        shifts.append((1, 1) + r)
        todo -= {tuple(a*b % p for a, b, p in zip(r, v, CORE[2:])) for v in orb}
    projections = []
    for p, d in data:
        if p in CORE:
            continue
        h = math.gcd(d, L)
        lab = [pow(img(p, x, y), d//h, p) for x, y in box]
        lut = {r: j for j, r in enumerate(set(lab))}
        if len(lut) != h:
            raise ArithmeticError("image")
        projections.append((d, h, [lut[r] for r in lab]))
    result = [U] * 4
    ij = [(3*(x%3)+y%3, 4*(x%4)+y%4) for x, y in box]
    for r in shifts:
        kept = [i for i, v in enumerate(values) if all(a != b for a,b in zip(v,r))]
        tests = [(9, 16, 0)] + [(a, b, 1 if b == 16 else 2) for a in range(9) for b in range(17)]
        costs = {(a,b): sum(i != a and j != b for i,j in map(ij.__getitem__, kept))*U//len(box)
                 for a,b,_ in tests}
        for d,h,lab in projections:
            tables = [[[0]*16 for _ in range(9)] for _ in range(h)]
            for i in kept:
                a,b = ij[i]
                tables[lab[i]][a][b] += 1
            worst = {k:0 for k in costs}
            for table in tables:
                rows = list(map(sum, table)) + [0]
                cols = list(map(sum, zip(*table))) + [0]
                n = sum(rows)
                for a,b,_ in tests:
                    z = n - rows[a] - cols[b] + (table[a][b] if b < 16 else 0)
                    if z > worst[a,b]:
                        worst[a,b] = z
            for key, n in worst.items():
                costs[key] += (-U*h*n)//(len(box)*d)
        for a,b,j in tests:
            result[j] = min(result[j],costs[a,b])
            if j == 1 and all(r[t]*pow(img(p, a//3, a%3), -1, p)%p in
                              {pow(i,3,p) for i in range(1,p)} for t,p in enumerate(CORE)):
                result[3] = min(result[3], costs[a,b])
    print("core",len(shifts),len(projections),*result,flush=True)
    return result


def require_margin(base, charge):
    if (min(base[0], base[3]) - charge)*8 <= U or base[2] <= charge:
        print("VIOLATION: exhausted residual mass")
        raise SystemExit(10)


def main():
    if len(sys.argv)>1:
        if sys.argv[1:] not in (["--self-test"],["--control"]):
            raise SystemExit(2)
        require_margin([U]*4, U if sys.argv[1]=="--self-test" else U//2)
        print("CONTROL_OK")
        return
    layers, factors = inventory()
    base = baseline(layers[2]+layers[3])
    bill = 0
    for q, data in sorted(layers.items()):
        if q >= 5 and 5*(len(data)*q+1) > 2*q*q:
            cost = layer(q, data, factors)
            print(q, len(data), cost)
            bill += cost
    for q in (2,3):
        for p, d in reversed(layers[q]):
            print("base",p,d)
    print("total",sum(map(len,layers.values())),bill)
    require_margin(base,bill)


if __name__ == "__main__":
    main()
