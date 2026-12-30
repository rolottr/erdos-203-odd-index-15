"""Small-order inventory, HNF comparisons and independent row-bitset replay."""
import hashlib
import json
import sys
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path

ROOT = Path(__file__).resolve().parent
M = 442309846495132437086437459092361272713231375021608599717068653579
BASE = 5040


def need(ok, message):
    if not ok:
        print("VIOLATION:", message)
        raise SystemExit(10)


def primes_of(n):
    k = 2
    while k*k <= n:
        if n % k == 0:
            yield k
            while n % k == 0:
                n //= k
        k += 1 if k == 2 else 2
    if n > 1:
        yield n


def order(a, p, bound):
    n = bound
    for q in primes_of(bound):
        while n % q == 0 and pow(a, n//q, p) == 1:
            n //= q
    need(pow(a, n, p) == 1, 'order bound')
    return n


def inventory(periods):
    rows = {}
    for d in sorted(periods):
        v = gcd((1 << d)-1, 3**d-1)
        for p in primes_of(v):
            if p not in rows:
                a = order(2, p, d)
                e = lcm(a, order(3, p, d))
                c = e//a
                x = pow(3, c, p)
                for b in range(a):
                    if x == 1:
                        break
                    x = (2*x) % p
                need(x == 1, 'missing HNF')
                rows[p] = (p, e, a, b, c)
    return sorted(rows.values(), key=lambda row: (row[1], row[0]))


def contained(row, lattice):
    _, _, a, b, c = row
    u, v, w = lattice
    return u % a == w % c == 0 and (v - b*(w//c)) % a == 0


def lattices(base, ratio):
    for a in range(1, ratio+1):
        if ratio % a == 0:
            for b in range(a):
                yield base*a, base*b, base*(ratio//a)


def data():
    periods = set(range(1, 5001)) | {BASE*r for r in (1, 2, 3, 5, 7, 11, 13, 17, 19, 23)}
    return inventory(periods)


def render(rows):
    return ''.join(' '.join(map(str,row))+'\n' for row in rows)




def small_basis(lattice):
    u,v,w = lattice
    x,y = (u,0),(v,w)
    def norm(a):
        return a[0]**2 + a[1]**2
    while True:
        if norm(x) > norm(y):
            x,y = y,x
        k = (2*(x[0]*y[0]+x[1]*y[1])+norm(x))//(2*norm(x))
        if not k:
            return x,y
        y = y[0]-k*x[0], y[1]-k*x[1]


def relation(x,y):
    return abs((1<<max(x,0))*3**max(y,0) - (1<<max(-x,0))*3**max(-y,0))


def exact_pool(lattice):
    return sorted(primes_of(gcd(*(relation(*z) for z in small_basis(lattice)))))


def masks(row, u, w):
    p,d,a,b,c = row
    stripe = ((1 << u)-1)//((1 << a)-1)
    for y in range(c):
        for x in range(a):
            yield sum(stripe << (u*j + (x+b*((j-y)//c))%a) for j in range(y,w,c))


def options_for(pool,u,w):
    universe = (1 << (u*w))-1
    fixed = universe
    options = []
    for r in pool:
        # Representatives of shifts under translations in the previous kernel.
        p,d,a,b,c = r
        orbit = set()
        for i in range(u*w):
            if (fixed >> i)&1:
                x,y = i%u,i//u
                orbit.add(((x-b*(y//c))%a,y%c))
                if len(orbit) == d:
                    break
        seen = set()
        choices = []
        for j,mask in enumerate(masks(r,u,w)):
            x,y = j%a,j//a
            if (x,y) not in seen:
                choices.append((j,mask))
                for s,t in orbit:
                    seen.add(((x+s-b*((y+t)//c))%a,(y+t)%c))
        options.append(choices)
        fixed &= choices[0][1]
    return options


def optimize(pool,u,w):
    options = options_for(pool,u,w)
    best = -1
    witness = []
    bound = sum(u*w//r[1] for r in pool)
    def visit(i, covered, left, shifts):
        nonlocal best,witness
        size = covered.bit_count()
        if size+left <= best:
            return
        if i == len(pool):
            best,witness = size,shifts
            return
        for j,mask in options[i]:
            visit(i+1,covered|mask,left-u*w//pool[i][1],shifts+[j])
    visit(0,0,bound,[])
    return Fraction(best,u*w),witness


def small(rows, limit):
    div = [[] for _ in range(limit+1)]
    for r in rows:
        for n in range(r[1],limit+1,r[1]):
            div[n].append(r)
    result = [[Fraction(0),None],[Fraction(0),None]]
    cache = {}
    counts = [0,0]
    for u in range(1,limit+1):
        for w in range(1,limit//u+1):
            n = u*w
            counts[0] += 1
            counts[1] += u-1
            candidates = [r for r in div[n] if u%r[2]==w%r[4]==0]
            cut = min(result[0][0],result[1][0])
            if sum(n//r[1] for r in candidates) <= cut*n:
                continue
            sizes = [0]*u
            for _,d,a,b,c in candidates:
                for v in range(b*(w//c)%a,u,a):
                    sizes[v] += n//d
            for v,total in enumerate(sizes):
                side = int(v!=0)
                if total*result[side][0].denominator <= n*result[side][0].numerator:
                    continue
                pool = tuple(r for r in candidates if contained(r,(u,v,w)))
                if pool not in cache:
                    cache[pool] = optimize(pool,u,w)
                score,shifts = cache[pool]
                if score > result[side][0]:
                    result[side] = [score, [u,v,w,[(r[0],j) for r,j in zip(pool,shifts)]]]
    return counts,result


def canonical(rows,limits):
    for limit in limits:
        counts,out = small(rows,limit)
        for i,(score,wit) in enumerate(out):
            print(limit,i,counts[i],score.numerator,score.denominator)


def hit_mask(p, e, t, u, w):
    # Rows of a target coset for (2^x 3^y)^e = t.
    a = pow(2,e,p)
    x = 1
    positions = {}
    while x not in positions:
        positions[x] = len(positions)
        x = x*a%p
    width = len(positions)
    need(u%width==0, 'horizontal periodicity')
    stripe = ((1<<u)-1)//((1<<width)-1)
    step = pow(3,-e,p)
    out = []
    for _ in range(w):
        out.append(stripe << positions[t] if t in positions else 0)
        t = t*step%p
    need(any(out), 'empty target')
    return out


def complement(u,w,events,expected):
    free = [(1<<u)-1]*w
    for event in events:
        free = [x & ~y for x,y in zip(free,event)]
    missed = sum(x.bit_count() for x in free)
    if missed != expected:
        first = next(((x&-x).bit_length()-1,y) for y,x in enumerate(free) if x) if missed else None
        need(False, f'uncovered={missed} first={first} expected={expected}')
    return free


def control(plant):
    # Use two copies of the 1D cycle, then delete just the cell (17,1).
    events = []
    for p in (3,5,7,13,19,37,73):
        row = sum(1<<k for k in range(36) if (78557*2**k+1)%p==0)
        events.append([row,row & ~(1<<17) if plant else row])
    complement(36,2,events,0)
    print("CONTROL_OK")


def self_test():
    try:
        control(True)
    except SystemExit as exc:
        if exc.code != 10:
            raise
    else:
        raise SystemExit('planted hole accepted')
    control(False)


def base_pool(rows):
    return [r for r in rows if BASE%r[1]==0]


def maximum_gain(free,row,q):
    # Align each column with its HNF representative, then add all rows bitwise.
    p,d,a,_,_ = row
    a //= gcd(a,q)
    c = d//(a*q)
    b = next(j for j in range(a) if pow(2,q*j,p)*pow(3,q*c,p)%p==1)
    full = (1<<BASE)-1
    stripe = full//((1<<a)-1)
    best = 0
    for y in range(c):
        planes = []
        for j,mask in enumerate(free[y::c]):
            z = b*j%a
            carry = (mask>>z)|((mask<<(BASE-z))&full)
            i = 0
            while carry and i<len(planes):
                planes[i],carry = planes[i]^carry,planes[i]&carry
                i += 1
            if carry:
                planes.append(carry)
        for x in range(a):
            hit = stripe<<x
            best = max(best,sum((hit&t).bit_count()<<i for i,t in enumerate(planes)))
    return best


def extend(rows,free):
    lines = (ROOT/'extensions.txt').read_text().splitlines()
    need(lines.pop(0)=='base 31 18217229','base record')
    result = {}
    for q in (11,13,17,19,23):
        for s,l in zip(range(-1,q),lattices(BASE,q)):
            a,b,hit,*values = map(int,lines.pop(0).split())
            need((a,b)==(q,s),'direction')
            extra = [r for r in rows if BASE%r[1] and contained(r,l)]
            need(len(values)==3*len(extra) and len(extra)<=q,'extension size')
            score = q*18217229
            picks = []
            for i,(p,d,*_) in enumerate(extra):
                pp,t,g = values[3*i:3*i+3]
                need(pp==p and d%q==0 and BASE%(d//q)==0,'extension order')
                active = hit_mask(p,q,t,BASE,BASE)
                gain = sum((x&y).bit_count() for x,y in zip(free,active))
                need(gain==g,'projection gain')
                need(maximum_gain(free,extra[i],q)==g,'max gain')
                score += gain
                picks.append((p,t))
            need(score==hit,'cover size')
            result[q,s] = score,picks
    need(not lines,'extra records')
    return result


def multiply(free,groups):
    # For each missed base point the number of remaining lifts is a product.
    terms = [(1,free)]
    for q,events in groups:
        terms = [(k*q,x) for k,x in terms] + [
            (-k,[a&b for a,b in zip(x,y)]) for k,x in terms for y in events]
    return sum(k*sum(a.bit_count() for a in x) for k,x in terms)


def mixed(rows,free,result,diag,full):
    from math import prod
    qs = [11,13,17,19,23] if full else [11,13,23]
    slopes = [max((hit,s) for (a,s),(hit,_) in result.items()
                  if a==q and (s>0)==diag)[1] for q in qs]
    a = prod(q for q,s in zip(qs,slopes) if s>=0)
    c = prod(qs)//a
    v = sum(s*c*(a//q)*pow(a//q,-1,q) for q,s in zip(qs,slopes) if s>=0)%a
    lattice = BASE*a,BASE*v,BASE*c
    groups = []
    pool = [r[0] for r in base_pool(rows)]
    residues = [(p,M%p) for p in pool]
    orders = {r[0]:r[1] for r in rows}
    for q,s in zip(qs,slopes):
        picks = result[q,s][1]
        pool += [p for p,t in picks]
        for slot,(p,t) in enumerate(picks):
            h = orders[p]//q
            mask = hit_mask(p,q,t,BASE,BASE)
            y = next(i for i,row in enumerate(mask) if row)
            x = (mask[y]&-mask[y]).bit_length()-1
            if s<0:
                y += h*((slot-y)*pow(h,-1,q)%q)
            else:
                x += h*((slot-x+s*y)*pow(h,-1,q)%q)
            residues.append((p,-pow(pow(2,x,p)*pow(3,y,p),-1,p)%p))
        groups.append((q,[hit_mask(p,q,t,BASE,BASE) for p,t in picks]))
    misses = multiply(free,groups)
    if diag and full:
        p = 27847
        need(list(primes_of(p))==[p] and lcm(order(2,p,p-1),order(3,p,p-1))==27846,'cross order')
        # Reserve unused slots at both q=13 and q=17. Target 1 on the old factor.
        active = hit_mask(p,13*17,1,BASE,BASE)
        misses -= multiply([x&y for x,y in zip(free,active)],
                           [(q,e) for q,e in groups if q not in (13,17)])
        pool.append(p)
        x = next(i for i in range(0,27846,126) if i%13==2 and i%17==3)
        residues.append((p,-pow(2,-x,p)%p))
    m,mod = 1,6
    for p,r in residues:
        m += mod*((r-m)*pow(mod,-1,p)%p)
        mod *= p
    if m <= max(pool):
        m += mod
    need(gcd(m,6)==1 and all(m%p==r for p,r in residues),'CRT reconstruction')
    record = ' '.join(map(str,(*lattice,lattice[0]*lattice[2]-misses,m,*sorted(pool))))
    if '--witness' in sys.argv:
        print(record)
    else:
        need(record==(ROOT/'witness.txt').read_text().splitlines()[2*int(full)+int(diag)],'witness bytes')
    u,v,w = lattice
    for p in pool:
        need(pow(2,u,p)==1 and pow(2,v,p)*pow(3,w,p)%p==1,'mixed membership')
    if not full:
        need(exact_pool(lattice)==sorted(pool),'mixed pool')
    else:
        # gcds.cpp checks these gcds from the actual lattice generators using GMP.
        values = json.loads((ROOT/'gcds.json').read_text())
        n = values[','.join(map(str,lattice))]
        need(sorted(primes_of(n))==sorted(pool),'large gcd factors')
    return lattice,len(pool),u*w-misses,misses


def index_floor():
    # log2(3) < 1585/1000, and a product of 2137 primes > 10^6 exceeds 2^h.
    h = (10**(6*2137)).bit_length()-1
    need(3**1000 < 2**1585, 'log majorant')
    return h,3*h*h*1000//(4*1585)+1


def projected_cap(pool):
    from itertools import product
    u,v,w = 360,228,24
    core = pool[:6]
    need(all(contained(r,(u,v,w)) for r in core),'core domain')
    tails = []
    for p,d,a,b,c in pool[6:]:
        e = lcm(order(pow(2,u,p),p,d),order(pow(2,v,p)*pow(3,w,p)%p,p,d))
        width = a//gcd(e,a)
        height = d//(width*e)
        shear = next(j for j in range(width) if pow(2,j*e,p)*pow(3,height*e,p)%p==1)
        row = (p,d//e,width,shear,height)
        need(contained(row,(u,v,w)),'projected kernel')
        tails.append((e,list(masks(row,u,w))))
    best = Fraction(0)
    for choices in product(*options_for(core,u,w)):
        free = (1<<(u*w))-1
        for _,mask in choices:
            free &= ~mask
        gain = sum(Fraction(max((free&z).bit_count() for z in family),e) for e,family in tails)
        best = max(best,1-(free.bit_count()-gain)/(u*w))
    return best


def main():
    if '--self-test' in sys.argv:
        self_test()
        return
    if '--plant' in sys.argv or '--control' in sys.argv:
        control('--plant' in sys.argv)
        return
    rows = data()
    need(render(rows)==(ROOT/'census.txt').read_text(),'census mismatch')
    if '--canonical' in sys.argv:
        canonical(rows,[4,24,97,137,360,721,1171,5000])
        return
    low = [r for r in rows if r[1]<=5000]
    density = sum(Fraction(1,r[1]) for r in low)
    counts,out = small(rows,5000)
    need(counts==[43376,20522428] and [s for s,_ in out]==[Fraction(13,25),Fraction(287,540)],'small optima')
    for score,(u,v,w,shifts) in out:
        print('small',score,u,v,w,shifts,file=sys.stderr)
        complement(u,w,[hit_mask(p,1,pow(2,j%a,p)*pow(3,j//a,p)%p,u,w)
                        for (p,j) in shifts for pp,d,a,b,c in low if p==pp],u*w*(1-score))
    pool = base_pool(rows)
    free = complement(BASE,BASE,[hit_mask(p,1,-pow(M,-1,p)%p,BASE,BASE) for p,*_ in pool],7184371)
    result = extend(rows,free)
    cap = projected_cap(pool)
    need(cap==Fraction(537371,725760),'projected base bound')
    print('base cap',cap,float(cap),file=sys.stderr)
    constants = {'count':len(low),'pmax':max(r[0] for r in low),'rect':str(out[0][0]),
                 'diag':str(out[1][0]),'base_cap':str(cap),'mass_floor':int(density*10**9)}
    print('order<=5000',len(low),float(density),'floor(1e9 sum)',constants['mass_floor'],file=sys.stderr)
    for full in [False,True]:
        for diag in [False,True]:
            lattice,n,hits,misses = mixed(rows,free,result,diag,full)
            key = ('diag' if diag else 'rect')+('5' if full else '3')
            constants[key] = str(hits)+'/'+str(hits+misses)
            print(key,lattice,n,hits,misses,misses/(hits+misses),file=sys.stderr)
    if '--witness' in sys.argv:
        return
    # Even if the four small power classes are translated independently.
    need([len(result[q,s][1]) for q,s in zip([11,13,17,19,23],[3,9,9,10,4])] == [3,2,3,3,2], 'direction counts')
    power = 1-Fraction(15,16)*Fraction(8,9)*Fraction(24,25)*Fraction(48,49)
    lift = Fraction((11-3)*((13-2)*(17-3)-1)*(19-3)*(23-2),11*13*17*19*23)
    gap = (1-cap)*lift
    hybrid = (1-cap-power)*lift
    need(hybrid>0,'hybrid gap before avoiding large power classes')
    constants.update(gap=gap,hybrid=hybrid,power=power,lift=lift)
    print('pure gap',gap,float(gap),'before large power classes',hybrid,float(hybrid))
    h,lower = index_floor()
    constants.update(h=h,index_floor=lower)
    print('Conditional on the external 2137-prime bound: bits',h,'index >=',lower)
    doc = {'script':'verify.py','script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
           'constants':{k:str(v) for k,v in constants.items()}}
    if '--emit' in sys.argv:
        (ROOT/'constants.json').write_text(json.dumps(doc,indent=2,sort_keys=True)+'\n')
    else:
        need(doc==json.loads((ROOT/'constants.json').read_text()),'manifest')
    print(json.dumps(doc['constants'],sort_keys=True))
    print('PASS')


if __name__ == '__main__':
    main()
