#!/usr/bin/env python3
"""
gen_cert_odd15.py

Exact rational & fixed-point integer certificate generator + independent verifier
for the Erdős #203 unconditional theorem:

  No finite pure or standard polynomial-coset hybrid covering system for
  Erdős Problem #203 uses only primes p > 3 of odd joint order e_p and
  subgroup index i_p = (p - 1) / e_p <= 15.

Strictly obeys:
  - Runs under `python3 -O` with ZERO `assert` statements.
  - Exact integer / Fraction arithmetic ONLY for all certified bounds.
  - `--self-test` includes >= 3 planted failure controls (must reject all).
  - Emits compact JSON certificate `data/cert_odd15_hybrid.json` (fed into
    `scripts/emit_lean_cert.py` to generate `Erdos203/CertificateData.lean`).
"""

import sys
import math
import json
from fractions import Fraction

SCALE = 10 ** 9  # Fixed-point denominator D = 10^9 for fast pure-kernel Lean checks

# Exact certified rational bounds for log 2 from Mathlib Real.log_two_gt_d9 / lt_d9:
LOG2_LO = Fraction(6931471803, 10 ** 10)
LOG2_HI = Fraction(6931471808, 10 ** 10)
LOG4_HI = 2 * LOG2_HI


def fail(msg):
    sys.stderr.write("ERROR: " + msg + "\n")
    raise SystemExit(1)


def sieve_primes(limit):
    spf = list(range(limit + 1))
    spf[0] = 0
    spf[1] = 0
    i = 2
    while i * i <= limit:
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
        i += 1
    primes = [p for p in range(2, limit + 1) if spf[p] == p]
    return spf, primes


def is_prime_det(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        a %= n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        comp = True
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                comp = False
                break
        if comp:
            return False
    return True


def cand_index(e):
    if e % 3 == 0:
        return 8
    r12 = e % 12
    if r12 == 11:
        return 2
    if r12 == 7:
        return 10
    if r12 == 5:
        return 14
    return 0


def small_divisor(n):
    d = 2
    while d * d <= n:
        if n % d == 0:
            return d
        d += 1 if d == 2 else 2
    return 0


def factor_odd(n, spf):
    res = []
    tmp = n
    while tmp > 1:
        f = spf[tmp]
        a = 0
        while tmp % f == 0:
            tmp //= f
            a += 1
        res.append((f, a))
    return res


def find_exclusion_witness(e, spf):
    """
    Returns None if e CAN be the odd joint order of a prime p > 3 with i_p <= 15.
    Otherwise returns a verifiable exclusion witness dict:
      {"kind": "mod12_eq1"}
      {"kind": "comp", "d": d}       (2 <= d < p and p % d == 0)
      {"kind": "not_div", "base": 2|3}  (pow(base, e, p) != 1)
      {"kind": "subord", "r": r}     (r | e, r > 1, 2^(e/r) = 1 and 3^(e/r) = 1 mod p)
    """
    idx = cand_index(e)
    if idx == 0:
        return {"kind": "mod12_eq1"}
    p = idx * e + 1
    if not is_prime_det(p):
        d = small_divisor(p)
        if d < 2 or d >= p or p % d != 0:
            fail(f"failed to factor composite p={p} for e={e}")
        return {"kind": "comp", "d": d}
    if pow(2, e, p) != 1:
        return {"kind": "not_div", "base": 2}
    if pow(3, e, p) != 1:
        return {"kind": "not_div", "base": 3}
    for (r, _a) in factor_odd(e, spf):
        if pow(2, e // r, p) == 1 and pow(3, e // r, p) == 1:
            return {"kind": "subord", "r": r}
    return None


def verify_exclusion_witness(e, wit):
    """Pure independent check of an exclusion witness (mirrors Lean checker)."""
    if e <= 1 or e % 2 == 0:
        return False
    kind = wit["kind"]
    idx = cand_index(e)
    if kind == "mod12_eq1":
        return idx == 0
    if idx == 0:
        return False
    p = idx * e + 1
    if kind == "comp":
        d = wit["d"]
        return 2 <= d < p and (p % d == 0)
    if kind == "not_div":
        b = wit["base"]
        return b in (2, 3) and pow(b, e, p) != 1
    if kind == "subord":
        r = wit["r"]
        return r > 1 and (e % r == 0) and pow(2, e // r, p) == 1 and pow(3, e // r, p) == 1
    return False


def ceil_frac_scale(x, D=SCALE):
    """Smallest integer n such that x <= n / D."""
    num = x.numerator * D
    den = x.denominator
    return (num + den - 1) // den


def floor_frac_scale(x, D=SCALE):
    """Largest integer n such that n / D <= x."""
    return (x.numerator * D) // x.denominator


def E_r_frac(r, lam):
    return Fraction(1) + lam * Fraction(3 * r - 1, (r - 1) * (r - 1))


def row_fac_frac(r, a, lam):
    if a == 0:
        return Fraction(1) + lam * Fraction(1, r - 1)
    return lam * (Fraction(a + 1) + Fraction(1, r - 1)) / Fraction(r ** a)


def pair_f_frac(e1, e2, q, lam_map, spf):
    t1, t2 = e1, e2
    q1 = 1
    while t1 % q == 0:
        t1 //= q
        q1 *= q
    q2 = 1
    while t2 % q == 0:
        t2 //= q
        q2 *= q
    w = Fraction(1, q1 * q2)
    while t1 > 1 or t2 > 1:
        f1 = spf[t1] if t1 > 1 else 10 ** 9
        f2 = spf[t2] if t2 > 1 else 10 ** 9
        f = f1 if f1 < f2 else f2
        p1 = 1
        while t1 % f == 0:
            t1 //= f
            p1 *= f
        p2 = 1
        while t2 % f == 0:
            t2 //= f
            p2 *= f
        w *= lam_map[f] * Fraction(1, p1 if p1 > p2 else p2)
    return w


def build_certificate(Q0=71, max_B=45, N1=8192, dq_den=50):
    spf, primes = sieve_primes(200000)
    head_primes = [q for q in primes if 5 <= q <= Q0]
    mid_primes = [q for q in primes if Q0 < q <= N1]

    # Clean rational schedule (exact fractions with denominator dq_den=50 or 100)
    # First run float coordinate descent to pick optimal rational delta_q in multiples of 1/dq_den!
    lam3 = Fraction(9, 8)
    lam_f = {3: float(lam3)}
    dq_num = {q: 7 for q in head_primes}  # start at 7/50 = 0.14
    dqt_m_num = 14  # 14/50 = 0.28
    dqt_i_num = 15  # 15/50 = 0.30

    # Collect top candidate exclusions B_q for each head stage q
    for q in head_primes:
        lam_f[q] = 1.0 / (1.0 - dq_num[q] / dq_den)

    B_by_q = {}
    for idx_q, q in enumerate(head_primes):
        prev_primes = [3] + head_primes[:idx_q]
        base_L = 1.0
        for r in prev_primes:
            base_L *= 1.0 + lam_f[r] / (r - 1.0)
        cands = []
        lim = 100000

        def dfs(pi_idx, cur, cur_L):
            w = find_exclusion_witness(cur, spf)
            if w is not None:
                cands.append((cur_L, cur, w))
            for j in range(pi_idx, len(prev_primes)):
                r = prev_primes[j]
                if cur > lim // r:
                    break
                f0 = 1.0 + lam_f[r] / (r - 1.0)
                nm = cur
                a = 0
                while nm <= lim // r:
                    nm *= r
                    a += 1
                    fa = lam_f[r] * (a + 1.0 + 1.0 / (r - 1.0)) / (r ** a)
                    dfs(j + 1, nm, cur_L * (fa / f0))

        qc = q
        while qc <= lim:
            dfs(0, qc, base_L / (qc * (q - 1.0)))
            if qc > lim // q:
                break
            qc *= q
        cands.sort(key=lambda t: -t[0])
        chosen = cands[:max_B]
        B_by_q[q] = [(e, w) for (_L, e, w) in chosen]

    # Optimize rational dq_num[q] in [1..24]/50 via float coordinate descent
    # Precompute prime factorizations for fast float evaluation
    B_facs = {q: [(e, factor_odd(e, spf)) for (e, _w) in B_by_q[q]] for q in head_primes}

    # Compute T0 (certified lower bound on theta(N1))
    all_le_N1 = [p for p in primes if p <= N1]
    sum_k = 0
    k_list = []
    for p in all_le_N1:
        p4 = p ** 4
        k = (p4.bit_length() - 1)
        if (1 << k) > p4 or (1 << (k + 1)) <= p4:
            fail(f"bit_length bug at p={p}")
        sum_k += k
        k_list.append(k)
    T0_frac = Fraction(sum_k, 4) * LOG2_LO

    def eval_float_total():
        lf = {3: 1.125}
        for q in head_primes:
            lf[q] = 1.0 / (1.0 - dq_num[q] / dq_den)
        prod_E = 1.0 + 1.125 * 2.0
        prod_L1 = 1.0 + 1.125 / 2.0
        head = 0.0
        for q in head_primes:
            D_UU = prod_E / ((q - 1.0) ** 2)
            sL = 0.0
            for (e, fac) in B_facs[q]:
                Lb = prod_L1 / (q - 1.0)
                for (r, a) in fac:
                    if r == q:
                        Lb /= (r ** a)
                    else:
                        f0 = 1.0 + lf[r] / (r - 1.0)
                        fa = lf[r] * (a + 1.0 + 1.0 / (r - 1.0)) / (r ** a)
                        Lb *= fa / f0
                sL += Lb
            sBB = 0.0
            bf = B_facs[q]
            nb = len(bf)
            for i in range(nb):
                e1 = bf[i][0]
                for j in range(nb):
                    e2 = bf[j][0]
                    # fast float pair_f
                    t1, t2 = e1, e2
                    q1 = 1
                    while t1 % q == 0:
                        t1 //= q; q1 *= q
                    q2 = 1
                    while t2 % q == 0:
                        t2 //= q; q2 *= q
                    ww = 1.0 / (q1 * q2)
                    while t1 > 1 or t2 > 1:
                        f1 = spf[t1] if t1 > 1 else 10 ** 9
                        f2 = spf[t2] if t2 > 1 else 10 ** 9
                        f = f1 if f1 < f2 else f2
                        p1 = 1
                        while t1 % f == 0:
                            t1 //= f; p1 *= f
                        p2 = 1
                        while t2 % f == 0:
                            t2 //= f; p2 *= f
                        ww *= lf[f] / (p1 if p1 > p2 else p2)
                    sBB += ww
            e2v = D_UU - 2.0 * sL + sBB
            s = math.sqrt(max(e2v, 0.0)) + 1.0 / (q * q)
            d = dq_num[q] / dq_den
            head += (s * s) / (4.0 * d * (1.0 - d))
            prod_E *= 1.0 + lf[q] * (3.0 * q - 1.0) / ((q - 1.0) ** 2)
            prod_L1 *= 1.0 + lf[q] / (q - 1.0)

        dm = dqt_m_num / dq_den
        di = dqt_i_num / dq_den
        lm = 1.0 / (1.0 - dm)
        cm = 1.0 / (4.0 * dm * (1.0 - dm))
        cur = prod_E
        mid = 0.0
        alg = 0.0
        for q in mid_primes:
            mid += cm * cur / ((q - 1.0) ** 2)
            alg += lm / (q * q)
            cur *= 1.0 + lm * (3.0 * q - 1.0) / ((q - 1.0) ** 2)
        li = 1.0 / (1.0 - di)
        ci = 1.0 / (4.0 * di * (1.0 - di))
        rsq = ((N1 + 1.0) / N1) ** 2
        cval = li * 3.0 * rsq
        C = math.log(4.0)
        alpha = cval * C
        K = math.ceil(alpha)
        m = K - 1
        L = math.log(N1 + 1.0)
        T0f = float(T0_frac)
        Ceff = max(0.0, C - T0f / (N1 + 1.0))
        A = math.exp(cval * Ceff / L)
        gN1 = (L ** m) / ((N1 + 1.0) ** 2)
        poly = sum((L ** j) / math.factorial(j) for j in range(m + 1))
        abel2 = (C * (N1 + 1.0) - T0f) * gN1 + C * (math.factorial(m) / (N1 + 1.0)) * poly
        inf_p = ci * cur * A * rsq * abel2 / (L ** K)
        alg_inf = li * ((C * (N1 + 1.0) - T0f) / ((N1 + 1.0) ** 2) + C / (N1 + 1.0)) / L
        return head + mid + inf_p + alg + alg_inf + 1.0 / 1296.0

    for _it in range(4):
        for q in head_primes:
            best_n, best_v = dq_num[q], eval_float_total()
            for cand in range(2, 23):
                dq_num[q] = cand
                v = eval_float_total()
                if v < best_v:
                    best_v = v
                    best_n = cand
            dq_num[q] = best_n
        best_n, best_v = dqt_m_num, eval_float_total()
        for cand in range(8, 22):
            dqt_m_num = cand
            v = eval_float_total()
            if v < best_v:
                best_v = v
                best_n = cand
        dqt_m_num = best_n
        best_n, best_v = dqt_i_num, eval_float_total()
        for cand in range(8, 22):
            dqt_i_num = cand
            v = eval_float_total()
            if v < best_v:
                best_v = v
                best_n = cand
        dqt_i_num = best_n

    # NOW DO 100% EXACT RATIONAL + FIXED-POINT DIRECTED-ROUNDING CERTIFICATION!!
    cert = {
        "Q0": Q0,
        "N1": N1,
        "SCALE": SCALE,
        "dq_den": dq_den,
        "dqt_mid_num": dqt_m_num,
        "dqt_inf_num": dqt_i_num,
        "base3_witnesses": [
            {"b": 1, "kind": "comp", "d": 5},
            {"b": 2, "kind": "not_div", "base": 3},
            {"b": 3, "kind": "comp", "d": 7},
            {"b": 4, "kind": "comp", "d": 11},
            {"b": 5, "kind": "comp", "d": 5},
            {"b": 6, "kind": "comp", "d": 19},
        ],
        "head_stages": [],
        "mid_primes": mid_primes,
        "sum_k_theta": sum_k,
        "primes_le_N1_k": list(zip(all_le_N1, k_list)),
    }

    lam_map = {3: lam3}
    for q in head_primes:
        lam_map[q] = Fraction(dq_den, dq_den - dq_num[q])

    # Compute exact directed-rounded stage bounds!
    # Keep P_cur_num / SCALE >= exact prod_E, and L1_cur_num / SCALE <= exact prod_L1 (Wait:
    # CAREFUL!! In D(U\B, U\B) = D_UU - 2*sum_L + sum_BB:
    #   - D_UU needs an UPPER bound (so P_cur_num / SCALE >= exact prod_E)!
    #   - sum_L has a MINUS sign, so we need a LOWER bound on L(b) (so L1_lo_num / SCALE <= exact prod_L1)!
    #   - sum_BB has a PLUS sign, so we need an UPPER bound on pair_f(b1, b2)!)
    # EVEN BETTER: For the 18 head stages (only 18 primes!), we can compute EXACT prod_E and prod_L1
    # (Wait: after 18 primes, fractions might have ~40 digits, still small — OR use directed rounding
    # P_hi >= prod_E and L1_lo <= prod_L1 at SCALE = 10^9 so every number stays <= 10^13!!
    # Check accuracy loss of SCALE = 10^9 over 18 stages: 18 * 10^-9 < 10^-7!! NEGLIGIBLE!!).
    P_hi = ceil_frac_scale(E_r_frac(3, lam3))    # P_hi / SCALE >= E_3(9/8) = 13/4
    L1_lo = floor_frac_scale(Fraction(1) + lam3 / 2)  # L1_lo / SCALE <= 1 + 9/16 = 25/16

    head_charge_hi = 0  # integer in units of 1 / SCALE (upper bound!)

    for idx_q, q in enumerate(head_primes):
        dq = Fraction(dq_num[q], dq_den)
        lam_q = lam_map[q]
        # Exact upper bound on D_UU = (P_hi / SCALE) / (q - 1)^2
        D_UU_hi = Fraction(P_hi, SCALE * (q - 1) * (q - 1))

        # Exact lower bound on sum_L using L1_lo / SCALE <= prod_L1:
        sum_L_lo_int = 0
        for (e, w) in B_by_q[q]:
            if not verify_exclusion_witness(e, w):
                fail(f"invalid witness for q={q}, e={e}")
            fac = factor_odd(e, spf)
            Lb = Fraction(L1_lo, SCALE * (q - 1))
            for (r, a) in fac:
                if r == q:
                    Lb /= Fraction(r ** a)
                else:
                    f0 = Fraction(1) + lam_map[r] * Fraction(1, r - 1)
                    fa = row_fac_frac(r, a, lam_map[r])
                    Lb *= fa / f0
            sum_L_lo_int += floor_frac_scale(Lb)

        # Exact upper bound on sum_BB:
        sum_BB_hi_int = 0
        Bs = [e for (e, _w) in B_by_q[q]]
        for e1 in Bs:
            for e2 in Bs:
                val = pair_f_frac(e1, e2, q, lam_map, spf)
                sum_BB_hi_int += ceil_frac_scale(val)

        # Upper bound on e2 = D_UU - 2*sum_L + sum_BB
        e2_hi = D_UU_hi - Fraction(2 * sum_L_lo_int, SCALE) + Fraction(sum_BB_hi_int, SCALE)
        if e2_hi < 0:
            e2_hi = Fraction(0)
        # Pick integer s_hi such that e2_hi <= (s_hi / SCALE)^2 (zero Real.sqrt in Lean!)
        s_hi = math.isqrt(ceil_frac_scale(e2_hi, SCALE * SCALE))
        while Fraction(s_hi * s_hi, SCALE * SCALE) < e2_hi:
            s_hi += 1

        # Hybrid total second moment <= (s_hi / SCALE + 1 / q^2)^2
        tot_s = Fraction(s_hi, SCALE) + Fraction(1, q * q)
        ch_q = (tot_s * tot_s) / (4 * dq * (1 - dq))
        ch_q_hi = ceil_frac_scale(ch_q)
        head_charge_hi += ch_q_hi

        cert["head_stages"].append({
            "q": q,
            "dq_num": dq_num[q],
            "P_hi_in": P_hi,
            "L1_lo_in": L1_lo,
            "sum_L_lo": sum_L_lo_int,
            "sum_BB_hi": sum_BB_hi_int,
            "s_hi": s_hi,
            "charge_hi": ch_q_hi,
            "B": [{"e": e, "wit": w} for (e, w) in B_by_q[q]],
        })

        # Advance P_hi (round UP) and L1_lo (round DOWN)
        P_hi = ceil_frac_scale(Fraction(P_hi, SCALE) * E_r_frac(q, lam_q))
        L1_lo = floor_frac_scale(Fraction(L1_lo, SCALE) * (Fraction(1) + lam_q * Fraction(1, q - 1)))

    # Mid primes Q0 < q <= N1 with directed rounding!
    dm = Fraction(dqt_m_num, dq_den)
    lam_m = Fraction(dq_den, dq_den - dqt_m_num)
    c_m = Fraction(1) / (4 * dm * (1 - dm))

    P_mid_hi = P_hi
    mid_charge_hi = 0
    alg_mid_hi = 0
    for q in mid_primes:
        term = c_m * Fraction(P_mid_hi, SCALE * (q - 1) * (q - 1))
        mid_charge_hi += ceil_frac_scale(term)
        alg_mid_hi += ceil_frac_scale(lam_m * Fraction(1, q * q))
        P_mid_hi = ceil_frac_scale(Fraction(P_mid_hi, SCALE) * E_r_frac(q, lam_m))

    # Inf tail q > N1 (100% EXACT RATIONAL UPPER BOUND using LOG2_LO, LOG2_HI, and (1 - x/8)^(-8)!)
    di = Fraction(dqt_i_num, dq_den)
    lam_i = Fraction(dq_den, dq_den - dqt_i_num)
    c_i = Fraction(1) / (4 * di * (1 - di))
    ratio_sq = Fraction((N1 + 1) * (N1 + 1), N1 * N1)
    c_val = lam_i * 3 * ratio_sq
    alpha_hi = c_val * LOG4_HI
    K = int(alpha_hi) + (0 if alpha_hi.denominator == 1 else 1)
    m = K - 1

    # Lower bound on L = log(N1 + 1): since N1 = 8192 = 2^13, log(8193) > 13 * log(2) > 13 * LOG2_LO!
    # Upper bound on L = log(N1 + 1): log(8193) = 13 * log(2) + log(1 + 1/8192) <= 13 * LOG2_HI + 1/8192!
    if N1 != 8192:
        fail("Expected N1 == 8192 = 2^13")
    L_lo = 13 * LOG2_LO
    L_hi = 13 * LOG2_HI + Fraction(1, 8192)

    # Check A = exp(c_val * C_eff / L) where C_eff = log 4 - T0 / (N1 + 1) <= LOG4_HI - T0_frac / (N1 + 1)
    C_eff_hi = LOG4_HI - T0_frac / Fraction(N1 + 1)
    if C_eff_hi < 0:
        C_eff_hi = Fraction(0)
    x_exp_hi = c_val * C_eff_hi / L_lo
    # Elementary Lean bound: for 0 <= x < 8, exp(x) <= (1 - x/8)^(-8)!
    if x_exp_hi >= 4:
        fail(f"x_exp_hi too large: {float(x_exp_hi)}")
    A_hi = (Fraction(1) / (Fraction(1) - x_exp_hi / 8)) ** 8

    # Check Abel #2:
    #   abel2 / L^K = (C * (N1+1) - T0) / ((N1+1)^2 * L) + (C / (N1+1)) * sum_{j=0}^m (m! / j!) / L^(K - j)
    #   HOLD EVERYTHING!! LOOK HOW CLEAN THAT SIMPLIFICATION IS!!
    #   DIVIDE BY L^K BEFORE BOUNDING L!!
    #   Then EVERY SINGLE TERM ONLY HAS L IN THE DENOMINATOR (L^(-1), L^(-2), ..., L^(-K)),
    #   SO WE ONLY NEED THE LOWER BOUND L_lo <= log(N1+1) — NEVER EVEN NEED L_hi!!
    #   CHECK THAT ALGEBRA!!
    #     g(N1+1) / L^K = L^m / ((N1+1)^2 * L^(m+1)) = 1 / ((N1+1)^2 * L)!!
    #     (m! * sum_{j=0}^m L^j / j!) / L^K = sum_{j=0}^m (m! / j!) / L^(K - j)!!
    #   EVERY SINGLE POWER OF L HAS A NEGATIVE EXPONENT -(K - j) <= -1!!
    #   SO REPLACING L BY L_lo IS 100% MONOTONE UPPER BOUND!!
    term1 = (LOG4_HI * (N1 + 1) - T0_frac) / (Fraction((N1 + 1) * (N1 + 1)) * L_lo)
    poly_div = Fraction(0)
    fact_m = math.factorial(m)
    for j in range(m + 1):
        poly_div += Fraction(fact_m, math.factorial(j)) / (L_lo ** (K - j))
    term2 = LOG4_HI * poly_div / Fraction(N1 + 1)
    inf_unit_hi = A_hi * ratio_sq * (term1 + term2)
    inf_charge_hi = ceil_frac_scale(c_i * Fraction(P_mid_hi, SCALE) * inf_unit_hi)

    alg_inf_hi = ceil_frac_scale(
        lam_i * ((LOG4_HI * (N1 + 1) - T0_frac) / Fraction((N1 + 1) * (N1 + 1)) +
                 LOG4_HI / Fraction(N1 + 1)) / L_lo
    )

    base3_hi = ceil_frac_scale(Fraction(1, 1296))
    grand_total_hi = base3_hi + head_charge_hi + mid_charge_hi + inf_charge_hi + alg_mid_hi + alg_inf_hi

    cert["summary"] = {
        "P_head_hi": P_hi,
        "P_mid_hi": P_mid_hi,
        "K_exp": K,
        "base3_hi": base3_hi,
        "head_charge_hi": head_charge_hi,
        "mid_charge_hi": mid_charge_hi,
        "inf_charge_hi": inf_charge_hi,
        "alg_mid_hi": alg_mid_hi,
        "alg_inf_hi": alg_inf_hi,
        "grand_total_hi": grand_total_hi,
        "grand_total_float": grand_total_hi / SCALE,
        "tot_B": sum(len(s["B"]) for s in cert["head_stages"]),
    }
    return cert


def _is_int(x):
    return isinstance(x, int) and not isinstance(x, bool)


def verify_certificate_independent(cert):
    """Exact verifier over Fraction/int (no float!). Returns (ok, msg).
    NOTE: Shares elementary helper definitions (cand_index, verify_exclusion_witness,
    E_r_frac, row_fac_frac, pair_f_frac) with build_certificate in this script;
    independent kernel soundness is established by Erdos203/*.lean + leanchecker."""
    for key in ("Q0", "N1", "SCALE", "dq_den", "dqt_mid_num", "dqt_inf_num", "sum_k_theta"):
        if key not in cert or not _is_int(cert[key]):
            return False, f"missing or non-integer field {key}"
    Q0 = cert["Q0"]
    N1 = cert["N1"]
    D = cert["SCALE"]
    dq_den = cert["dq_den"]
    if Q0 != 71 or N1 != 8192 or D != SCALE or dq_den != 50:
        return False, f"unsupported parameters (Q0={Q0}, N1={N1}, SCALE={D}, dq_den={dq_den})"
    if not (1 <= cert["dqt_mid_num"] < dq_den) or not (1 <= cert["dqt_inf_num"] < dq_den):
        return False, "invalid dqt_mid_num or dqt_inf_num"
    spf, _primes = sieve_primes(200000)

    # 1. Verify base-3 witnesses b = 1..6 (exact set, integer fields)
    seen_b = set()
    for w in cert["base3_witnesses"]:
        b = w.get("b")
        if not _is_int(b) or b < 1 or b > 6 or b in seen_b:
            return False, f"invalid or duplicate base3 b={b}"
        e = 3 ** b
        if not verify_exclusion_witness(e, w):
            return False, f"base3 witness failed at b={b}"
        seen_b.add(b)
    if seen_b != {1, 2, 3, 4, 5, 6}:
        return False, "base3 witnesses incomplete"

    # 2. Verify exact head prime schedule and all B_q exclusion witnesses
    expected_head = [p for p in range(5, Q0 + 1) if is_prime_det(p)]
    head_stages = cert["head_stages"]
    if [st.get("q") if _is_int(st.get("q")) else None for st in head_stages] != expected_head:
        return False, "head stages prime schedule incomplete or out of order"
    lam_map = {3: Fraction(9, 8)}
    for st in head_stages:
        q = st["q"]
        if not is_prime_det(q) or q < 5 or q > Q0:
            return False, f"invalid stage prime {q}"
        dq_num = st.get("dq_num")
        if not _is_int(dq_num) or not (1 <= dq_num < dq_den):
            return False, f"invalid dq_num at q={q}"
        if not _is_int(st.get("s_hi")) or st["s_hi"] < 0:
            return False, f"invalid or negative s_hi at q={q}"
        if not _is_int(st.get("charge_hi")) or st["charge_hi"] < 0:
            return False, f"invalid or negative charge_hi at q={q}"
        lam_map[q] = Fraction(dq_den, dq_den - dq_num)

    P_hi = ceil_frac_scale(E_r_frac(3, lam_map[3]), D)
    L1_lo = floor_frac_scale(Fraction(1) + lam_map[3] / 2, D)
    head_tot = 0
    seen_q = []

    for st in head_stages:
        q = st["q"]
        seen_q.append(q)
        dq = Fraction(st["dq_num"], dq_den)
        D_UU_hi = Fraction(P_hi, D * (q - 1) * (q - 1))
        seen_e = set()
        sum_L_lo = 0
        Bs = []
        for item in st["B"]:
            e = item.get("e")
            if not _is_int(e) or e <= 1:
                return False, f"invalid e={e} at stage q={q}"
            if e in seen_e:
                return False, f"duplicate e={e} at stage q={q}"
            seen_e.add(e)
            if e % q != 0 or e % 2 == 0:
                return False, f"bad e={e} at stage q={q}"
            fac = factor_odd(e, spf)
            for (r, _a) in fac:
                if r > q or (r != 3 and r not in seen_q):
                    return False, f"e={e} not smooth at stage q={q}"
            if not verify_exclusion_witness(e, item["wit"]):
                return False, f"invalid exclusion witness at q={q}, e={e}"
            Bs.append(e)
            Lb = Fraction(L1_lo, D * (q - 1))
            for (r, a) in fac:
                if r == q:
                    Lb /= Fraction(r ** a)
                else:
                    f0 = Fraction(1) + lam_map[r] * Fraction(1, r - 1)
                    fa = row_fac_frac(r, a, lam_map[r])
                    Lb *= fa / f0
            sum_L_lo += floor_frac_scale(Lb, D)

        sum_BB_hi = 0
        for e1 in Bs:
            for e2 in Bs:
                sum_BB_hi += ceil_frac_scale(pair_f_frac(e1, e2, q, lam_map, spf), D)

        e2_hi = D_UU_hi - Fraction(2 * sum_L_lo, D) + Fraction(sum_BB_hi, D)
        s_hi = st["s_hi"]
        if Fraction(s_hi * s_hi, D * D) < e2_hi:
            return False, f"s_hi^2 < e2_hi at q={q}"
        tot_s = Fraction(s_hi, D) + Fraction(1, q * q)
        ch = (tot_s * tot_s) / (4 * dq * (1 - dq))
        if Fraction(st["charge_hi"], D) < ch:
            return False, f"charge_hi too small at q={q}"
        head_tot += st["charge_hi"]

        P_hi = ceil_frac_scale(Fraction(P_hi, D) * E_r_frac(q, lam_map[q]), D)
        L1_lo = floor_frac_scale(Fraction(L1_lo, D) * (Fraction(1) + lam_map[q] * Fraction(1, q - 1)), D)

    # 3. Verify mid_primes completeness AND exact membership in (Q0, N1]
    mid_list = cert["mid_primes"]
    if not all(_is_int(q) for q in mid_list):
        return False, "non-integer entry in mid_primes"
    expected_mid = [n for n in range(Q0 + 1, N1 + 1) if is_prime_det(n)]
    if mid_list != expected_mid:
        return False, "mid_primes does not equal exact sorted primes in (Q0, N1]"

    # 4. Verify theta(N1) lower bound (strictly increasing distinct primes <= N1)
    sum_k = 0
    prev_p = 0
    for entry in cert["primes_le_N1_k"]:
        if len(entry) != 2 or not _is_int(entry[0]) or not _is_int(entry[1]):
            return False, "malformed primes_le_N1_k entry"
        p, k = entry
        if not (prev_p < p <= N1) or not is_prime_det(p):
            return False, f"bad or duplicate prime {p} in theta list"
        if k < 0 or (1 << k) > p ** 4:
            return False, f"invalid k={k} (negative or 2^k > p^4) at p={p}"
        prev_p = p
        sum_k += k
    if sum_k != cert["sum_k_theta"]:
        return False, "sum_k mismatch"

    # 5. Recompute total and compare summary fields
    dm = Fraction(cert["dqt_mid_num"], dq_den)
    lam_m = Fraction(dq_den, dq_den - cert["dqt_mid_num"])
    c_m = Fraction(1) / (4 * dm * (1 - dm))
    mid_tot = 0
    alg_mid = 0
    for q in mid_list:
        mid_tot += ceil_frac_scale(c_m * Fraction(P_hi, D * (q - 1) * (q - 1)), D)
        alg_mid += ceil_frac_scale(lam_m * Fraction(1, q * q), D)
        P_hi = ceil_frac_scale(Fraction(P_hi, D) * E_r_frac(q, lam_m), D)

    di = Fraction(cert["dqt_inf_num"], dq_den)
    lam_i = Fraction(dq_den, dq_den - cert["dqt_inf_num"])
    c_i = Fraction(1) / (4 * di * (1 - di))
    rsq = Fraction((N1 + 1) * (N1 + 1), N1 * N1)
    c_val = lam_i * 3 * rsq
    alpha_hi = c_val * LOG4_HI
    summ = cert.get("summary", {})
    K = summ.get("K_exp")
    if not _is_int(K) or K < 1 or Fraction(K) < alpha_hi:
        return False, "invalid K or K < alpha_hi"
    m = K - 1
    L_lo = 13 * LOG2_LO
    T0_frac = Fraction(sum_k, 4) * LOG2_LO
    C_eff_hi = LOG4_HI - T0_frac / Fraction(N1 + 1)
    if C_eff_hi < 0:
        C_eff_hi = Fraction(0)
    x_exp_hi = c_val * C_eff_hi / L_lo
    if x_exp_hi >= 8:
        return False, f"x_exp_hi={x_exp_hi} >= 8 violates analytic exp bound"
    A_hi = (Fraction(1) / (Fraction(1) - x_exp_hi / 8)) ** 8
    term1 = (LOG4_HI * (N1 + 1) - T0_frac) / (Fraction((N1 + 1) * (N1 + 1)) * L_lo)
    fact_m = math.factorial(m)
    poly_div = sum(Fraction(fact_m, math.factorial(j)) / (L_lo ** (K - j)) for j in range(m + 1))
    term2 = LOG4_HI * poly_div / Fraction(N1 + 1)
    inf_tot = ceil_frac_scale(c_i * Fraction(P_hi, D) * A_hi * rsq * (term1 + term2), D)
    alg_inf = ceil_frac_scale(
        lam_i * ((LOG4_HI * (N1 + 1) - T0_frac) / Fraction((N1 + 1) * (N1 + 1)) +
                 LOG4_HI / Fraction(N1 + 1)) / L_lo, D
    )
    base3 = ceil_frac_scale(Fraction(1, 1296), D)
    grand = base3 + head_tot + mid_tot + inf_tot + alg_mid + alg_inf
    recomputed = {
        "base3_hi": base3,
        "head_charge_hi": head_tot,
        "mid_charge_hi": mid_tot,
        "alg_mid_hi": alg_mid,
        "inf_charge_hi": inf_tot,
        "alg_inf_hi": alg_inf,
        "grand_total_hi": grand,
        "P_mid_hi": P_hi,
    }
    for k, v in recomputed.items():
        if k in summ and summ[k] != v:
            return False, f"summary mismatch for {k}: got {summ[k]}, expected {v}"
    if grand >= D:
        return False, f"grand total {grand}/{D} >= 1"
    return True, f"VERIFIED EXACT: {grand}/{D} = {grand / D:.6f} < 1"


def run_self_test():
    cert = build_certificate(Q0=71, max_B=45, N1=8192, dq_den=50)
    ok, msg = verify_certificate_independent(cert)
    if not ok:
        fail("valid certificate failed verification: " + msg)
    print("PASS valid certificate:", msg)

    # Planted failure 1: corrupt a composite witness (try to exclude actual valid prime p=23, e=11!)
    bad1 = json.loads(json.dumps(cert))
    bad1["head_stages"][2]["B"].append({"e": 11, "wit": {"kind": "comp", "d": 3}})
    ok1, m1 = verify_certificate_independent(bad1)
    if ok1:
        fail("Planted failure 1 (fake composite for e=11, p=23) was NOT rejected!")
    print("PASS planted failure 1 rejected:", m1)

    # Planted failure 2: drop a prime (73) from mid_primes!
    bad2 = json.loads(json.dumps(cert))
    bad2["mid_primes"] = [q for q in bad2["mid_primes"] if q != 73]
    ok2, m2 = verify_certificate_independent(bad2)
    if ok2:
        fail("Planted failure 2 (missing mid prime 73) was NOT rejected!")
    print("PASS planted failure 2 rejected:", m2)

    # Planted failure 3: claim a false lower bound k for theta(N1) (2^k > p^4)!
    bad3 = json.loads(json.dumps(cert))
    p0, k0 = bad3["primes_le_N1_k"][0]
    bad3["primes_le_N1_k"][0] = [p0, k0 + 1]
    bad3["sum_k_theta"] += 1
    ok3, m3 = verify_certificate_independent(bad3)
    if ok3:
        fail("Planted failure 3 (inflated 2^k > p^4) was NOT rejected!")
    print("PASS planted failure 3 rejected:", m3)

    # Planted failure 4: duplicate an excluded e in B_q (would double-subtract L(e)!)
    bad4 = json.loads(json.dumps(cert))
    bad4["head_stages"][0]["B"].append(bad4["head_stages"][0]["B"][0])
    ok4, m4 = verify_certificate_independent(bad4)
    if ok4:
        fail("Planted failure 4 (duplicate e in B_q) was NOT rejected!")
    print("PASS planted failure 4 rejected:", m4)

    # Planted failure 5: drop all head stages
    bad5 = json.loads(json.dumps(cert))
    bad5["head_stages"] = []
    ok5, m5 = verify_certificate_independent(bad5)
    if ok5:
        fail("Planted failure 5 (missing all head stages) was NOT rejected!")
    print("PASS planted failure 5 rejected:", m5)

    # Planted failure 6: duplicate [2, 4] in theta list
    bad6 = json.loads(json.dumps(cert))
    bad6["primes_le_N1_k"].append([2, 4])
    bad6["sum_k_theta"] += 4
    ok6, m6 = verify_certificate_independent(bad6)
    if ok6:
        fail("Planted failure 6 (duplicate theta prime [2, 4]) was NOT rejected!")
    print("PASS planted failure 6 rejected:", m6)

    # Planted failure 7: negative s_hi
    bad7 = json.loads(json.dumps(cert))
    bad7["head_stages"][0]["s_hi"] = -abs(bad7["head_stages"][0]["s_hi"])
    ok7, m7 = verify_certificate_independent(bad7)
    if ok7:
        fail("Planted failure 7 (negative s_hi) was NOT rejected!")
    print("PASS planted failure 7 rejected:", m7)

    # Planted failure 8: altered N1=8190 dropping 8191
    bad8 = json.loads(json.dumps(cert))
    bad8["N1"] = 8190
    bad8["mid_primes"] = [q for q in bad8["mid_primes"] if q != 8191]
    bad8["primes_le_N1_k"] = [pk for pk in bad8["primes_le_N1_k"] if pk[0] != 8191]
    ok8, m8 = verify_certificate_independent(bad8)
    if ok8:
        fail("Planted failure 8 (N1 changed to 8190) was NOT rejected!")
    print("PASS planted failure 8 rejected:", m8)

    print("SELF-TEST PASS (all 8 planted failures rejected!)")


def main():
    if "--self-test" in sys.argv:
        run_self_test()
        return
    cert = build_certificate(Q0=71, max_B=45, N1=8192, dq_den=50)
    ok, msg = verify_certificate_independent(cert)
    if not ok:
        fail("Generated certificate failed verification: " + msg)
    with open("cert_odd15_hybrid.json", "w") as f:
        json.dump(cert, f, indent=2)
    s = cert["summary"]
    print(msg)
    print(f"  Q0={cert['Q0']}, N1={cert['N1']}, tot_B={s['tot_B']}, mid_primes={len(cert['mid_primes'])}, K={s['K_exp']}")
    print(f"  base3 = {s['base3_hi'] / SCALE:.6f}")
    print(f"  head  = {s['head_charge_hi'] / SCALE:.6f}")
    print(f"  mid   = {s['mid_charge_hi'] / SCALE:.6f}")
    print(f"  inf   = {s['inf_charge_hi'] / SCALE:.6f}")
    print(f"  alg   = {(s['alg_mid_hi'] + s['alg_inf_hi']) / SCALE:.6f}")
    print(f"  TOTAL = {s['grand_total_hi']} / {SCALE} = {s['grand_total_float']:.6f} < 1.000000")
    print("  Stage dq_nums:", [(st["q"], st["dq_num"], len(st["B"])) for st in cert["head_stages"]])


if __name__ == "__main__":
    main()
