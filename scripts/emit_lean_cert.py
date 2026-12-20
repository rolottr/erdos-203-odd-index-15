#!/usr/bin/env python3
"""
emit_lean_cert.py

Reads cert_odd15_hybrid.json, independently recomputes every Nat-only integer
certificate check matching Erdos203/CertificateData.lean (zero float, zero Rat),
and emits Erdos203/CertificateData.lean for pure-kernel Lean 4 `decide` verification
(ZERO native_decide).

Runs under `python3 -O` with zero `assert` statements and `--self-test` (>= 3 planted failures).
"""

import json
import math
import sys

SCALE = 10 ** 9
DQ_DEN = 50
SMALL_PRIMES_89 = [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37,
    41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
]
HEAD_PRIMES = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]


def fail(msg):
    sys.stderr.write("ERROR: " + msg + "\n")
    raise SystemExit(1)


def ceil_div(a, b):
    if b <= 0:
        fail("ceil_div with non-positive denominator")
    return (a + b - 1) // b


def is_prime_small(n):
    if n < 2:
        return False
    if n in SMALL_PRIMES_89:
        return True
    return all(n % d != 0 for d in SMALL_PRIMES_89)


def has_small_div_89(n):
    return any(d < n and n % d == 0 for d in SMALL_PRIMES_89)


def _is_int(x):
    return isinstance(x, int) and not isinstance(x, bool)


def _cand_index(e):
    if e % 3 == 0:
        return 8
    m = e % 12
    if m == 11:
        return 2
    if m == 7:
        return 10
    if m == 5:
        return 14
    return 0


def verify_excl_wit(e, wit):
    if not _is_int(e) or e <= 1 or e % 2 == 0 or not isinstance(wit, dict):
        return False
    kind = wit.get("kind")
    idx = _cand_index(e)
    if kind == "mod12_eq1":
        return idx == 0
    if idx == 0:
        return False
    p = idx * e + 1
    if kind == "comp":
        d = wit.get("d")
        return _is_int(d) and 2 <= d < p and (p % d == 0)
    if kind == "not_div":
        b = wit.get("base")
        return _is_int(b) and b in (2, 3) and pow(b, e, p) != 1
    if kind == "subord":
        r = wit.get("r")
        return _is_int(r) and r > 1 and (e % r == 0) and pow(2, e // r, p) == 1 and pow(3, e // r, p) == 1
    return False


def factor_using_list(n, allowed):
    if not _is_int(n) or n <= 0:
        fail(f"factor_using_list requires positive integer, got {n!r}")
    res = []
    tmp = n
    for p in allowed:
        a = 0
        while tmp % p == 0:
            tmp //= p
            a += 1
        if a > 0:
            res.append((p, a))
    if tmp != 1:
        fail(f"failed to factor {n} over {allowed}, rem={tmp}")
    return res


def lookup_exp(fac, r):
    for (p, a) in fac:
        if p == r:
            return a
    return 0


def row_step_lo(acc, r, a, ln, ld):
    if a == 0:
        return (acc * (ld * (r - 1) + ln)) // (ld * (r - 1))
    return (acc * (ln * ((a + 1) * (r - 1) + 1))) // (ld * (r - 1) * (r ** a))


def row_l_lo(q, prev, fac, lam_num, lam_den):
    acc = SCALE
    for r in prev:
        a = lookup_exp(fac, r)
        acc = row_step_lo(acc, r, a, lam_num[r], lam_den[r])
    aq = lookup_exp(fac, q)
    return acc // ((q ** aq) * (q - 1))


def sum_bb_upper(q, prev, vecs, lam_num, lam_den):
    total = 0
    n = len(vecs)
    for i in range(n):
        q1, v1 = vecs[i]
        total += pair_k_hi(q, prev, q1, q1, v1, v1, lam_num, lam_den)
        row = 0
        for j in range(i + 1, n):
            q2, v2 = vecs[j]
            row += pair_k_hi(q, prev, q1, q2, v1, v2, lam_num, lam_den)
        total += 2 * row
    return total


def pair_k_hi(q, prev, q1, q2, v1, v2, lam_num, lam_den):
    num = 1
    den = 1
    for r, a1, a2 in zip(prev, v1, v2):
        if a1 == 0 and a2 == 0:
            continue
        num *= lam_num[r]
        den *= lam_den[r] * (r ** max(a1, a2))
    return ceil_div(num * SCALE, (q ** (q1 + q2)) * den)


def check_mid_complete(start, stop, ps):
    idx = 0
    for n in range(start, stop):
        if idx < len(ps) and n == ps[idx]:
            if not is_prime_small(ps[idx]):
                return False
            idx += 1
        else:
            if not has_small_div_89(n):
                return False
    return idx == len(ps)


def eval_mid_chunk_trace(P_cur, mid_ch, alg_ch, chunk, dm_num):
    ln = DQ_DEN
    ld = DQ_DEN - dm_num
    c_num = DQ_DEN * DQ_DEN
    c_den = 4 * dm_num * ld
    rows = []
    for q in chunk:
        qm1_sq = (q - 1) * (q - 1)
        mid_ch += ceil_div(c_num * P_cur, c_den * qm1_sq)
        alg_ch += ceil_div(ln * SCALE, ld * q * q)
        P_cur = ceil_div(P_cur * (ld * qm1_sq + ln * (3 * q - 1)), ld * qm1_sq)
        rows.append((q, P_cur, mid_ch, alg_ch))
    return P_cur, mid_ch, alg_ch, rows


def verify_nat_cert(cert):
    """Consistency checker and Nat-only emitter mirroring Erdos203/CertificateData.lean.
    Tail bounds inf_hi and alg_inf_hi are additionally proved inside Erdos203/Certificate.lean."""
    if cert.get("SCALE") != SCALE or cert.get("dq_den") != DQ_DEN or cert.get("N1") != 8192 or cert.get("Q0") != 71:
        return False, "parameter mismatch"

    seen_b = set()
    for bw in cert.get("base3_witnesses", []):
        b = bw.get("b")
        if not _is_int(b) or b < 1 or b > 6 or b in seen_b:
            return False, f"invalid or duplicate base3 b={b}"
        if not verify_excl_wit(3 ** b, bw):
            return False, f"invalid base3 exclusion witness at b={b}"
        seen_b.add(b)
    if seen_b != {1, 2, 3, 4, 5, 6}:
        return False, "base3 witnesses incomplete"

    head_stages = cert["head_stages"]
    if [s["q"] for s in head_stages] != HEAD_PRIMES:
        return False, "head primes mismatch"

    lam_num = {3: 9}
    lam_den = {3: 8}
    dq_map = {}
    for st in head_stages:
        q = st["q"]
        d = st["dq_num"]
        if not (1 <= d < DQ_DEN):
            return False, f"bad dq_num at q={q}"
        dq_map[q] = d
        lam_num[q] = DQ_DEN
        lam_den[q] = DQ_DEN - d

    # Base P_in = ceil(E_3(9/8) * SCALE) = ceil((1 + (9/8)*(8/4)) * SCALE) = ceil(13/4 * SCALE)
    P_cur = ceil_div(13 * SCALE, 4)
    if P_cur != 3250000000:
        return False, f"unexpected base P_cur {P_cur}"

    stage_records = []
    head_charge_total = 0
    for idx_q, st in enumerate(head_stages):
        q = st["q"]
        prev = [3] + HEAD_PRIMES[:idx_q]
        allowed = prev + [q]
        # Sort B by ascending e for linear Nodup check
        B_items = sorted(st["B"], key=lambda it: it["e"])
        es = [it["e"] for it in B_items]
        for i in range(len(es) - 1):
            if not (es[i] < es[i + 1]):
                return False, f"duplicate/unsorted e at q={q}"

        B_enriched = []
        sum_L = 0
        for it in B_items:
            e = it["e"]
            fac = factor_using_list(e, allowed)
            prod = 1
            for (r, a) in fac:
                prod *= r ** a
            if prod != e or lookup_exp(fac, q) == 0:
                return False, f"bad factorization for e={e} at q={q}"
            if not verify_excl_wit(e, it.get("wit")):
                return False, f"invalid exclusion witness at q={q}, e={e}"
            sum_L += row_l_lo(q, prev, fac, lam_num, lam_den)
            B_enriched.append((e, it["wit"], fac))

        vecs = [(lookup_exp(fac, q), [lookup_exp(fac, r) for r in prev]) for (_e, _w, fac) in B_enriched]
        sum_BB = sum_bb_upper(q, prev, vecs, lam_num, lam_den)

        # Find minimal s_hi satisfying exact Nat inequality:
        # P_cur * SCALE + sum_BB * SCALE * (q-1)^2 <= s_hi^2 * (q-1)^2 + 2 * sum_L * SCALE * (q-1)^2
        qm1_sq = (q - 1) * (q - 1)
        lhs = P_cur * SCALE + sum_BB * SCALE * qm1_sq
        sub = 2 * sum_L * SCALE * qm1_sq
        if lhs <= sub:
            s_hi = 0
        else:
            rem = lhs - sub
            s_hi = math.isqrt(ceil_div(rem, qm1_sq))
            while s_hi * s_hi * qm1_sq < rem:
                s_hi += 1
        if P_cur * SCALE + sum_BB * SCALE * qm1_sq > s_hi * s_hi * qm1_sq + 2 * sum_L * SCALE * qm1_sq:
            return False, f"s_hi Nat check failed at q={q}"

        d = dq_map[q]
        num_ch = 2500 * (s_hi * q * q + SCALE) ** 2
        den_ch = SCALE * (q ** 4) * 4 * d * (DQ_DEN - d)
        ch_hi = ceil_div(num_ch, den_ch)
        if num_ch > ch_hi * den_ch:
            return False, f"charge_hi Nat check failed at q={q}"

        ln, ld = lam_num[q], lam_den[q]
        P_next = ceil_div(P_cur * (ld * qm1_sq + ln * (3 * q - 1)), ld * qm1_sq)
        if P_cur * (ld * qm1_sq + ln * (3 * q - 1)) > P_next * (ld * qm1_sq):
            return False, f"P_next Nat check failed at q={q}"

        head_charge_total += ch_hi
        stage_records.append({
            "q": q,
            "prev": prev,
            "dq_num": d,
            "P_in": P_cur,
            "P_out": P_next,
            "s_hi": s_hi,
            "charge_hi": ch_hi,
            "B": B_enriched,
        })
        P_cur = P_next

    # Mid primes completeness in 16 small chunks (width <= 512, length <= 87 -> depth << 512!)
    mid_primes = cert["mid_primes"]
    ranges = [(72 + 512 * i, min(8193, 72 + 512 * (i + 1))) for i in range(16)]
    if ranges[-1][1] != 8193:
        fail(f"mid ranges end at {ranges[-1][1]} != 8193")
    mid_chunks = []
    for (a, b) in ranges:
        ch = [p for p in mid_primes if a <= p < b]
        if not check_mid_complete(a, b, ch):
            return False, f"mid_complete failed on [{a}, {b})"
        mid_chunks.append((a, b, ch))
    if sum(len(c[2]) for c in mid_chunks) != len(mid_primes):
        return False, "mid_chunks count mismatch"

    dm_num = cert["dqt_mid_num"]
    P_mid = P_cur
    mid_ch = 0
    alg_mid = 0
    mid_eval_trace = []
    for (_a, _b, ch) in mid_chunks:
        P_in_m, mc_in, ac_in = P_mid, mid_ch, alg_mid
        P_mid, mid_ch, alg_mid, rows = eval_mid_chunk_trace(P_mid, mid_ch, alg_mid, ch, dm_num)
        mid_eval_trace.append((P_in_m, mc_in, ac_in, P_mid, mid_ch, alg_mid, rows))

    # Theta chunks (16 small chunks of <= 65 primes -> depth << 512!)
    pk_list = cert["primes_le_N1_k"]
    n_pk = len(pk_list)
    q_sz = (n_pk + 15) // 16
    theta_chunks = [pk_list[i:i + q_sz] for i in range(0, n_pk, q_sz)]
    prev_p = 0
    sum_k = 0
    for ch in theta_chunks:
        for (p, k) in ch:
            if not (prev_p < p <= 8192):
                return False, f"bad theta prime order at p={p}"
            if not is_prime_small(p):
                return False, f"non-prime {p} in theta list"
            if (1 << k) > p ** 4:
                return False, f"2^k > p^4 at p={p}, k={k}"
            prev_p = p
            sum_k += k
    if sum_k != cert["sum_k_theta"]:
        return False, "theta sum_k mismatch"

    # Check P_mid <= cert summary P_mid_hi (and use exact P_mid!)
    inf_hi = cert["summary"]["inf_charge_hi"]
    alg_inf_hi = cert["summary"]["alg_inf_hi"]
    base3_hi = cert["summary"]["base3_hi"]
    if not (_is_int(base3_hi) and _is_int(inf_hi) and _is_int(alg_inf_hi)):
        return False, "non-integer summary charge field"
    if base3_hi != ceil_div(SCALE, 1296):
        return False, f"base3_hi {base3_hi} != ceil(SCALE/1296) = {ceil_div(SCALE, 1296)}"
    if inf_hi <= 0 or alg_inf_hi <= 0:
        return False, "tail charges inf_hi and alg_inf_hi must be positive (re-verified in Erdos203/Certificate.lean)"
    # If P_mid > cert["summary"]["P_mid_hi"], scale inf_hi conservatively (actually P_mid should be <=!)
    if P_mid > cert["summary"]["P_mid_hi"]:
        return False, f"P_mid {P_mid} > cert P_mid_hi {cert['summary']['P_mid_hi']}"

    grand = base3_hi + head_charge_total + mid_ch + inf_hi + alg_mid + alg_inf_hi
    if grand >= SCALE:
        return False, f"grand total {grand} >= {SCALE}"

    return True, {
        "stage_records": stage_records,
        "head_charge_total": head_charge_total,
        "P_head_out": P_cur,
        "mid_chunks": mid_chunks,
        "mid_eval_trace": mid_eval_trace,
        "P_mid_out": P_mid,
        "mid_charge_total": mid_ch,
        "alg_mid_total": alg_mid,
        "theta_chunks": theta_chunks,
        "sum_k": sum_k,
        "dqt_mid_num": dm_num,
        "dqt_inf_num": cert["dqt_inf_num"],
        "K_exp": cert["summary"]["K_exp"],
        "base3_hi": base3_hi,
        "inf_hi": inf_hi,
        "alg_inf_hi": alg_inf_hi,
        "grand_total": grand,
        "base3_witnesses": cert["base3_witnesses"],
    }


def fmt_wit(w):
    k = w["kind"]
    if k == "mod12_eq1":
        return ".mod12Eq1"
    if k == "comp":
        return f".comp {w['d']}"
    if k == "not_div":
        return f".notDiv {w['base']}"
    if k == "subord":
        return f".subord {w['r']}"
    fail(f"unknown wit kind {k}")


def fmt_nat_list(xs, per_line=16):
    if not xs:
        return "[]"
    lines = []
    for i in range(0, len(xs), per_line):
        chunk = ", ".join(str(x) for x in xs[i:i + per_line])
        lines.append("  " + chunk)
    return "[\n" + ",\n".join(lines) + "\n]"


def emit_lean(info, out_path):
    dq_cases = "\n".join(f"  | {st['q']} => {st['dq_num']}" for st in info["stage_records"])
    lines = []
    lines.append("import Erdos203.Defs")
    lines.append("")
    lines.append("namespace Erdos203")
    lines.append("")
    lines.append("def CERT_SCALE : ℕ := 1000000000")
    lines.append("def CERT_DQ_DEN : ℕ := 50")
    lines.append(f"def CERT_DQT_MID_NUM : ℕ := {info['dqt_mid_num']}")
    lines.append(f"def CERT_DQT_INF_NUM : ℕ := {info['dqt_inf_num']}")
    lines.append(f"def CERT_K_EXP : ℕ := {info['K_exp']}")
    lines.append(f"def CERT_SUM_K_THETA : ℕ := {info['sum_k']}")
    lines.append(f"def CERT_BASE3_HI : ℕ := {info['base3_hi']}")
    lines.append(f"def CERT_HEAD_CHARGE_HI : ℕ := {info['head_charge_total']}")
    lines.append(f"def CERT_MID_CHARGE_HI : ℕ := {info['mid_charge_total']}")
    lines.append(f"def CERT_ALG_MID_HI : ℕ := {info['alg_mid_total']}")
    lines.append(f"def CERT_INF_CHARGE_HI : ℕ := {info['inf_hi']}")
    lines.append(f"def CERT_ALG_INF_HI : ℕ := {info['alg_inf_hi']}")
    lines.append(f"def CERT_P_HEAD_HI : ℕ := {info['P_head_out']}")
    lines.append(f"def CERT_P_MID_HI : ℕ := {info['P_mid_out']}")
    lines.append(f"def CERT_GRAND_TOTAL_HI : ℕ := {info['grand_total']}")
    lines.append("")
    lines.append("def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b")
    lines.append("")
    lines.append("def smallPrimes89 : List ℕ :=")
    lines.append("  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37,")
    lines.append("   41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]")
    lines.append("")
    lines.append("def headPrimes : List ℕ :=")
    lines.append("  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]")
    lines.append("")
    lines.append("def headDqNum : ℕ → ℕ")
    lines.append(dq_cases)
    lines.append("  | _ => 0")
    lines.append("")
    lines.append("def lamNum (r : ℕ) : ℕ := if r == 3 then 9 else CERT_DQ_DEN")
    lines.append("def lamDen (r : ℕ) : ℕ := if r == 3 then 8 else CERT_DQ_DEN - headDqNum r")
    lines.append("")
    lines.append("def isPrimeSmall (n : ℕ) : Bool :=")
    lines.append("  2 <= n && (smallPrimes89.contains n || smallPrimes89.all (fun d => n % d != 0))")
    lines.append("")
    lines.append("def hasSmallDiv89 (n : ℕ) : Bool :=")
    lines.append("  smallPrimes89.any (fun d => d < n && n % d == 0)")
    lines.append("")
    lines.append("def isSortedLt : List ℕ → Bool")
    lines.append("  | [] => true")
    lines.append("  | [_] => true")
    lines.append("  | a :: b :: rest => decide (a < b) && isSortedLt (b :: rest)")
    lines.append("")
    lines.append("def checkMidOne (n : ℕ) (ps : List ℕ) : Option (List ℕ) :=")
    lines.append("  match ps with")
    lines.append("  | q :: qs =>")
    lines.append("    if n == q then (if isPrimeSmall q then some qs else none)")
    lines.append("    else (if hasSmallDiv89 n then some (q :: qs) else none)")
    lines.append("  | [] => if hasSmallDiv89 n then some [] else none")
    lines.append("")
    lines.append("def checkMidSeq : ℕ → ℕ → List ℕ → Option (List ℕ)")
    lines.append("  | 0, _, ps => some ps")
    lines.append("  | k + 1, n, ps =>")
    lines.append("    match checkMidOne n ps with")
    lines.append("    | none => none")
    lines.append("    | some ps' => checkMidSeq k (n + 1) ps'")
    lines.append("")
    lines.append("def checkMidBlocks : ℕ → ℕ → List ℕ → Option (List ℕ)")
    lines.append("  | 0, _, ps => some ps")
    lines.append("  | b + 1, n, ps =>")
    lines.append("    match checkMidSeq 8 n ps with")
    lines.append("    | none => none")
    lines.append("    | some ps' => checkMidBlocks b (n + 8) ps'")
    lines.append("")
    lines.append("def checkMidRange (blocks rem start : ℕ) (ps : List ℕ) : Bool :=")
    lines.append("  match checkMidBlocks blocks start ps with")
    lines.append("  | none => false")
    lines.append("  | some ps1 =>")
    lines.append("    match checkMidSeq rem (start + 8 * blocks) ps1 with")
    lines.append("    | some [] => true")
    lines.append("    | _ => false")
    lines.append("")
    lines.append("def checkThetaChunk (lo hi : ℕ) (pk : List (ℕ × ℕ)) : Bool :=")
    lines.append("  isSortedLt (pk.map Prod.fst) &&")
    lines.append("  pk.all (fun x => decide (lo < x.1) && decide (x.1 <= hi) &&")
    lines.append("    isPrimeSmall x.1 && decide (2 ^ x.2 <= x.1 ^ 4))")
    lines.append("")
    lines.append("def checkMidTrace (P mc ac : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ → Bool")
    lines.append("  | [], fin => P == fin.1 && mc == fin.2.1 && ac == fin.2.2")
    lines.append("  | (q, P', mc', ac') :: rest, fin =>")
    lines.append("    let ln := CERT_DQ_DEN")
    lines.append("    let ld := CERT_DQ_DEN - CERT_DQT_MID_NUM")
    lines.append("    let cNum := CERT_DQ_DEN * CERT_DQ_DEN")
    lines.append("    let cDen := 4 * CERT_DQT_MID_NUM * ld")
    lines.append("    let qm1Sq := (q - 1) * (q - 1)")
    lines.append("    decide (mc <= mc') && decide (ac <= ac') &&")
    lines.append("    decide (cNum * P <= (mc' - mc) * (cDen * qm1Sq)) &&")
    lines.append("    decide (ln * CERT_SCALE <= (ac' - ac) * (ld * q * q)) &&")
    lines.append("    decide (P * (ld * qm1Sq + ln * (3 * q - 1)) <= P' * (ld * qm1Sq)) &&")
    lines.append("    checkMidTrace P' mc' ac' rest fin")
    lines.append("")
    lines.append("def lookupExp : List (ℕ × ℕ) → ℕ → ℕ")
    lines.append("  | [], _ => 0")
    lines.append("  | (p, a) :: rest, r => if p == r then a else lookupExp rest r")
    lines.append("")
    lines.append("def prodFac : List (ℕ × ℕ) → ℕ")
    lines.append("  | [] => 1")
    lines.append("  | (p, a) :: rest => p ^ a * prodFac rest")
    lines.append("")
    lines.append("def checkExclEntry (q : ℕ) (prev : List ℕ) (entry : ℕ × ExclWit × List (ℕ × ℕ)) : Bool :=")
    lines.append("  let e := entry.1")
    lines.append("  let w := entry.2.1")
    lines.append("  let fac := entry.2.2")
    lines.append("  decide (1 < e) && checkExclWit e w &&")
    lines.append("  isSortedLt (fac.map Prod.fst) &&")
    lines.append("  fac.all (fun ra => decide (0 < ra.2) && (ra.1 == q || prev.contains ra.1)) &&")
    lines.append("  (fac.map Prod.fst).contains q &&")
    lines.append("  (prodFac fac == e)")
    lines.append("")
    lines.append("def rowStepLo (acc r a : ℕ) : ℕ :=")
    lines.append("  let ln := lamNum r")
    lines.append("  let ld := lamDen r")
    lines.append("  if a == 0 then (acc * (ld * (r - 1) + ln)) / (ld * (r - 1))")
    lines.append("  else (acc * (ln * ((a + 1) * (r - 1) + 1))) / (ld * (r - 1) * r ^ a)")
    lines.append("")
    lines.append("def rowLLo (q : ℕ) (prev : List ℕ) (fac : List (ℕ × ℕ)) : ℕ :=")
    lines.append("  let acc := prev.foldl (fun acc r => rowStepLo acc r (lookupExp fac r)) CERT_SCALE")
    lines.append("  acc / (q ^ (lookupExp fac q) * (q - 1))")
    lines.append("")
    lines.append("def pairKAcc : List ℕ → List ℕ → List ℕ → ℕ → ℕ → ℕ × ℕ")
    lines.append("  | r :: rs, a1 :: as1, a2 :: as2, num, den =>")
    lines.append("    if a1 == 0 && a2 == 0 then pairKAcc rs as1 as2 num den")
    lines.append("    else pairKAcc rs as1 as2 (num * lamNum r) (den * (lamDen r * r ^ max a1 a2))")
    lines.append("  | _, _, _, num, den => (num, den)")
    lines.append("")
    lines.append("def pairKHi (q : ℕ) (prev : List ℕ) (q1 q2 : ℕ) (v1 v2 : List ℕ) : ℕ :=")
    lines.append("  let nd := pairKAcc prev v1 v2 1 1")
    lines.append("  ceilDiv (nd.1 * CERT_SCALE) (q ^ (q1 + q2) * nd.2)")
    lines.append("")
    lines.append("def sumListNat : List ℕ → ℕ")
    lines.append("  | [] => 0")
    lines.append("  | x :: xs => x + sumListNat xs")
    lines.append("")
    lines.append("def sumBBUpper (q : ℕ) (prev : List ℕ) : List (ℕ × List ℕ) → ℕ")
    lines.append("  | [] => 0")
    lines.append("  | x :: xs =>")
    lines.append("    pairKHi q prev x.1 x.1 x.2 x.2 +")
    lines.append("    2 * sumListNat (xs.map (fun y => pairKHi q prev x.1 y.1 x.2 y.2)) +")
    lines.append("    sumBBUpper q prev xs")
    lines.append("")
    lines.append("def checkHeadStage (q : ℕ) (prev : List ℕ) (P_in P_out s_hi charge_hi : ℕ)")
    lines.append("    (B : List (ℕ × ExclWit × List (ℕ × ℕ))) : Bool :=")
    lines.append("  let d := headDqNum q")
    lines.append("  let ln := lamNum q")
    lines.append("  let ld := lamDen q")
    lines.append("  let qm1Sq := (q - 1) * (q - 1)")
    lines.append("  let sumL := sumListNat (B.map (fun it => rowLLo q prev it.2.2))")
    lines.append("  let vecs := B.map (fun it => (lookupExp it.2.2 q, prev.map (lookupExp it.2.2)))")
    lines.append("  let sumBB := sumBBUpper q prev vecs")
    lines.append("  isSortedLt (B.map Prod.fst) &&")
    lines.append("  B.all (checkExclEntry q prev) &&")
    lines.append("  decide (P_in * CERT_SCALE + sumBB * CERT_SCALE * qm1Sq <=")
    lines.append("          s_hi * s_hi * qm1Sq + 2 * sumL * CERT_SCALE * qm1Sq) &&")
    lines.append("  decide (2500 * (s_hi * q * q + CERT_SCALE) ^ 2 <=")
    lines.append("          charge_hi * CERT_SCALE * q ^ 4 * 4 * d * (CERT_DQ_DEN - d)) &&")
    lines.append("  decide (P_in * (ld * qm1Sq + ln * (3 * q - 1)) <= P_out * (ld * qm1Sq))")
    lines.append("")

    # Base-3 witnesses
    lines.append("-- Base 3-primary exclusion witnesses for b = 1..6")
    for w in info["base3_witnesses"]:
        b = w["b"]
        lines.append(f"theorem base3_wit_{b}_ok : checkExclWit (3 ^ {b}) ({fmt_wit(w)}) = true := by decide")
    lines.append("")

    # Head stages data & theorems
    for idx_q, st in enumerate(info["stage_records"]):
        q = st["q"]
        prev_str = "[" + ", ".join(str(x) for x in st["prev"]) + "]"
        lines.append(f"def stageB_{q} : List (ℕ × ExclWit × List (ℕ × ℕ)) := [")
        for (e, w, fac) in st["B"]:
            fac_str = "[" + ", ".join(f"({r}, {a})" for (r, a) in fac) + "]"
            lines.append(f"  ({e}, {fmt_wit(w)}, {fac_str}),")
        # remove trailing comma on last item
        lines[-1] = lines[-1][:-1]
        lines.append("]")
        lines.append("")
        lines.append(
            f"theorem stage_{q}_ok : checkHeadStage {q} {prev_str} "
            f"{st['P_in']} {st['P_out']} {st['s_hi']} {st['charge_hi']} stageB_{q} = true := by decide"
        )
        lines.append("")

    # Head charge sum equality
    sum_expr = " + ".join(str(st["charge_hi"]) for st in info["stage_records"])
    lines.append(f"theorem head_charge_sum_eq : {sum_expr} = CERT_HEAD_CHARGE_HI := by decide")
    lines.append("")

    # Mid primes chunks & completeness + trace checks (16 small chunks, zero nested division!)
    for i, ((a, b, ch), tr) in enumerate(zip(info["mid_chunks"], info["mid_eval_trace"])):
        w = b - a
        blocks, rem = divmod(w, 8)
        rows = tr[6]
        lines.append(f"def midTrace_{i} : List (ℕ × ℕ × ℕ × ℕ) := [")
        for j, (q, Pn, mn, an) in enumerate(rows):
            comma = "," if j + 1 < len(rows) else ""
            lines.append(f"  ({q}, {Pn}, {mn}, {an}){comma}")
        lines.append("]")
        lines.append(f"def midChunk_{i} : List ℕ := midTrace_{i}.map Prod.fst")
        lines.append("")
        lines.append(
            f"theorem midChunk_{i}_complete : checkMidRange {blocks} {rem} {a} midChunk_{i} = true := by decide"
        )
        lines.append(
            f"theorem midChunk_{i}_eval : checkMidTrace {tr[0]} {tr[1]} {tr[2]} midTrace_{i} "
            f"({tr[3]}, {tr[4]}, {tr[5]}) = true := by decide"
        )
        lines.append("")

    mid_join = " ++ ".join(f"midChunk_{i}" for i in range(len(info["mid_chunks"])))
    lines.append(f"def midPrimes : List ℕ := {mid_join}")
    lines.append("")

    # Theta chunks
    prev_hi = 0
    for i, ch in enumerate(info["theta_chunks"]):
        lo = prev_hi
        hi = ch[-1][0]
        prev_hi = hi
        s_k = sum(k for (_p, k) in ch)
        lines.append(f"def thetaChunk_{i} : List (ℕ × ℕ) := [")
        for j in range(0, len(ch), 8):
            row = ", ".join(f"({p}, {k})" for (p, k) in ch[j:j + 8])
            lines.append("  " + row + ("," if j + 8 < len(ch) else ""))
        lines.append("]")
        lines.append("")
        lines.append(
            f"theorem thetaChunk_{i}_ok : checkThetaChunk {lo} {hi} thetaChunk_{i} = true := by decide"
        )
        lines.append(
            f"theorem thetaChunk_{i}_sum : sumListNat (thetaChunk_{i}.map Prod.snd) = {s_k} := by decide"
        )
        lines.append("")

    sum_theta_expr = " + ".join(str(sum(k for (_p, k) in ch)) for ch in info["theta_chunks"])
    lines.append(f"theorem theta_sum_eq : {sum_theta_expr} = CERT_SUM_K_THETA := by decide")
    lines.append("")
    lines.append("theorem cert_grand_total_lt : CERT_BASE3_HI + CERT_HEAD_CHARGE_HI +")
    lines.append("    CERT_MID_CHARGE_HI + CERT_INF_CHARGE_HI + CERT_ALG_MID_HI + CERT_ALG_INF_HI =")
    lines.append("    CERT_GRAND_TOTAL_HI ∧ CERT_GRAND_TOTAL_HI < CERT_SCALE := by decide")
    lines.append("")
    lines.append("end Erdos203")
    lines.append("")

    with open(out_path, "w") as f:
        f.write("\n".join(lines))


def run_self_test(cert_path):
    with open(cert_path) as f:
        cert = json.load(f)
    ok, info = verify_nat_cert(cert)
    if not ok:
        fail(f"valid cert failed Nat verification: {info}")
    print(f"PASS valid Nat cert: grand={info['grand_total']}/{SCALE} ({info['grand_total']/SCALE:.6f} < 1)")

    # Planted failure 1: drop prime 73 from mid_primes
    bad1 = json.loads(json.dumps(cert))
    bad1["mid_primes"] = [p for p in bad1["mid_primes"] if p != 73]
    ok1, m1 = verify_nat_cert(bad1)
    if ok1:
        fail("planted failure 1 (dropped mid prime 73) NOT rejected")
    print("PASS planted failure 1 rejected:", m1)

    # Planted failure 2: duplicate entry in stage 5 B
    bad2 = json.loads(json.dumps(cert))
    bad2["head_stages"][0]["B"].append(bad2["head_stages"][0]["B"][0])
    ok2, m2 = verify_nat_cert(bad2)
    if ok2:
        fail("planted failure 2 (duplicate B entry) NOT rejected")
    print("PASS planted failure 2 rejected:", m2)

    # Planted failure 3: inflate k in theta list
    bad3 = json.loads(json.dumps(cert))
    bad3["primes_le_N1_k"][0][1] += 1
    bad3["sum_k_theta"] += 1
    ok3, m3 = verify_nat_cert(bad3)
    if ok3:
        fail("planted failure 3 (inflated 2^k > p^4) NOT rejected")
    print("PASS planted failure 3 rejected:", m3)

    # Planted failure 4: put composite 77 in mid_primes
    bad4 = json.loads(json.dumps(cert))
    bad4["mid_primes"] = sorted(bad4["mid_primes"] + [77])
    ok4, m4 = verify_nat_cert(bad4)
    if ok4:
        fail("planted failure 4 (composite 77 in mid_primes) NOT rejected")
    print("PASS planted failure 4 rejected:", m4)

    # Planted failure 5: invalid exclusion witness (fake 2 | 71)
    bad5 = json.loads(json.dumps(cert))
    bad5["head_stages"][0]["B"][0]["wit"] = {"kind": "comp", "d": 2}
    ok5, m5 = verify_nat_cert(bad5)
    if ok5:
        fail("planted failure 5 (invalid witness 2 | 71) NOT rejected")
    print("PASS planted failure 5 rejected:", m5)

    # Planted failure 6: missing base3 witness + zero tail budget
    bad6 = json.loads(json.dumps(cert))
    bad6["base3_witnesses"] = []
    bad6["summary"]["inf_charge_hi"] = 0
    ok6, m6 = verify_nat_cert(bad6)
    if ok6:
        fail("planted failure 6 (missing base3 witnesses) NOT rejected")
    print("PASS planted failure 6 rejected:", m6)

    print("SELF-TEST PASS (all 6 planted failures rejected!)")


def main():
    cert_path = "data/cert_odd15_hybrid.json"
    out_path = "Erdos203/CertificateData.lean"
    args = sys.argv[1:]
    if "--cert" in args:
        cert_path = args[args.index("--cert") + 1]
    if "--out" in args:
        out_path = args[args.index("--out") + 1]
    if "--self-test" in args:
        run_self_test(cert_path)
        return
    with open(cert_path) as f:
        cert = json.load(f)
    ok, info = verify_nat_cert(cert)
    if not ok:
        fail(f"Nat verification failed: {info}")
    emit_lean(info, out_path)
    print(
        f"EMITTED {out_path}: grand={info['grand_total']}/{SCALE} "
        f"(head={info['head_charge_total']}, mid={info['mid_charge_total']}, "
        f"inf={info['inf_hi']}, alg_mid={info['alg_mid_total']}, alg_inf={info['alg_inf_hi']}, "
        f"P_head={info['P_head_out']}, P_mid={info['P_mid_out']})"
    )


if __name__ == "__main__":
    main()
