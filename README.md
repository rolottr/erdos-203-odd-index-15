# Erdős Problem #203: Unconditional Odd-Order Index-`≤ 15` Pure & Hybrid Covering Exclusion (Lean 4)

**Author:** Nicolas Fernando Martini (`nmartini.dev@gmail.com`)  
**Upstream target:** `google-deepmind/formal-conjectures` — [`FormalConjectures/ErdosProblems/203.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/203.lean) (commit `7db2ea3b91bfbd0ab620215163e6c488bbb916d5`)  
**Status:** Preliminary partial result (general Erdős Problem #203 remains **OPEN**).  
**Evidence labels:** Scope: `partial` | Proof: `Lean 4 kernel-verified` (standard axioms only; zero `sorry`, `admit`, `native_decide`, `set_option`) | Review: `cross-family AI blind review (Codex gpt-6.3-astra High); not human peer-reviewed`.

> **Correction (2026-12-21).** The "Relation to Prior Work" section used to cite a December 2026 note by a GitHub path that returned HTTP 404. The note is in the repository `tuanngocfun/open_solving` (not a repository of its own); the link and the description below are corrected. Nothing in the theorems or in the scope statement changes. The upstream statement is unchanged since the commit cited above (checked 2026-12-21 against upstream `main` at `2b2948b71928c7ed08fd6f32622d83f8379fc77b`).

> **Scope & Status:** General [Erdős Problem #203](https://www.erdosproblems.com/203) — whether there exists a positive integer `m` coprime to `6` such that `2^k 3^l m + 1` is composite for all `k, l ≥ 0` — remains **OPEN**. This repository contains a pure-kernel Lean 4 formalization of an unconditional partial obstruction excluding all finite pure and algebraic-power/Sophie-Germain hybrid covering systems built from odd-order primes of subgroup index `i_p ≤ 15`.

## Main Formalized Theorems (`Erdos203.Main`)

For a prime `p > 3`, define its joint multiplicative order and subgroup index in `(ℤ/pℤ)ˣ`:
- `jointOrder p := Nat.lcm (orderOf (2 : ZMod p)) (orderOf (3 : ZMod p))`
- `subgroupIndex p := (p - 1) / jointOrder p`

When `Odd (jointOrder p)` and `subgroupIndex p ≤ 15`, quadratic reciprocity modulo 24 forces `p ≡ 1, 23 (mod 24)` and uniquely pins `subgroupIndex p ∈ {2, 8, 10, 14}` as a function of `jointOrder p mod 12` (`Erdos203.odd_order_index_le_15_candIndex`), making `p ↦ jointOrder p` injective on this entire class (`Erdos203.eq_of_jointOrder_eq_of_odd_index_le_15`).

All four theorems below hold with **no period cap, no order cap, and no cardinality cap** on `S` or `Q`:

1. **`Erdos203.erdos203_no_odd_order_index_le_15_hybrid`**
   For every finite set `S` of primes `p > 3` with `Odd (jointOrder p)` and `subgroupIndex p ≤ 15`, every residue assignment `c : ∀ p, ZMod p`, and every finite set `Q` of odd primes:
   ```lean
   ∃ k l : ℕ, k % 4 = 1 ∧ l % 4 = 1 ∧
     (∀ q ∈ Q, ¬ (q ∣ k ∧ q ∣ l)) ∧
     (∀ p ∈ S, (2 : ZMod p) ^ k * (3 : ZMod p) ^ l ≠ c p)
   ```
   Simultaneously avoids the Sophie Germain locus `(k ≡ 2, l ≡ 0 (mod 4))`, every odd-prime Capelli power locus `(q ℤ)^2` (`q ∈ Q`), and every prime coset `2^k 3^l ≡ c p (mod p)` (`p ∈ S`).

2. **`Erdos203.erdos203_no_odd_order_index_le_15_pure`**
   Specializes `Q = ∅`: no finite pure arbitrary-offset covering system of `ℕ²` can use only primes `p > 3` with odd `jointOrder p` and `subgroupIndex p ≤ 15`.

3. **`Erdos203.erdos203_no_odd_order_index_le_15_multiplier`**
   For every `m : ℕ` and every finite set `S` of primes `p > 3` with odd `jointOrder p` and `subgroupIndex p ≤ 15`, there exist `k, l : ℕ` with `k % 4 = 1` and `l % 4 = 1` such that `∀ p ∈ S, ¬ p ∣ 2 ^ k * 3 ^ l * m + 1`.

4. **`Erdos203.erdos203_no_odd_order_index_le_15_power_hybrid`**
   For every `R ≠ 0`, every `t : ℕ`, and every finite set `S` of primes `p > 3` with odd `jointOrder p` and `subgroupIndex p ≤ 15`, there exist `k, l : ℕ` with `k % 4 = 1` and `l % 4 = 1`, avoiding `(q ∣ k ∧ q ∣ l)` for every odd prime `q ∣ R`, such that `∀ p ∈ S, ¬ p ∣ 2 ^ k * 3 ^ l * t ^ R + 1`.

## Non-Vacuity Witnesses (`Erdos203.Witnesses`)

All four admissible odd-order index classes `{2, 8, 10, 14}` are explicitly inhabited and verified in the Lean kernel:
- `Erdos203.witness_index_2`: `p = 23`, `jointOrder 23 = 11`, `subgroupIndex 23 = 2`
- `Erdos203.witness_index_8`: `p = 601`, `jointOrder 601 = 75`, `subgroupIndex 601 = 8`
- `Erdos203.witness_index_10`: `p = 431`, `jointOrder 431 = 43`, `subgroupIndex 431 = 10`
- `Erdos203.witness_index_14`: `p = 38711`, `jointOrder 38711 = 2765`, `subgroupIndex 38711 = 14`
- `Erdos203.witness_sanity_arithmetic`: `23 ∣ 2^1 * 3^0 * 11 + 1` and `jointOrder 5 = 4` (even order excluded by `Odd`)
- `Erdos203.witness_all_four_classes_nonvacuous`: `S = {23, 601, 431, 38711}`, `Q = {3, 5, 7}` simultaneously inhabit the hypotheses of `erdos203_no_odd_order_index_le_15_hybrid`.

## Proof Architecture & Exact Certificate Budget

The proof adapts the Balister–Bollobás–Morris–Sahasrabudhe–Tiba (BBMST) distortion method on a finite CRT torus over all odd primes dividing `Q` or any `jointOrder p` (`p ∈ S`), with fixed-point scale `CERT_SCALE = 10^9`:

- **Base stage (`q = 3`, `Erdos203.baseStage`):** punctured uniform measure on `(ℤ/3^C ℤ)^2 \ (3ℤ)^2`, certifying `v_3(e_p) ≥ 7` for pure powers `e_p = 3^b` via 6 pure-kernel exclusion witnesses (`b = 1..6`), contributing `≤ 1/1296 ≤ 771,605 / 10^9`.
- **Head stages (`q ∈ {5, 7, ..., 71}`, 18 primes):** exact BBMST prime+algebraic distortion using `pairK_sum_le_excl` (finite `smoothBox` + `M → ∞`, zero `tsum`) with 801 certified exclusion witnesses and upper-triangle quadratic sums, contributing `≤ 346,561,859 / 10^9`.
- **Mid stages (`71 < q ≤ 8192`, 1,008 primes):** 16 certified completeness & literal-trace evaluation chunks, contributing `≤ 533,181,497 / 10^9` (prime) and `≤ 3,517,072 / 10^9` (algebraic `(qℤ)^2`).
- **Analytic tail (`q > 8192`, arbitrary finite set `tailPrimes`):** unconditional Chebyshev `θ(x) ≤ (log 4) x` Abel summation (`Erdos203.ChebyshevTail`) paired with a certified 16-chunk lower bound on `θ(8192)` (`1,028` primes, `sum_k = 46,012`), contributing `≤ 84,912,158 / 10^9` (prime) and `≤ 34,820 / 10^9` (algebraic).
- **Certified grand total (`Erdos203.cert_budget_lt_one`):**
  `968,979,011 / 1,000,000,000 = 0.968979011 < 1` (the JSON generator summary `968,979,006` differs by 5 fixed-point units from downward rounding at stage 19; Lean checks the conservative upper bound `968,979,011`).

## Relation to Prior Work (Checked 2026-12-20)

- **Databases & upstream:** `teorth/erdosproblems` and `erdosproblemaday.com/problem/203` list #203 as `open`; `erdosproblems.com/203` carries no solved claim; Palomar registry and arXiv returned no matching #203 entries and OEIS returned no sequences mentioning #203 (2026-12-20 check).
- **Period-bounded & prime-count exclusions:** Prior works excluded finite covering systems of bounded period or small prime count, including `kosza123/erdos203-period-12252240`, `https://github.com/sntntHb/erdos-203-covering-bounds`, `jaredwilder/erdos203`, `jaredwilder/erdos203-obstruction-calculus`, Zenodo preprints (`24140115`, `24691742`, `24718940`, `24732252`), `erdosproblemaday.com` write-ups (`2026-10-12`, `2026-10-14`), and verified partial submissions (`2uz8xd`, `y5pmzf`, `xzjpke`, `p373ba`, `nnc2bz`, `vcmt52`, and `https://erdosproblemaday.com/submission/laqgif`). Our result is orthogonal and has **no period bound** within the odd-order `i_p ≤ 15` class.
- **Structural odd-order exclusions:** Builds on the BBMST distortion method (`https://arxiv.org/abs/2211.01417`) and extends the structural odd-order approach (compare the December 2026 note *Full joint order together with odd order at index two*, [`tuanngocfun/open_solving`, `erdos-203/astra63-frontier/odd-index-two`](https://github.com/tuanngocfun/open_solving/tree/e66f9923bcf6687d5dee417ac4d68c100eb1a2ff/erdos-203/astra63-frontier/odd-index-two), added 2026-12-12: no finite pure cover, and no standard polynomial-coset hybrid cover, uses only primes of subgroup index `1` together with odd-order primes of index `2`; a mathematical reduction with a reproducible integer certificate, not a Lean proof, and not verified here) to all four admissible odd-order classes `i_p ∈ {2, 8, 10, 14}` simultaneously (`i_p ≤ 15`), plus unshifted odd-prime `(qℤ)²` power loci and the Sophie Germain locus `(2, 0) + (4ℤ)²`, formalized in pure-kernel Lean 4. No absolute priority claim is made.
- **Honest limitations:** Even-order primes (`2 ∣ jointOrder p`) and odd-order primes with `subgroupIndex p ≥ 16` are outside the scope of these theorems. General Erdős Problem #203 remains open.

## What Is Not Claimed

- General Erdős Problem #203 (`∃ m, m.Coprime 6 ∧ ∀ k l, ¬ (2^k * 3^l * m + 1).Prime`) is **not** solved.
- The theorems do not exclude coverings that include even-order primes or odd-order primes with `subgroupIndex p ≥ 16`, nor do they prove avoidance of infinite sets of primes.
- The empirical C searches (`docs/TRACK1_SEARCH.md`) establish no non-existence claim beyond the bounded searches run.

## How to Verify

```bash
lake exe cache get
bash verify.sh
```

`verify.sh` runs `scripts/lean_gate.py` (source scan, `lake build Erdos203 Erdos203.Main Erdos203.Witnesses`, `leanchecker` kernel replay, and axiom audit on all 10 headline declarations verifying `Classical.choice`, `Quot.sound`, `propext` only with zero `sorry`, `admit`, `native_decide`, or `set_option`), followed by `python3 -O scripts/gen_cert_odd15.py --self-test` (8 planted failures rejected), `python3 -O scripts/emit_lean_cert.py --cert data/cert_odd15_hybrid.json --self-test` (6 planted failures rejected), and compiling/running `scripts/track1_hunt.c --self-test` and `scripts/track1_large.c --self-test` with `-O2 -Wall -Wextra -Werror`.

## Verification Details & Empirical Search

- **Lean toolchain:** `leanprover/lean4:v4.34.1` with Mathlib `v4.34.1` (pinned in `lake-manifest.json`).
- **Modules (9 files, 8,273 lines):** `Erdos203/{Defs,BBMST,GroupSlice,EulerKernel,ChebyshevTail,CertificateData,Certificate,Main,Witnesses}.lean`.
- **Empirical witness search (`docs/TRACK1_SEARCH.md`):** Supplementary C searches (`track1_hunt.c`, `track1_large.c`) over pure and `m = t^R` hybrid grids up to `M = 2520` (peak coverage `67.12%` at `M = 1440, R = 5`; `66.89%` at `M = 2520, R = 5`) and smooth prime pools up to `p ≤ 5,000,000` (including `N_37/2 = 2,671,465,728,531,600` with 2,140 primes, `∑ 1/e_p = 1.62225`, and true `N_37 = 5,342,931,457,063,200` with 2,356 primes, `∑ 1/e_p = 1.64443`) found no full covering witness.

## AI Involvement

- Lean 4 formalization, certificate tooling, C searches, and packaging drafted with **Gemini Neon** (Google DeepMind via Antigravity).
- Blind statement check (`Verdict: ready`, 0 Critical / 0 Major) and independent blind adversarial review (which independently recomputed all 807 witnesses, 1,008 mid-prime rows, 1,028 theta entries, and the `968,979,011 / 10^9` budget and flagged verifier/doc fixes subsequently applied) performed by **Codex `gpt-6.3-astra` High** (OpenAI).
- Publication approved and overseen by **Nicolas Fernando Martini** (`rolottr`). Not human peer-reviewed.

Licensed under Apache-2.0 ([`LICENSE`](LICENSE)). See [`NOTICE`](NOTICE) and [`CITATION.cff`](CITATION.cff).
