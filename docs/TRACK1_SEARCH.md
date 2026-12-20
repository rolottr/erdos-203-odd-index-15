# Track 1 Search Log — Erdős Problem #203 Full Witness Hunt

Date: 2026-12-20
Build: C `-O2 -Wall -Wextra -Werror`, all `--self-test` passed

Note: "Track 1" denotes the empirical covering-witness search described below; "Track 2" denotes the pure-kernel Lean 4 obstruction proof in `Erdos203/`.

## Search 1: `track1_hunt.c` (Pure & Algebraic-Power Hybrid 2D Covers)
- Grid periods tested: `M ∈ {360, 720, 1440, 2520}`.
- Regimes: pure covering (`R = 1`) and algebraic-power hybrid covers `m = t^R` with `R ∈ {3, 5, 12, 15}` (pre-clearing Capelli loci `(q ℤ)^2` for odd primes `q ∣ R`, and Sophie Germain `(2, 0) + (4ℤ)^2` when `4 ∣ R`, while restricting candidate target cosets `c_p` to the negation of the `R`-th power subgroup mod `p`).
- Solver: greedy + multi-pass coordinate descent over coset offsets `c_p`.
- Result: **No full covering witness found.** Peak coverage reached `67.12%` (`M = 1440, R = 5`; `M = 2520, R = 5` reached `66.89%`, and `M = 720, R = 5` reached `66.69%`). Algebraic power restrictions on `c_p` strictly decreased prime coverage for `R ∈ {3, 12, 15}` compared to unrestricted offsets.

## Search 2: `track1_large.c` (Large Smooth-Period Prime Catalog & Reciprocal Sum Scan)
- Scanned all primes `p ≤ 5,000,000` with joint multiplicative order `e_p = lcm(ord_p(2), ord_p(3))` dividing large smooth LCM periods:
  - `N_37 / 2 = 2,671,465,728,531,600` (missing one factor of 2 relative to `lcm(1..37)`): 2,140 primes found, `∑ 1/e_p = 1.62225`.
  - `N_37 = lcm(1..37) = 5,342,931,457,063,200`: 2,356 primes found, `∑ 1/e_p = 1.64443`.
  - `2 · 3 · 5 · N_31`: 2,278 primes found, `∑ 1/e_p = 1.64723`.
- Also ran greedy coverage projections on high-density prime subsets.
- Result: **No full covering witness found** (total reciprocal order sum across 2,278 primes remains `~1.65`, consistent with heuristic non-existence of finite covering systems for Erdős #203).

## Conclusion
Track 1 found no counterexample / covering witness settling `erdos_203` positively; general Erdős Problem #203 remains OPEN. Track 2 therefore pursued and closed the unconditional pure-kernel Lean 4 odd-order index-`≤ 15` pure + polynomial-hybrid obstruction.
