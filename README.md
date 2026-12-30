# Erdős Problem #203: Unconditional Odd-Order Index-`≤ 15` Pure & Hybrid Covering Exclusion (Lean 4)

**Author:** Nicolas Fernando Martini (`nmartini.dev@gmail.com`)  
**Upstream target:** `google-deepmind/formal-conjectures` — [`FormalConjectures/ErdosProblems/203.lean`](https://github.com/google-deepmind/formal-conjectures/blob/2b2948b71928c7ed08fd6f32622d83f8379fc77b/FormalConjectures/ErdosProblems/203.lean) (pinned at commit `2b2948b71928c7ed08fd6f32622d83f8379fc77b`; the statement is unchanged since `7db2ea3b91bfbd0ab620215163e6c488bbb916d5`)  
**Status:** Partial results. General Erdős Problem #203 remains **OPEN**. The earlier reviews below cover the Lean development only.

**Earlier Lean release:** Scope: `partial` | Proof: `Lean 4 kernel-verified` (standard axioms only; zero `sorry`, `admit`, `native_decide`, `set_option`) | Review: `cross-family AI blind review (Codex gpt-6.3-astra High)` of the `v0.1.0` theorems, and, for the bridge module added on 2026-12-21, an independent AI statement check and a blind audit before its publication (see "AI Involvement"); AI reviews of partial transfers, not human peer-reviewed.

## What v0.2.0 adds

The [2026-12-30 prior-work check](PRIOR_WORK.md) found no full solution. This version keeps the existing Lean theorems, upstream bridge, hybrid JSON and legacy tests. It adds three **Gate-0 computational checks**. The programs reproduce finite calculations. The mathematical arguments in the accompanying notes remain outside Lean and have not received independent review for this version.

| Calculation | Scope and result |
|---|---|
| [Hybrid obstruction](gate0/hybrid/) | One coset per fixed prime from 5 through 1,000,000, plus one translated point mod 4 and one per member of a finite set of odd primes. The weighted residual is at least `0.009827093098142`. For actual prime hits and compatible standard power classes it is at least `0.125116428512600`. Both are positive, excluding covers in the respective models. These figures are weighted masses, not percentages of uncovered terms. |
| [Lattice census and witnesses](gate0/lattices/) | Among lattices of index at most 5,000, the maximum covered fractions are `13/25` for rectangles and `287/540` for nonrectangles. The checks also compare 88 extensions of Arifuddin’s period-5,040 assignment and reproduce four partial multipliers. The largest diagonal example misses 6,179,465,383,082 of 26,985,313,555,200 cells. |
| [Square periods](gate0/periods/) | Conditional union bounds below one for eight specified periods and a 79,594-hit assignment on the 360-square. These examples illustrate known types of finite exclusions. |

A term missed by these certificates may still be composite. No result here rules out every finite covering system or proves that a prime occurs for every multiplier. The geometric index bound in the lattice notes explicitly assumes an external prime-count estimate. None of the new programs changes the scope of the Lean theorems.

## Earlier release history

> **Correction (2026-12-21).** The prior-work section (then called "Relation to Prior Work") used to cite a December 2026 note by a GitHub path that returned HTTP 404. The note is in the repository `tuanngocfun/open_solving` (not a repository of its own); the link and the description below are corrected. Nothing in the theorems or in the scope statement changes. The upstream statement is unchanged since the commit cited above (checked 2026-12-21 against upstream `main` at `2b2948b71928c7ed08fd6f32622d83f8379fc77b`).

> **Update (2026-12-21).** A kernel-checked link to the pinned upstream statement was added: `Erdos203/UpstreamCheck.lean` imports `FormalConjectures/ErdosProblems/203.lean` (formal-conjectures at commit `2b2948b71928c7ed08fd6f32622d83f8379fc77b`, now a Lake dependency) and is gated by `verify.sh`. It states the exclusion for `2^k * 3^l * m + 1` in the terms of the upstream statement; `erdos_203` itself is still open. The bridge module was reviewed separately before its publication: by a blind statement check and a blind audit, and by a cold run of the verification workflow on the exact commit (see "AI Involvement").
>
> **Revision of the bridge (2026-12-21, before publication).** A first draft defined the "finite cover" by *every* prime divisor of every value lying in `S`. That is not a covering system, and it cannot hold for any finite `S`; the link built on it was vacuous. A cover is now what a covering system is (each value has *some* prime divisor in `S`), with prime and proper divisors where the upstream statement needs them. An earlier form of the module also stated an implication from the existence of such a cover by admissible primes to the upstream statement; since `not_coveredBy` refutes that hypothesis, the implication was vacuous. Two independent blind readings of the anonymized statements flagged it, and it was removed before publication.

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

## Prior Work and the Place of This Result (checked 2026-12-20, re-checked 2026-12-21)

- **Databases & upstream:** `teorth/erdosproblems` and `erdosproblemaday.com/problem/203` list #203 as `open`; `erdosproblems.com/203` carries no solved claim; Palomar registry and arXiv returned no matching #203 entries and OEIS returned no sequences mentioning #203 (2026-12-20 check).
- **Re-check of 2026-12-21, the day the bridge module was published:** the problem page, the `teorth/erdosproblems` database, `erdosproblemaday.com`, the pinned upstream file and its pull requests, GitHub repository and code search, the Palomar registry, arXiv, Zenodo and OEIS were queried again. The status is `open` wherever one is stated; no arXiv paper and no registry entry on the problem was found; every repository, preprint, write-up and submission named in the next list was returned again; and `erdosproblemaday.com` lists this repository's own partial submission [`8qypkb`](https://erdosproblemaday.com/submission/8qypkb) (2026-12-20). The `tuanngocfun/open_solving` note was not returned by that search and was not re-read; its link was checked to resolve. The search also returned further items that the lists below do not name. They are given here as the search returned them; their content was not assessed for overlap with this repository: [`veljjanoski/erdos203`](https://github.com/veljjanoski/erdos203) (a search for a two-dimensional covering system, reported there as not resolving the problem, with its data and the structural reasons it gives); [`Foundation-0/math0`](https://github.com/Foundation-0/math0), folder `erdos_203` (a computer-assisted lower bound on the number of primes such a cover would need); [`the-omega-institute/trureturing`](https://github.com/the-omega-institute/trureturing) (a Lean blueprint file stating a proved prerequisite of an obstruction route); [`ddanila/lefttosolve`](https://github.com/ddanila/lefttosolve) and [`oneski/left-to-solve-dossiers`](https://github.com/oneski/left-to-solve-dossiers) (Lean work and dossiers for Left to Solve, with a folder or a dossier for this statement); [`vibemathing/problem-um-ep-203-erd-s-problem-203-fea99547`](https://github.com/vibemathing/problem-um-ep-203-erd-s-problem-203-fea99547) and [`guozichaolh/ai-math-research-results`](https://github.com/guozichaolh/ai-math-research-results) (candidate research and notes). The check did not include a general web search.
- **Period-bounded & prime-count exclusions:** Prior works excluded finite covering systems of bounded period or small prime count, including `kosza123/erdos203-period-12252240`, `https://github.com/sntntHb/erdos-203-covering-bounds`, `jaredwilder/erdos203`, `jaredwilder/erdos203-obstruction-calculus`, Zenodo preprints (`24140115`, `24691742`, `24718940`, `24732252`), `erdosproblemaday.com` write-ups (`2026-10-12`, `2026-10-14`), and verified partial submissions (`2uz8xd`, `y5pmzf`, `xzjpke`, `p373ba`, `nnc2bz`, `vcmt52`, and `https://erdosproblemaday.com/submission/laqgif`). Our result is orthogonal and has **no period bound** within the odd-order `i_p ≤ 15` class.
- **Structural odd-order exclusions:** Builds on the BBMST distortion method (`https://arxiv.org/abs/2211.01417`) and extends the structural odd-order approach (compare the December 2026 note *Full joint order together with odd order at index two*, [`tuanngocfun/open_solving`, `erdos-203/astra63-frontier/odd-index-two`](https://github.com/tuanngocfun/open_solving/tree/e66f9923bcf6687d5dee417ac4d68c100eb1a2ff/erdos-203/astra63-frontier/odd-index-two), added 2026-12-12: no finite pure cover, and no standard polynomial-coset hybrid cover, uses only primes of subgroup index `1` together with odd-order primes of index `2`; a mathematical reduction with a reproducible integer certificate, not a Lean proof, and not verified here) to all four admissible odd-order classes `i_p ∈ {2, 8, 10, 14}` simultaneously (`i_p ≤ 15`), plus unshifted odd-prime `(qℤ)²` power loci and the Sophie Germain locus `(2, 0) + (4ℤ)²`, formalized in pure-kernel Lean 4. No absolute priority claim is made.
- **Honest limitations:** Even-order primes (`2 ∣ jointOrder p`) and odd-order primes with `subgroupIndex p ≥ 16` are outside the scope of these theorems. General Erdős Problem #203 remains open.

## What Is Not Claimed

- General Erdős Problem #203 (`∃ m, m.Coprime 6 ∧ ∀ k l, ¬ (2^k * 3^l * m + 1).Prime`) is **not** solved. The kernel-checked link (`Erdos203/UpstreamCheck.lean`) covers the definitions and the restricted exclusion in the terms of the upstream statement, not the full statement; see "Kernel-Checked Link to the Pinned Upstream Statement".
- The theorems do not exclude coverings that include even-order primes or odd-order primes with `subgroupIndex p ≥ 16`, nor do they prove avoidance of infinite sets of primes.
- The empirical C searches (`docs/TRACK1_SEARCH.md`) establish no non-existence claim beyond the bounded searches run.
- The reviews described under "AI Involvement" are AI reviews of partial transfers of the statement: they are not human peer review, and they are not a solution of Erdős Problem #203.

## Kernel-Checked Link to the Pinned Upstream Statement

`google-deepmind/formal-conjectures` is a Lake dependency, pinned to commit `2b2948b71928c7ed08fd6f32622d83f8379fc77b` (`lakefile.toml`, `lake-manifest.json`; it pins the same Mathlib commit as this repository). `Erdos203/UpstreamCheck.lean` imports `FormalConjectures/ErdosProblems/203.lean` and type-checks every theorem that mentions the upstream statement against the declaration itself, through `type_of% @erdos_203`:

- `instanceAt m` is the part of `erdos_203` about one multiplier (`m.Coprime 6 ∧ ∀ k l, ¬ (2^k * 3^l * m + 1).Prime`). `upstream_eq` states that `∃ m, instanceAt m` *is* the pinned statement (the same proposition, by `rfl`); `upstream_of_instanceAt` and `instanceAt_of_upstream` are the two directions.
- `admissible p` is the class of primes the theorems cover (prime, `> 3`, odd joint order, subgroup index at most `15`).
- `coveredBy m S` is a finite covering system in the terms of the upstream statement: *every* value `2^k * 3^l * m + 1` with `k, l ≥ 0` has *some* prime divisor in `S`. `properlyCoveredBy m S` adds that the divisor is a proper factor. Both conditions matter: `1` divides every value, and a value that is itself a prime of `S` divides itself (`checks/bridge/Positive.lean` exhibits `601 = 2^3 * 3 * 25 + 1`, which is prime).
- `upstream_of_properCover`: a proper cover of a multiplier coprime to `6` proves the pinned statement. Whether any multiplier coprime to `6` has a finite covering system at all, with or without the restriction on the primes, is open; this is the standard reduction, not evidence for either answer.
- `not_coveredBy`: no finite set of admissible primes covers all values of any multiplier, i.e. for some `k ≡ l ≡ 1 (mod 4)` the value `2^k * 3^l * m + 1` has no prime divisor in `S`. This is Theorem 3 (`erdos203_no_odd_order_index_le_15_multiplier`) with the quantifiers of a covering claim; it needs no condition on `m`, and `no_admissible_finite_cover` states that avoidance with the exponents `k ≡ l ≡ 1 (mod 4)` in its type. `not_properlyCovered` and `not_exists_admissible_cover` follow, and `no_single_admissible_cover` is the case of one prime.

**Only a pinned extract is possible.** `erdos_203` is open, so no bridge theorem can prove or refute it. The gate's `--bridge` check compares a bridge theorem's type with the full upstream statement (or its negation) and therefore does not apply; `verify.sh` prints `statement fidelity: not kernel-checked (no --bridge)` for that reason. What is kernel-checked is the extract: the expression `2^k * 3^l * m + 1`, `Nat.Prime`, `Nat.Coprime 6`, the proposition `∃ m, instanceAt m` being the pinned statement itself, and the reduction `upstream_of_properCover`. No implication from a cover by admissible primes is stated: `not_coveredBy` refutes its hypothesis, so it would be vacuous. Axioms of every bridge theorem: at most `propext`, `Classical.choice`, `Quot.sound`; no bridge theorem uses an upstream theorem as a fact.

Controls (`checks/bridge/`, run by `scripts/bridge_check.py`): `Negative.lean` holds eight planted claims with plausible proofs that the kernel must reject: a cover without proper divisors; a cover without primality or proper divisors; "every prime divisor lies in `S`" presented as the covering system; the exclusion without the hypothesis on the primes; the exclusion presented as a refutation of `erdos_203`; a mis-transcribed expression `2^k * 3^l * (m + 1)`; every prime claimed admissible; and a multiplier that need not be coprime to `6`. A block that fails for another reason (an unknown name, a syntax error) is rejected by the harness, and the controls are compiled with auto-bound implicit variables switched off. `Positive.lean` holds the corrected twins, the distinguishing examples (`305 = 5 · 61` has a prime divisor in `{5}` but not all of them; `1` is a proper divisor of every value of the multiplier `25`, which is not an instance because `601` is prime), and the binder counts of all eleven bridge theorems. `--self-test` plants five harness failures and requires each to be rejected.

## How to Verify

Use a Git checkout on Linux with elan, Git, Python 3.10+, Bash, GNU coreutils, GCC, G++ and the GMP development package (`libgmp-dev` on Ubuntu). The package pins the Lean and Mathlib versions.

```bash
lake exe cache get
./verify.sh
```

The script clears the local project build directory, retains the dependency cache, runs the legacy checks, uses `leanchecker` on all 11 local modules, including separate invocations for each of the 10 files under `Erdos203/` and cross-checks `#print axioms` for 21 declarations. The open statement in the pinned dependency is used for its type only. The new suite compares C and Python hybrid transcripts, runs C++ and Python lattice checks, recomputes two large gcds with GMP and tests all three calculations against planted faults. Run `bash gate0/verify.sh` for those finite checks alone. The full script also checks `SHA256SUMS` against every other tracked file and scans for private identifiers.

In the earlier verification workflow, `lake exe cache get` fetches the compiled Mathlib, and `verify.sh` then also compiles the pinned `formal_conjectures` package. [GitHub Actions](https://github.com/rolottr/erdos-203-odd-index-15/actions/workflows/verify.yml) ran these two steps, after installing elan, on every push to `main`, on a clean runner without any restored build; the run for commit `e98327b` took 14 m 54 s ([run 50884446441](https://github.com/rolottr/erdos-203-odd-index-15/actions/runs/50884446441)). That run and the earlier run of the same commit on a temporary branch reproduce the committed `logs/` line for line.

`verify.sh` runs `scripts/lean_gate.py` (source scan, `lake build Erdos203 Erdos203.Main Erdos203.Witnesses`, `leanchecker` kernel replay, and axiom audit on all 10 headline declarations verifying `Classical.choice`, `Quot.sound`, `propext` only with zero `sorry`, `admit`, `native_decide`, or `set_option`), then gates `Erdos203.UpstreamCheck` the same way through `scripts/gate_upstream.py`, which first runs the gate's source scan accepting only the quoted numeric component of the pinned module name on the import line (axiom audit of its 11 theorems), then runs the bridge controls (`scripts/bridge_check.py --self-test`, `scripts/bridge_check.py`), followed by `python3 -O scripts/gen_cert_odd15.py --self-test` (8 planted failures rejected), `python3 -O scripts/emit_lean_cert.py --cert data/cert_odd15_hybrid.json --self-test` (6 planted failures rejected), and compiling/running `scripts/track1_hunt.c --self-test` and `scripts/track1_large.c --self-test` with `-O2 -Wall -Wextra -Werror`. `logs/` holds the recorded outputs of the two gate runs and of the bridge controls from the earlier release, run on a single-CPU Linux machine.

## Verification Details & Empirical Search

- **Lean toolchain:** `leanprover/lean4:v4.34.1` with Mathlib `v4.34.1` (pinned in `lake-manifest.json`), and formal-conjectures at `2b2948b71928c7ed08fd6f32622d83f8379fc77b` (which pins the same Mathlib commit and brings `TauCeti`).
- **Modules (9 files, 8,273 lines):** `Erdos203/{Defs,BBMST,GroupSlice,EulerKernel,ChebyshevTail,CertificateData,Certificate,Main,Witnesses}.lean`, plus the bridge module `Erdos203/UpstreamCheck.lean`.
- **Empirical witness search (`docs/TRACK1_SEARCH.md`):** Supplementary C searches (`track1_hunt.c`, `track1_large.c`) over pure and `m = t^R` hybrid grids up to `M = 2520` (peak coverage `67.12%` at `M = 1440, R = 5`; `66.89%` at `M = 2520, R = 5`) and smooth prime pools up to `p ≤ 5,000,000` (including `N_37/2 = 2,671,465,728,531,600` with 2,140 primes, `∑ 1/e_p = 1.62225`, and true `N_37 = 5,342,931,457,063,200` with 2,356 primes, `∑ 1/e_p = 1.64443`) found no full covering witness.

## AI Involvement

The v0.2.0 certificate packaging, verification harness and documentation were prepared with OpenAI Codex. The finite calculations include AI-assisted work. No separate review of this version is claimed. All reviews named here were performed by AI models. None of them is a human peer review, and none is a solution of Erdős Problem #203.

- **Original release (`v0.1.0`).** Lean 4 formalization, certificate tooling, C searches, and packaging drafted with **Gemini Neon** (Google DeepMind via Antigravity). Its blind statement check (`Verdict: ready`, 0 Critical / 0 Major) and independent blind adversarial review (which independently recomputed all 807 witnesses, 1,008 mid-prime rows, 1,028 theta entries, and the `968,979,011 / 10^9` budget and flagged verifier/doc fixes subsequently applied) were performed by **Codex `gpt-6.3-astra` High** (OpenAI).
- **Bridge module (2026-12-21).** `Erdos203/UpstreamCheck.lean`, its gate wrapper and its controls were drafted with **GLM-5.4 (Z.ai)** under the owner's direction; the commit was staged, tested cold in CI and pushed under the owner's direction.
- **Independent review of the bridge module, before its publication.**
  - *Blind statement checks.* Three readings were made, each by a fresh reader (Gemini, Google DeepMind) who received only anonymized statements of the bridge, without the repository, the proofs, the mapping or any review, and translated them back into mathematics. The first two concerned an earlier form of the module, and both flagged one corollary as vacuous, because it assumed a cover by admissible primes, whose existence the module's own exclusion theorem refutes; that corollary was removed. The second and the third then compared the statements with the pinned upstream file, each only after its own translation had been committed; the third, of the published form, found the target identical to the pinned statement and passed with no statement to fix, within the limits stated under "What Is Not Claimed".
  - *Blind audit.* A second reviewer (Gemini), in an isolated workspace and without running Lean, audited the source of the published commit and its raw verification logs: the proofs, the links to the pinned declaration, the planted-failure controls and the axioms passed, with no formal objection. Its two conditions, a cold run of the verification workflow on the exact commit and the archiving of the raw run logs, were met before publication.
- **Clean verification of the published commit.** Before `main` was moved, commit `e98327b` ran the verification workflow on a temporary branch, on a clean GitHub runner ([run 50879471196](https://github.com/rolottr/erdos-203-odd-index-15/actions/runs/50879471196), 12 m 02 s); `main` was then fast-forwarded to exactly that commit, and its run passed again ([run 50884446441](https://github.com/rolottr/erdos-203-odd-index-15/actions/runs/50884446441), 14 m 54 s). In both runs every package was cloned afresh and the pinned upstream package was compiled from source, and both gates, the kernel replay, the axiom audit (standard axioms only) and the controls passed.
- Earlier publication approved and overseen by **Nicolas Fernando Martini** (`rolottr`). Not human peer-reviewed. The earlier reviews apply only to the versions identified above.

Licensed under Apache-2.0 ([`LICENSE`](LICENSE)). See [`NOTICE`](NOTICE) and [`CITATION.cff`](CITATION.cff).