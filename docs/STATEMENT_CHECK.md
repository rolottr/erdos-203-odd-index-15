# Statement Check — Erdős Problem #203 (Odd-Order Index-≤ 15 Pure & Hybrid Exclusion)

Date: 2026-12-20
Scope: Unconditional partial obstruction for Erdős Problem #203 (general `erdos_203` remains OPEN).

## 1. Upstream Target Comparison
From the upstream `formal-conjectures` file `FormalConjectures/ErdosProblems/203.lean` (a pinned Lake dependency since the bridge below; statement unchanged since `7db2ea3b91bf`):
- Full open conjecture: `∃ m, m.Coprime 6 ∧ ∀ k l : ℕ, ¬ (2 ^ k * 3 ^ l * m + 1).Prime`.
- Standard covering-system route: a finite set `S` of primes `p > 3` (possibly combined with algebraic power factorizations for `m = t^R` and Sophie Germain `k ≡ 2, l ≡ 0 (mod 4)`) covers every `(k, l) ∈ ℕ²` with either an algebraic locus or a prime divisibility `p ∣ 2^k * 3^l * m + 1`.

## 2. Back-Translation of Formalized Theorems (`Erdos203/Main.lean`)

1. **`Erdos203.erdos203_no_odd_order_index_le_15_hybrid`**
   - For any finite set `S` of primes `p > 3` whose joint multiplicative order `e_p = lcm(ord_p(2), ord_p(3))` is odd and whose subgroup index `i_p = (p - 1) / e_p` satisfies `i_p ≤ 15`, any assignment of residues `c_p ∈ ZMod p`, and any finite set `Q` of odd primes:
   - There exist natural numbers `k, l` with `k ≡ 1 (mod 4)`, `l ≡ 1 (mod 4)` (avoiding Sophie Germain `(2, 0) + (4ℤ)²`), avoiding `(q ∣ k ∧ q ∣ l)` for every `q ∈ Q` (avoiding every odd-prime Capelli power locus `(qℤ)²`), and satisfying `2^k · 3^l ≠ c_p (mod p)` for every `p ∈ S`.
2. **`Erdos203.erdos203_no_odd_order_index_le_15_pure`**
   - Specializes `Q = ∅`: no finite pure arbitrary-offset covering system of `ℕ²` uses only primes `p > 3` with odd `e_p` and `i_p ≤ 15`.
3. **`Erdos203.erdos203_no_odd_order_index_le_15_multiplier`**
   - For any integer `m : ℕ` and any finite set `S` of odd-order primes `p > 3` with `i_p ≤ 15`, there exist `k, l : ℕ` with `k ≡ l ≡ 1 (mod 4)` such that no `p ∈ S` divides `2^k · 3^l · m + 1`.
4. **`Erdos203.erdos203_no_odd_order_index_le_15_power_hybrid`**
   - For any `R ≠ 0`, any `t : ℕ`, and any finite set `S` of odd-order primes `p > 3` with `i_p ≤ 15`, there exist `k, l : ℕ` with `k ≡ l ≡ 1 (mod 4)`, not simultaneously divisible by any odd prime `q ∣ R`, such that no `p ∈ S` divides `2^k · 3^l · t^R + 1`.

## 3. Non-Vacuity Witnesses (`Erdos203/Witnesses.lean`)
Every single one of the four admissible odd-order index classes `i_p ∈ {2, 8, 10, 14}` is inhabited by an explicit, pure-kernel verified prime:
- `i_p = 2`: `p = 23`, `e_23 = 11` (`witness_index_2`)
- `i_p = 8`: `p = 601`, `e_601 = 75` (`witness_index_8`)
- `i_p = 10`: `p = 431`, `e_431 = 43` (`witness_index_10`)
- `i_p = 14`: `p = 38711`, `e_38711 = 2765` (`witness_index_14`)
- Combined witness `witness_all_four_classes_nonvacuous`: `S = {23, 601, 431, 38711}`, `Q = {3, 5, 7}` simultaneously satisfy all hypotheses.
- Arithmetic sanity `witness_sanity_arithmetic`: `23 ∣ 2^1 · 3^0 · 11 + 1` and `jointOrder 5 = 4` (even order excluded by `Odd`).

## 4. Honest Boundary Statement
- Does NOT settle full Erdős Problem #203: even-order primes (`2 ∣ e_p`) and odd-order primes with `i_p ≥ 16` remain outside the theorem's scope.
- Scope and prior-work relation (as of 20 Dec 2026):
  - Mathematically: extends the structural odd-order exclusion approach (compare the December 2026 note *Full joint order together with odd order at index two*, [`tuanngocfun/open_solving`, `erdos-203/astra63-frontier/odd-index-two`](https://github.com/tuanngocfun/open_solving/tree/e66f9923bcf6687d5dee417ac4d68c100eb1a2ff/erdos-203/astra63-frontier/odd-index-two), which excludes finite pure covers and standard polynomial-coset hybrid covers using only primes of index `1` together with odd-order primes of index `2`; not verified here) to all four admissible odd-order classes `i_p ∈ {2, 8, 10, 14}` simultaneously (`i_p ≤ 15`) plus unshifted odd-prime `(qℤ)²` power loci and the Sophie Germain locus `(2, 0) + (4ℤ)²`, with zero period/order/cardinality cap.
  - Formally: end-to-end pure-kernel Lean 4 formalization of this covering-system obstruction (zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms). No absolute priority claim is made.

## 5. Kernel-Checked Link to the Pinned Upstream Statement (2026-12-21, revised the same day)

Upstream is a pinned Lake dependency (formal-conjectures at `2b2948b71928c7ed08fd6f32622d83f8379fc77b`, the statement unchanged since `7db2ea3b91bf`), and `Erdos203/UpstreamCheck.lean` imports it. What the bridge establishes, each item type-checked against the declaration `Erdos203.erdos_203` itself:

1. `instanceAt m` is the part of `erdos_203` about one multiplier, and `∃ m, instanceAt m` is the pinned statement itself (`upstream_eq`, by `rfl`; `upstream_of_instanceAt`, `instanceAt_of_upstream`).
2. `coveredBy m S` is a finite covering system: for all `k, l ≥ 0`, the value `2^k * 3^l * m + 1` has some prime divisor in `S`. `properlyCoveredBy m S` requires that divisor to be a proper factor.
3. A proper cover of an `m` coprime to `6` would prove `erdos_203` (`upstream_of_properCover`).
4. No finite set of admissible primes (odd joint order, index `≤ 15`) covers all values of any `m` (`not_coveredBy`): this is Theorem 3 with the quantifiers of a covering claim, `∃ k l, ∀ p ∈ S, ¬ p ∣ 2^k * 3^l * m + 1`. No condition on `m` is needed. No implication from such a cover to `erdos_203` is stated, since its hypothesis is refuted; the only implication toward the statement is `upstream_of_properCover`, with no restriction on the primes.
5. This is a pinned extract: `erdos_203` is open, so no theorem proves or refutes it and the gate's `--bridge` check does not apply.

Back-translation for a reader: "if, for some `m` coprime to `6`, every number `2^k·3^l·m + 1` had a prime factor from a fixed finite list, each factor being a proper factor, that would give an `m` as in the problem; and no such list exists if all its primes have odd joint order and subgroup index at most 15."

Two conditions of the definition are load-bearing. *Some* prime divisor, not all: requiring every prime divisor of every value to lie in the finite list `S` can never hold (take `k = 1 + ord(2 mod M)` and `l = 1`, where `M` is a suitable power product of the primes of `S`; then `2^k·3·m + 1` agrees with `6m + 1` modulo `M` and so has a prime factor outside `S`). Prime and proper: `1` divides every value, and a value that is itself a prime of the list divides itself; `2^3·3·25 + 1 = 601` is such a value. A first draft of this module used the "every prime divisor" form; it was replaced before publication.

The planted failures in `checks/bridge/Negative.lean` (a cover without proper divisors, a cover without primality, the "every prime divisor" form, the exclusion without the hypothesis on the primes, the exclusion presented as a refutation of the problem, a mis-transcribed expression, every prime claimed admissible, a multiplier that need not be coprime to `6`) are rejected by the kernel with `autoImplicit` switched off; `checks/bridge/Positive.lean` exhibits the distinguishing examples.
