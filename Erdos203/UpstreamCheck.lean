/-
Copyright the contributors of this file.
Licensed under the Apache License, Version 2.0 (see LICENSE). This module imports and quotes
declarations of google-deepmind/formal-conjectures (Copyright the Formal Conjectures Authors),
pinned to a commit in `lakefile.toml`; those declarations are Apache-2.0 (see NOTICE).
-/
import FormalConjectures.ErdosProblems.«203»
import Erdos203.Main
import Erdos203.Witnesses

/-!
# Kernel-checked link to the pinned upstream statement

`FormalConjectures/ErdosProblems/203.lean` at the pinned commit states `Erdos203.erdos_203`: there is an `m`
coprime to `6` with `2 ^ k * 3 ^ l * m + 1` composite for all `k, l`. That statement is open. This module
proves only what the library proves, and every theorem that mentions the upstream statement is type-checked
against that declaration itself (`type_of% @erdos_203`), so no statement is compared by reading. Because the
full statement is open, what is checked is an extract of it:

* `instanceAt`: the part of the upstream statement about one multiplier `m`; the upstream statement *is*
  `∃ m, instanceAt m` (the same proposition, by `rfl`).
* `admissible`: the primes the library's theorems cover (odd joint order, subgroup index at most `15`).
* `coveredBy`: a finite covering system in the terms of the upstream statement. *Every* value
  `2 ^ k * 3 ^ l * m + 1` (`k, l ≥ 0`) has *some* prime divisor in `S`.
* `upstream_of_properCover`: a covering system whose divisors are proper factors proves the upstream
  statement (for an `m` coprime to `6`).
* `not_coveredBy`: no finite set of admissible primes covers all values of any multiplier. This is the
  library's multiplier theorem with the quantifiers of a covering claim.
* No implication from a cover by admissible primes to the upstream statement is stated: `not_coveredBy`
  refutes its hypothesis, so such an implication would be vacuous.

A cover needs its divisors to be prime and proper: `1` divides every value, and a prime value of
`2 ^ k * 3 ^ l * m + 1` that lies in `S` divides itself (`checks/bridge/Positive.lean` shows both).

Not proved: anything about primes of even joint order or subgroup index at least `16`, hence not
`erdos_203` itself. Whether any multiplier coprime to `6` has a finite covering system at all is open.
-/

namespace Erdos203.UpstreamCheck

/-- The part of the upstream statement about one multiplier `m`: `m` is coprime to `6` and no
number `2 ^ k * 3 ^ l * m + 1` (`k, l ≥ 0`) is prime. -/
def instanceAt (m : ℕ) : Prop :=
  m.Coprime 6 ∧ ∀ k l, ¬ (2 ^ k * 3 ^ l * m + 1).Prime

/-- The upstream statement is, literally, the existence of a multiplier satisfying that part:
the two propositions are the same. -/
theorem upstream_eq : (∃ m : ℕ, instanceAt m) = type_of% @erdos_203 :=
  rfl

/-- A multiplier satisfying the part gives the upstream statement. -/
theorem upstream_of_instanceAt {m : ℕ} (h : instanceAt m) : type_of% @erdos_203 :=
  ⟨m, h⟩

/-- The upstream statement gives a multiplier satisfying the part. -/
theorem instanceAt_of_upstream : type_of% @erdos_203 → ∃ m, instanceAt m :=
  fun ⟨m, h⟩ => ⟨m, h⟩

/-- The primes the library's theorems cover: prime, `> 3`, of odd joint order, with subgroup
index at most `15`. -/
def admissible (p : ℕ) : Prop :=
  p.Prime ∧ 3 < p ∧ Odd (jointOrder p) ∧ subgroupIndex p ≤ 15

/-- A finite covering system, in the terms of the upstream statement: every value
`2 ^ k * 3 ^ l * m + 1` with `k, l ≥ 0` has *some* prime divisor in `S`. -/
def coveredBy (m : ℕ) (S : Finset ℕ) : Prop :=
  ∀ k l : ℕ, ∃ p ∈ S, p.Prime ∧ p ∣ 2 ^ k * 3 ^ l * m + 1

/-- A covering system all of whose divisors are proper factors of the values. -/
def properlyCoveredBy (m : ℕ) (S : Finset ℕ) : Prop :=
  ∀ k l : ℕ, ∃ p ∈ S, p.Prime ∧ p ∣ 2 ^ k * 3 ^ l * m + 1 ∧ p ≠ 2 ^ k * 3 ^ l * m + 1

/-- A proper cover is a cover. -/
theorem properlyCoveredBy.coveredBy {m : ℕ} {S : Finset ℕ} (h : properlyCoveredBy m S) :
    coveredBy m S := by
  intro k l
  obtain ⟨p, hpS, hpr, hdvd, -⟩ := h k l
  exact ⟨p, hpS, hpr, hdvd⟩

/-- A proper finite cover of a multiplier coprime to `6` proves the upstream statement. -/
theorem upstream_of_properCover (m : ℕ) (S : Finset ℕ) (hc : m.Coprime 6)
    (h : properlyCoveredBy m S) : type_of% @erdos_203 := by
  refine ⟨m, hc, fun k l hprime => ?_⟩
  obtain ⟨p, -, hp, hdvd, hne⟩ := h k l
  rcases (Nat.prime_def.mp hprime).2 p hdvd with h1 | h2
  · exact hp.ne_one h1
  · exact hne h2

/-- No finite set of admissible primes covers all values of any multiplier: some `k ≡ l ≡ 1 (mod 4)`
give a value `2 ^ k * 3 ^ l * m + 1` without a prime divisor in `S`. This is the library's multiplier
theorem with the quantifiers of a covering claim; it needs no condition on `m`. -/
theorem not_coveredBy {m : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, admissible p) : ¬ coveredBy m S := by
  intro h
  obtain ⟨k, l, -, -, havoid⟩ := erdos203_no_odd_order_index_le_15_multiplier m S hS
  obtain ⟨p, hpS, -, hdvd⟩ := h k l
  exact havoid p hpS hdvd

/-- In particular no such set is a proper cover. -/
theorem not_properlyCovered {m : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, admissible p) :
    ¬ properlyCoveredBy m S :=
  fun h => not_coveredBy hS h.coveredBy

/-- The upstream statement restricted to multipliers with a finite cover by admissible primes is
false (with or without proper divisors, with or without coprimality to `6`). -/
theorem not_exists_admissible_cover :
    ¬ ∃ (m : ℕ) (S : Finset ℕ), (∀ p ∈ S, admissible p) ∧ coveredBy m S :=
  fun ⟨_m, _S, hS, h⟩ => not_coveredBy hS h

/-- The library's multiplier theorem in the notation of this module. -/
theorem no_admissible_finite_cover (m : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, admissible p) :
    ∃ k l : ℕ, k % 4 = 1 ∧ l % 4 = 1 ∧ ∀ p ∈ S, ¬ p ∣ 2 ^ k * 3 ^ l * m + 1 :=
  erdos203_no_odd_order_index_le_15_multiplier m S hS

/-- Any one admissible prime leaves some value `2 ^ k * 3 ^ l * m + 1` without that divisor. -/
theorem no_single_admissible_cover (m p : ℕ) (hp : admissible p) :
    ∃ k l : ℕ, ¬ p ∣ 2 ^ k * 3 ^ l * m + 1 := by
  obtain ⟨k, l, -, -, h⟩ := no_admissible_finite_cover m {p} (by simpa using hp)
  exact ⟨k, l, h p (by simp)⟩

/-- Non-vacuity: `admissible` holds for `p = 23` (joint order `11`, index `2`). -/
theorem witness_admissible_23 : admissible 23 :=
  ⟨witness_index_2.1, witness_index_2.2.1, witness_index_2.2.2.2.1, witness_index_2.2.2.2.2.2⟩

end Erdos203.UpstreamCheck
