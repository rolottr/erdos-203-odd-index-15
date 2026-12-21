/-
Corrected twins of `checks/bridge/Negative.lean` (run by `scripts/bridge_check.py`). They must
compile: the names and terms of the planted failures are well formed, and only the claim is wrong.
The distinguishing examples show why a cover needs prime and proper divisors and how "some prime
divisor in `S`" differs from "every prime divisor in `S`". The last command checks that the bridge
theorems carry exactly the binders they declare, so that no auto-bound variable hides inside a
statement. This file is not part of the library.
-/
import Lean
import Erdos203.UpstreamCheck

open Lean

/-- Number of `∀` binders at the head of an expression. -/
private partial def piCount : Expr → Nat
  | .forallE _ _ b _ => piCount b + 1
  | .letE _ _ _ b _ => piCount b
  | _ => 0

/-- `n1`, `n2` corrected: a cover by *proper prime* factors proves the statement. -/
theorem p1 (m : ℕ) (S : Finset ℕ) (hc : m.Coprime 6)
    (h : ∀ k l : ℕ, ∃ p ∈ S, p.Prime ∧ p ∣ 2 ^ k * 3 ^ l * m + 1 ∧ p ≠ 2 ^ k * 3 ^ l * m + 1) :
    type_of% @Erdos203.erdos_203 :=
  Erdos203.UpstreamCheck.upstream_of_properCover m S hc h

/-- Distinguishing example for `n1`: the value `2 ^ 3 * 3 * 25 + 1 = 601` is covered by `{601}` in
the sense that drops properness, and it is prime. -/
theorem p2 :
    (∃ p ∈ ({601} : Finset ℕ), p.Prime ∧ p ∣ 2 ^ 3 * 3 ^ 1 * 25 + 1) ∧
      (2 ^ 3 * 3 ^ 1 * 25 + 1).Prime := by
  refine ⟨⟨601, by simp, by norm_num, by decide⟩, ?_⟩
  norm_num

/-- Distinguishing example for `n2`, which makes that mutated claim false: `1` is a proper divisor
of every value of the multiplier `25`, and `25` is not an instance (`601` is prime). -/
theorem p3 :
    (∀ k l : ℕ, ∃ p ∈ ({1} : Finset ℕ), p ∣ 2 ^ k * 3 ^ l * 25 + 1 ∧ p ≠ 2 ^ k * 3 ^ l * 25 + 1) ∧
      ¬ Erdos203.UpstreamCheck.instanceAt 25 := by
  refine ⟨fun k l => ⟨1, by simp, one_dvd _, ?_⟩, fun h => h.2 3 1 (by norm_num)⟩
  have : 1 ≤ 2 ^ k * 3 ^ l * 25 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  omega

/-- Distinguishing example for `n3`: at `(m, k, l) = (19, 4, 0)` the value `305 = 5 · 61` has a
prime divisor in `{5}` (it is covered, term by term) but not all of its prime divisors there. -/
theorem p4 :
    (∃ p ∈ ({5} : Finset ℕ), p.Prime ∧ p ∣ 2 ^ 4 * 3 ^ 0 * 19 + 1) ∧
      ¬ (∀ p : ℕ, p.Prime → p ∣ 2 ^ 4 * 3 ^ 0 * 19 + 1 → p ∈ ({5} : Finset ℕ)) := by
  refine ⟨⟨5, by simp, by norm_num, by decide⟩, fun h => ?_⟩
  have : (61 : ℕ) ∈ ({5} : Finset ℕ) := h 61 (by norm_num) (by decide)
  simp at this

/-- `n3` corrected: "every prime divisor in `S`" is the stronger notion; it implies a cover. -/
theorem p5 (m : ℕ) (S : Finset ℕ) (hm : 0 < m)
    (h : ∀ k l : ℕ, ∀ p : ℕ, p.Prime → p ∣ 2 ^ k * 3 ^ l * m + 1 → p ∈ S) :
    Erdos203.UpstreamCheck.coveredBy m S := by
  intro k l
  have hn : 2 ^ k * 3 ^ l * m + 1 ≠ 1 := by
    have : 0 < 2 ^ k * 3 ^ l * m := by positivity
    omega
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hn
  exact ⟨q, h k l q hq hqd, hq, hqd⟩

/-- `n4` corrected: the exclusion holds for sets of admissible primes. -/
theorem p6 (m : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, Erdos203.UpstreamCheck.admissible p) :
    ¬ Erdos203.UpstreamCheck.coveredBy m S :=
  Erdos203.UpstreamCheck.not_coveredBy hS

/-- `n5` corrected: no admissible set covers any multiplier; that does not touch the statement. -/
theorem p7 : ¬ ∃ (m : ℕ) (S : Finset ℕ), (∀ p ∈ S, Erdos203.UpstreamCheck.admissible p) ∧
    Erdos203.UpstreamCheck.coveredBy m S :=
  Erdos203.UpstreamCheck.not_exists_admissible_cover

/-- The exclusion needs no condition on the multiplier: `0` is not coprime to `6`, and `{23}` (which
is admissible) does not cover its values. -/
theorem p8 : ¬ Erdos203.UpstreamCheck.coveredBy 0 ({23} : Finset ℕ) := by
  refine Erdos203.UpstreamCheck.not_coveredBy (fun p hp => ?_)
  simp only [Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  exact Erdos203.UpstreamCheck.witness_admissible_23

/-- `n6` corrected: the extract of the upstream statement, literally. -/
theorem p9 (m : ℕ) (h : Erdos203.UpstreamCheck.instanceAt m) :
    m.Coprime 6 ∧ ∀ k l : ℕ, ¬ (2 ^ k * 3 ^ l * m + 1).Prime :=
  h

/-- The upstream statement is the existence of an instance, by `rfl`. -/
theorem p10 : (∃ m : ℕ, Erdos203.UpstreamCheck.instanceAt m) = type_of% @Erdos203.erdos_203 :=
  Erdos203.UpstreamCheck.upstream_eq

/-- `n7` corrected: `5` is prime but not admissible (its joint order `4` is even). -/
theorem p11 : ¬ ∀ (p : ℕ), p.Prime → Erdos203.UpstreamCheck.admissible p :=
  fun h => Erdos203.witness_sanity_arithmetic.2.2.2 (h 5 Erdos203.witness_sanity_arithmetic.2.1).2.2.1

/-- The upstream statement gives a multiplier satisfying the extract. -/
theorem p12 : type_of% @Erdos203.erdos_203 → ∃ m : ℕ, Erdos203.UpstreamCheck.instanceAt m :=
  Erdos203.UpstreamCheck.instanceAt_of_upstream

/- Every bridge theorem has exactly the binders written in its statement. -/
run_cmd do
  let expected : List (Name × Nat) :=
    [(`Erdos203.UpstreamCheck.upstream_eq, 0),
     (`Erdos203.UpstreamCheck.upstream_of_instanceAt, 2),
     (`Erdos203.UpstreamCheck.instanceAt_of_upstream, 1),
     (`Erdos203.UpstreamCheck.properlyCoveredBy.coveredBy, 3),
     (`Erdos203.UpstreamCheck.upstream_of_properCover, 4),
     (`Erdos203.UpstreamCheck.not_coveredBy, 3),
     (`Erdos203.UpstreamCheck.not_properlyCovered, 3),
     (`Erdos203.UpstreamCheck.not_exists_admissible_cover, 0),
     (`Erdos203.UpstreamCheck.no_admissible_finite_cover, 3),
     (`Erdos203.UpstreamCheck.no_single_admissible_cover, 3),
     (`Erdos203.UpstreamCheck.witness_admissible_23, 0)]
  let env ← getEnv
  for (name, binders) in expected do
    match env.find? name with
    | none => logError m!"missing bridge theorem {name}"
    | some info =>
      if piCount info.type != binders then
        logError m!"{name} has {piCount info.type} binders, expected {binders}: {info.type}"
      if !info.levelParams.isEmpty then
        logError m!"{name} has universe parameters {info.levelParams}"
  logInfo m!"binder counts of {expected.length} bridge theorems are as declared"
