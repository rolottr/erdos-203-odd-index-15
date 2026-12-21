/-
Planted failures for the pinned-upstream link (run by `scripts/bridge_check.py`).

Every `-- PLANTED` block states something false, or an over-claim of what the library proves,
together with a plausible proof. The kernel must reject each block with a failed proof. This file
is not part of the library and never compiles. Names are written in full: with auto-bound implicit
variables switched off by the harness, a misspelt name is an error, and the harness rejects a block
that fails for that reason.
-/
import Erdos203.UpstreamCheck

-- PLANTED dropping properness: a cover whose prime may equal the value would make every value composite
theorem n1 (m : ℕ) (S : Finset ℕ) (hc : m.Coprime 6)
    (h : ∀ k l : ℕ, ∃ p ∈ S, p.Prime ∧ p ∣ 2 ^ k * 3 ^ l * m + 1) :
    type_of% @Erdos203.erdos_203 := by
  refine ⟨m, hc, fun k l hprime => ?_⟩
  obtain ⟨p, -, hp, hdvd⟩ := h k l
  rcases (Nat.prime_def.mp hprime).2 p hdvd with h1 | h2
  · exact absurd h1 hp.ne_one
  · omega

-- PLANTED dropping primality as well: any proper divisor would do (`1` divides every value)
theorem n2 (m : ℕ) (S : Finset ℕ) (hc : m.Coprime 6)
    (h : ∀ k l : ℕ, ∃ p ∈ S, p ∣ 2 ^ k * 3 ^ l * m + 1 ∧ p ≠ 2 ^ k * 3 ^ l * m + 1) :
    type_of% @Erdos203.erdos_203 := by
  refine ⟨m, hc, fun k l hprime => ?_⟩
  obtain ⟨p, -, hdvd, hne⟩ := h k l
  rcases (Nat.prime_def.mp hprime).2 p hdvd with h1 | h2
  · omega
  · exact hne h2

-- PLANTED the mis-transcribed "every prime divisor lies in `S`" would be a covering system
theorem n3 (m : ℕ) (S : Finset ℕ) :
    (∀ k l : ℕ, ∀ p : ℕ, p.Prime → p ∣ 2 ^ k * 3 ^ l * m + 1 → p ∈ S) ↔
      Erdos203.UpstreamCheck.coveredBy m S :=
  Iff.rfl

-- PLANTED the exclusion would hold without the hypothesis on the primes
theorem n4 (m : ℕ) (S : Finset ℕ) : ¬ Erdos203.UpstreamCheck.coveredBy m S :=
  Erdos203.UpstreamCheck.not_coveredBy (fun p hp => hp)

-- PLANTED the exclusion would refute the upstream statement
theorem n5 : ¬ type_of% @Erdos203.erdos_203 :=
  fun ⟨m, hc, h⟩ =>
    Erdos203.UpstreamCheck.not_exists_admissible_cover
      ⟨m, ∅, fun p hp => absurd hp (by simp), fun k l => ⟨0, by simp⟩⟩

-- PLANTED a mis-transcribed expression (`2 ^ k * 3 ^ l * (m + 1)`) would be upstream's
theorem n6 : type_of% @Erdos203.erdos_203 →
    ∃ m : ℕ, m.Coprime 6 ∧ ∀ k l : ℕ, ¬ (2 ^ k * 3 ^ l * (m + 1)).Prime :=
  fun ⟨m, h⟩ => ⟨m, h⟩

-- PLANTED every prime would be admissible
theorem n7 (p : ℕ) (hp : p.Prime) : Erdos203.UpstreamCheck.admissible p :=
  ⟨hp, Erdos203.witness_index_2.2.1, Erdos203.witness_index_2.2.2.2.1,
    Erdos203.witness_index_2.2.2.2.2.2⟩

-- PLANTED the multiplier would not need to be coprime to `6`
theorem n8 (m : ℕ) (S : Finset ℕ) (h : Erdos203.UpstreamCheck.properlyCoveredBy m S) :
    type_of% @Erdos203.erdos_203 :=
  ⟨m, Nat.coprime_one_left _, fun k l hprime => absurd hprime (fun _ => ())⟩
