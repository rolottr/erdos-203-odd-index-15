import Erdos203.Defs
import Erdos203.Main

namespace Erdos203

/-- Pure-kernel helper: certify exact `orderOf (a : ZMod p) = e` using `powMod` and
    a complete list `pf` of prime factors of `e` (zero `native_decide`). -/
theorem orderOf_zmod_eq {a p e : ℕ} (hp1 : 1 < p) (he_pos : 0 < e) (he_lt : e < 2 ^ 32)
    (hpow1 : powMod a e p = 1)
    {pf : List ℕ} (hpf_complete : ∀ r, r.Prime → r ∣ e → r ∈ pf)
    (hpf_ne1 : ∀ r ∈ pf, 1 < r ∧ r ∣ e ∧ powMod a (e / r) p ≠ 1) :
    orderOf (a : ZMod p) = e := by
  have hmod1 : 1 % p = 1 := Nat.mod_eq_of_lt hp1
  have hpow_zmod : (a : ZMod p) ^ e = 1 := by
    rw [powMod_eq he_lt] at hpow1
    have hcast : ((a ^ e : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' _ _ p).mpr (by rw [hpow1, hmod1])
    simpa using hcast
  have hdvd : orderOf (a : ZMod p) ∣ e := orderOf_dvd_of_pow_eq_one hpow_zmod
  rcases hdvd with ⟨k, hk⟩
  by_cases hk1 : k = 1
  · rw [hk1, mul_one] at hk; exact hk.symm
  · exfalso
    have hk_ne1 : k ≠ 1 := hk1
    let r := k.minFac
    have hr_prime : r.Prime := Nat.minFac_prime hk_ne1
    have hr_dvd_k : r ∣ k := Nat.minFac_dvd k
    have hr_dvd_e : r ∣ e := hk ▸ dvd_mul_of_dvd_right hr_dvd_k _
    have hr_mem : r ∈ pf := hpf_complete r hr_prime hr_dvd_e
    have hr_prop := hpf_ne1 r hr_mem
    have hord_dvd_div : orderOf (a : ZMod p) ∣ e / r := by
      rcases hr_dvd_k with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have he_eq : e = orderOf (a : ZMod p) * t * r := by rw [hk, ht]; ring
      rw [he_eq, Nat.mul_div_cancel _ hr_prime.pos]
    have hpow_sub : (a : ZMod p) ^ (e / r) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_div
    have hmod_sub : a ^ (e / r) % p = 1 := by
      have hcast : ((a ^ (e / r) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using hpow_sub
      have := (ZMod.natCast_eq_natCast_iff' _ _ p).mp hcast
      rwa [hmod1] at this
    have hdiv_lt : e / r < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self e r) he_lt
    rw [powMod_eq hdiv_lt] at hr_prop
    exact hr_prop.2.2 hmod_sub

/-- Pure-kernel primality check for `p = 38711` via 2-level trial division up to `197` (`197^2 = 38809 > 38711`). -/
private def checkNoDiv38711 : Bool :=
  (List.range 14).all fun a => (List.range 14).all fun b => 38711 % (14 * a + b + 2) != 0

private theorem checkNoDiv38711_ok : checkNoDiv38711 = true := by decide

theorem prime_38711 : Nat.Prime 38711 := by
  by_contra hnp
  have hmf_p : (38711 : ℕ).minFac.Prime := Nat.minFac_prime (by decide)
  have hmf_d : (38711 : ℕ).minFac ∣ 38711 := Nat.minFac_dvd 38711
  have hmf_sq : (38711 : ℕ).minFac ^ 2 ≤ 38711 := Nat.minFac_sq_le_self (by decide) hnp
  have hmf_ge2 : 2 ≤ (38711 : ℕ).minFac := hmf_p.two_le
  have hmf_le197 : (38711 : ℕ).minFac ≤ 197 := by nlinarith
  have ha : ((38711 : ℕ).minFac - 2) / 14 ∈ List.range 14 := List.mem_range.mpr (by omega)
  have hb : ((38711 : ℕ).minFac - 2) % 14 ∈ List.range 14 := List.mem_range.mpr (by omega)
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp checkNoDiv38711_ok _ ha) _ hb
  simp only [bne_iff_ne, ne_eq] at hchk
  have hadd : 14 * (((38711 : ℕ).minFac - 2) / 14) + ((38711 : ℕ).minFac - 2) % 14 + 2 = (38711 : ℕ).minFac := by omega
  rw [hadd] at hchk
  exact hchk (Nat.mod_eq_zero_of_dvd hmf_d)

/-- Non-vacuity witness for index class `i_p = 2`: `p = 23`, `e_23 = 11`, `i_23 = 2`. -/
theorem witness_index_2 :
    Nat.Prime 23 ∧ 3 < 23 ∧ jointOrder 23 = 11 ∧ Odd (jointOrder 23) ∧
    subgroupIndex 23 = 2 ∧ subgroupIndex 23 ≤ 15 := by
  have hpf11 : ∀ r, r.Prime → r ∣ 11 → r ∈ ([11] : List ℕ) := fun r hr hd => by
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp hd with h1 | h11
    · exact absurd h1 hr.ne_one
    · simp [h11]
  have ho2 : orderOf (2 : ZMod 23) = 11 :=
    orderOf_zmod_eq (by decide) (by decide) (by decide) (by decide) hpf11
      (fun r hr => by simp at hr; subst hr; exact ⟨by decide, by decide, by decide⟩)
  have ho3 : orderOf (3 : ZMod 23) = 11 :=
    orderOf_zmod_eq (by decide) (by decide) (by decide) (by decide) hpf11
      (fun r hr => by simp at hr; subst hr; exact ⟨by decide, by decide, by decide⟩)
  have hj : jointOrder 23 = 11 := by simp [jointOrder, ho2, ho3]
  have hi : subgroupIndex 23 = 2 := by simp [subgroupIndex, hj]
  exact ⟨by norm_num, by decide, hj, ⟨5, by omega⟩, hi, by omega⟩

/-- Non-vacuity witness for index class `i_p = 8`: `p = 601`, `e_601 = 75`, `i_601 = 8`. -/
theorem witness_index_8 :
    Nat.Prime 601 ∧ 3 < 601 ∧ jointOrder 601 = 75 ∧ Odd (jointOrder 601) ∧
    subgroupIndex 601 = 8 ∧ subgroupIndex 601 ≤ 15 := by
  have hpf25 : ∀ r, r.Prime → r ∣ 25 → r ∈ ([5] : List ℕ) := fun r hr hd => by
    have : r ∣ 5 ^ 2 := by simpa using hd
    have h5 : r ∣ 5 := hr.dvd_of_dvd_pow this
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp h5 with h1 | h5'
    · exact absurd h1 hr.ne_one
    · simp [h5']
  have hpf75 : ∀ r, r.Prime → r ∣ 75 → r ∈ ([3, 5] : List ℕ) := fun r hr hd => by
    have : r ∣ 3 * 5 ^ 2 := by simpa using hd
    rcases hr.dvd_mul.mp this with h3 | h25
    · rcases (Nat.dvd_prime Nat.prime_three).mp h3 with h1 | h3'
      · exact absurd h1 hr.ne_one
      · simp [h3']
    · have := hpf25 r hr h25; simp at this; simp [this]
  have ho2 : orderOf (2 : ZMod 601) = 25 :=
    orderOf_zmod_eq (by decide) (by decide) (by decide) (by decide) hpf25
      (fun r hr => by simp at hr; subst hr; exact ⟨by decide, by decide, by decide⟩)
  have ho3 : orderOf (3 : ZMod 601) = 75 :=
    orderOf_zmod_eq (by decide) (by decide) (by decide) (by decide) hpf75
      (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩)
  have hj : jointOrder 601 = 75 := by simp [jointOrder, ho2, ho3]; decide
  have hi : subgroupIndex 601 = 8 := by simp [subgroupIndex, hj]
  exact ⟨by norm_num, by decide, hj, ⟨37, by omega⟩, hi, by omega⟩

/-- Non-vacuity witness for index class `i_p = 10`: `p = 431`, `e_431 = 43`, `i_431 = 10`. -/
theorem witness_index_10 :
    Nat.Prime 431 ∧ 3 < 431 ∧ jointOrder 431 = 43 ∧ Odd (jointOrder 431) ∧
    subgroupIndex 431 = 10 ∧ subgroupIndex 431 ≤ 15 := by
  have hpf43 : ∀ r, r.Prime → r ∣ 43 → r ∈ ([43] : List ℕ) := fun r hr hd => by
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 43)).mp hd with h1 | h43
    · exact absurd h1 hr.ne_one
    · simp [h43]
  have ho2 : orderOf (2 : ZMod 431) = 43 :=
    orderOf_zmod_eq (by decide) (by decide) (by decide) (by decide) hpf43
      (fun r hr => by simp at hr; subst hr; exact ⟨by decide, by decide, by decide⟩)
  have ho3 : orderOf (3 : ZMod 431) = 43 :=
    orderOf_zmod_eq (by decide) (by decide) (by decide) (by decide) hpf43
      (fun r hr => by simp at hr; subst hr; exact ⟨by decide, by decide, by decide⟩)
  have hj : jointOrder 431 = 43 := by simp [jointOrder, ho2, ho3]
  have hi : subgroupIndex 431 = 10 := by simp [subgroupIndex, hj]
  exact ⟨by norm_num, by decide, hj, ⟨21, by omega⟩, hi, by omega⟩

/-- Non-vacuity witness for index class `i_p = 14`: `p = 38711`, `e_38711 = 2765`, `i_38711 = 14`. -/
theorem witness_index_14 :
    Nat.Prime 38711 ∧ 3 < 38711 ∧ jointOrder 38711 = 2765 ∧ Odd (jointOrder 38711) ∧
    subgroupIndex 38711 = 14 ∧ subgroupIndex 38711 ≤ 15 := by
  have hpf2765 : ∀ r, r.Prime → r ∣ 2765 → r ∈ ([5, 7, 79] : List ℕ) := fun r hr hd => by
    have : r ∣ 5 * (7 * 79) := by simpa using hd
    rcases hr.dvd_mul.mp this with h5 | h553
    · rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp h5 with h1 | h5'
      · exact absurd h1 hr.ne_one
      · simp [h5']
    · rcases hr.dvd_mul.mp h553 with h7 | h79
      · rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h7 with h1 | h7'
        · exact absurd h1 hr.ne_one
        · simp [h7']
      · rcases (Nat.dvd_prime (by norm_num : Nat.Prime 79)).mp h79 with h1 | h79'
        · exact absurd h1 hr.ne_one
        · simp [h79']
  have ho2 : orderOf (2 : ZMod 38711) = 2765 :=
    orderOf_zmod_eq (by decide) (by decide) (by decide) (by decide) hpf2765
      (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩)
  have ho3 : orderOf (3 : ZMod 38711) = 2765 :=
    orderOf_zmod_eq (by decide) (by decide) (by decide) (by decide) hpf2765
      (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩)
  have hj : jointOrder 38711 = 2765 := by simp [jointOrder, ho2, ho3]
  have hi : subgroupIndex 38711 = 14 := by simp [subgroupIndex, hj]
  exact ⟨prime_38711, by decide, hj, ⟨1382, by omega⟩, hi, by omega⟩

/-- Concrete divisibility & parity sanity witnesses:
    - `23 ∣ 2^1 * 3^0 * 11 + 1` (confirming non-vacuity of `p ∣ 2^k 3^l m + 1`),
    - `jointOrder 5 = 4` is even (confirming `Odd (jointOrder p)` is nontrivial). -/
theorem witness_sanity_arithmetic :
    23 ∣ 2 ^ 1 * 3 ^ 0 * 11 + 1 ∧ Nat.Prime 5 ∧ jointOrder 5 = 4 ∧ ¬ Odd (jointOrder 5) := by
  have hpf4 : ∀ r, r.Prime → r ∣ 4 → r ∈ ([2] : List ℕ) := fun r hr hd => by
    have : r ∣ 2 ^ 2 := by simpa using hd
    rcases (Nat.dvd_prime Nat.prime_two).mp (hr.dvd_of_dvd_pow this) with h1 | h2
    · exact absurd h1 hr.ne_one
    · simp [h2]
  have ho2 : orderOf (2 : ZMod 5) = 4 :=
    orderOf_zmod_eq (by decide) (by decide) (by decide) (by decide) hpf4
      (fun r hr => by simp at hr; subst hr; exact ⟨by decide, by decide, by decide⟩)
  have ho3 : orderOf (3 : ZMod 5) = 4 :=
    orderOf_zmod_eq (by decide) (by decide) (by decide) (by decide) hpf4
      (fun r hr => by simp at hr; subst hr; exact ⟨by decide, by decide, by decide⟩)
  have hj : jointOrder 5 = 4 := by simp [jointOrder, ho2, ho3]
  refine ⟨by decide, by norm_num, hj, ?_⟩
  rw [hj]; decide

/-- Joint non-vacuity witness showing all 4 odd-order index classes `{2, 8, 10, 14}`
    simultaneously inhabit the hypothesis of `erdos203_no_odd_order_index_le_15_hybrid`! -/
theorem witness_all_four_classes_nonvacuous :
    ∃ (S Q : Finset ℕ), S.card = 4 ∧ Q.card = 3 ∧
      (∀ p ∈ S, p.Prime ∧ 3 < p ∧ Odd (jointOrder p) ∧ subgroupIndex p ≤ 15) ∧
      (∀ q ∈ Q, q.Prime ∧ Odd q) := by
  refine ⟨{23, 601, 431, 38711}, {3, 5, 7}, by decide, by decide, ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨witness_index_2.1, witness_index_2.2.1, witness_index_2.2.2.2.1, witness_index_2.2.2.2.2.2⟩
    · exact ⟨witness_index_8.1, witness_index_8.2.1, witness_index_8.2.2.2.1, witness_index_8.2.2.2.2.2⟩
    · exact ⟨witness_index_10.1, witness_index_10.2.1, witness_index_10.2.2.2.1, witness_index_10.2.2.2.2.2⟩
    · exact ⟨witness_index_14.1, witness_index_14.2.1, witness_index_14.2.2.2.1, witness_index_14.2.2.2.2.2⟩
  · intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨by norm_num, ⟨1, by omega⟩⟩
    · exact ⟨by norm_num, ⟨2, by omega⟩⟩
    · exact ⟨by norm_num, ⟨3, by omega⟩⟩

end Erdos203
