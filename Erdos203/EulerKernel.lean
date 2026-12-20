import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace Erdos203

/-- Local pair kernel factor at an earlier prime `r`:
    `1` when `a = b = 0`, else `lam / r^(max a b)`. -/
noncomputable def localF (lam : ℝ) (r a b : ℕ) : ℝ :=
  if a = 0 ∧ b = 0 then 1 else lam / ((r : ℝ) ^ max a b)

/-- Local Euler factor `E_r(lam) = 1 + lam * (3r - 1) / (r - 1)^2`. -/
noncomputable def localE (lam : ℝ) (r : ℕ) : ℝ :=
  1 + lam * (3 * (r : ℝ) - 1) / ((r : ℝ) - 1) ^ 2

/-- Local 1D row sum factor at prime `r` for fixed exponent `a`. -/
noncomputable def localRow (lam : ℝ) (r a : ℕ) : ℝ :=
  if a = 0 then 1 + lam / ((r : ℝ) - 1)
  else lam * ((a : ℝ) + 1 + 1 / ((r : ℝ) - 1)) / ((r : ℝ) ^ a)

theorem localF_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (r a b : ℕ) :
    0 ≤ localF lam r a b := by
  unfold localF
  split_ifs
  · exact zero_le_one
  · exact div_nonneg hlam (pow_nonneg (Nat.cast_nonneg r) _)

theorem localF_symm (lam : ℝ) (r a b : ℕ) :
    localF lam r a b = localF lam r b a := by
  unfold localF
  split_ifs <;> simp_all [max_comm]

theorem localE_nonneg {lam : ℝ} (hlam : 0 ≤ lam) {r : ℕ} (hr : 1 < r) :
    0 ≤ localE lam r := by
  unfold localE
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (1 : ℝ) < r := Nat.one_lt_cast.mpr hr
    linarith
  have hnum : (0 : ℝ) ≤ 3 * (r : ℝ) - 1 := by linarith
  exact add_nonneg zero_le_one (div_nonneg (mul_nonneg hlam hnum) (sq_nonneg _))

theorem localRow_nonneg {lam : ℝ} (hlam : 0 ≤ lam) {r : ℕ} (hr : 1 < r) (a : ℕ) :
    0 ≤ localRow lam r a := by
  unfold localRow
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (1 : ℝ) < r := Nat.one_lt_cast.mpr hr
    linarith
  split_ifs
  · exact add_nonneg zero_le_one (div_nonneg hlam (le_of_lt hr1))
  · exact div_nonneg (mul_nonneg hlam (by positivity)) (pow_nonneg (Nat.cast_nonneg r) _)

/-- Exact finite geometric tail identity:
    `∑ k ∈ Icc 1 M, (r : ℝ)⁻¹ ^ k = (1 - (r : ℝ)⁻¹ ^ M) / (r - 1)`. -/
theorem sum_inv_pow_Icc {r : ℕ} (hr : 1 < r) (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, ((r : ℝ) ^ k)⁻¹ = (1 - ((r : ℝ) ^ M)⁻¹) / ((r : ℝ) - 1) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
  have hr1_ne : (r : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < r := Nat.one_lt_cast.mpr hr; linarith
  induction M with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hnot, ih]
    field_simp
    ring

theorem sum_inv_pow_Icc_le {r : ℕ} (hr : 1 < r) (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, ((r : ℝ) ^ k)⁻¹ ≤ ((r : ℝ) - 1)⁻¹ := by
  rw [sum_inv_pow_Icc hr M, ← one_div ((r : ℝ) - 1)]
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (1 : ℝ) < r := Nat.one_lt_cast.mpr hr; linarith
  apply div_le_div_of_nonneg_right _ (le_of_lt hr1)
  have : (0 : ℝ) ≤ ((r : ℝ) ^ M)⁻¹ := inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg r) _)
  linarith

/-- Exact closed form for `∑ k ∈ Icc 1 M, (2*k + 1) / r^k`! -/
theorem sum_odd_mul_inv_pow_Icc {r : ℕ} (hr : 1 < r) (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (2 * (k : ℝ) + 1) / ((r : ℝ) ^ k) =
      ((3 * (r : ℝ) - 1) - ((2 * (M : ℝ) + 3) * (r : ℝ) - (2 * (M : ℝ) + 1)) / ((r : ℝ) ^ M)) /
        ((r : ℝ) - 1) ^ 2 := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
  have hr1_ne : (r : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < r := Nat.one_lt_cast.mpr hr; linarith
  induction M with
  | zero =>
    have h0 : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty_of_lt (by decide : 0 < 1)
    simp only [h0, Finset.sum_empty, Nat.cast_zero, mul_zero, zero_add, pow_zero, div_one]
    field_simp; ring
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hnot, ih, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp
    ring

theorem sum_odd_mul_inv_pow_Icc_le {r : ℕ} (hr : 1 < r) (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (2 * (k : ℝ) + 1) / ((r : ℝ) ^ k) ≤
      (3 * (r : ℝ) - 1) / ((r : ℝ) - 1) ^ 2 := by
  rw [sum_odd_mul_inv_pow_Icc hr M]
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (1 : ℝ) < r := Nat.one_lt_cast.mpr hr; linarith
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hnum : (0 : ℝ) ≤ (2 * (M : ℝ) + 3) * (r : ℝ) - (2 * (M : ℝ) + 1) := by nlinarith
  have hdiv : (0 : ℝ) ≤ ((2 * (M : ℝ) + 3) * (r : ℝ) - (2 * (M : ℝ) + 1)) / ((r : ℝ) ^ M) :=
    div_nonneg hnum (pow_nonneg (Nat.cast_nonneg r) _)
  linarith

/-- Finite box row sum at prime `r`. -/
noncomputable def boxRow (M : ℕ) (lam : ℝ) (r a : ℕ) : ℝ :=
  ∑ b ∈ Finset.range (M + 1), localF lam r a b

/-- Finite box pair sum at prime `r`. -/
noncomputable def boxE (M : ℕ) (lam : ℝ) (r : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (M + 1), boxRow M lam r a

/-- Exact formula for `boxE M lam r` by grouping pairs `(a, b)` by `k = max a b`! -/
theorem boxE_eq {lam : ℝ} {r : ℕ} (M : ℕ) :
    boxE M lam r = 1 + lam * ∑ k ∈ Finset.Icc 1 M, (2 * (k : ℝ) + 1) / ((r : ℝ) ^ k) := by
  unfold boxE boxRow
  induction M with
  | zero => simp [localF]
  | succ m ih =>
    have h1 : ∀ a, ∑ b ∈ Finset.range (m + 2), localF lam r a b =
        (∑ b ∈ Finset.range (m + 1), localF lam r a b) + localF lam r a (m + 1) := fun a =>
      Finset.sum_range_succ _ (m + 1)
    simp_rw [h1, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ (fun a => ∑ b ∈ Finset.range (m + 1), localF lam r a b) (m + 1),
        Finset.sum_range_succ (fun a => localF lam r a (m + 1)) (m + 1)]
    rw [ih]
    have hlast1 : ∑ a ∈ Finset.range (m + 1), localF lam r a (m + 1) =
        ((m + 1 : ℕ) : ℝ) * (lam / ((r : ℝ) ^ (m + 1))) := by
      have : ∀ a ∈ Finset.range (m + 1), localF lam r a (m + 1) = lam / ((r : ℝ) ^ (m + 1)) := by
        intro a ha
        have hlt : a < m + 1 := Finset.mem_range.mp ha
        unfold localF
        rw [ite_eq_right_iff.mpr (fun h => by omega), max_eq_right (le_of_lt hlt)]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hlast2 : ∑ b ∈ Finset.range (m + 1), localF lam r (m + 1) b =
        ((m + 1 : ℕ) : ℝ) * (lam / ((r : ℝ) ^ (m + 1))) := by
      have : ∀ b ∈ Finset.range (m + 1), localF lam r (m + 1) b = lam / ((r : ℝ) ^ (m + 1)) := by
        intro b hb
        have hlt : b < m + 1 := Finset.mem_range.mp hb
        unfold localF
        rw [ite_eq_right_iff.mpr (fun h => by omega), max_eq_left (le_of_lt hlt)]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hdiag : localF lam r (m + 1) (m + 1) = lam / ((r : ℝ) ^ (m + 1)) := by
      unfold localF; rw [ite_eq_right_iff.mpr (fun h => by omega), max_self]
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hlast1, hlast2, hdiag, hsplit, Finset.sum_insert hnot]
    push_cast
    ring

theorem boxE_le_localE {lam : ℝ} (hlam : 0 ≤ lam) {r : ℕ} (hr : 1 < r) (M : ℕ) :
    boxE M lam r ≤ localE lam r := by
  rw [boxE_eq M, localE]
  have h := sum_odd_mul_inv_pow_Icc_le hr M
  have hmul := mul_le_mul_of_nonneg_left h hlam
  rw [← mul_div_assoc] at hmul
  linarith

theorem boxRow_eq_of_le {lam : ℝ} {r : ℕ} (hr : 1 < r) {a M : ℕ} (hM : a ≤ M) :
    boxRow M lam r a =
      if a = 0 then
        1 + lam * (1 - ((r : ℝ) ^ M)⁻¹) / ((r : ℝ) - 1)
      else
        lam * ((a : ℝ) + 1 + (1 - ((r : ℝ) ^ (M - a))⁻¹) / ((r : ℝ) - 1)) / ((r : ℝ) ^ a) := by
  unfold boxRow
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
  split_ifs with ha0
  · subst ha0
    have hsplit : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h0 : localF lam r 0 0 = 1 := by simp [localF]
    have hrest : ∑ b ∈ Finset.Icc 1 M, localF lam r 0 b =
        lam * ∑ b ∈ Finset.Icc 1 M, ((r : ℝ) ^ b)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
      unfold localF
      rw [ite_eq_right_iff.mpr (fun h => by omega), max_eq_right (by omega), div_eq_mul_inv]
    rw [h0, hrest, sum_inv_pow_Icc hr M]
    ring
  · have hsplit : Finset.range (M + 1) = Finset.range (a + 1) ∪ Finset.Icc (a + 1) M := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range (a + 1)) (Finset.Icc (a + 1) M) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Icc] at hx1 hx2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hleft : ∑ b ∈ Finset.range (a + 1), localF lam r a b =
        ((a : ℝ) + 1) * (lam / ((r : ℝ) ^ a)) := by
      have : ∀ b ∈ Finset.range (a + 1), localF lam r a b = lam / ((r : ℝ) ^ a) := by
        intro b hb
        have hble : b ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        unfold localF
        rw [ite_eq_right_iff.mpr (fun h => by omega), max_eq_left hble]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; rfl
    have hright : ∑ b ∈ Finset.Icc (a + 1) M, localF lam r a b =
        (lam / ((r : ℝ) ^ a)) * ∑ k ∈ Finset.Icc 1 (M - a), ((r : ℝ) ^ k)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun b => b - a) ?_ ?_ ?_ ?_
      · intro b hb; simp only [Finset.mem_Icc] at hb ⊢; omega
      · intro b1 hb1 b2 hb2 heq
        simp only [Finset.mem_coe, Finset.mem_Icc] at hb1 hb2
        dsimp only at heq; omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_Icc] at hk
        refine ⟨k + a, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_coe, Finset.mem_Icc]; omega
      · intro b hb
        have hbg : a < b := (Finset.mem_Icc.mp hb).1
        unfold localF
        rw [ite_eq_right_iff.mpr (fun h => by omega), max_eq_right (le_of_lt hbg)]
        have hba : a + (b - a) = b := by omega
        conv_lhs => rw [← hba]
        rw [pow_add]
        field_simp
    rw [hleft, hright, sum_inv_pow_Icc hr (M - a)]
    ring

theorem tendsto_boxRow {lam : ℝ} {r : ℕ} (hr : 1 < r) (a : ℕ) :
    Filter.Tendsto (fun M => boxRow M lam r a) Filter.atTop (nhds (localRow lam r a)) := by
  have hr_inv_lt : ((r : ℝ)⁻¹) < 1 := by
    rw [inv_lt_one_iff₀]; right; exact Nat.one_lt_cast.mpr hr
  have hr_inv_nn : (0 : ℝ) ≤ (r : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg r)
  have hpow0 : Filter.Tendsto (fun k : ℕ => ((r : ℝ) ^ k)⁻¹) Filter.atTop (nhds 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one hr_inv_nn hr_inv_lt
    simpa only [inv_pow] using this
  have hshift : Filter.Tendsto (fun M : ℕ => ((r : ℝ) ^ (M - a))⁻¹) Filter.atTop (nhds 0) := by
    refine hpow0.comp ?_
    rw [Filter.tendsto_atTop_atTop]
    intro b; exact ⟨b + a, fun n hn => by omega⟩
  have hev : ∀ᶠ M in Filter.atTop, boxRow M lam r a =
      if a = 0 then 1 + lam * (1 - ((r : ℝ) ^ M)⁻¹) / ((r : ℝ) - 1)
      else lam * ((a : ℝ) + 1 + (1 - ((r : ℝ) ^ (M - a))⁻¹) / ((r : ℝ) - 1)) / ((r : ℝ) ^ a) :=
    Filter.eventually_atTop.mpr ⟨a, fun M hM => boxRow_eq_of_le hr hM⟩
  refine Filter.Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
  unfold localRow
  split_ifs with ha0
  · have hlim : Filter.Tendsto (fun M => 1 + lam * (1 - ((r : ℝ) ^ M)⁻¹) / ((r : ℝ) - 1))
        Filter.atTop (nhds (1 + lam * (1 - 0) / ((r : ℝ) - 1))) := by
      refine Filter.Tendsto.const_add 1 ?_
      refine Filter.Tendsto.div_const ?_ _
      refine Filter.Tendsto.const_mul lam ?_
      exact Filter.Tendsto.const_sub 1 hpow0
    simpa using hlim
  · have hlim : Filter.Tendsto
        (fun M => lam * ((a : ℝ) + 1 + (1 - ((r : ℝ) ^ (M - a))⁻¹) / ((r : ℝ) - 1)) / ((r : ℝ) ^ a))
        Filter.atTop
        (nhds (lam * ((a : ℝ) + 1 + (1 - 0) / ((r : ℝ) - 1)) / ((r : ℝ) ^ a))) := by
      refine Filter.Tendsto.div_const ?_ _
      refine Filter.Tendsto.const_mul lam ?_
      refine Filter.Tendsto.const_add ((a : ℝ) + 1) ?_
      refine Filter.Tendsto.div_const ?_ _
      exact Filter.Tendsto.const_sub 1 hshift
    simpa [one_div] using hlim

/-- Pair kernel `pairK lam q prev e1 e2` on smooth numbers with top prime `q`
    and earlier primes `prev`. -/
noncomputable def pairK (lam : ℕ → ℝ) (q : ℕ) (prev : List ℕ) (e1 e2 : ℕ) : ℝ :=
  ((q : ℝ) ^ (e1.factorization q + e2.factorization q))⁻¹ *
    (prev.map (fun r => localF (lam r) r (e1.factorization r) (e2.factorization r))).prod

/-- Exact closed-form row sum `rowL lam q prev b` for a fixed smooth number `b`. -/
noncomputable def rowL (lam : ℕ → ℝ) (q : ℕ) (prev : List ℕ) (b : ℕ) : ℝ :=
  (((q : ℝ) ^ (b.factorization q))⁻¹ * ((q : ℝ) - 1)⁻¹) *
    (prev.map (fun r => localRow (lam r) r (b.factorization r))).prod

/-- Total Euler product `D_UU lam q prev`. -/
noncomputable def totalUU (lam : ℕ → ℝ) (q : ℕ) (prev : List ℕ) : ℝ :=
  (((q : ℝ) - 1)⁻¹ ^ 2) * (prev.map (fun r => localE (lam r) r)).prod

theorem pairK_nonneg {lam : ℕ → ℝ} (hlam : ∀ r ∈ prev, 0 ≤ lam r) (q : ℕ) (e1 e2 : ℕ) :
    0 ≤ pairK lam q prev e1 e2 := by
  unfold pairK
  apply mul_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg q) _))
  apply List.prod_nonneg
  intro x hx
  rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
  exact localF_nonneg (hlam r hr) r _ _

theorem pairK_symm (lam : ℕ → ℝ) (q : ℕ) (prev : List ℕ) (e1 e2 : ℕ) :
    pairK lam q prev e1 e2 = pairK lam q prev e2 e1 := by
  unfold pairK
  rw [add_comm (e1.factorization q)]
  congr 1
  congr 1
  refine List.map_congr_left fun r _ => localF_symm (lam r) r _ _

/-- Finite box of all smooth numbers `q^c * ∏_{r ∈ prev} r^{a_r}` with `1 ≤ c ≤ M`
    and `0 ≤ a_r ≤ M`. -/
def smoothBox (M q : ℕ) : List ℕ → Finset ℕ
  | [] => (Finset.Icc 1 M).image (fun c => q ^ c)
  | r :: rs => (smoothBox M q rs).biUnion (fun m => (Finset.range (M + 1)).image (fun a => r ^ a * m))

theorem smoothBox_pos {M q : ℕ} (hq : 0 < q) {prev : List ℕ} (hp : ∀ r ∈ prev, 0 < r)
    {x : ℕ} (hx : x ∈ smoothBox M q prev) : 0 < x := by
  induction prev generalizing x with
  | nil =>
    simp only [smoothBox, Finset.mem_image] at hx
    rcases hx with ⟨c, _, rfl⟩
    exact Nat.pow_pos hq
  | cons r rs ih =>
    simp only [smoothBox, Finset.mem_biUnion, Finset.mem_image] at hx
    rcases hx with ⟨m, hm, a, _, rfl⟩
    exact Nat.mul_pos (Nat.pow_pos (hp r (by simp))) (ih (fun s hs => hp s (by simp [hs])) hm)

theorem smoothBox_not_dvd_of_not_mem {M q : ℕ} (hq : q.Prime) {prev : List ℕ}
    (hp : ∀ r ∈ prev, r.Prime) {p : ℕ} (hp_prime : p.Prime)
    (hpq : p ≠ q) (hp_not : p ∉ prev) {x : ℕ} (hx : x ∈ smoothBox M q prev) : ¬ p ∣ x := by
  induction prev generalizing x with
  | nil =>
    simp only [smoothBox, Finset.mem_image] at hx
    rcases hx with ⟨c, _, rfl⟩
    intro hd
    have hp_dvd_q := hp_prime.dvd_of_dvd_pow hd
    exact hpq ((Nat.dvd_prime hq).mp hp_dvd_q |>.resolve_left hp_prime.ne_one)
  | cons r rs ih =>
    simp only [smoothBox, Finset.mem_biUnion, Finset.mem_image] at hx
    rcases hx with ⟨m, hm, a, _, rfl⟩
    intro hd
    rcases hp_prime.dvd_mul.mp hd with hd1 | hd2
    · have hp_dvd_r := hp_prime.dvd_of_dvd_pow hd1
      have hpr : p = r := (Nat.dvd_prime (hp r (by simp))).mp hp_dvd_r |>.resolve_left hp_prime.ne_one
      exact hp_not (by simp [hpr])
    · exact ih (fun s hs => hp s (by simp [hs])) (fun h => hp_not (by simp [h])) hm hd2

theorem factorization_eq_zero_of_not_mem_smoothBox {M q : ℕ} (hq : q.Prime) {prev : List ℕ}
    (hp : ∀ r ∈ prev, r.Prime) {p : ℕ} (hp_prime : p.Prime)
    (hpq : p ≠ q) (hp_not : p ∉ prev) {x : ℕ} (hx : x ∈ smoothBox M q prev) :
    x.factorization p = 0 := by
  have hnd := smoothBox_not_dvd_of_not_mem hq hp hp_prime hpq hp_not hx
  exact Nat.factorization_eq_zero_of_not_dvd hnd

theorem mem_smoothBox_of_smooth {M q : ℕ} (hq : q.Prime) {prev : List ℕ}
    (hnd : prev.Nodup) (hq_not : q ∉ prev) (hp : ∀ r ∈ prev, r.Prime)
    {e : ℕ} (he_pos : 0 < e) (hq_dvd : q ∣ e)
    (hsmooth : ∀ r, r.Prime → r ∣ e → r = q ∨ r ∈ prev)
    (hMq : e.factorization q ≤ M)
    (hMprev : ∀ r ∈ prev, e.factorization r ≤ M) :
    e ∈ smoothBox M q prev := by
  induction prev generalizing e with
  | nil =>
    simp only [smoothBox, Finset.mem_image, Finset.mem_Icc]
    refine ⟨e.factorization q, ⟨?_, hMq⟩, ?_⟩
    · exact Nat.Prime.factorization_pos_of_dvd hq (Nat.ne_of_gt he_pos) hq_dvd
    · -- e = q ^ (e.factorization q) since q is the ONLY prime dividing e!
      have hprod := Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt he_pos)
      conv_rhs => rw [← hprod]
      rw [Finsupp.prod]
      have hsupp : e.factorization.support = {q} := by
        ext r
        simp only [Nat.support_factorization, Nat.mem_primeFactors, Finset.mem_singleton]
        constructor
        · rintro ⟨hrp, hrd, _⟩
          rcases hsmooth r hrp hrd with rfl | hmem
          · rfl
          · simp at hmem
        · rintro rfl
          exact ⟨hq, hq_dvd, Nat.ne_of_gt he_pos⟩
      rw [hsupp, Finset.prod_singleton]
  | cons r rs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hr_not, hnd'⟩
    have hr : r.Prime := hp r (by simp)
    have hps : ∀ s ∈ rs, s.Prime := fun s hs => hp s (by simp [hs])
    have hqr : q ≠ r := fun h => hq_not (by simp [h])
    have hq_not' : q ∉ rs := fun h => hq_not (by simp [h])
    set a := e.factorization r
    set m := e / (r ^ a)
    have hpow_dvd : r ^ a ∣ e := Nat.ordProj_dvd e r
    have he_eq : r ^ a * m = e := Nat.mul_div_cancel' hpow_dvd
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd he_pos hpow_dvd) (Nat.pow_pos hr.pos)
    have hr_ndvd_m : ¬ r ∣ m := Nat.not_dvd_ordCompl hr (Nat.ne_of_gt he_pos)
    have hq_dvd_m : q ∣ m := by
      have hcop : Nat.Coprime q (r ^ a) :=
        ((Nat.coprime_primes hq hr).mpr hqr).pow_right a
      exact hcop.dvd_of_dvd_mul_left (he_eq.symm ▸ hq_dvd)
    have hsmooth_m : ∀ s, s.Prime → s ∣ m → s = q ∨ s ∈ rs := by
      intro s hsp hsd
      have hsd_e : s ∣ e := he_eq ▸ dvd_mul_of_dvd_right hsd _
      rcases hsmooth s hsp hsd_e with rfl | hmem
      · left; rfl
      · simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hrs
        · exact absurd hsd hr_ndvd_m
        · right; exact hrs
    have hfac_m_eq : ∀ s, s ≠ r → m.factorization s = e.factorization s := by
      intro s hsr
      have h1 : e.factorization = (r ^ a).factorization + m.factorization := by
        rw [← he_eq, Nat.factorization_mul (Nat.ne_of_gt (Nat.pow_pos hr.pos)) (Nat.ne_of_gt hm_pos)]
      have h2 : e.factorization s = (r ^ a).factorization s + m.factorization s := by
        rw [h1, Finsupp.add_apply]
      have h3 : (r ^ a).factorization s = 0 := by
        rw [Nat.factorization_pow, Finsupp.smul_apply, hr.factorization, Finsupp.single_eq_of_ne hsr, smul_zero]
      omega
    have hm_mem : m ∈ smoothBox M q rs :=
      ih hnd' hq_not' hps hm_pos hq_dvd_m hsmooth_m
        (by rw [hfac_m_eq q hqr]; exact hMq)
        (fun s hs => by
          have hsr : s ≠ r := fun h => hr_not (h ▸ hs)
          rw [hfac_m_eq s hsr]; exact hMprev s (by simp [hs]))
    simp only [smoothBox, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
    exact ⟨m, hm_mem, a, Nat.lt_succ_of_le (hMprev r (by simp)), he_eq⟩

/-- Exact factored evaluation of `∑ e ∈ smoothBox M q prev, pairK lam q prev b e`! -/
theorem sum_smoothBox_row (M : ℕ) {lam : ℕ → ℝ} {q : ℕ} (hq : q.Prime) {prev : List ℕ}
    (hnd : prev.Nodup) (hq_not : q ∉ prev) (hp : ∀ r ∈ prev, r.Prime)
    {b : ℕ} (_hb_pos : 0 < b) :
    ∑ e ∈ smoothBox M q prev, pairK lam q prev b e =
      (((q : ℝ) ^ (b.factorization q))⁻¹ * (∑ c ∈ Finset.Icc 1 M, ((q : ℝ) ^ c)⁻¹)) *
        (prev.map (fun r => boxRow M (lam r) r (b.factorization r))).prod := by
  induction prev with
  | nil =>
    simp only [smoothBox, pairK, List.map_nil, List.prod_nil, mul_one]
    rw [Finset.sum_image]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hfq : (q ^ c).factorization q = c := by
        rw [Nat.factorization_pow, Finsupp.smul_apply, hq.factorization_self, smul_eq_mul, mul_one]
      rw [hfq, pow_add, mul_inv]
    · intro c1 _ c2 _ heq
      exact Nat.pow_right_injective hq.two_le heq
  | cons r rs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hr_not, hnd'⟩
    have hr : r.Prime := hp r (by simp)
    have hps : ∀ s ∈ rs, s.Prime := fun s hs => hp s (by simp [hs])
    have hqr : q ≠ r := fun h => hq_not (by simp [h])
    have hq_not' : q ∉ rs := fun h => hq_not (by simp [h])
    simp only [smoothBox]
    -- The biUnion over m ∈ smoothBox M q rs is pairwise disjoint because r ∤ m!
    rw [Finset.sum_biUnion]
    · have hinner : ∀ m ∈ smoothBox M q rs,
          ∑ e ∈ (Finset.range (M + 1)).image (fun a => r ^ a * m), pairK lam q (r :: rs) b e =
          pairK lam q rs b m * boxRow M (lam r) r (b.factorization r) := by
        intro m hm
        have hm_pos : 0 < m := smoothBox_pos hq.pos (fun s hs => (hps s hs).pos) hm
        have hrm0 : m.factorization r = 0 :=
          factorization_eq_zero_of_not_mem_smoothBox hq hps hr hqr.symm hr_not hm
        rw [Finset.sum_image]
        · unfold boxRow
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          unfold pairK
          have hfac : (r ^ a * m).factorization = (r ^ a).factorization + m.factorization :=
            Nat.factorization_mul (Nat.ne_of_gt (Nat.pow_pos hr.pos)) (Nat.ne_of_gt hm_pos)
          have hfq : (r ^ a * m).factorization q = m.factorization q := by
            rw [hfac, Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
                hr.factorization, Finsupp.single_eq_of_ne hqr, smul_zero, zero_add]
          have hfr : (r ^ a * m).factorization r = a := by
            rw [hfac, Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
                hr.factorization_self, smul_eq_mul, mul_one, hrm0, add_zero]
          have hfs : ∀ s ∈ rs, (r ^ a * m).factorization s = m.factorization s := by
            intro s hs
            have hsr : s ≠ r := fun h => hr_not (h ▸ hs)
            rw [hfac, Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
                hr.factorization, Finsupp.single_eq_of_ne hsr, smul_zero, zero_add]
          simp only [List.map_cons, List.prod_cons, hfq, hfr]
          rw [List.map_congr_left (fun s hs => by rw [hfs s hs])]
          ring
        · intro a1 _ a2 _ heq
          have hcancel : r ^ a1 = r ^ a2 := Nat.eq_of_mul_eq_mul_right hm_pos heq
          exact Nat.pow_right_injective hr.two_le hcancel
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ih hnd' hq_not' hps]
      simp only [List.map_cons, List.prod_cons]
      ring
    · intro m1 hm1 m2 hm2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨a1, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨a2, _, heq⟩
      have hm1_pos : 0 < m1 := smoothBox_pos hq.pos (fun s hs => (hps s hs).pos) hm1
      have hm2_pos : 0 < m2 := smoothBox_pos hq.pos (fun s hs => (hps s hs).pos) hm2
      have h1 : (r ^ a1 * m1).factorization r = a1 := by
        rw [Nat.factorization_mul (Nat.ne_of_gt (Nat.pow_pos hr.pos)) (Nat.ne_of_gt hm1_pos),
            Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, hr.factorization_self,
            smul_eq_mul, mul_one,
            factorization_eq_zero_of_not_mem_smoothBox hq hps hr hqr.symm hr_not hm1, add_zero]
      have h2 : (r ^ a2 * m2).factorization r = a2 := by
        rw [Nat.factorization_mul (Nat.ne_of_gt (Nat.pow_pos hr.pos)) (Nat.ne_of_gt hm2_pos),
            Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, hr.factorization_self,
            smul_eq_mul, mul_one,
            factorization_eq_zero_of_not_mem_smoothBox hq hps hr hqr.symm hr_not hm2, add_zero]
      have ha : a1 = a2 := by rw [← h1, ← h2, heq]
      subst ha
      exact hne (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hr.pos) heq.symm)

/-- Exact factored evaluation of `∑ e1 ∈ smoothBox, ∑ e2 ∈ smoothBox, pairK`! -/
theorem sum_smoothBox_pair (M : ℕ) {lam : ℕ → ℝ} {q : ℕ} (hq : q.Prime) {prev : List ℕ}
    (hnd : prev.Nodup) (hq_not : q ∉ prev) (hp : ∀ r ∈ prev, r.Prime) :
    ∑ e1 ∈ smoothBox M q prev, ∑ e2 ∈ smoothBox M q prev, pairK lam q prev e1 e2 =
      (∑ c ∈ Finset.Icc 1 M, ((q : ℝ) ^ c)⁻¹) ^ 2 *
        (prev.map (fun r => boxE M (lam r) r)).prod := by
  have hrow : ∀ e1 ∈ smoothBox M q prev,
      ∑ e2 ∈ smoothBox M q prev, pairK lam q prev e1 e2 =
        (((q : ℝ) ^ (e1.factorization q))⁻¹ * (∑ c ∈ Finset.Icc 1 M, ((q : ℝ) ^ c)⁻¹)) *
          (prev.map (fun r => boxRow M (lam r) r (e1.factorization r))).prod := fun e1 he1 =>
    sum_smoothBox_row M hq hnd hq_not hp (smoothBox_pos hq.pos (fun s hs => (hp s hs).pos) he1)
  rw [Finset.sum_congr rfl hrow]
  clear hrow
  -- Now sum over e1 ∈ smoothBox M q prev by induction on prev!
  induction prev with
  | nil =>
    simp only [smoothBox, List.map_nil, List.prod_nil, mul_one]
    rw [Finset.sum_image]
    · rw [← Finset.sum_mul, sq]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      have hfq : (q ^ c).factorization q = c := by
        rw [Nat.factorization_pow, Finsupp.smul_apply, hq.factorization_self, smul_eq_mul, mul_one]
      rw [hfq]
    · intro c1 _ c2 _ heq; exact Nat.pow_right_injective hq.two_le heq
  | cons r rs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hr_not, hnd'⟩
    have hr : r.Prime := hp r (by simp)
    have hps : ∀ s ∈ rs, s.Prime := fun s hs => hp s (by simp [hs])
    have hqr : q ≠ r := fun h => hq_not (by simp [h])
    have hq_not' : q ∉ rs := fun h => hq_not (by simp [h])
    simp only [smoothBox]
    rw [Finset.sum_biUnion]
    · have hinner : ∀ m ∈ smoothBox M q rs,
          ∑ e1 ∈ (Finset.range (M + 1)).image (fun a => r ^ a * m),
            (((q : ℝ) ^ (e1.factorization q))⁻¹ * (∑ c ∈ Finset.Icc 1 M, ((q : ℝ) ^ c)⁻¹)) *
              ((r :: rs).map (fun s => boxRow M (lam s) s (e1.factorization s))).prod =
          ((((q : ℝ) ^ (m.factorization q))⁻¹ * (∑ c ∈ Finset.Icc 1 M, ((q : ℝ) ^ c)⁻¹)) *
            (rs.map (fun s => boxRow M (lam s) s (m.factorization s))).prod) *
            boxE M (lam r) r := by
        intro m hm
        have hm_pos : 0 < m := smoothBox_pos hq.pos (fun s hs => (hps s hs).pos) hm
        have hrm0 : m.factorization r = 0 :=
          factorization_eq_zero_of_not_mem_smoothBox hq hps hr hqr.symm hr_not hm
        rw [Finset.sum_image]
        · unfold boxE
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hfac : (r ^ a * m).factorization = (r ^ a).factorization + m.factorization :=
            Nat.factorization_mul (Nat.ne_of_gt (Nat.pow_pos hr.pos)) (Nat.ne_of_gt hm_pos)
          have hfq : (r ^ a * m).factorization q = m.factorization q := by
            rw [hfac, Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
                hr.factorization, Finsupp.single_eq_of_ne hqr, smul_zero, zero_add]
          have hfr : (r ^ a * m).factorization r = a := by
            rw [hfac, Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
                hr.factorization_self, smul_eq_mul, mul_one, hrm0, add_zero]
          have hfs : ∀ s ∈ rs, (r ^ a * m).factorization s = m.factorization s := by
            intro s hs
            have hsr : s ≠ r := fun h => hr_not (h ▸ hs)
            rw [hfac, Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
                hr.factorization, Finsupp.single_eq_of_ne hsr, smul_zero, zero_add]
          simp only [List.map_cons, List.prod_cons, hfq, hfr]
          rw [List.map_congr_left (fun s hs => by rw [hfs s hs])]
          ring
        · intro a1 _ a2 _ heq
          exact Nat.pow_right_injective hr.two_le (Nat.eq_of_mul_eq_mul_right hm_pos heq)
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ih hnd' hq_not' hps]
      simp only [List.map_cons, List.prod_cons]
      ring
    · intro m1 hm1 m2 hm2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨a1, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨a2, _, heq⟩
      have hm1_pos : 0 < m1 := smoothBox_pos hq.pos (fun s hs => (hps s hs).pos) hm1
      have hm2_pos : 0 < m2 := smoothBox_pos hq.pos (fun s hs => (hps s hs).pos) hm2
      have h1 : (r ^ a1 * m1).factorization r = a1 := by
        rw [Nat.factorization_mul (Nat.ne_of_gt (Nat.pow_pos hr.pos)) (Nat.ne_of_gt hm1_pos),
            Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, hr.factorization_self,
            smul_eq_mul, mul_one,
            factorization_eq_zero_of_not_mem_smoothBox hq hps hr hqr.symm hr_not hm1, add_zero]
      have h2 : (r ^ a2 * m2).factorization r = a2 := by
        rw [Nat.factorization_mul (Nat.ne_of_gt (Nat.pow_pos hr.pos)) (Nat.ne_of_gt hm2_pos),
            Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, hr.factorization_self,
            smul_eq_mul, mul_one,
            factorization_eq_zero_of_not_mem_smoothBox hq hps hr hqr.symm hr_not hm2, add_zero]
      have ha : a1 = a2 := by rw [← h1, ← h2, heq]
      subst ha
      exact hne (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hr.pos) heq.symm)

theorem sum_smoothBox_pair_le_totalUU (M : ℕ) {lam : ℕ → ℝ} {prev : List ℕ}
    (hlam : ∀ r ∈ prev, 0 ≤ lam r) {q : ℕ} (hq : q.Prime)
    (hnd : prev.Nodup) (hq_not : q ∉ prev) (hp : ∀ r ∈ prev, r.Prime) :
    ∑ e1 ∈ smoothBox M q prev, ∑ e2 ∈ smoothBox M q prev, pairK lam q prev e1 e2 ≤
      totalUU lam q prev := by
  rw [sum_smoothBox_pair M hq hnd hq_not hp, totalUU]
  apply mul_le_mul
  · have hq1 := sum_inv_pow_Icc_le hq.one_lt M
    have hnn : 0 ≤ ∑ c ∈ Finset.Icc 1 M, ((q : ℝ) ^ c)⁻¹ :=
      Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg q) _)
    exact pow_le_pow_left₀ hnn hq1 2
  · clear hnd hq_not
    induction prev with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons, List.prod_cons]
      have hr : r.Prime := hp r (by simp)
      have hlam_r : 0 ≤ lam r := hlam r (by simp)
      have hbe_nn : 0 ≤ boxE M (lam r) r := by
        unfold boxE boxRow
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => localF_nonneg hlam_r r _ _
      have hle_tail : (rs.map (fun s => boxE M (lam s) s)).prod ≤
          (rs.map (fun s => localE (lam s) s)).prod :=
        ih (fun s hs => hlam s (by simp [hs])) (fun s hs => hp s (by simp [hs]))
      have hnn_tail : 0 ≤ (rs.map (fun s => boxE M (lam s) s)).prod := by
        apply List.prod_nonneg
        intro x hx; rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
        unfold boxE boxRow
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          localF_nonneg (hlam s (by simp [hs])) s _ _
      exact mul_le_mul (boxE_le_localE hlam_r hr.one_lt M) hle_tail hnn_tail
        (localE_nonneg hlam_r hr.one_lt)
  · apply List.prod_nonneg
    intro x hx; rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
    unfold boxE boxRow
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      localF_nonneg (hlam r hr) r _ _
  · exact sq_nonneg _

/-- THE EXACT COMPOSITE-EXCLUSION THEOREM (`D(A, A) ≤ D(U, U) - 2*D(B, U) + D(B, B)`):
    Zero `tsum`, zero `Summable`, 100% elementary finite sums + limit `M → ∞`! -/
theorem pairK_sum_le_excl {lam : ℕ → ℝ} {prev : List ℕ} (hlam : ∀ r ∈ prev, 0 ≤ lam r)
    {q : ℕ} (hq : q.Prime)
    (hnd : prev.Nodup) (hq_not : q ∉ prev) (hp : ∀ r ∈ prev, r.Prime)
    {A B : Finset ℕ} (hdisj : Disjoint A B)
    (hA : ∀ e ∈ A, 0 < e ∧ q ∣ e ∧ ∀ r, r.Prime → r ∣ e → r = q ∨ r ∈ prev)
    (hB : ∀ e ∈ B, 0 < e ∧ q ∣ e ∧ ∀ r, r.Prime → r ∣ e → r = q ∨ r ∈ prev) :
    ∑ e1 ∈ A, ∑ e2 ∈ A, pairK lam q prev e1 e2 ≤
      totalUU lam q prev - 2 * (∑ b ∈ B, rowL lam q prev b) +
        ∑ b1 ∈ B, ∑ b2 ∈ B, pairK lam q prev b1 b2 := by
  -- Find M0 bounding all prime valuations in A ∪ B
  let M0 : ℕ := ((A ∪ B).sup id) + 1
  have hsub : ∀ M ≥ M0, A ∪ B ⊆ smoothBox M q prev := by
    intro M hM e he
    have he_le : e ≤ M := by
      have h1 : e ≤ (A ∪ B).sup id := Finset.le_sup (f := id) he
      omega
    have hprops : 0 < e ∧ q ∣ e ∧ ∀ r, r.Prime → r ∣ e → r = q ∨ r ∈ prev := by
      rcases Finset.mem_union.mp he with h1 | h2
      · exact hA e h1
      · exact hB e h2
    refine mem_smoothBox_of_smooth hq hnd hq_not hp hprops.1 hprops.2.1 hprops.2.2 ?_ ?_
    · have : e.factorization q ≤ e := le_trans (Nat.le_of_lt (Nat.lt_pow_self hq.one_lt))
        (Nat.le_of_dvd hprops.1 (Nat.ordProj_dvd e q))
      omega
    · intro r hr
      have : e.factorization r ≤ e := le_trans (Nat.le_of_lt (Nat.lt_pow_self (hp r hr).one_lt))
        (Nat.le_of_dvd hprops.1 (Nat.ordProj_dvd e r))
      omega
  -- Finite-box algebraic inequality for every M ≥ M0:
  have hbox_ineq : ∀ M ≥ M0,
      ∑ e1 ∈ A, ∑ e2 ∈ A, pairK lam q prev e1 e2 ≤
        totalUU lam q prev - 2 * (∑ b ∈ B, ∑ e ∈ smoothBox M q prev, pairK lam q prev b e) +
          ∑ b1 ∈ B, ∑ b2 ∈ B, pairK lam q prev b1 b2 := by
    intro M hM
    set U := smoothBox M q prev
    have hAB_sub : A ∪ B ⊆ U := hsub M hM
    set R := U \ (A ∪ B)
    have hU_eq : U = A ∪ B ∪ R := by
      ext x; simp only [R, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro hx; by_cases h : x ∈ A ∨ x ∈ B <;> tauto
      · rintro ((h | h) | ⟨hx, _⟩)
        · exact hAB_sub (Finset.mem_union_left B h)
        · exact hAB_sub (Finset.mem_union_right A h)
        · exact hx
    have hdisj_AB_R : Disjoint (A ∪ B) R := disjoint_sdiff_self_right
    have hdisj_A_R : Disjoint A R := Finset.disjoint_of_subset_left Finset.subset_union_left hdisj_AB_R
    have hdisj_B_R : Disjoint B R := Finset.disjoint_of_subset_left Finset.subset_union_right hdisj_AB_R
    -- Split any sum over U into A + B + R
    have hsplit_sum : ∀ f : ℕ → ℝ, ∑ x ∈ U, f x = (∑ x ∈ A, f x) + (∑ x ∈ B, f x) + (∑ x ∈ R, f x) := by
      intro f
      conv_lhs => rw [hU_eq]
      rw [Finset.sum_union hdisj_AB_R, Finset.sum_union hdisj]
    let S (X Y : Finset ℕ) : ℝ := ∑ x ∈ X, ∑ y ∈ Y, pairK lam q prev x y
    have hsymm : ∀ X Y, S X Y = S Y X := fun X Y => by
      simp only [S]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => pairK_symm lam q prev x y
    have hSUU : S U U = S A A + S A B + S A R + (S B A + S B B + S B R) + (S R A + S R B + S R R) := by
      simp only [S]
      rw [hsplit_sum]
      simp_rw [hsplit_sum, Finset.sum_add_distrib]
    have hSBU : S B U = S B A + S B B + S B R := by
      simp only [S]
      simp_rw [hsplit_sum, Finset.sum_add_distrib]
    have hnn_AR : 0 ≤ S A R := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pairK_nonneg hlam q _ _
    have hnn_RR : 0 ≤ S R R := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pairK_nonneg hlam q _ _
    have hUU_le : S U U ≤ totalUU lam q prev := sum_smoothBox_pair_le_totalUU M hlam hq hnd hq_not hp
    have hAB_eq : S A B = S B A := hsymm A B
    have hAR_eq : S A R = S R A := hsymm A R
    have hBR_eq : S B R = S R B := hsymm B R
    change S A A ≤ totalUU lam q prev - 2 * S B U + S B B
    linarith
  -- Now take M → ∞: `∑ e ∈ smoothBox M q prev, pairK lam q prev b e → rowL lam q prev b`!
  have hlim_b : ∀ b ∈ B, Filter.Tendsto
      (fun M => ∑ e ∈ smoothBox M q prev, pairK lam q prev b e)
      Filter.atTop (nhds (rowL lam q prev b)) := by
    intro b hb
    have hb_pos := (hB b hb).1
    have hrew : (fun M => ∑ e ∈ smoothBox M q prev, pairK lam q prev b e) =
        (fun M => (((q : ℝ) ^ (b.factorization q))⁻¹ * (∑ c ∈ Finset.Icc 1 M, ((q : ℝ) ^ c)⁻¹)) *
          (prev.map (fun r => boxRow M (lam r) r (b.factorization r))).prod) := by
      ext M; exact sum_smoothBox_row M hq hnd hq_not hp hb_pos
    rw [hrew]
    unfold rowL
    apply Filter.Tendsto.mul
    · apply Filter.Tendsto.const_mul
      have hq_inv_lt : ((q : ℝ)⁻¹) < 1 := by
        rw [inv_lt_one_iff₀]; right; exact Nat.one_lt_cast.mpr hq.one_lt
      have hpow0 : Filter.Tendsto (fun M : ℕ => ((q : ℝ) ^ M)⁻¹) Filter.atTop (nhds 0) := by
        simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (Nat.cast_nonneg q)) hq_inv_lt
      have hsum_eq : (fun M => ∑ c ∈ Finset.Icc 1 M, ((q : ℝ) ^ c)⁻¹) =
          (fun M => (1 - ((q : ℝ) ^ M)⁻¹) / ((q : ℝ) - 1)) := by
        ext M; exact sum_inv_pow_Icc hq.one_lt M
      rw [hsum_eq]
      have hlim := (Filter.Tendsto.const_sub 1 hpow0).div_const ((q : ℝ) - 1)
      simpa [one_div] using hlim
    · clear hnd hq_not hdisj hA hB hb hb_pos hrew hsub hbox_ineq hlam
      induction prev with
      | nil => simp
      | cons r rs ih =>
        simp only [List.map_cons, List.prod_cons]
        exact (tendsto_boxRow (hp r (by simp)).one_lt (b.factorization r)).mul
          (ih (fun s hs => hp s (by simp [hs])))
  have hlim_sum : Filter.Tendsto
      (fun M => totalUU lam q prev - 2 * (∑ b ∈ B, ∑ e ∈ smoothBox M q prev, pairK lam q prev b e) +
        ∑ b1 ∈ B, ∑ b2 ∈ B, pairK lam q prev b1 b2)
      Filter.atTop
      (nhds (totalUU lam q prev - 2 * (∑ b ∈ B, rowL lam q prev b) +
        ∑ b1 ∈ B, ∑ b2 ∈ B, pairK lam q prev b1 b2)) := by
    refine Filter.Tendsto.add_const _ ?_
    refine Filter.Tendsto.const_sub _ ?_
    refine Filter.Tendsto.const_mul 2 ?_
    exact tendsto_finsetSum B hlim_b
  exact ge_of_tendsto hlim_sum (Filter.eventually_atTop.mpr ⟨M0, hbox_ineq⟩)

end Erdos203
