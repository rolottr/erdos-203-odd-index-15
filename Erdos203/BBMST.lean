import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace Erdos203

section SingleStep

variable {F : Type*} [Fintype F] [Nonempty F] [DecidableEq F]

/-- The BBMST distortion Markov kernel on a finite nonempty fiber `F`
    with bad subset `B : Finset F` and threshold `δ ∈ (0, 1)`. -/
noncomputable def bbmstKernel (B : Finset F) (δ : ℝ) (y : F) : ℝ :=
  let N : ℝ := Fintype.card F
  let α : ℝ := (B.card : ℝ) / N
  if α ≤ δ then
    if y ∈ B then 0 else ((1 - α) * N)⁻¹
  else
    if y ∈ B then ((α - δ) / ((1 - δ) * α)) / N else (1 - δ)⁻¹ / N

private lemma card_pos_real (F : Type*) [Fintype F] [Nonempty F] :
    (0 : ℝ) < (Fintype.card F : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

theorem bbmstKernel_nonneg (B : Finset F) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (y : F) :
    0 ≤ bbmstKernel B δ y := by
  unfold bbmstKernel
  dsimp only
  have hN : (0 : ℝ) < Fintype.card F := card_pos_real F
  split_ifs with hle hy hy
  · exact le_refl 0
  · have h1 : 0 < 1 - (B.card : ℝ) / (Fintype.card F : ℝ) := by linarith
    exact inv_nonneg.mpr (le_of_lt (mul_pos h1 hN))
  · have hα : δ < (B.card : ℝ) / (Fintype.card F : ℝ) := lt_of_not_ge hle
    have hα0 : 0 < (B.card : ℝ) / (Fintype.card F : ℝ) := lt_trans hδ0 hα
    exact div_nonneg (div_nonneg (by linarith) (mul_nonneg (by linarith) (le_of_lt hα0))) (le_of_lt hN)
  · exact div_nonneg (inv_nonneg.mpr (by linarith)) (le_of_lt hN)

theorem bbmstKernel_sum_one (B : Finset F) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∑ y : F, bbmstKernel B δ y = 1 := by
  have hN : (0 : ℝ) < Fintype.card F := card_pos_real F
  have hN_ne : (Fintype.card F : ℝ) ≠ 0 := ne_of_gt hN
  have hcompl : ((Bᶜ : Finset F).card : ℝ) = (Fintype.card F : ℝ) - (B.card : ℝ) := by
    have h := Finset.card_add_card_compl B
    have h' : (B.card : ℝ) + ((Bᶜ : Finset F).card : ℝ) = (Fintype.card F : ℝ) := by exact_mod_cast h
    linarith
  rw [← Finset.sum_add_sum_compl B]
  unfold bbmstKernel
  dsimp only
  set N : ℝ := (Fintype.card F : ℝ)
  set α : ℝ := (B.card : ℝ) / N
  have hBc : ((Bᶜ : Finset F).card : ℝ) = (1 - α) * N := by
    rw [hcompl]; simp only [α]; field_simp
  have hB : (B.card : ℝ) = α * N := by simp only [α]; field_simp
  split_ifs with hle
  · have h2 : (∑ y ∈ Bᶜ, if y ∈ B then (0 : ℝ) else ((1 - α) * N)⁻¹) =
        ((Bᶜ : Finset F).card : ℝ) * ((1 - α) * N)⁻¹ := by
      calc ∑ y ∈ Bᶜ, (if y ∈ B then (0 : ℝ) else ((1 - α) * N)⁻¹)
          = ∑ _y ∈ Bᶜ, ((1 - α) * N)⁻¹ := by
            refine Finset.sum_congr rfl fun y hy => ?_
            have : y ∉ B := Finset.mem_compl.mp hy
            simp [this]
        _ = ((Bᶜ : Finset F).card : ℝ) * ((1 - α) * N)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_const_zero, zero_add, h2, hBc]
    have hpos : (1 - α) * N ≠ 0 := ne_of_gt (mul_pos (by linarith) hN)
    exact mul_inv_cancel₀ hpos
  · have hα : δ < α := lt_of_not_ge hle
    have hα_ne : α ≠ 0 := ne_of_gt (lt_trans hδ0 hα)
    have h1d_ne : 1 - δ ≠ 0 := ne_of_gt (by linarith)
    have h2 : (∑ y ∈ Bᶜ, if y ∈ B then ((α - δ) / ((1 - δ) * α)) / N else (1 - δ)⁻¹ / N) =
        ((Bᶜ : Finset F).card : ℝ) * ((1 - δ)⁻¹ / N) := by
      calc ∑ y ∈ Bᶜ, (if y ∈ B then ((α - δ) / ((1 - δ) * α)) / N else (1 - δ)⁻¹ / N)
          = ∑ _y ∈ Bᶜ, ((1 - δ)⁻¹ / N) := by
            refine Finset.sum_congr rfl fun y hy => ?_
            have : y ∉ B := Finset.mem_compl.mp hy
            simp [this]
        _ = ((Bᶜ : Finset F).card : ℝ) * ((1 - δ)⁻¹ / N) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_const, nsmul_eq_mul, h2, hB, hBc]
    field_simp
    ring

theorem bbmstKernel_le_density (B : Finset F) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (y : F) :
    bbmstKernel B δ y ≤ (1 - δ)⁻¹ / (Fintype.card F : ℝ) := by
  unfold bbmstKernel
  dsimp only
  have hN : (0 : ℝ) < Fintype.card F := card_pos_real F
  set N : ℝ := (Fintype.card F : ℝ)
  set α : ℝ := (B.card : ℝ) / N
  split_ifs with hle hy hy
  · exact div_nonneg (inv_nonneg.mpr (by linarith)) (le_of_lt hN)
  · rw [mul_inv, ← div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ (le_of_lt hN)
    exact inv_anti₀ (by linarith) (by linarith)
  · apply div_le_div_of_nonneg_right _ (le_of_lt hN)
    have hα : δ < α := lt_of_not_ge hle
    have hα0 : 0 < α := lt_trans hδ0 hα
    have h1d : 0 < 1 - δ := by linarith
    rw [div_le_iff₀ (mul_pos h1d hα0)]
    have : (1 - δ)⁻¹ * ((1 - δ) * α) = α := by field_simp
    rw [this]
    linarith
  · exact le_refl _

theorem bbmstKernel_bad_mass_le (B : Finset F) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∑ y ∈ B, bbmstKernel B δ y ≤
      ((B.card : ℝ) / (Fintype.card F : ℝ)) ^ 2 / (4 * δ * (1 - δ)) := by
  have hN : (0 : ℝ) < Fintype.card F := card_pos_real F
  have hN_ne : (Fintype.card F : ℝ) ≠ 0 := ne_of_gt hN
  set N : ℝ := (Fintype.card F : ℝ)
  set α : ℝ := (B.card : ℝ) / N
  have hB : (B.card : ℝ) = α * N := by simp only [α]; field_simp
  unfold bbmstKernel
  dsimp only
  split_ifs with hle
  · rw [Finset.sum_const_zero]
    exact div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hδ0)) (by linarith))
  · have hα : δ < α := lt_of_not_ge hle
    have hα_ne : α ≠ 0 := ne_of_gt (lt_trans hδ0 hα)
    have h1d : 0 < 1 - δ := by linarith
    have h1 : (∑ _y ∈ B, ((α - δ) / ((1 - δ) * α)) / N) = (α - δ) / (1 - δ) := by
      rw [Finset.sum_const, nsmul_eq_mul, hB]; field_simp
    change (∑ _y ∈ B, ((α - δ) / ((1 - δ) * α)) / N) ≤ _
    rw [h1]
    rw [div_le_div_iff₀ h1d (mul_pos (mul_pos (by norm_num) hδ0) h1d)]
    nlinarith [sq_nonneg (α - 2 * δ)]

end SingleStep

section DistortStep

variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y] [DecidableEq Y]

/-- Extend a probability measure `μ` on `X` to `X × Y` using the BBMST kernel
    for fiber bad sets `B : X → Finset Y` and threshold `δ`. -/
noncomputable def distortStep (μ : X → ℝ) (B : X → Finset Y) (δ : ℝ) (p : X × Y) : ℝ :=
  μ p.1 * bbmstKernel (B p.1) δ p.2

omit [Fintype X] in
theorem distortStep_nonneg {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (B : X → Finset Y) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (p : X × Y) :
    0 ≤ distortStep μ B δ p :=
  mul_nonneg (hμ p.1) (bbmstKernel_nonneg (B p.1) hδ0 hδ1 p.2)

theorem distortStep_sum_prod {μ : X → ℝ} (B : X → Finset Y) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (g : X → ℝ) :
    ∑ p : X × Y, distortStep μ B δ p * g p.1 = ∑ x : X, μ x * g x := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold distortStep
  calc ∑ y : Y, μ x * bbmstKernel (B x) δ y * g x
      = (μ x * g x) * ∑ y : Y, bbmstKernel (B x) δ y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
    _ = μ x * g x := by rw [bbmstKernel_sum_one (B x) hδ0 hδ1, mul_one]

theorem distortStep_sum_one {μ : X → ℝ} (hsum : ∑ x : X, μ x = 1)
    (B : X → Finset Y) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∑ p : X × Y, distortStep μ B δ p = 1 := by
  have h := distortStep_sum_prod (μ := μ) B hδ0 hδ1 (fun _ => (1 : ℝ))
  simpa [hsum] using h

omit [Fintype X] in
theorem distortStep_sum_fst_set [DecidableEq X] {μ : X → ℝ}
    (B : X → Finset Y) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (A : Finset X) :
    ∑ p ∈ A ×ˢ (Finset.univ : Finset Y), distortStep μ B δ p = ∑ x ∈ A, μ x := by
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold distortStep
  dsimp only
  rw [← Finset.mul_sum, bbmstKernel_sum_one (B x) hδ0 hδ1, mul_one]

omit [Fintype X] in
theorem distortStep_sum_product_le [DecidableEq X] {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (B : X → Finset Y) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (A : Finset X) (C : Finset Y) :
    ∑ p ∈ A ×ˢ C, distortStep μ B δ p ≤
      (∑ x ∈ A, μ x) * ((1 - δ)⁻¹ * ((C.card : ℝ) / (Fintype.card Y : ℝ))) := by
  rw [Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  unfold distortStep
  dsimp only
  rw [← Finset.mul_sum]
  have h1 : ∑ y ∈ C, bbmstKernel (B x) δ y ≤ (C.card : ℝ) * ((1 - δ)⁻¹ / (Fintype.card Y : ℝ)) := by
    calc ∑ y ∈ C, bbmstKernel (B x) δ y
        ≤ ∑ _y ∈ C, ((1 - δ)⁻¹ / (Fintype.card Y : ℝ)) :=
          Finset.sum_le_sum fun y _ => bbmstKernel_le_density (B x) hδ0 hδ1 y
      _ = (C.card : ℝ) * ((1 - δ)⁻¹ / (Fintype.card Y : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc μ x * ∑ y ∈ C, bbmstKernel (B x) δ y
      ≤ μ x * ((C.card : ℝ) * ((1 - δ)⁻¹ / (Fintype.card Y : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 (hμ x)
    _ = μ x * ((1 - δ)⁻¹ * ((C.card : ℝ) / (Fintype.card Y : ℝ))) := by ring

theorem distortStep_bad_le [DecidableEq X] {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (B : X → Finset Y) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∑ p ∈ (Finset.univ : Finset (X × Y)).filter (fun p => p.2 ∈ B p.1), distortStep μ B δ p ≤
      (4 * δ * (1 - δ))⁻¹ * ∑ x : X, μ x * ((B x).card / (Fintype.card Y : ℝ)) ^ 2 := by
  have hrew :
      ∑ p ∈ (Finset.univ : Finset (X × Y)).filter (fun p => p.2 ∈ B p.1), distortStep μ B δ p =
      ∑ x : X, μ x * ∑ y ∈ B x, bbmstKernel (B x) δ y := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    have : ∑ y : Y, (if y ∈ B x then distortStep μ B δ (x, y) else 0) =
           ∑ y ∈ B x, distortStep μ B δ (x, y) := by
      rw [← Finset.sum_filter]
      congr 1; ext y; simp
    simp [distortStep] at this ⊢
  rw [hrew, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have hb := bbmstKernel_bad_mass_le (B x) hδ0 hδ1
  calc μ x * ∑ y ∈ B x, bbmstKernel (B x) δ y
      ≤ μ x * (((B x).card / (Fintype.card Y : ℝ)) ^ 2 / (4 * δ * (1 - δ))) :=
        mul_le_mul_of_nonneg_left hb (hμ x)
    _ = (4 * δ * (1 - δ))⁻¹ * (μ x * ((B x).card / (Fintype.card Y : ℝ)) ^ 2) := by ring

/-- Weighted Cauchy-Schwarz for non-negative `μ` summing to `1`:
    `(∑ x, μ x * (a x + c))` squared version:
    `∑ x, μ x * (a x + c) ^ 2 ≤ (√(∑ x, μ x * (a x)^2) + c) ^ 2` for `0 ≤ c` and `0 ≤ a x`!
    Even cleaner: avoid `√` completely using any upper bound `s ≥ 0` with `∑ μ x (a x)^2 ≤ s^2`! -/
theorem weighted_add_const_sq_le {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hsum : ∑ x : X, μ x = 1)
    {a : X → ℝ} (ha : ∀ x, 0 ≤ a x) {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hbound : ∑ x : X, μ x * (a x) ^ 2 ≤ s ^ 2) :
    ∑ x : X, μ x * (a x + c) ^ 2 ≤ (s + c) ^ 2 := by
  have hcs : (∑ x : X, μ x * a x) ^ 2 ≤ ∑ x : X, μ x * (a x) ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset X)
      (fun x => Real.sqrt (μ x)) (fun x => Real.sqrt (μ x) * a x)
    have hlhs : ∑ x : X, Real.sqrt (μ x) * (Real.sqrt (μ x) * a x) = ∑ x : X, μ x * a x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hμ x)]
    have hr1 : ∑ x : X, (Real.sqrt (μ x)) ^ 2 = 1 := by
      calc ∑ x : X, (Real.sqrt (μ x)) ^ 2 = ∑ x : X, μ x :=
            Finset.sum_congr rfl fun x _ => Real.sq_sqrt (hμ x)
        _ = 1 := hsum
    have hr2 : ∑ x : X, (Real.sqrt (μ x) * a x) ^ 2 = ∑ x : X, μ x * (a x) ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_pow, Real.sq_sqrt (hμ x)]
    rw [hlhs, hr1, one_mul, hr2] at h1
    exact h1
  have hlin : ∑ x : X, μ x * a x ≤ s := by
    have hsq : (∑ x : X, μ x * a x) ^ 2 ≤ s ^ 2 := le_trans hcs hbound
    have hnn : 0 ≤ ∑ x : X, μ x * a x := Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (ha x)
    nlinarith
  have hexp : ∑ x : X, μ x * (a x + c) ^ 2 =
      (∑ x : X, μ x * (a x) ^ 2) + 2 * c * (∑ x : X, μ x * a x) + c ^ 2 := by
    have h1 : ∀ x : X, μ x * (a x + c) ^ 2 = μ x * (a x) ^ 2 + 2 * c * (μ x * a x) + c ^ 2 * μ x := by
      intro x; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_one]
  rw [hexp]
  nlinarith

/-- If a probability measure `μ` assigns strictly less than `1` to a bad subset `Bad`,
    there exists a point outside `Bad`. -/
theorem exists_not_mem_of_prob_lt_one {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {μ : Ω → ℝ} (hsum : ∑ x : Ω, μ x = 1)
    {Bad : Finset Ω} (hlt : ∑ x ∈ Bad, μ x < 1) :
    ∃ x : Ω, x ∉ Bad := by
  by_contra hall
  push Not at hall
  have huniv : Bad = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
  rw [huniv, hsum] at hlt
  exact lt_irrefl 1 hlt

end DistortStep

end Erdos203
