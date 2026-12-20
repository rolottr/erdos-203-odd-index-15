import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Fintype.BigOperators
import Erdos203.Defs

namespace Erdos203

/-- The 2D cell `(ZMod m × ZMod m)` at modulus `m`. -/
abbrev Cell (m : ℕ) : Type := ZMod m × ZMod m

/-- Inductive product torus over a list of distinct prime stages `rs` with exponents `exp`. -/
def Torus (exp : ℕ → ℕ) : List ℕ → Type
  | [] => Unit
  | r :: rs => Torus exp rs × Cell (r ^ exp r)

/-- Product of prime powers `∏ r^exp(r)` over `rs`. -/
def modProd (exp : ℕ → ℕ) : List ℕ → ℕ
  | [] => 1
  | r :: rs => r ^ exp r * modProd exp rs

theorem modProd_pos {exp : ℕ → ℕ} {rs : List ℕ} (hp : ∀ r ∈ rs, 0 < r) :
    0 < modProd exp rs := by
  induction rs with
  | nil => exact Nat.one_pos
  | cons r rs ih =>
    simp only [modProd]
    exact Nat.mul_pos (Nat.pow_pos (hp r (by simp))) (ih fun x hx => hp x (by simp [hx]))

theorem coprime_pow_modProd {exp : ℕ → ℕ} {r : ℕ} {rs : List ℕ}
    (hr : r.Prime) (hnot : r ∉ rs) (hp : ∀ s ∈ rs, s.Prime) :
    Nat.Coprime (r ^ exp r) (modProd exp rs) := by
  induction rs with
  | nil => simp [modProd]
  | cons s rs ih =>
    simp only [modProd]
    have hs : s.Prime := hp s (by simp)
    have hne : r ≠ s := fun h => hnot (by simp [h])
    have hc1 : Nat.Coprime r s := (Nat.coprime_primes hr hs).mpr hne
    have hc_pow : Nat.Coprime (r ^ exp r) (s ^ exp s) := hc1.pow _ _
    have hc_tail : Nat.Coprime (r ^ exp r) (modProd exp rs) :=
      ih (fun h => hnot (by simp [h])) (fun x hx => hp x (by simp [hx]))
    exact hc_pow.mul_right hc_tail

/-- Explicit projection from `Cell m` to `Torus exp rs` sending `(k, l)` to `(k mod r^C, l mod r^C)`
    at each stage `r ∈ rs`! Even simpler than CRT inverse: we map `ℕ × ℕ → Torus exp rs`, and
    prove SURJECTIVITY via `Nat.chineseRemainder`! -/
def projTorus (exp : ℕ → ℕ) : (rs : List ℕ) → ℕ → ℕ → Torus exp rs
  | [], _, _ => ()
  | r :: rs, k, l => (projTorus exp rs k l, ((k : ZMod (r ^ exp r)), (l : ZMod (r ^ exp r))))

theorem dvd_modProd_of_mem {exp : ℕ → ℕ} {s : ℕ} {rs : List ℕ} (hs : s ∈ rs) :
    s ^ exp s ∣ modProd exp rs := by
  induction rs with
  | nil => simp at hs
  | cons t ts ih =>
    simp only [List.mem_cons] at hs
    simp only [modProd]
    rcases hs with rfl | hts
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih hts) _

theorem projTorus_congr {exp : ℕ → ℕ} {rs : List ℕ} {k1 l1 k2 l2 : ℕ}
    (hk : ∀ s ∈ rs, (k1 : ZMod (s ^ exp s)) = (k2 : ZMod (s ^ exp s)))
    (hl : ∀ s ∈ rs, (l1 : ZMod (s ^ exp s)) = (l2 : ZMod (s ^ exp s))) :
    projTorus exp rs k1 l1 = projTorus exp rs k2 l2 := by
  induction rs with
  | nil => rfl
  | cons t ts ih =>
    simp only [projTorus]
    exact Prod.ext
      (ih (fun s hs => hk s (by simp [hs])) (fun s hs => hl s (by simp [hs])))
      (Prod.ext (hk t (by simp)) (hl t (by simp)))

/-- Surjectivity of `projTorus`: every point of `Torus exp rs` lifts to `(k, l) : ℕ × ℕ`
    with `k % 4 = 1` and `l % 4 = 1` whenever every `r ∈ rs` is an odd prime! -/
theorem exists_lift_odd_primes {exp : ℕ → ℕ} {rs : List ℕ}
    (hnd : rs.Nodup) (hp : ∀ r ∈ rs, r.Prime ∧ 2 < r) (x : Torus exp rs) :
    ∃ k l : ℕ, projTorus exp rs k l = x ∧ k % 4 = 1 ∧ l % 4 = 1 := by
  induction rs with
  | nil =>
    refine ⟨1, 1, rfl, by decide, by decide⟩
  | cons r rs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
    have hr : r.Prime ∧ 2 < r := hp r (by simp)
    have hps : ∀ s ∈ rs, s.Prime ∧ 2 < s := fun s hs => hp s (by simp [hs])
    rcases x with ⟨x_rest, ⟨u, v⟩⟩
    rcases ih hnd' hps x_rest with ⟨k0, l0, hk0_proj, hk0_4, hl0_4⟩
    have hpos_r : 0 < r ^ exp r := Nat.pow_pos (by omega)
    have : NeZero (r ^ exp r) := ⟨Nat.ne_of_gt hpos_r⟩
    have hc_mod : Nat.Coprime (r ^ exp r) (modProd exp rs) :=
      coprime_pow_modProd hr.1 hnot (fun s hs => (hps s hs).1)
    have hc_4 : Nat.Coprime (r ^ exp r) 4 := by
      have hodd : Nat.Coprime r 2 := (Nat.coprime_primes hr.1 Nat.prime_two).mpr (by omega)
      have : Nat.Coprime (r ^ exp r) (2 ^ 2) := hodd.pow _ _
      simpa using this
    have hc_all : Nat.Coprime (r ^ exp r) (4 * modProd exp rs) := hc_4.mul_right hc_mod
    let resK := Nat.chineseRemainder hc_all u.val k0
    let resL := Nat.chineseRemainder hc_all v.val l0
    refine ⟨resK.val, resL.val, ?_, ?_, ?_⟩
    · simp only [projTorus]
      apply Prod.ext
      · rw [← hk0_proj]
        refine projTorus_congr ?_ ?_
        · intro s hs
          have hdvd : s ^ exp s ∣ 4 * modProd exp rs := dvd_mul_of_dvd_right (dvd_modProd_of_mem hs) 4
          exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (resK.property.2.of_dvd hdvd)
        · intro s hs
          have hdvd : s ^ exp s ∣ 4 * modProd exp rs := dvd_mul_of_dvd_right (dvd_modProd_of_mem hs) 4
          exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (resL.property.2.of_dvd hdvd)
      · have hku : (resK.val : ZMod (r ^ exp r)) = u := by
          have h1 := (ZMod.natCast_eq_natCast_iff _ _ (r ^ exp r)).mpr resK.property.1
          rwa [ZMod.natCast_zmod_val] at h1
        have hlv : (resL.val : ZMod (r ^ exp r)) = v := by
          have h1 := (ZMod.natCast_eq_natCast_iff _ _ (r ^ exp r)).mpr resL.property.1
          rwa [ZMod.natCast_zmod_val] at h1
        exact Prod.ext hku hlv
    · have h4 : resK.val % 4 = k0 % 4 := resK.property.2.of_dvd (dvd_mul_right 4 _)
      exact h4.trans hk0_4
    · have h4 : resL.val % 4 = l0 % 4 := resL.property.2.of_dvd (dvd_mul_right 4 _)
      exact h4.trans hl0_4

/-- Primary slice of prime `p` at prime coordinate `r` (modulus `r ^ C`):
    all `(u, v) ∈ ZMod (r^C) × ZMod (r^C)` matching `((2^mr)^u * (3^mr)^v = c^mr)` in `ZMod p`,
    where `er = r^(v_r(jointOrder p))` and `mr = jointOrder p / er`. -/
noncomputable def primeSlice (p : ℕ) (c : ZMod p) (r C : ℕ) [NeZero (r ^ C)] : Finset (Cell (r ^ C)) :=
  let e := jointOrder p
  let er := r ^ (e.factorization r)
  let mr := e / er
  Finset.univ.filter fun xy : Cell (r ^ C) =>
    ((2 : ZMod p) ^ mr) ^ xy.1.val * ((3 : ZMod p) ^ mr) ^ xy.2.val = c ^ mr

/-- If `(2 : ZMod p)^k * (3 : ZMod p)^l = c`, then `(k mod r^C, l mod r^C) ∈ primeSlice p c r C`
    whenever `e.factorization r ≤ C`. -/
theorem mem_primeSlice_of_hit {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (c : ZMod p)
    {r C : ℕ} (_hr : r.Prime) (hC : (jointOrder p).factorization r ≤ C) [NeZero (r ^ C)]
    {k l : ℕ} (hhit : (2 : ZMod p) ^ k * (3 : ZMod p) ^ l = c) :
    ((k : ZMod (r ^ C)), (l : ZMod (r ^ C))) ∈ primeSlice p c r C := by
  unfold primeSlice
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  set e := jointOrder p
  set a := e.factorization r
  set er := r ^ a
  set mr := e / er
  have he_pos : 0 < e := jointOrder_pos hp hp3
  have her_dvd : er ∣ e := Nat.ordProj_dvd e r
  have hem : er * mr = e := Nat.mul_div_cancel' her_dvd
  have h2_er : ((2 : ZMod p) ^ mr) ^ er = 1 := by
    rw [← pow_mul, mul_comm, hem]
    exact pow_jointOrder_two_eq_one p
  have h3_er : ((3 : ZMod p) ^ mr) ^ er = 1 := by
    rw [← pow_mul, mul_comm, hem]
    exact pow_jointOrder_three_eq_one p
  have hpow_dvd : er ∣ r ^ C := Nat.pow_dvd_pow r hC
  have h2_rC : ((2 : ZMod p) ^ mr) ^ (r ^ C) = 1 := by
    rcases hpow_dvd with ⟨t, ht⟩; rw [ht, pow_mul, h2_er, one_pow]
  have h3_rC : ((3 : ZMod p) ^ mr) ^ (r ^ C) = 1 := by
    rcases hpow_dvd with ⟨t, ht⟩; rw [ht, pow_mul, h3_er, one_pow]
  have hk_eq : ((2 : ZMod p) ^ mr) ^ (k : ZMod (r ^ C)).val = ((2 : ZMod p) ^ mr) ^ k := by
    rw [ZMod.val_natCast]
    have hq : k = k % r ^ C + r ^ C * (k / r ^ C) := by
      have := Nat.div_add_mod k (r ^ C); omega
    conv_rhs => rw [hq, pow_add, pow_mul, h2_rC, one_pow, mul_one]
  have hl_eq : ((3 : ZMod p) ^ mr) ^ (l : ZMod (r ^ C)).val = ((3 : ZMod p) ^ mr) ^ l := by
    rw [ZMod.val_natCast]
    have hq : l = l % r ^ C + r ^ C * (l / r ^ C) := by
      have := Nat.div_add_mod l (r ^ C); omega
    conv_rhs => rw [hq, pow_add, pow_mul, h3_rC, one_pow, mul_one]
  rw [hk_eq, hl_eq, ← pow_mul, ← pow_mul, mul_comm mr k, mul_comm mr l, pow_mul, pow_mul,
      ← mul_pow, hhit]

/-- Exact cardinality upper bound for `primeSlice`:
    `((primeSlice p c r C).card : ℝ) / Fintype.card (Cell (r ^ C)) ≤ (r ^ (v_r(jointOrder p)) : ℝ)⁻¹`!
    Proof uses ONLY Lagrange's theorem + First Isomorphism Theorem (zero discrete logs!). -/
theorem primeSlice_card_le {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (c : ZMod p)
    {r C : ℕ} (hr : r.Prime) (hC : (jointOrder p).factorization r ≤ C) [NeZero (r ^ C)] :
    ((primeSlice p c r C).card : ℝ) / (Fintype.card (Cell (r ^ C)) : ℝ) ≤
      ((r ^ ((jointOrder p).factorization r) : ℕ) : ℝ)⁻¹ := by
  have hpos_rC : 0 < r ^ C := Nat.pow_pos hr.pos
  set e := jointOrder p
  set a := e.factorization r
  set er := r ^ a
  set mr := e / er
  have he_pos : 0 < e := jointOrder_pos hp hp3
  have her_pos : 0 < er := Nat.pow_pos hr.pos
  have her_dvd : er ∣ e := Nat.ordProj_dvd e r
  have hem : er * mr = e := Nat.mul_div_cancel' her_dvd
  have hcard_pos : (0 : ℝ) < (Fintype.card (Cell (r ^ C)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  -- If the slice is empty, LHS = 0 ≤ RHS trivially!
  by_cases hemp : (primeSlice p c r C).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp]
    simp only [Finset.card_empty, Nat.cast_zero, zero_div]
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  -- If a = 0, er = 1, and card ≤ Fintype.card trivially!
  by_cases ha0 : a = 0
  · have her1 : er = 1 := by simp [er, ha0]
    change _ ≤ ((er : ℕ) : ℝ)⁻¹
    rw [her1]
    simp only [Nat.cast_one, inv_one]
    rw [div_le_one hcard_pos]
    exact_mod_cast Finset.card_le_univ _
  have hC1 : 1 ≤ C := by omega
  have hrC_gt1 : 1 < r ^ C := lt_of_lt_of_le hr.one_lt (by
    simpa [pow_one] using Nat.pow_le_pow_right hr.pos hC1)
  have hval1 : (1 : ZMod (r ^ C)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hrC_gt1]
  have : Fact p.Prime := ⟨hp⟩
  let u2 : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) (two_ne_zero_zmod hp3)
  let u3 : (ZMod p)ˣ := Units.mk0 (3 : ZMod p) (three_ne_zero_zmod hp3)
  have h2_er : (u2 ^ mr) ^ er = 1 := by
    ext; simp only [Units.val_pow_eq_pow_val, Units.val_one, u2, Units.val_mk0]
    rw [← pow_mul, mul_comm, hem]; exact pow_jointOrder_two_eq_one p
  have h3_er : (u3 ^ mr) ^ er = 1 := by
    ext; simp only [Units.val_pow_eq_pow_val, Units.val_one, u3, Units.val_mk0]
    rw [← pow_mul, mul_comm, hem]; exact pow_jointOrder_three_eq_one p
  have h2_rC : (u2 ^ mr) ^ (r ^ C) = 1 := by
    rcases Nat.pow_dvd_pow r hC with ⟨t, ht⟩
    rw [ht, pow_mul, h2_er, one_pow]
  have h3_rC : (u3 ^ mr) ^ (r ^ C) = 1 := by
    rcases Nat.pow_dvd_pow r hC with ⟨t, ht⟩
    rw [ht, pow_mul, h3_er, one_pow]
  let f2 : Multiplicative (ZMod (r ^ C)) →* (ZMod p)ˣ :=
    { toFun := fun x => (u2 ^ mr) ^ (Multiplicative.toAdd x).val
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [toAdd_mul, ZMod.val_add]
        rw [← pow_add]
        set s := (Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val
        have hq : s = s % r ^ C + r ^ C * (s / r ^ C) := by
          have := Nat.div_add_mod s (r ^ C); omega
        conv_rhs => rw [hq, pow_add, pow_mul, h2_rC, one_pow, mul_one] }
  let f3 : Multiplicative (ZMod (r ^ C)) →* (ZMod p)ˣ :=
    { toFun := fun x => (u3 ^ mr) ^ (Multiplicative.toAdd x).val
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [toAdd_mul, ZMod.val_add]
        rw [← pow_add]
        set s := (Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val
        have hq : s = s % r ^ C + r ^ C * (s / r ^ C) := by
          have := Nat.div_add_mod s (r ^ C); omega
        conv_rhs => rw [hq, pow_add, pow_mul, h3_rC, one_pow, mul_one] }
  let ψ : (Multiplicative (ZMod (r ^ C)) × Multiplicative (ZMod (r ^ C))) →* (ZMod p)ˣ :=
    f2.coprod f3
  have hcop : Nat.Coprime er mr := by
    have hndvd : ¬ r ∣ mr := Nat.not_dvd_ordCompl hr (Nat.ne_of_gt he_pos)
    exact (hr.coprime_iff_not_dvd.mpr hndvd).pow_left a
  have her_dvd_or : er ∣ orderOf (2 : ZMod p) ∨ er ∣ orderOf (3 : ZMod p) := by
    have hfac_lcm : (Nat.lcm (orderOf (2 : ZMod p)) (orderOf (3 : ZMod p))).factorization r =
        max ((orderOf (2 : ZMod p)).factorization r) ((orderOf (3 : ZMod p)).factorization r) := by
      exact Nat.factorization_lcm (Nat.ne_of_gt (orderOf_two_pos hp hp3))
        (Nat.ne_of_gt (orderOf_three_pos hp hp3)) ▸ rfl
    have hle_max : a ≤ max ((orderOf (2 : ZMod p)).factorization r)
        ((orderOf (3 : ZMod p)).factorization r) := by
      simp only [a, e, jointOrder, hfac_lcm, le_refl]
    rcases le_max_iff.mp hle_max with hle2 | hle3
    · left
      exact dvd_trans (Nat.pow_dvd_pow r hle2) (Nat.ordProj_dvd _ r)
    · right
      exact dvd_trans (Nat.pow_dvd_pow r hle3) (Nat.ordProj_dvd _ r)
  have her_dvd_range : er ∣ Nat.card ψ.range := by
    rcases her_dvd_or with hd2 | hd3
    · have hord_u2 : orderOf u2 = orderOf (2 : ZMod p) := by
        simpa [u2] using (orderOf_units (y := u2)).symm
      have hmem : u2 ^ mr ∈ ψ.range := by
        refine ⟨(Multiplicative.ofAdd (1 : ZMod (r ^ C)), 1), ?_⟩
        simp only [ψ, f2, f3, MonoidHom.coprod_apply, MonoidHom.coe_mk, OneHom.coe_mk,
                   toAdd_ofAdd, toAdd_one, ZMod.val_zero, pow_zero, mul_one, hval1, pow_one]
      have hord_pow : orderOf (u2 ^ mr) = orderOf u2 / Nat.gcd (orderOf u2) mr := orderOf_pow (n := mr) u2
      have hd_ord : er ∣ orderOf (u2 ^ mr) := by
        rw [hord_pow, hord_u2]
        have hcop_g : Nat.Coprime er (Nat.gcd (orderOf (2 : ZMod p)) mr) :=
          hcop.coprime_dvd_right (Nat.gcd_dvd_right _ _)
        have hmul_dvd : er ∣ (orderOf (2 : ZMod p) / Nat.gcd (orderOf (2 : ZMod p)) mr) *
            Nat.gcd (orderOf (2 : ZMod p)) mr := by
          rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]; exact hd2
        exact hcop_g.dvd_of_dvd_mul_right hmul_dvd
      have hord_sub : orderOf (⟨u2 ^ mr, hmem⟩ : ψ.range) = orderOf (u2 ^ mr) :=
        Subgroup.orderOf_mk (H := ψ.range) (u2 ^ mr) hmem
      have hlag : orderOf (⟨u2 ^ mr, hmem⟩ : ψ.range) ∣ Nat.card ψ.range := orderOf_dvd_natCard _
      rw [hord_sub] at hlag
      exact dvd_trans hd_ord hlag
    · have hord_u3 : orderOf u3 = orderOf (3 : ZMod p) := by
        simpa [u3] using (orderOf_units (y := u3)).symm
      have hmem : u3 ^ mr ∈ ψ.range := by
        refine ⟨(1, Multiplicative.ofAdd (1 : ZMod (r ^ C))), ?_⟩
        simp only [ψ, f2, f3, MonoidHom.coprod_apply, MonoidHom.coe_mk, OneHom.coe_mk,
                   toAdd_ofAdd, toAdd_one, ZMod.val_zero, pow_zero, one_mul, hval1, pow_one]
      have hord_pow : orderOf (u3 ^ mr) = orderOf u3 / Nat.gcd (orderOf u3) mr := orderOf_pow (n := mr) u3
      have hd_ord : er ∣ orderOf (u3 ^ mr) := by
        rw [hord_pow, hord_u3]
        have hcop_g : Nat.Coprime er (Nat.gcd (orderOf (3 : ZMod p)) mr) :=
          hcop.coprime_dvd_right (Nat.gcd_dvd_right _ _)
        have hmul_dvd : er ∣ (orderOf (3 : ZMod p) / Nat.gcd (orderOf (3 : ZMod p)) mr) *
            Nat.gcd (orderOf (3 : ZMod p)) mr := by
          rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]; exact hd3
        exact hcop_g.dvd_of_dvd_mul_right hmul_dvd
      have hord_sub : orderOf (⟨u3 ^ mr, hmem⟩ : ψ.range) = orderOf (u3 ^ mr) :=
        Subgroup.orderOf_mk (H := ψ.range) (u3 ^ mr) hmem
      have hlag : orderOf (⟨u3 ^ mr, hmem⟩ : ψ.range) ∣ Nat.card ψ.range := orderOf_dvd_natCard _
      rw [hord_sub] at hlag
      exact dvd_trans hd_ord hlag
  rcases hemp with ⟨xy0, hxy0⟩
  let g0 : Multiplicative (ZMod (r ^ C)) × Multiplicative (ZMod (r ^ C)) :=
    (Multiplicative.ofAdd xy0.1, Multiplicative.ofAdd xy0.2)
  have hcard_le_ker : (primeSlice p c r C).card ≤ Nat.card ψ.ker := by
    let emb : Cell (r ^ C) → (Multiplicative (ZMod (r ^ C)) × Multiplicative (ZMod (r ^ C))) :=
      fun xy => (Multiplicative.ofAdd xy.1, Multiplicative.ofAdd xy.2) * g0⁻¹
    have hinj : Function.Injective emb := by
      intro x1 x2 h
      have h' : (Multiplicative.ofAdd x1.1, Multiplicative.ofAdd x1.2) =
                (Multiplicative.ofAdd x2.1, Multiplicative.ofAdd x2.2) := mul_right_cancel h
      exact Prod.ext (Multiplicative.ofAdd.injective (congrArg Prod.fst h'))
        (Multiplicative.ofAdd.injective (congrArg Prod.snd h'))
    have hmaps : ∀ xy ∈ primeSlice p c r C, emb xy ∈ ψ.ker := by
      intro xy hxy
      rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
      apply Units.ext
      have h1 : ((ψ (Multiplicative.ofAdd xy.1, Multiplicative.ofAdd xy.2) : (ZMod p)ˣ) : ZMod p) = c ^ mr := by
        simp only [primeSlice, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
        simpa [ψ, f2, f3, u2, u3] using hxy
      have h0 : ((ψ g0 : (ZMod p)ˣ) : ZMod p) = c ^ mr := by
        simp only [primeSlice, Finset.mem_filter, Finset.mem_univ, true_and] at hxy0
        simpa [ψ, f2, f3, u2, u3, g0] using hxy0
      rw [h1, h0]
    have : Fintype ψ.ker := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    let img := (primeSlice p c r C).image emb
    have hcard_img : img.card = (primeSlice p c r C).card := Finset.card_image_of_injective _ hinj
    rw [← hcard_img]
    let f_sub : {z // z ∈ img} → ψ.ker := fun z =>
      ⟨z.1, by
        rcases Finset.mem_image.mp z.2 with ⟨xy, hxy, hEq⟩
        rw [← hEq]
        exact hmaps xy hxy⟩
    have hf_inj : Function.Injective f_sub := by
      intro x1 x2 hab
      have hval : (f_sub x1).1 = (f_sub x2).1 := congrArg Subtype.val hab
      exact Subtype.ext hval
    have hle := Fintype.card_le_of_injective f_sub hf_inj
    simpa [Fintype.card_coe] using hle
  -- First Isomorphism Theorem: `Nat.card ψ.ker * Nat.card ψ.range = Fintype.card (Cell (r^C))`
  have hiso : Nat.card ψ.ker * Nat.card ψ.range = Fintype.card (Cell (r ^ C)) := by
    have h1 := Subgroup.card_mul_index ψ.ker
    have h2 : ψ.ker.index = Nat.card ψ.range := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv
    rw [h2] at h1
    simpa [Nat.card_eq_fintype_card, Cell] using h1
  have hrange_pos : 0 < Nat.card ψ.range := Nat.card_pos
  have her_le_range : er ≤ Nat.card ψ.range := Nat.le_of_dvd hrange_pos her_dvd_range
  have hmul_le : (primeSlice p c r C).card * er ≤ Fintype.card (Cell (r ^ C)) := by
    calc (primeSlice p c r C).card * er
        ≤ Nat.card ψ.ker * Nat.card ψ.range := Nat.mul_le_mul hcard_le_ker her_le_range
      _ = Fintype.card (Cell (r ^ C)) := hiso
  rw [div_le_iff₀ hcard_pos, ← div_eq_inv_mul, le_div_iff₀ (Nat.cast_pos.mpr her_pos)]
  exact_mod_cast hmul_le

end Erdos203
