import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

namespace Erdos203

/-- Joint multiplicative order `e_p = lcm(ord_p(2), ord_p(3))` in `(ZMod p)ˣ`. -/
noncomputable def jointOrder (p : ℕ) : ℕ :=
  Nat.lcm (orderOf (2 : ZMod p)) (orderOf (3 : ZMod p))

/-- Subgroup index `i_p = (p - 1) / e_p` of `⟨2, 3⟩ ≤ (ZMod p)ˣ`. -/
noncomputable def subgroupIndex (p : ℕ) : ℕ :=
  (p - 1) / jointOrder p

/-- Unique admissible index `i ∈ {2, 8, 10, 14}` for an odd joint order `e` with `i ≤ 15`,
    or `0` when no index `≤ 15` is admissible (namely `3 ∤ e` and `e % 12 = 1`). -/
def candIndex (e : ℕ) : ℕ :=
  if e % 3 = 0 then 8
  else if e % 12 = 11 then 2
  else if e % 12 = 7 then 10
  else if e % 12 = 5 then 14
  else 0

/-- Fuel-bounded structural binary modular exponentiation for fast pure-kernel `decide`
    (zero `WellFounded.fix`, zero `native_decide`). -/
def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e == 0 then 1 % m
    else
      let h := powModFuel fuel a (e / 2) m
      let sq := (h * h) % m
      if e % 2 == 0 then sq else (sq * (a % m)) % m

/-- Binary modular exponentiation for exponents `< 2 ^ 32`. -/
def powMod (a e m : ℕ) : ℕ := powModFuel 32 a e m

theorem powModFuel_eq : ∀ (fuel a e m : ℕ), e < 2 ^ fuel → powModFuel fuel a e m = a ^ e % m
  | 0, a, e, m, hlt => by
    have he0 : e = 0 := by simp at hlt; omega
    subst he0; simp [powModFuel]
  | fuel + 1, a, e, m, hlt => by
    unfold powModFuel
    by_cases he0 : e = 0
    · subst he0; simp
    · have hbeq0 : (e == 0) = false := beq_false_of_ne he0
      simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
      have hlt2 : e / 2 < 2 ^ fuel := by rw [pow_succ] at hlt; omega
      rw [powModFuel_eq fuel a (e / 2) m hlt2]
      have hsq : (a ^ (e / 2) % m * (a ^ (e / 2) % m)) % m = a ^ (2 * (e / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, show e / 2 + e / 2 = 2 * (e / 2) by omega]
      by_cases hev : e % 2 = 0
      · have hbeq2 : (e % 2 == 0) = true := beq_iff_eq.mpr hev
        simp only [hbeq2, ↓reduceIte]
        rw [hsq, show 2 * (e / 2) = e by omega]
      · have hbeq2 : (e % 2 == 0) = false := beq_false_of_ne hev
        simp only [hbeq2, Bool.false_eq_true, ↓reduceIte]
        rw [hsq, Nat.mod_mul_mod, Nat.mul_mod, Nat.mod_mod,
            ← Nat.mul_mod, ← pow_succ, show 2 * (e / 2) + 1 = e by omega]

theorem powMod_eq {a e m : ℕ} (hlt : e < 2 ^ 32) : powMod a e m = a ^ e % m :=
  powModFuel_eq 32 a e m hlt

theorem two_ne_zero_zmod {p : ℕ} (hp3 : 3 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

theorem three_ne_zero_zmod {p : ℕ} (hp3 : 3 < p) : (3 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
  have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  omega

theorem orderOf_two_dvd_sub_one {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    orderOf (2 : ZMod p) ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (two_ne_zero_zmod hp3))

theorem orderOf_three_dvd_sub_one {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    orderOf (3 : ZMod p) ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (three_ne_zero_zmod hp3))

theorem jointOrder_dvd_sub_one {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    jointOrder p ∣ p - 1 :=
  Nat.lcm_dvd (orderOf_two_dvd_sub_one hp hp3) (orderOf_three_dvd_sub_one hp hp3)

theorem orderOf_two_pos {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    0 < orderOf (2 : ZMod p) := by
  have hd := orderOf_two_dvd_sub_one hp hp3
  exact Nat.pos_of_dvd_of_pos hd (by omega)

theorem orderOf_three_pos {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    0 < orderOf (3 : ZMod p) := by
  have hd := orderOf_three_dvd_sub_one hp hp3
  exact Nat.pos_of_dvd_of_pos hd (by omega)

theorem jointOrder_pos {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : 0 < jointOrder p :=
  Nat.pos_of_dvd_of_pos (jointOrder_dvd_sub_one hp hp3) (by omega)

theorem jointOrder_gt_one {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : 1 < jointOrder p := by
  have hne : (2 : ZMod p) ≠ 1 := by
    intro h
    have h1 : ((1 : ℕ) : ZMod p) = 0 := by
      have h2 : (2 : ZMod p) - 1 = 0 := sub_eq_zero.mpr h
      have h3 : (2 : ZMod p) - 1 = (1 : ZMod p) := by ring
      simpa [h3] using h2
    have hd : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp h1
    have : p ≤ 1 := Nat.le_of_dvd (by decide) hd
    omega
  have ho2 : 1 < orderOf (2 : ZMod p) := by
    have hpos := orderOf_two_pos hp hp3
    by_contra hle
    have h1 : orderOf (2 : ZMod p) = 1 := by omega
    exact hne (by simpa [h1] using pow_orderOf_eq_one (2 : ZMod p))
  have hdvd : orderOf (2 : ZMod p) ∣ jointOrder p := Nat.dvd_lcm_left _ _
  have hle : orderOf (2 : ZMod p) ≤ jointOrder p := Nat.le_of_dvd (jointOrder_pos hp hp3) hdvd
  omega

theorem subgroupIndex_mul_jointOrder {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    subgroupIndex p * jointOrder p = p - 1 :=
  Nat.div_mul_cancel (jointOrder_dvd_sub_one hp hp3)

theorem subgroupIndex_pos {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : 0 < subgroupIndex p := by
  have hmul := subgroupIndex_mul_jointOrder hp hp3
  by_contra h0
  have hzero : subgroupIndex p = 0 := by omega
  rw [hzero, zero_mul] at hmul
  omega

theorem pow_jointOrder_two_eq_one (p : ℕ) :
    (2 : ZMod p) ^ jointOrder p = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left _ _)

theorem pow_jointOrder_three_eq_one (p : ℕ) :
    (3 : ZMod p) ^ jointOrder p = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _)

theorem isSquare_of_pow_odd_eq_one {α : Type*} [CommMonoid α] {a : α} {e : ℕ}
    (hodd : Odd e) (hpow : a ^ e = 1) : IsSquare a := by
  rcases hodd with ⟨t, rfl⟩
  refine ⟨a ^ (t + 1), ?_⟩
  rw [← pow_add, show (t + 1) + (t + 1) = (2 * t + 1) + 1 by omega, pow_succ, hpow, one_mul]

theorem isSquare_two_of_odd_jointOrder {p : ℕ} (hodd : Odd (jointOrder p)) :
    IsSquare (2 : ZMod p) :=
  isSquare_of_pow_odd_eq_one hodd (pow_jointOrder_two_eq_one p)

theorem isSquare_three_of_odd_jointOrder {p : ℕ} (hodd : Odd (jointOrder p)) :
    IsSquare (3 : ZMod p) :=
  isSquare_of_pow_odd_eq_one hodd (pow_jointOrder_three_eq_one p)

private theorem zmod3_two_not_sq : ∀ r : ZMod 3, ((2 : ℤ) : ZMod 3) ≠ r * r := by
  intro r h
  fin_cases r <;> cases h

theorem mod_twelve_of_isSquare_three {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hsq : IsSquare (3 : ZMod p)) : p % 12 = 1 ∨ p % 12 = 11 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp_odd : p % 2 = 1 := by
    have := hp.eq_two_or_odd
    omega
  have h3ne : (3 : ZMod p) ≠ 0 := three_ne_zero_zmod hp3
  have hleg_ne : legendreSym p 3 ≠ -1 := by
    intro h
    exact ((legendreSym.eq_neg_one_iff p).mp h) (by simpa using hsq)
  have hleg1 : legendreSym p 3 = 1 := by
    have hnz : ((3 : ℤ) : ZMod p) ≠ 0 := by simpa using h3ne
    by_contra hne1
    exact hleg_ne ((legendreSym.eq_neg_one_iff_not_one p hnz).mpr hne1)
  have hmod3_ne0 : p % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hp).mp hd with h1 | h2 <;> omega
  have hnot_sq2_3 : ¬ IsSquare ((2 : ℤ) : ZMod 3) := by
    rintro ⟨r, hr⟩
    exact zmod3_two_not_sq r hr
  have hleg32 : legendreSym 3 2 = -1 := (legendreSym.eq_neg_one_iff 3).mpr hnot_sq2_3
  have hleg31 : legendreSym 3 1 = 1 := by simp
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hp4 with hp4_1 | hp4_3
  · have hrec := legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 3) hp4_1 (by decide)
    have h3p : legendreSym 3 p = 1 := by
      have : legendreSym p (3 : ℕ) = 1 := by simpa using hleg1
      rw [hrec, this]
    have hmod3 : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hmod3 with hm1 | hm2
    · left; omega
    · exfalso
      have heq3 : legendreSym 3 p = legendreSym 3 2 := by
        rw [legendreSym.mod 3 p, legendreSym.mod 3 2]
        have h1 : (p : ℤ) % (3 : ℕ) = 2 := by omega
        rw [h1]; norm_num
      rw [h3p, hleg32] at heq3
      norm_num at heq3
  · have hrec := legendreSym.quadratic_reciprocity_three_mod_four (p := p) (q := 3) hp4_3 (by decide)
    have h3p : legendreSym 3 p = -1 := by
      have : legendreSym p (3 : ℕ) = 1 := by simpa using hleg1
      rw [hrec, this]
    have hmod3 : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hmod3 with hm1 | hm2
    · exfalso
      have heq3 : legendreSym 3 p = legendreSym 3 1 := by
        rw [legendreSym.mod 3 p, legendreSym.mod 3 1]
        have h1 : (p : ℤ) % (3 : ℕ) = 1 := by omega
        rw [h1]; norm_num
      rw [h3p, hleg31] at heq3
      norm_num at heq3
    · right; omega

theorem mod_24_of_odd_jointOrder {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hodd : Odd (jointOrder p)) : p % 24 = 1 ∨ p % 24 = 23 := by
  have : Fact p.Prime := ⟨hp⟩
  have h8 : p % 8 = 1 ∨ p % 8 = 7 :=
    (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).mp (isSquare_two_of_odd_jointOrder hodd)
  have h12 : p % 12 = 1 ∨ p % 12 = 11 :=
    mod_twelve_of_isSquare_three hp hp3 (isSquare_three_of_odd_jointOrder hodd)
  omega

/-- Complete classification of odd-order primes with subgroup index `≤ 15`:
    `candIndex (jointOrder p) ≠ 0` and `p = candIndex (jointOrder p) * jointOrder p + 1`. -/
theorem odd_order_index_le_15_candIndex {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hodd : Odd (jointOrder p)) (hidx : subgroupIndex p ≤ 15) :
    candIndex (jointOrder p) ≠ 0 ∧ p = candIndex (jointOrder p) * jointOrder p + 1 := by
  generalize he_def : jointOrder p = e
  generalize hi_def : subgroupIndex p = i
  have hmul : i * e = p - 1 := by rw [← he_def, ← hi_def]; exact subgroupIndex_mul_jointOrder hp hp3
  have hp_eq : p = i * e + 1 := by omega
  have h24 : p % 24 = 1 ∨ p % 24 = 23 := mod_24_of_odd_jointOrder hp hp3 hodd
  have hi_pos : 0 < i := by rw [← hi_def]; exact subgroupIndex_pos hp hp3
  have hi_le : i ≤ 15 := by rw [← hi_def]; exact hidx
  have he_odd : e % 2 = 1 := by rw [← he_def]; rcases hodd with ⟨t, ht⟩; omega
  have hp_odd : p % 2 = 1 := by omega
  have hi_even : i % 2 = 0 := by
    have hmul_mod : (i * e) % 2 = 0 := by omega
    rw [Nat.mul_mod, he_odd, mul_one, Nat.mod_mod] at hmul_mod
    exact hmul_mod
  have hi_cases : i = 2 ∨ i = 4 ∨ i = 6 ∨ i = 8 ∨ i = 10 ∨ i = 12 ∨ i = 14 := by omega
  rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he12 : e % 12 = 11 := by omega
    have he3 : e % 3 ≠ 0 := by omega
    simp [candIndex, he3, he12, hp_eq]
  · omega
  · omega
  · have he3 : e % 3 = 0 := by omega
    simp [candIndex, he3, hp_eq]
  · have he12 : e % 12 = 7 := by omega
    have he3 : e % 3 ≠ 0 := by omega
    simp [candIndex, he3, he12, hp_eq]
  · omega
  · have he12 : e % 12 = 5 := by omega
    have he3 : e % 3 ≠ 0 := by omega
    simp [candIndex, he3, he12, hp_eq]

/-- Injectivity of `p ↦ jointOrder p` on odd-order primes with `i_p ≤ 15`! -/
theorem eq_of_jointOrder_eq_of_odd_index_le_15 {p₁ p₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₁3 : 3 < p₁) (hodd₁ : Odd (jointOrder p₁)) (hidx₁ : subgroupIndex p₁ ≤ 15)
    (hp₂ : p₂.Prime) (hp₂3 : 3 < p₂) (hodd₂ : Odd (jointOrder p₂)) (hidx₂ : subgroupIndex p₂ ≤ 15)
    (heq : jointOrder p₁ = jointOrder p₂) : p₁ = p₂ := by
  have h1 := (odd_order_index_le_15_candIndex hp₁ hp₁3 hodd₁ hidx₁).2
  have h2 := (odd_order_index_le_15_candIndex hp₂ hp₂3 hodd₂ hidx₂).2
  rw [h1, h2, heq]

/-- Witness certifying that an odd integer `e > 1` CANNOT be `jointOrder p` for any
    prime `p > 3` with `Odd (jointOrder p)` and `subgroupIndex p ≤ 15`. -/
inductive ExclWit : Type
  | mod12Eq1 : ExclWit
  | comp (d : ℕ) : ExclWit
  | notDiv (b : ℕ) : ExclWit
  | subord (r : ℕ) : ExclWit
  deriving DecidableEq, Repr

/-- Pure-kernel Boolean checker for `ExclWit`. -/
def checkExclWit (e : ℕ) (w : ExclWit) : Bool :=
  let idx := candIndex e
  match w with
  | .mod12Eq1 => idx == 0
  | .comp d =>
    let p := idx * e + 1
    idx != 0 && 2 <= d && d < p && p % d == 0
  | .notDiv b =>
    let p := idx * e + 1
    idx != 0 && e < 4294967296 && (b == 2 || b == 3) && powMod b e p != 1 % p
  | .subord r =>
    let p := idx * e + 1
    idx != 0 && e < 4294967296 && 1 < r && e % r == 0 &&
      powMod 2 (e / r) p == 1 % p && powMod 3 (e / r) p == 1 % p

theorem not_valid_of_checkExclWit {e : ℕ} {w : ExclWit}
    (he1 : 1 < e) (hw : checkExclWit e w = true)
    {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hodd : Odd (jointOrder p))
    (hidx : subgroupIndex p ≤ 15) : jointOrder p ≠ e := by
  intro heq
  have ⟨hidx_ne, hp_eq⟩ := odd_order_index_le_15_candIndex hp hp3 hodd hidx
  rw [heq] at hidx_ne hp_eq
  cases w with
  | mod12Eq1 =>
    simp [checkExclWit] at hw
    exact hidx_ne hw
  | comp d =>
    simp [checkExclWit, Bool.and_eq_true] at hw
    rcases hw with ⟨⟨⟨_, hd2⟩, hdlt⟩, hdvd⟩
    have hdlt' : d < p := by omega
    rw [← hp_eq] at hdvd
    have hd : d ∣ p := Nat.dvd_of_mod_eq_zero hdvd
    rcases (Nat.dvd_prime hp).mp hd with h1 | h2 <;> omega
  | notDiv b =>
    simp [checkExclWit, Bool.and_eq_true, Bool.or_eq_true] at hw
    rcases hw with ⟨⟨⟨_, helt⟩, hb⟩, hne⟩
    have helt' : e < 2 ^ 32 := by omega
    rw [← hp_eq, powMod_eq helt'] at hne
    rcases hb with rfl | rfl
    · have hpow : (2 : ZMod p) ^ e = 1 := by rw [← heq]; exact pow_jointOrder_two_eq_one p
      have hmod : 2 ^ e % p = 1 % p := by
        have hcast : ((2 ^ e : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using hpow
        exact (ZMod.natCast_eq_natCast_iff' _ _ p).mp hcast
      exact hne hmod
    · have hpow : (3 : ZMod p) ^ e = 1 := by rw [← heq]; exact pow_jointOrder_three_eq_one p
      have hmod : 3 ^ e % p = 1 % p := by
        have hcast : ((3 ^ e : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using hpow
        exact (ZMod.natCast_eq_natCast_iff' _ _ p).mp hcast
      exact hne hmod
  | subord r =>
    simp [checkExclWit, Bool.and_eq_true] at hw
    rcases hw with ⟨⟨⟨⟨⟨_, helt⟩, hr1⟩, hrdvd⟩, h2⟩, h3⟩
    have hdivlt : e / r < 2 ^ 32 := by
      have : e / r ≤ e := Nat.div_le_self e r
      omega
    rw [← hp_eq, powMod_eq hdivlt] at h2 h3
    have hp2 : (2 : ZMod p) ^ (e / r) = 1 := by
      have hcast : ((2 ^ (e / r) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
        (ZMod.natCast_eq_natCast_iff' _ _ p).mpr h2
      simpa using hcast
    have hp3' : (3 : ZMod p) ^ (e / r) = 1 := by
      have hcast : ((3 ^ (e / r) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
        (ZMod.natCast_eq_natCast_iff' _ _ p).mpr h3
      simpa using hcast
    have hdiv : jointOrder p ∣ e / r :=
      Nat.lcm_dvd (orderOf_dvd_of_pow_eq_one hp2) (orderOf_dvd_of_pow_eq_one hp3')
    rw [heq] at hdiv
    have hpos : 0 < e / r := by
      have hd : r ∣ e := Nat.dvd_of_mod_eq_zero hrdvd
      rcases hd with ⟨k, hk⟩
      have hkpos : 0 < k := by
        by_contra h0
        have : k = 0 := by omega
        rw [this, mul_zero] at hk; omega
      rw [hk, Nat.mul_div_cancel_left k (by omega)]
      exact hkpos
    have hle : e ≤ e / r := Nat.le_of_dvd hpos hdiv
    have hlt : e / r < e := Nat.div_lt_self (by omega) hr1
    omega

end Erdos203
