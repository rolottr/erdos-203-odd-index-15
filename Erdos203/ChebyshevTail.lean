import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import Erdos203.EulerKernel

open scoped BigOperators Chebyshev

namespace Erdos203

/-- Finite Abel summation identity on `Ioc N M` for `N < M`. -/
theorem abel_summation_Ioc (a f : ℕ → ℝ) {N M : ℕ} (hNM : N < M) :
    let S : ℕ → ℝ := fun n => ∑ k ∈ Finset.Icc 1 n, a k
    ∑ k ∈ Finset.Ioc N M, a k * f k =
      S M * f M - S N * f (N + 1) +
        ∑ k ∈ Finset.Ioc N (M - 1), S k * (f k - f (k + 1)) := by
  intro S
  induction M, hNM using Nat.le_induction with
  | base =>
    rw [Nat.succ_eq_add_one]
    have hIoc1 : Finset.Ioc N (N + 1) = {N + 1} := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    have hIoc0 : Finset.Ioc N N = ∅ := by simp
    have hSN : S (N + 1) - S N = a (N + 1) := by
      simp only [S]
      have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      ring
    simp only [Nat.add_sub_cancel, hIoc1, hIoc0, Finset.sum_singleton, Finset.sum_empty, add_zero]
    rw [← hSN]; ring
  | succ m hm ih =>
    have hIoc_m1 : Finset.Ioc N (m + 1) = insert (m + 1) (Finset.Ioc N m) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hIoc_sub : Finset.Ioc N m = insert m (Finset.Ioc N (m - 1)) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hSm : S (m + 1) - S m = a (m + 1) := by
      simp only [S]
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      ring
    rw [hIoc_m1, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel, hIoc_sub,
        Finset.sum_insert (by simp; omega), ← hSm]
    ring

/-- Indicator of primes weighted by `log k`. -/
noncomputable def primeLog (k : ℕ) : ℝ :=
  if k.Prime then Real.log k else 0

theorem sum_primeLog_eq_theta (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, primeLog k = Chebyshev.theta n := by
  rw [Chebyshev.theta]
  simp only [Nat.floor_natCast, Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

theorem sum_primeLog_le_log4 (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, primeLog k ≤ Real.log 4 * (n : ℝ) := by
  rw [sum_primeLog_eq_theta]
  exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)

/-- Elementary `exp` upper bound: for `0 ≤ x < 8`, `exp x ≤ (1 - x / 8)⁻¹ ^ 8`. -/
theorem exp_le_inv_sub_pow_eight {x : ℝ} (_hx0 : 0 ≤ x) (hx8 : x < 8) :
    Real.exp x ≤ ((1 - x / 8)⁻¹) ^ 8 := by
  have h1 : 1 - x / 8 ≤ Real.exp (-x / 8) := by
    have := Real.add_one_le_exp (-x / 8)
    linarith
  have hpos : 0 < 1 - x / 8 := by linarith
  have hinv : Real.exp (x / 8) ≤ (1 - x / 8)⁻¹ := by
    rw [le_inv_comm₀ (Real.exp_pos _) hpos]
    simpa [Real.exp_neg, neg_div] using h1
  have hpow : (Real.exp (x / 8)) ^ 8 ≤ ((1 - x / 8)⁻¹) ^ 8 :=
    pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hinv 8
  have hexp : (Real.exp (x / 8)) ^ 8 = Real.exp x := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rwa [hexp] at hpow

/-- MVT telescoping for `1 / (k * log k) ≤ log (log k) - log (log (k - 1))` when `k ≥ 4`. -/
theorem inv_mul_log_le_log_log_sub {k : ℕ} (hk : 4 ≤ k) :
    ((k : ℝ) * Real.log k)⁻¹ ≤ Real.log (Real.log k) - Real.log (Real.log ((k - 1 : ℕ) : ℝ)) := by
  have hk1_ge : (3 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
    have : 3 ≤ k - 1 := by omega
    exact_mod_cast this
  have hlt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by
    have : k - 1 < k := by omega
    exact_mod_cast this
  have hsub1 : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by
    have : k - 1 + 1 = k := by omega
    have h' : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast this
    linarith
  let h : ℝ → ℝ := fun x => Real.log (Real.log x)
  have hderiv : ∀ x ∈ Set.Icc (((k - 1 : ℕ) : ℝ)) (k : ℝ),
      HasDerivAt h ((x * Real.log x)⁻¹) x := by
    intro x hx
    have hx_gt1 : 1 < x := by linarith [hx.1]
    have hx_ne : x ≠ 0 := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos hx_gt1
    have hlog_ne : Real.log x ≠ 0 := ne_of_gt hlog_pos
    have hd1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx_ne
    have hd2 : HasDerivAt Real.log (Real.log x)⁻¹ (Real.log x) := Real.hasDerivAt_log hlog_ne
    have hcomp := hd2.comp x hd1
    refine hcomp.congr_deriv ?_
    rw [mul_inv, mul_comm]
  have hcont : ContinuousOn h (Set.Icc ((k - 1 : ℕ) : ℝ) (k : ℝ)) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo ((k - 1 : ℕ) : ℝ) (k : ℝ), HasDerivAt h ((x * Real.log x)⁻¹) x :=
    fun x hx => hderiv x (Set.Ioo_subset_Icc_self hx)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h (fun x => (x * Real.log x)⁻¹) hlt hcont hdiff
  rw [hsub1, div_one] at hslope
  rw [← hslope]
  have hc_gt1 : 1 < c := by linarith [hc.1]
  have hlogc_pos : 0 < Real.log c := Real.log_pos hc_gt1
  have hlog_le : Real.log c ≤ Real.log k := Real.log_le_log (by linarith) (le_of_lt hc.2)
  have hmul_le : c * Real.log c ≤ (k : ℝ) * Real.log k :=
    mul_le_mul (le_of_lt hc.2) hlog_le (le_of_lt hlogc_pos) (by linarith [hc.2])
  exact inv_anti₀ (mul_pos (by linarith) hlogc_pos) hmul_le

/-- Abel #1: For `3 ≤ N₁ < M` and `T₀ ≤ θ(N₁)`,
    `∑_{p ∈ (N₁, M]} 1/p ≤ (log 4 - T₀ / (N₁ + 1)) / log (N₁ + 1) + log 4 * log (log M / log (N₁ + 1))`. -/
theorem sum_inv_prime_Ioc_le {N₁ M : ℕ} (hN1 : 3 ≤ N₁) (hNM : N₁ < M)
    {T₀ : ℝ} (hT0 : T₀ ≤ Chebyshev.theta N₁) :
    ∑ p ∈ (Finset.Ioc N₁ M).filter Nat.Prime, ((p : ℝ))⁻¹ ≤
      (Real.log 4 - T₀ / ((N₁ + 1 : ℕ) : ℝ)) / Real.log ((N₁ + 1 : ℕ) : ℝ) +
        Real.log 4 * Real.log (Real.log M / Real.log ((N₁ + 1 : ℕ) : ℝ)) := by
  let f : ℕ → ℝ := fun k => ((k : ℝ) * Real.log k)⁻¹
  have hlhs : ∑ p ∈ (Finset.Ioc N₁ M).filter Nat.Prime, ((p : ℝ))⁻¹ =
      ∑ k ∈ Finset.Ioc N₁ M, primeLog k * f k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_gt1 : (1 : ℝ) < k := by
      have : 1 < k := by have := (Finset.mem_Ioc.mp hk).1; omega
      exact_mod_cast this
    have hlog_ne : Real.log k ≠ 0 := ne_of_gt (Real.log_pos hk_gt1)
    unfold primeLog f
    split_ifs
    · field_simp
    · simp
  rw [hlhs, abel_summation_Ioc primeLog f hNM]
  -- Bound each piece using S(k) ≤ log 4 * k and S(N1) ≥ T0!
  have hSN1_ge : T₀ ≤ ∑ k ∈ Finset.Icc 1 N₁, primeLog k := by
    rw [sum_primeLog_eq_theta]; exact hT0
  have hSM_le : ∑ k ∈ Finset.Icc 1 M, primeLog k ≤ Real.log 4 * (M : ℝ) := sum_primeLog_le_log4 M
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM_gt1 : (1 : ℝ) < M := Nat.one_lt_cast.mpr (by omega)
  have hN1_gt1 : (1 : ℝ) < ((N₁ + 1 : ℕ) : ℝ) := Nat.one_lt_cast.mpr (by omega)
  have hlogM_pos : 0 < Real.log M := Real.log_pos hM_gt1
  have hlogN1_pos : 0 < Real.log ((N₁ + 1 : ℕ) : ℝ) := Real.log_pos hN1_gt1
  have hfM_nn : 0 ≤ f M := inv_nonneg.mpr (mul_nonneg (le_of_lt hM_pos) (le_of_lt hlogM_pos))
  have hfN1_nn : 0 ≤ f (N₁ + 1) := inv_nonneg.mpr (mul_nonneg (by positivity) (le_of_lt hlogN1_pos))
  have hf_dec : ∀ k ∈ Finset.Ioc N₁ (M - 1), 0 ≤ f k - f (k + 1) := by
    intro k hk
    have hk1 : (1 : ℝ) < k := by have := (Finset.mem_Ioc.mp hk).1; exact_mod_cast (by omega : 1 < k)
    have hlogk : 0 < Real.log k := Real.log_pos hk1
    have hle : (k : ℝ) * Real.log k ≤ ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) :=
      mul_le_mul (by push_cast; linarith) (Real.log_le_log (by linarith) (by push_cast; linarith))
        (le_of_lt hlogk) (by positivity)
    have : f (k + 1) ≤ f k := inv_anti₀ (mul_pos (by linarith) hlogk) hle
    linarith
  have hsum_mid_le :
      ∑ k ∈ Finset.Ioc N₁ (M - 1), (∑ j ∈ Finset.Icc 1 k, primeLog j) * (f k - f (k + 1)) ≤
      Real.log 4 * ∑ k ∈ Finset.Ioc N₁ (M - 1), (k : ℝ) * (f k - f (k + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have h1 := sum_primeLog_le_log4 k
    have h2 := mul_le_mul_of_nonneg_right h1 (hf_dec k hk)
    linarith
  -- Telescoping identity: k * (f k - f (k + 1)) = (1/log k - 1/log(k+1)) + f (k + 1)!
  have htele_step : ∀ k ∈ Finset.Ioc N₁ (M - 1),
      (k : ℝ) * (f k - f (k + 1)) =
        ((Real.log k)⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) + f (k + 1) := by
    intro k hk
    have hk_ne : (k : ℝ) ≠ 0 := by have := (Finset.mem_Ioc.mp hk).1; exact_mod_cast (by omega : k ≠ 0)
    have hkp1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hlk_ne : Real.log k ≠ 0 := ne_of_gt (Real.log_pos (by have := (Finset.mem_Ioc.mp hk).1; exact_mod_cast (by omega : 1 < k)))
    have hlkp1_ne : Real.log ((k + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by have := (Finset.mem_Ioc.mp hk).1; exact_mod_cast (by omega : 1 < k + 1)))
    unfold f
    push_cast
    field_simp
    ring
  have htele_log :
      ∑ k ∈ Finset.Ioc N₁ (M - 1), ((Real.log k)⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) =
        (Real.log ((N₁ + 1 : ℕ) : ℝ))⁻¹ - (Real.log M)⁻¹ := by
    clear hsum_mid_le htele_step hf_dec hSM_le hSN1_ge hlhs hM_pos hM_gt1 hlogM_pos hfM_nn
    induction M, hNM using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hsplit : Finset.Ioc N₁ m = insert m (Finset.Ioc N₁ (m - 1)) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [Nat.add_sub_cancel, hsplit, Finset.sum_insert (by simp; omega), ih]
      push_cast; ring
  have htele_loglog :
      ∑ k ∈ Finset.Ioc N₁ (M - 1), f (k + 1) ≤
        Real.log (Real.log M / Real.log ((N₁ + 1 : ℕ) : ℝ)) := by
    have hstep : ∀ k ∈ Finset.Ioc N₁ (M - 1),
        f (k + 1) ≤ Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) := by
      intro k hk
      have hk4 : 4 ≤ k + 1 := by have := (Finset.mem_Ioc.mp hk).1; omega
      simpa [f, Nat.add_sub_cancel] using inv_mul_log_le_log_log_sub hk4
    have hsum_le := Finset.sum_le_sum hstep
    have htele2 : ∑ k ∈ Finset.Ioc N₁ (M - 1),
        (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) =
        Real.log (Real.log M) - Real.log (Real.log ((N₁ + 1 : ℕ) : ℝ)) := by
      clear hsum_le hstep htele_log htele_step hsum_mid_le hf_dec hSM_le hSN1_ge hlhs
            hM_pos hM_gt1 hlogM_pos hfM_nn
      induction M, hNM using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hsplit : Finset.Ioc N₁ m = insert m (Finset.Ioc N₁ (m - 1)) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [Nat.add_sub_cancel, hsplit, Finset.sum_insert (by simp; omega), ih]
        push_cast; ring
    rw [htele2, ← Real.log_div (ne_of_gt hlogM_pos) (ne_of_gt hlogN1_pos)] at hsum_le
    exact hsum_le
  have hmid_comb :
      ∑ k ∈ Finset.Ioc N₁ (M - 1), (k : ℝ) * (f k - f (k + 1)) ≤
        (Real.log ((N₁ + 1 : ℕ) : ℝ))⁻¹ - (Real.log M)⁻¹ +
          Real.log (Real.log M / Real.log ((N₁ + 1 : ℕ) : ℝ)) := by
    rw [Finset.sum_congr rfl htele_step, Finset.sum_add_distrib, htele_log]
    linarith
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have htermM : (∑ k ∈ Finset.Icc 1 M, primeLog k) * f M ≤ Real.log 4 * (Real.log M)⁻¹ := by
    have h1 := mul_le_mul_of_nonneg_right hSM_le hfM_nn
    have h2 : Real.log 4 * (M : ℝ) * f M = Real.log 4 * (Real.log M)⁻¹ := by
      unfold f; field_simp [ne_of_gt hM_pos, ne_of_gt hlogM_pos]
    linarith
  have htermN1 : T₀ / ((N₁ + 1 : ℕ) : ℝ) / Real.log ((N₁ + 1 : ℕ) : ℝ) ≤
      (∑ k ∈ Finset.Icc 1 N₁, primeLog k) * f (N₁ + 1) := by
    have h1 := mul_le_mul_of_nonneg_right hSN1_ge hfN1_nn
    have h2 : T₀ * f (N₁ + 1) = T₀ / ((N₁ + 1 : ℕ) : ℝ) / Real.log ((N₁ + 1 : ℕ) : ℝ) := by
      unfold f; field_simp
    linarith
  have hfinal_mid := mul_le_mul_of_nonneg_left hmid_comb hlog4_nn
  have hdiv_eq : (Real.log 4 - T₀ / ((N₁ + 1 : ℕ) : ℝ)) / Real.log ((N₁ + 1 : ℕ) : ℝ) =
      Real.log 4 * (Real.log ((N₁ + 1 : ℕ) : ℝ))⁻¹ -
        T₀ / ((N₁ + 1 : ℕ) : ℝ) / Real.log ((N₁ + 1 : ℕ) : ℝ) := by
    rw [sub_div, div_eq_mul_inv]
  linarith

/-- Exact telescoping anti-derivative `F_poly m x = -(m! / x) * ∑_{j=0}^m (log x)^j / j!`. -/
noncomputable def F_poly (m : ℕ) (x : ℝ) : ℝ :=
  -((m.factorial : ℝ) / x) * ∑ j ∈ Finset.range (m + 1), (Real.log x) ^ j / (j.factorial : ℝ)

theorem hasDerivAt_F_poly (m : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (F_poly m) ((Real.log x) ^ m / x ^ 2) x := by
  have hx_ne : x ≠ 0 := ne_of_gt hx
  have h1 : HasDerivAt (fun t => -((m.factorial : ℝ) / t)) ((m.factorial : ℝ) / x ^ 2) x := by
    have hd : HasDerivAt (fun t => (m.factorial : ℝ) * t⁻¹) ((m.factorial : ℝ) * (-(x ^ 2)⁻¹)) x :=
      (hasDerivAt_inv hx_ne).const_mul (m.factorial : ℝ)
    convert hd.neg using 1
    · ext t; simp [div_eq_mul_inv]
    · ring
  have hterm : ∀ j : ℕ, HasDerivAt (fun t => (Real.log t) ^ j / (j.factorial : ℝ))
      (if j = 0 then 0 else (Real.log x) ^ (j - 1) / (((j - 1).factorial : ℝ) * x)) x := by
    intro j
    cases j with
    | zero =>
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ↓reduceIte]
      exact hasDerivAt_const x (1 : ℝ)
    | succ j' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hd_pow : HasDerivAt (fun t => (Real.log t) ^ (j' + 1))
          (((j' + 1 : ℕ) : ℝ) * (Real.log x) ^ j' * x⁻¹) x :=
        (Real.hasDerivAt_log hx_ne).pow (j' + 1)
      have hd_div := hd_pow.div_const (((j' + 1).factorial : ℝ))
      convert hd_div using 1
      have hfac : (((j' + 1).factorial : ℕ) : ℝ) = ((j' + 1 : ℕ) : ℝ) * (j'.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hjp1_ne : ((j' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfj_ne : (j'.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j')
      rw [hfac]
      field_simp
  have hsum_d : HasDerivAt
      (fun t => ∑ j ∈ Finset.range (m + 1), (Real.log t) ^ j / (j.factorial : ℝ))
      (∑ j ∈ Finset.range (m + 1),
        if j = 0 then 0 else (Real.log x) ^ (j - 1) / (((j - 1).factorial : ℝ) * x)) x :=
    HasDerivAt.fun_sum fun j _ => hterm j
  have hsum_eval :
      (∑ j ∈ Finset.range (m + 1),
        if j = 0 then (0 : ℝ) else (Real.log x) ^ (j - 1) / (((j - 1).factorial : ℝ) * x)) =
      (∑ j ∈ Finset.range m, (Real.log x) ^ j / (j.factorial : ℝ)) / x := by
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel, add_zero, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [div_div]
  have hprod := h1.fun_mul hsum_d
  refine hprod.congr_deriv ?_
  rw [hsum_eval, Finset.sum_range_succ (fun j => (Real.log x) ^ j / (j.factorial : ℝ)) m]
  have hfm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp
  ring

theorem F_poly_nonpos (m : ℕ) {x : ℝ} (hx : 1 ≤ x) : F_poly m x ≤ 0 := by
  unfold F_poly
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hsum : 0 ≤ ∑ j ∈ Finset.range (m + 1), (Real.log x) ^ j / (j.factorial : ℝ) :=
    Finset.sum_nonneg fun j _ => div_nonneg (pow_nonneg hlog j) (Nat.cast_nonneg _)
  have hcoef : -((m.factorial : ℝ) / x) ≤ 0 := by
    have : 0 ≤ (m.factorial : ℝ) / x := div_nonneg (Nat.cast_nonneg _) (by linarith)
    linarith
  exact mul_nonpos_of_nonpos_of_nonneg hcoef hsum

/-- `x ↦ (log x)^m / x^2` is antitone on `{x | 1 < x ∧ (m : ℝ) ≤ 2 * log x}`. -/
theorem log_pow_div_sq_antitone (m : ℕ) {a b : ℝ} (ha1 : 1 < a) (hab : a ≤ b)
    (hm : (m : ℝ) ≤ 2 * Real.log a) :
    (Real.log b) ^ m / b ^ 2 ≤ (Real.log a) ^ m / a ^ 2 := by
  cases m with
  | zero =>
    simp only [pow_zero]
    exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos (by linarith))
      (pow_le_pow_left₀ (by linarith) hab 2)
  | succ m' =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_refl _
    let g : ℝ → ℝ := fun x => (Real.log x) ^ (m' + 1) / x ^ 2
    have hderiv : ∀ x ∈ Set.Icc a b,
        HasDerivAt g (((((m' + 1 : ℕ) : ℝ) - 2 * Real.log x) * (Real.log x) ^ m') / x ^ 3) x := by
      intro x hx
      have hx_gt1 : 1 < x := lt_of_lt_of_le ha1 hx.1
      have hx_pos : 0 < x := by linarith
      have hx_ne : x ≠ 0 := ne_of_gt hx_pos
      have hd_num : HasDerivAt (fun t => (Real.log t) ^ (m' + 1))
          (((m' + 1 : ℕ) : ℝ) * (Real.log x) ^ m' * x⁻¹) x := by
        simpa [Nat.add_sub_cancel] using (Real.hasDerivAt_log hx_ne).fun_pow (m' + 1)
      have hd_den : HasDerivAt (fun t => t ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_id x).fun_pow 2
      have hq := hd_num.fun_div hd_den (pow_ne_zero 2 hx_ne)
      refine hq.congr_deriv ?_
      have hpow : (Real.log x) ^ (m' + 1) = Real.log x * (Real.log x) ^ m' := by
        rw [pow_succ, mul_comm]
      rw [hpow]
      field_simp
    have hcont : ContinuousOn g (Set.Icc a b) :=
      fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo a b,
        HasDerivAt g (((((m' + 1 : ℕ) : ℝ) - 2 * Real.log x) * (Real.log x) ^ m') / x ^ 3) x :=
      fun x hx => hderiv x (Set.Ioo_subset_Icc_self hx)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hlt hcont hdiff
    have hc_gt1 : 1 < c := lt_trans ha1 hc.1
    have hlog_c : Real.log a ≤ Real.log c := Real.log_le_log (by linarith) (le_of_lt hc.1)
    have hnum_le : ((((m' + 1 : ℕ) : ℝ) - 2 * Real.log c) * (Real.log c) ^ m') ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg (le_of_lt (Real.log_pos hc_gt1)) _)
    have hslope_le : (g b - g a) / (b - a) ≤ 0 := by
      rw [← hslope]
      exact div_nonpos_of_nonpos_of_nonneg hnum_le (pow_nonneg (by linarith) 3)
    have hsub_le : g b - g a ≤ 0 := by
      have hba : 0 < b - a := by linarith
      exact (div_nonpos_iff.mp hslope_le).resolve_left (fun h => by linarith) |>.1
    linarith

/-- Telescoping bound on `∑ k ∈ Ioc (N₁ + 1) M, (log k)^m / k^2` via `F_poly`! -/
theorem sum_log_pow_div_sq_le (m : ℕ) {N₁ M : ℕ} (hN1 : 3 ≤ N₁)
    (hm_cond : (m : ℝ) ≤ 2 * Real.log ((N₁ + 1 : ℕ) : ℝ)) :
    ∑ k ∈ Finset.Ioc (N₁ + 1) M, (Real.log k) ^ m / (k : ℝ) ^ 2 ≤
      -F_poly m ((N₁ + 1 : ℕ) : ℝ) := by
  by_cases hle : M ≤ N₁ + 1
  · have hemp : Finset.Ioc (N₁ + 1) M = ∅ := by
      ext x; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty]
    have hfp := F_poly_nonpos m (x := ((N₁ + 1 : ℕ) : ℝ)) (by exact_mod_cast (by omega : 1 ≤ N₁ + 1))
    linarith
  push Not at hle
  have hstep : ∀ k ∈ Finset.Ioc (N₁ + 1) M,
      (Real.log k) ^ m / (k : ℝ) ^ 2 ≤ F_poly m (k : ℝ) - F_poly m ((k - 1 : ℕ) : ℝ) := by
    intro k hk
    have hk_gt : N₁ + 1 < k := (Finset.mem_Ioc.mp hk).1
    have hkm1_ge : N₁ + 1 ≤ k - 1 := by omega
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hkm1_gt1 : (1 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < k - 1)
    have hlt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : k - 1 < k)
    have hsub1 : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by
      have : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (by omega : k - 1 + 1 = k)
      linarith
    have hcont : ContinuousOn (F_poly m) (Set.Icc ((k - 1 : ℕ) : ℝ) (k : ℝ)) :=
      fun x hx => (hasDerivAt_F_poly m (lt_of_lt_of_le hkm1_pos hx.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo ((k - 1 : ℕ) : ℝ) (k : ℝ),
        HasDerivAt (F_poly m) ((Real.log x) ^ m / x ^ 2) x :=
      fun x hx => hasDerivAt_F_poly m (lt_trans hkm1_pos hx.1)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (F_poly m) _ hlt hcont hdiff
    rw [hsub1, div_one] at hslope
    rw [← hslope]
    have hc_gt1 : 1 < c := lt_trans hkm1_gt1 hc.1
    have hlog_ge : Real.log ((N₁ + 1 : ℕ) : ℝ) ≤ Real.log c :=
      Real.log_le_log (by positivity) (le_trans (by exact_mod_cast hkm1_ge) (le_of_lt hc.1))
    exact log_pow_div_sq_antitone m hc_gt1 (le_of_lt hc.2) (by linarith)
  have hsum_le := Finset.sum_le_sum hstep
  have htele : ∑ k ∈ Finset.Ioc (N₁ + 1) M, (F_poly m (k : ℝ) - F_poly m ((k - 1 : ℕ) : ℝ)) =
      F_poly m (M : ℝ) - F_poly m ((N₁ + 1 : ℕ) : ℝ) := by
    clear hsum_le hstep
    induction M, hle using Nat.le_induction with
    | base =>
      have h1 : Finset.Ioc (N₁ + 1) (N₁ + 2) = {N₁ + 2} := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
      rw [h1, Finset.sum_singleton]
      have : N₁ + 2 - 1 = N₁ + 1 := by omega
      rw [this]
    | succ r hr ih =>
      have h1 : Finset.Ioc (N₁ + 1) (r + 1) = insert (r + 1) (Finset.Ioc (N₁ + 1) r) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
      ring
  rw [htele] at hsum_le
  have hFM_le : F_poly m (M : ℝ) ≤ 0 := F_poly_nonpos m (by exact_mod_cast (by omega : 1 ≤ M))
  linarith

/-- Abel #2: For `3 ≤ N₁ < M`, `m : ℕ` with `m ≤ 2 * log (N₁ + 1)`, and `T₀ ≤ θ(N₁)`:
    `∑_{q ∈ (N₁, M] prime} (log q)^(m + 1) / q^2 ≤
      (log 4 * (N₁ + 1) - T₀) * (log (N₁ + 1))^m / (N₁ + 1)^2 + log 4 * (-F_poly m (N₁ + 1))`. -/
theorem sum_prime_log_pow_div_sq_le (m : ℕ) {N₁ M : ℕ} (hN1 : 3 ≤ N₁) (hNM : N₁ < M)
    {T₀ : ℝ} (hT0 : T₀ ≤ Chebyshev.theta N₁)
    (hm_cond : (m : ℝ) ≤ 2 * Real.log ((N₁ + 1 : ℕ) : ℝ)) :
    ∑ q ∈ (Finset.Ioc N₁ M).filter Nat.Prime, (Real.log q) ^ (m + 1) / (q : ℝ) ^ 2 ≤
      (Real.log 4 * ((N₁ + 1 : ℕ) : ℝ) - T₀) * (Real.log ((N₁ + 1 : ℕ) : ℝ)) ^ m /
          ((N₁ + 1 : ℕ) : ℝ) ^ 2 +
        Real.log 4 * (-F_poly m ((N₁ + 1 : ℕ) : ℝ)) := by
  let g : ℕ → ℝ := fun k => (Real.log k) ^ m / (k : ℝ) ^ 2
  have hlhs : ∑ q ∈ (Finset.Ioc N₁ M).filter Nat.Prime, (Real.log q) ^ (m + 1) / (q : ℝ) ^ 2 =
      ∑ k ∈ Finset.Ioc N₁ M, primeLog k * g k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold primeLog g
    split_ifs
    · rw [pow_succ]; ring
    · simp
  rw [hlhs, abel_summation_Ioc primeLog g hNM]
  have hSN1_ge : T₀ ≤ ∑ k ∈ Finset.Icc 1 N₁, primeLog k := by
    rw [sum_primeLog_eq_theta]; exact hT0
  have hSM_le : ∑ k ∈ Finset.Icc 1 M, primeLog k ≤ Real.log 4 * (M : ℝ) := sum_primeLog_le_log4 M
  have hg_nn : ∀ k, 1 ≤ k → 0 ≤ g k := fun k hk =>
    div_nonneg (pow_nonneg (Real.log_nonneg (by exact_mod_cast hk)) m) (sq_nonneg _)
  have hg_dec : ∀ k ∈ Finset.Ioc N₁ (M - 1), 0 ≤ g k - g (k + 1) := by
    intro k hk
    have hk_ge : N₁ + 1 ≤ k := (Finset.mem_Ioc.mp hk).1
    have hk_gt1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
    have hlog_ge : Real.log ((N₁ + 1 : ℕ) : ℝ) ≤ Real.log k :=
      Real.log_le_log (by positivity) (by exact_mod_cast hk_ge)
    have hle := log_pow_div_sq_antitone m hk_gt1 (by push_cast; linarith : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) (by linarith)
    linarith
  have hsum_mid_le :
      ∑ k ∈ Finset.Ioc N₁ (M - 1), (∑ j ∈ Finset.Icc 1 k, primeLog j) * (g k - g (k + 1)) ≤
      Real.log 4 * ∑ k ∈ Finset.Ioc N₁ (M - 1), (k : ℝ) * (g k - g (k + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have h1 := mul_le_mul_of_nonneg_right (sum_primeLog_le_log4 k) (hg_dec k hk)
    linarith
  have htele : ∑ k ∈ Finset.Ioc N₁ (M - 1), (k : ℝ) * (g k - g (k + 1)) =
      ((N₁ + 1 : ℕ) : ℝ) * g (N₁ + 1) - (M : ℝ) * g M + ∑ k ∈ Finset.Ioc (N₁ + 1) M, g k := by
    have hstep : ∀ k : ℕ, (k : ℝ) * (g k - g (k + 1)) =
        ((k : ℝ) * g k - ((k + 1 : ℕ) : ℝ) * g (k + 1)) + g (k + 1) := by
      intro k; push_cast; ring
    simp_rw [hstep, Finset.sum_add_distrib]
    have ht1 : ∑ k ∈ Finset.Ioc N₁ (M - 1), ((k : ℝ) * g k - ((k + 1 : ℕ) : ℝ) * g (k + 1)) =
        ((N₁ + 1 : ℕ) : ℝ) * g (N₁ + 1) - (M : ℝ) * g M := by
      clear hsum_mid_le hg_dec hSM_le hSN1_ge hlhs hstep
      induction M, hNM using Nat.le_induction with
      | base => simp
      | succ r hr ih =>
        have hsplit : Finset.Ioc N₁ r = insert r (Finset.Ioc N₁ (r - 1)) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [Nat.add_sub_cancel, hsplit, Finset.sum_insert (by simp; omega), ih]
        push_cast; ring
    have ht2 : ∑ k ∈ Finset.Ioc N₁ (M - 1), g (k + 1) = ∑ k ∈ Finset.Ioc (N₁ + 1) M, g k := by
      refine Finset.sum_nbij (fun k => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Ioc] at hk ⊢; omega
      · intro a _ b _ h; dsimp only at h; omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_Ioc] at hk
        refine ⟨k - 1, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_coe, Finset.mem_Ioc]; omega
      · intro _ _; rfl
    rw [ht1, ht2]
  have htail_le : ∑ k ∈ Finset.Ioc (N₁ + 1) M, g k ≤ -F_poly m ((N₁ + 1 : ℕ) : ℝ) :=
    sum_log_pow_div_sq_le m hN1 hm_cond
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h1 := mul_le_mul_of_nonneg_right hSM_le (hg_nn M (by omega))
  have h2 := mul_le_mul_of_nonneg_right hSN1_ge (hg_nn (N₁ + 1) (by omega))
  rw [htele] at hsum_mid_le
  have h3 := mul_le_mul_of_nonneg_left htail_le hlog4_nn
  dsimp only
  have hrhs : (Real.log 4 * ((N₁ + 1 : ℕ) : ℝ) - T₀) * (Real.log ((N₁ + 1 : ℕ) : ℝ)) ^ m /
        ((N₁ + 1 : ℕ) : ℝ) ^ 2 = (Real.log 4 * ((N₁ + 1 : ℕ) : ℝ) - T₀) * g (N₁ + 1) := by
    unfold g; ring
  rw [hrhs]
  nlinarith

/-- Hybrid algebraic tail bound: `∑_{q ∈ (N₁, M] prime} 1 / q^2` via Abel #2 at `m = 0`! -/
theorem sum_prime_inv_sq_Ioc_le {N₁ M : ℕ} (hN1 : 3 ≤ N₁) (hNM : N₁ < M)
    {T₀ : ℝ} (hT0 : T₀ ≤ Chebyshev.theta N₁) :
    ∑ q ∈ (Finset.Ioc N₁ M).filter Nat.Prime, ((q : ℝ) ^ 2)⁻¹ ≤
      ((Real.log 4 * ((N₁ + 1 : ℕ) : ℝ) - T₀) / ((N₁ + 1 : ℕ) : ℝ) ^ 2 +
        Real.log 4 / ((N₁ + 1 : ℕ) : ℝ)) / Real.log ((N₁ + 1 : ℕ) : ℝ) := by
  have hL_pos : 0 < Real.log ((N₁ + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N₁ + 1))
  have h0 := sum_prime_log_pow_div_sq_le 0 hN1 hNM hT0
    (by simp only [Nat.cast_zero]; exact mul_nonneg (by norm_num) (le_of_lt hL_pos))
  have hF0 : -F_poly 0 ((N₁ + 1 : ℕ) : ℝ) = ((N₁ + 1 : ℕ) : ℝ)⁻¹ := by
    simp [F_poly]
  rw [hF0] at h0
  have hmul : Real.log ((N₁ + 1 : ℕ) : ℝ) *
      ∑ q ∈ (Finset.Ioc N₁ M).filter Nat.Prime, ((q : ℝ) ^ 2)⁻¹ ≤
      ∑ q ∈ (Finset.Ioc N₁ M).filter Nat.Prime, (Real.log q) ^ 1 / (q : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    have hq_ge : N₁ + 1 ≤ q := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
    have hlog_le : Real.log ((N₁ + 1 : ℕ) : ℝ) ≤ Real.log q :=
      Real.log_le_log (by positivity) (by exact_mod_cast hq_ge)
    rw [pow_one, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hlog_le (inv_nonneg.mpr (sq_nonneg _))
  rw [le_div_iff₀ hL_pos]
  have hcomb := le_trans hmul h0
  simpa [div_eq_mul_inv, mul_comm] using hcomb

/-- For `1 ≤ N₁ < q`, `q / (q - 1) ≤ (N₁ + 1) / N₁`. -/
theorem div_sub_one_le {N₁ q : ℕ} (hN1 : 1 ≤ N₁) (hq : N₁ < q) :
    (q : ℝ) / ((q : ℝ) - 1) ≤ ((N₁ + 1 : ℕ) : ℝ) / (N₁ : ℝ) := by
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (1 : ℝ) < q := Nat.one_lt_cast.mpr (by omega)
    linarith
  have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ hq1 hN1_pos]
  have hge : ((N₁ + 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (by omega)
  push_cast at hge ⊢
  nlinarith

theorem inv_sub_one_sq_le {N₁ q : ℕ} (hN1 : 1 ≤ N₁) (hq : N₁ < q) :
    ((q : ℝ) - 1)⁻¹ ^ 2 ≤ (((N₁ + 1 : ℕ) : ℝ) / (N₁ : ℝ)) ^ 2 / (q : ℝ) ^ 2 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (1 : ℝ) < q := Nat.one_lt_cast.mpr (by omega)
    linarith
  have hratio := div_sub_one_le hN1 hq
  have hsq : ((q : ℝ) / ((q : ℝ) - 1)) ^ 2 ≤ (((N₁ + 1 : ℕ) : ℝ) / (N₁ : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg (le_of_lt hq_pos) (le_of_lt hq1)) hratio 2
  have hlhs : ((q : ℝ) - 1)⁻¹ ^ 2 = ((q : ℝ) / ((q : ℝ) - 1)) ^ 2 / (q : ℝ) ^ 2 := by
    field_simp
  rw [hlhs]
  exact div_le_div_of_nonneg_right hsq (sq_nonneg _)

theorem localE_le_exp_div {lam : ℝ} (hlam : 0 ≤ lam) {N₁ r : ℕ} (hN1 : 1 ≤ N₁) (hr : N₁ < r) :
    localE lam r ≤ Real.exp ((lam * 3 * (((N₁ + 1 : ℕ) : ℝ) / (N₁ : ℝ)) ^ 2) / (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (1 : ℝ) < r := Nat.one_lt_cast.mpr (by omega)
    linarith
  have hratio := div_sub_one_le hN1 hr
  have hsq : ((r : ℝ) / ((r : ℝ) - 1)) ^ 2 ≤ (((N₁ + 1 : ℕ) : ℝ) / (N₁ : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg (le_of_lt hr_pos) (le_of_lt hr1)) hratio 2
  have hfrac : (3 * (r : ℝ) - 1) / ((r : ℝ) - 1) ^ 2 ≤
      3 * (((N₁ + 1 : ℕ) : ℝ) / (N₁ : ℝ)) ^ 2 / (r : ℝ) := by
    have h1 : (3 * (r : ℝ) - 1) / ((r : ℝ) - 1) ^ 2 ≤ 3 * (r : ℝ) / ((r : ℝ) - 1) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    have h2 : 3 * (r : ℝ) / ((r : ℝ) - 1) ^ 2 = 3 * ((r : ℝ) / ((r : ℝ) - 1)) ^ 2 / (r : ℝ) := by
      field_simp
    have h3 : 3 * ((r : ℝ) / ((r : ℝ) - 1)) ^ 2 / (r : ℝ) ≤
        3 * (((N₁ + 1 : ℕ) : ℝ) / (N₁ : ℝ)) ^ 2 / (r : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) (le_of_lt hr_pos)
    linarith
  have hE : localE lam r ≤ 1 + (lam * 3 * (((N₁ + 1 : ℕ) : ℝ) / (N₁ : ℝ)) ^ 2) / (r : ℝ) := by
    unfold localE
    have hmul := mul_le_mul_of_nonneg_left hfrac hlam
    have hrew1 : lam * ((3 * (r : ℝ) - 1) / ((r : ℝ) - 1) ^ 2) =
        lam * (3 * (r : ℝ) - 1) / ((r : ℝ) - 1) ^ 2 := by ring
    have hrew2 : lam * (3 * (((N₁ + 1 : ℕ) : ℝ) / (N₁ : ℝ)) ^ 2 / (r : ℝ)) =
        (lam * 3 * (((N₁ + 1 : ℕ) : ℝ) / (N₁ : ℝ)) ^ 2) / (r : ℝ) := by ring
    linarith
  have hexp := Real.add_one_le_exp ((lam * 3 * (((N₁ + 1 : ℕ) : ℝ) / (N₁ : ℝ)) ^ 2) / (r : ℝ))
  linarith

/-- Master infinite-tail prime charge bound combining Abel #1, Abel #2, `exp_le_inv_sub_pow_eight`,
    and division by `L^K` (leaving ONLY negative powers of `L = log (N₁ + 1)`!). -/
theorem tail_prime_charge_le {N₁ M K : ℕ} (hN1 : 3 ≤ N₁) (hNM : N₁ < M) (hK1 : 1 ≤ K)
    {lam T₀ : ℝ} (hlam : 0 ≤ lam) (hT0 : T₀ ≤ Chebyshev.theta N₁)
    (hK_ge : lam * 3 * (((N₁ + 1 : ℕ) : ℝ) / (N₁ : ℝ)) ^ 2 * Real.log 4 ≤ (K : ℝ))
    (hm_cond : ((K - 1 : ℕ) : ℝ) ≤ 2 * Real.log ((N₁ + 1 : ℕ) : ℝ))
    (hCeff_nn : 0 ≤ Real.log 4 - T₀ / ((N₁ + 1 : ℕ) : ℝ))
    (hx_lt8 : (lam * 3 * (((N₁ + 1 : ℕ) : ℝ) / (N₁ : ℝ)) ^ 2) *
      (Real.log 4 - T₀ / ((N₁ + 1 : ℕ) : ℝ)) / Real.log ((N₁ + 1 : ℕ) : ℝ) < 8) :
    let ratioSq : ℝ := (((N₁ + 1 : ℕ) : ℝ) / (N₁ : ℝ)) ^ 2
    let cVal : ℝ := lam * 3 * ratioSq
    let L : ℝ := Real.log ((N₁ + 1 : ℕ) : ℝ)
    let xExp : ℝ := cVal * (Real.log 4 - T₀ / ((N₁ + 1 : ℕ) : ℝ)) / L
    ∑ q ∈ (Finset.Ioc N₁ M).filter Nat.Prime,
      (((q : ℝ) - 1)⁻¹ ^ 2) * (∏ r ∈ (Finset.Ioc N₁ q).filter Nat.Prime, localE lam r) ≤
      (((1 - xExp / 8)⁻¹) ^ 8) * ratioSq *
        ((Real.log 4 * ((N₁ + 1 : ℕ) : ℝ) - T₀) / (((N₁ + 1 : ℕ) : ℝ) ^ 2 * L) +
          (Real.log 4 / ((N₁ + 1 : ℕ) : ℝ)) *
            ∑ j ∈ Finset.range K, (((K - 1).factorial : ℝ) / (j.factorial : ℝ)) / L ^ (K - j)) := by
  intro ratioSq cVal L xExp
  have hL_pos : 0 < L := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hcVal_nn : 0 ≤ cVal := by
    have : 0 ≤ ratioSq := sq_nonneg _
    exact mul_nonneg (mul_nonneg hlam (by norm_num)) this
  have hxExp_nn : 0 ≤ xExp := div_nonneg (mul_nonneg hcVal_nn hCeff_nn) (le_of_lt hL_pos)
  have hA_le : Real.exp xExp ≤ ((1 - xExp / 8)⁻¹) ^ 8 := exp_le_inv_sub_pow_eight hxExp_nn hx_lt8
  -- Step 1: pointwise bound for each prime q ∈ (N₁, M]
  have hpt : ∀ q ∈ (Finset.Ioc N₁ M).filter Nat.Prime,
      (((q : ℝ) - 1)⁻¹ ^ 2) * (∏ r ∈ (Finset.Ioc N₁ q).filter Nat.Prime, localE lam r) ≤
        (Real.exp xExp * ratioSq / L ^ K) * ((Real.log q) ^ K / (q : ℝ) ^ 2) := by
    intro q hq
    have hNq : N₁ < q := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
    have hq_ge : N₁ + 1 ≤ q := by omega
    have hlogq_ge : L ≤ Real.log q := Real.log_le_log (by positivity) (Nat.cast_le.mpr hq_ge)
    have hratio_ge1 : 1 ≤ Real.log q / L := (one_le_div hL_pos).mpr hlogq_ge
    -- Product bound via exp + Abel #1
    have hprod_le_exp : ∏ r ∈ (Finset.Ioc N₁ q).filter Nat.Prime, localE lam r ≤
        Real.exp (cVal * ∑ r ∈ (Finset.Ioc N₁ q).filter Nat.Prime, ((r : ℝ))⁻¹) := by
      have h1 : ∏ r ∈ (Finset.Ioc N₁ q).filter Nat.Prime, localE lam r ≤
          ∏ r ∈ (Finset.Ioc N₁ q).filter Nat.Prime, Real.exp (cVal / (r : ℝ)) := by
        refine Finset.prod_le_prod₀ ?_ ?_
        · intro r hr
          exact localE_nonneg hlam (Finset.mem_filter.mp hr).2.one_lt
        · intro r hr
          have hNr : N₁ < r := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1
          exact localE_le_exp_div hlam (by omega) hNr
      rw [← Real.exp_sum] at h1
      have hsum_eq : ∑ r ∈ (Finset.Ioc N₁ q).filter Nat.Prime, cVal / (r : ℝ) =
          cVal * ∑ r ∈ (Finset.Ioc N₁ q).filter Nat.Prime, ((r : ℝ))⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by rw [div_eq_mul_inv]
      rwa [hsum_eq] at h1
    have habel1 := sum_inv_prime_Ioc_le hN1 hNq hT0
    have hexp_arg : cVal * ∑ r ∈ (Finset.Ioc N₁ q).filter Nat.Prime, ((r : ℝ))⁻¹ ≤
        xExp + (cVal * Real.log 4) * Real.log (Real.log q / L) := by
      have hmul := mul_le_mul_of_nonneg_left habel1 hcVal_nn
      have hrhs : cVal * ((Real.log 4 - T₀ / ((N₁ + 1 : ℕ) : ℝ)) / L +
          Real.log 4 * Real.log (Real.log q / L)) =
          xExp + (cVal * Real.log 4) * Real.log (Real.log q / L) := by
        simp only [xExp]; ring
      linarith
    have hprod_le_rpow : ∏ r ∈ (Finset.Ioc N₁ q).filter Nat.Prime, localE lam r ≤
        Real.exp xExp * ((Real.log q) ^ K / L ^ K) := by
      calc ∏ r ∈ (Finset.Ioc N₁ q).filter Nat.Prime, localE lam r
          ≤ Real.exp (cVal * ∑ r ∈ (Finset.Ioc N₁ q).filter Nat.Prime, ((r : ℝ))⁻¹) := hprod_le_exp
        _ ≤ Real.exp (xExp + (cVal * Real.log 4) * Real.log (Real.log q / L)) :=
            Real.exp_le_exp.mpr hexp_arg
        _ = Real.exp xExp * Real.exp ((cVal * Real.log 4) * Real.log (Real.log q / L)) :=
            Real.exp_add _ _
        _ = Real.exp xExp * (Real.log q / L) ^ (cVal * Real.log 4) := by
            rw [Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hratio_ge1)]
            congr 1; ring_nf
        _ ≤ Real.exp xExp * (Real.log q / L) ^ (K : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos _))
            exact Real.rpow_le_rpow_of_exponent_le hratio_ge1 hK_ge
        _ = Real.exp xExp * ((Real.log q) ^ K / L ^ K) := by
            rw [Real.rpow_natCast, div_pow]
    have hinv_le := inv_sub_one_sq_le (by omega : 1 ≤ N₁) hNq
    have hprod_nn : 0 ≤ ∏ r ∈ (Finset.Ioc N₁ q).filter Nat.Prime, localE lam r :=
      Finset.prod_nonneg fun r hr => localE_nonneg hlam (Finset.mem_filter.mp hr).2.one_lt
    have hmul := mul_le_mul hinv_le hprod_le_rpow hprod_nn (div_nonneg (sq_nonneg _) (sq_nonneg _))
    have hrew : (ratioSq / (q : ℝ) ^ 2) * (Real.exp xExp * ((Real.log q) ^ K / L ^ K)) =
        (Real.exp xExp * ratioSq / L ^ K) * ((Real.log q) ^ K / (q : ℝ) ^ 2) := by ring
    linarith
  -- Step 2: sum over q and apply Abel #2 at m = K - 1!
  have hsum1 : ∑ q ∈ (Finset.Ioc N₁ M).filter Nat.Prime,
      (((q : ℝ) - 1)⁻¹ ^ 2) * (∏ r ∈ (Finset.Ioc N₁ q).filter Nat.Prime, localE lam r) ≤
      (Real.exp xExp * ratioSq / L ^ K) *
        ∑ q ∈ (Finset.Ioc N₁ M).filter Nat.Prime, (Real.log q) ^ K / (q : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hpt
  have hK_eq : (K - 1) + 1 = K := by omega
  have habel2 := sum_prime_log_pow_div_sq_le (K - 1) hN1 hNM hT0 hm_cond
  rw [hK_eq] at habel2
  -- Step 3: divide Abel #2 RHS by L^K cleanly!
  have hdiv_eq :
      ((Real.log 4 * ((N₁ + 1 : ℕ) : ℝ) - T₀) * L ^ (K - 1) / ((N₁ + 1 : ℕ) : ℝ) ^ 2 +
        Real.log 4 * (-F_poly (K - 1) ((N₁ + 1 : ℕ) : ℝ))) / L ^ K =
      (Real.log 4 * ((N₁ + 1 : ℕ) : ℝ) - T₀) / (((N₁ + 1 : ℕ) : ℝ) ^ 2 * L) +
        (Real.log 4 / ((N₁ + 1 : ℕ) : ℝ)) *
          ∑ j ∈ Finset.range K, (((K - 1).factorial : ℝ) / (j.factorial : ℝ)) / L ^ (K - j) := by
    have hLK : L ^ K = L ^ (K - 1) * L := by
      conv_lhs => rw [← hK_eq, pow_succ]
    have hL_ne : L ≠ 0 := ne_of_gt hL_pos
    have hLK_ne : L ^ K ≠ 0 := pow_ne_zero K hL_ne
    have hLm_ne : L ^ (K - 1) ≠ 0 := pow_ne_zero (K - 1) hL_ne
    have hN1_ne : ((N₁ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [add_div]
    congr 1
    · rw [hLK]; field_simp
    · unfold F_poly
      rw [hK_eq]
      have hneg : -(-(((K - 1).factorial : ℝ) / ((N₁ + 1 : ℕ) : ℝ)) *
          ∑ j ∈ Finset.range K, L ^ j / (j.factorial : ℝ)) =
          (((K - 1).factorial : ℝ) / ((N₁ + 1 : ℕ) : ℝ)) *
          ∑ j ∈ Finset.range K, L ^ j / (j.factorial : ℝ) := by ring
      rw [hneg, mul_div_assoc, mul_div_assoc, ← mul_assoc, Finset.mul_sum, Finset.sum_div,
          Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < K := Finset.mem_range.mp hj
      have hpow_split : L ^ K = L ^ j * L ^ (K - j) := by
        rw [← pow_add, show j + (K - j) = K by omega]
      have hLj_ne : L ^ j ≠ 0 := pow_ne_zero j hL_ne
      have hLkj_ne : L ^ (K - j) ≠ 0 := pow_ne_zero (K - j) hL_ne
      have hfj_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      rw [hpow_split]
      field_simp
  have hcoef_nn : 0 ≤ Real.exp xExp * ratioSq / L ^ K :=
    div_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (sq_nonneg _)) (pow_nonneg (le_of_lt hL_pos) _)
  have hstep2 :
      (Real.exp xExp * ratioSq / L ^ K) *
        ∑ q ∈ (Finset.Ioc N₁ M).filter Nat.Prime, (Real.log q) ^ K / (q : ℝ) ^ 2 ≤
      Real.exp xExp * ratioSq *
        ((Real.log 4 * ((N₁ + 1 : ℕ) : ℝ) - T₀) / (((N₁ + 1 : ℕ) : ℝ) ^ 2 * L) +
          (Real.log 4 / ((N₁ + 1 : ℕ) : ℝ)) *
            ∑ j ∈ Finset.range K, (((K - 1).factorial : ℝ) / (j.factorial : ℝ)) / L ^ (K - j)) := by
    have hmul := mul_le_mul_of_nonneg_left habel2 hcoef_nn
    have hrew : (Real.exp xExp * ratioSq / L ^ K) *
        ((Real.log 4 * ((N₁ + 1 : ℕ) : ℝ) - T₀) * L ^ (K - 1) / ((N₁ + 1 : ℕ) : ℝ) ^ 2 +
          Real.log 4 * (-F_poly (K - 1) ((N₁ + 1 : ℕ) : ℝ))) =
        Real.exp xExp * ratioSq *
        (((Real.log 4 * ((N₁ + 1 : ℕ) : ℝ) - T₀) * L ^ (K - 1) / ((N₁ + 1 : ℕ) : ℝ) ^ 2 +
          Real.log 4 * (-F_poly (K - 1) ((N₁ + 1 : ℕ) : ℝ))) / L ^ K) := by ring
    rw [hrew, hdiv_eq] at hmul
    exact hmul
  have hrhs_nn : 0 ≤ (Real.log 4 * ((N₁ + 1 : ℕ) : ℝ) - T₀) / (((N₁ + 1 : ℕ) : ℝ) ^ 2 * L) +
      (Real.log 4 / ((N₁ + 1 : ℕ) : ℝ)) *
        ∑ j ∈ Finset.range K, (((K - 1).factorial : ℝ) / (j.factorial : ℝ)) / L ^ (K - j) := by
    have hN1_pos : (0 : ℝ) < ((N₁ + 1 : ℕ) : ℝ) := by positivity
    have hnum_nn : 0 ≤ Real.log 4 * ((N₁ + 1 : ℕ) : ℝ) - T₀ := by
      have h1 := mul_le_mul_of_nonneg_right hCeff_nn (le_of_lt hN1_pos)
      have h2 : (Real.log 4 - T₀ / ((N₁ + 1 : ℕ) : ℝ)) * ((N₁ + 1 : ℕ) : ℝ) =
          Real.log 4 * ((N₁ + 1 : ℕ) : ℝ) - T₀ := by field_simp
      linarith
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    apply add_nonneg
    · exact div_nonneg hnum_nn (mul_nonneg (sq_nonneg _) (le_of_lt hL_pos))
    · apply mul_nonneg (div_nonneg hlog4_nn (le_of_lt hN1_pos))
      exact Finset.sum_nonneg fun j _ =>
        div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg (le_of_lt hL_pos) _)
  have hstep3 : Real.exp xExp * ratioSq *
      ((Real.log 4 * ((N₁ + 1 : ℕ) : ℝ) - T₀) / (((N₁ + 1 : ℕ) : ℝ) ^ 2 * L) +
        (Real.log 4 / ((N₁ + 1 : ℕ) : ℝ)) *
          ∑ j ∈ Finset.range K, (((K - 1).factorial : ℝ) / (j.factorial : ℝ)) / L ^ (K - j)) ≤
      (((1 - xExp / 8)⁻¹) ^ 8) * ratioSq *
      ((Real.log 4 * ((N₁ + 1 : ℕ) : ℝ) - T₀) / (((N₁ + 1 : ℕ) : ℝ) ^ 2 * L) +
        (Real.log 4 / ((N₁ + 1 : ℕ) : ℝ)) *
          ∑ j ∈ Finset.range K, (((K - 1).factorial : ℝ) / (j.factorial : ℝ)) / L ^ (K - j)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA_le (sq_nonneg _)) hrhs_nn
  exact le_trans hsum1 (le_trans hstep2 hstep3)

end Erdos203
