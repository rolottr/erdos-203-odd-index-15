import Erdos203.Defs
import Erdos203.EulerKernel
import Erdos203.ChebyshevTail
import Erdos203.CertificateData

open scoped BigOperators Chebyshev

namespace Erdos203

/-- Stage threshold schedule `δ_q ∈ (0, 1)` for all primes `q ≥ 5`. -/
noncomputable def certDelta (q : ℕ) : ℝ :=
  if q ≤ 71 then (headDqNum q : ℝ) / (CERT_DQ_DEN : ℝ)
  else if q ≤ 8192 then (CERT_DQT_MID_NUM : ℝ) / (CERT_DQ_DEN : ℝ)
  else (CERT_DQT_INF_NUM : ℝ) / (CERT_DQ_DEN : ℝ)

/-- Stage density inflation factor `λ_r` (`9/8` at `r = 3`, `(1 - δ_r)⁻¹` for `r ≥ 5`). -/
noncomputable def certLam (r : ℕ) : ℝ :=
  if r = 3 then (9 : ℝ) / 8
  else (1 - certDelta r)⁻¹

theorem headPrimes_props :
    headPrimes.Nodup ∧ (∀ q ∈ headPrimes, q.Prime ∧ 5 ≤ q ∧ q ≤ 71 ∧ 1 ≤ headDqNum q ∧ headDqNum q < CERT_DQ_DEN) := by
  refine ⟨by decide, ?_⟩
  intro q hq
  simp only [headPrimes, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by decide, by decide, by decide, by decide⟩

theorem certDelta_pos {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) : 0 < certDelta q := by
  unfold certDelta
  split_ifs with h1 h2
  · have hmem : q ∈ headPrimes := by
      have : q ≤ 71 := h1
      interval_cases q <;> first | decide | (exfalso; exact absurd hq (by norm_num))
    have hd := (headPrimes_props.2 q hmem).2.2.2.1
    exact div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num [CERT_DQ_DEN])
  · norm_num [CERT_DQT_MID_NUM, CERT_DQ_DEN]
  · norm_num [CERT_DQT_INF_NUM, CERT_DQ_DEN]

theorem certDelta_lt_one {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) : certDelta q < 1 := by
  unfold certDelta
  split_ifs with h1 h2
  · have hmem : q ∈ headPrimes := by
      interval_cases q <;> first | decide | (exfalso; exact absurd hq (by norm_num))
    have hd := (headPrimes_props.2 q hmem).2.2.2.2
    rw [div_lt_one (by norm_num [CERT_DQ_DEN])]
    exact_mod_cast hd
  · norm_num [CERT_DQT_MID_NUM, CERT_DQ_DEN]
  · norm_num [CERT_DQT_INF_NUM, CERT_DQ_DEN]

theorem certLam_nonneg {r : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) : 0 ≤ certLam r := by
  unfold certLam
  split_ifs with h3
  · norm_num
  · have hr5 : 5 ≤ r := by
      have := hr.two_le
      have hne4 : r ≠ 4 := fun h => by subst h; norm_num at hr
      omega
    have hlt := certDelta_lt_one hr hr5
    exact inv_nonneg.mpr (by linarith)

theorem certLam_eq_head {r : ℕ} (hr : r = 3 ∨ r ∈ headPrimes) :
    certLam r = (lamNum r : ℝ) / (lamDen r : ℝ) := by
  rcases hr with rfl | hmem
  · norm_num [certLam, lamNum, lamDen]
  · have hp := headPrimes_props.2 r hmem
    have hne3 : r ≠ 3 := by omega
    have hle71 : r ≤ 71 := hp.2.2.1
    have hdlt : headDqNum r < CERT_DQ_DEN := hp.2.2.2.2
    simp only [certLam, hne3, ↓reduceIte, certDelta, hle71, lamNum, lamDen, beq_iff_eq]
    have hsub : ((CERT_DQ_DEN - headDqNum r : ℕ) : ℝ) = (CERT_DQ_DEN : ℝ) - (headDqNum r : ℝ) :=
      Nat.cast_sub (le_of_lt hdlt)
    rw [hsub]
    have h50 : (CERT_DQ_DEN : ℝ) ≠ 0 := by norm_num [CERT_DQ_DEN]
    have hden : (CERT_DQ_DEN : ℝ) - (headDqNum r : ℝ) ≠ 0 := by
      have : (headDqNum r : ℝ) < (CERT_DQ_DEN : ℝ) := Nat.cast_lt.mpr hdlt
      linarith
    field_simp

theorem certLam_eq_mid {q : ℕ} (hq1 : 71 < q) (hq2 : q ≤ 8192) :
    certLam q = (CERT_DQ_DEN : ℝ) / ((CERT_DQ_DEN - CERT_DQT_MID_NUM : ℕ) : ℝ) := by
  have hne3 : q ≠ 3 := by omega
  have hnot71 : ¬ q ≤ 71 := by omega
  simp only [certLam, hne3, ↓reduceIte, certDelta, hnot71, hq2]
  norm_num [CERT_DQ_DEN, CERT_DQT_MID_NUM]

theorem certLam_eq_inf {q : ℕ} (hq : 8192 < q) :
    certLam q = (CERT_DQ_DEN : ℝ) / ((CERT_DQ_DEN - CERT_DQT_INF_NUM : ℕ) : ℝ) := by
  have hne3 : q ≠ 3 := by omega
  have hnot71 : ¬ q ≤ 71 := by omega
  have hnot8192 : ¬ q ≤ 8192 := by omega
  simp only [certLam, hne3, ↓reduceIte, certDelta, hnot71, hnot8192]
  norm_num [CERT_DQ_DEN, CERT_DQT_INF_NUM]

/-- Soundness of `ceilDiv`: `a ≤ ceilDiv a b * b` whenever `0 < b`. -/
theorem le_ceilDiv_mul {a b : ℕ} (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  unfold ceilDiv
  have h := Nat.div_add_mod (a + b - 1) b
  have hmod : (a + b - 1) % b < b := Nat.mod_lt _ hb
  have hcomm : (a + b - 1) / b * b = b * ((a + b - 1) / b) := mul_comm _ _
  have hsum : b * ((a + b - 1) / b) + (a + b - 1) % b + 1 = a + b := by omega
  omega

theorem div_le_ceilDiv_real {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast le_ceilDiv_mul hb

/-- Soundness of `isSortedLt`: implies `List.Pairwise (· < ·)` and hence `List.Nodup`. -/
theorem isSortedLt_pairwise : ∀ {l : List ℕ}, isSortedLt l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isSortedLt, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := isSortedLt_pairwise h.2
    rw [List.pairwise_cons]
    refine ⟨?_, ih⟩
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hrest
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp ih).1 x hrest)

theorem isSortedLt_nodup {l : List ℕ} (h : isSortedLt l = true) : l.Nodup :=
  (isSortedLt_pairwise h).imp (fun hlt => ne_of_lt hlt)

theorem smallPrimes89_prime : ∀ d ∈ smallPrimes89, d.Prime := by
  intro d hd
  simp only [smallPrimes89, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

private def checkSmall90Complete : Bool :=
  (List.range 91).all fun n =>
    smallPrimes89.contains n || n < 2 ||
      [2, 3, 5, 7].any (fun d => d < n && n % d == 0)

private theorem checkSmall90Complete_ok : checkSmall90Complete = true := by decide

theorem mem_smallPrimes89_of_prime_le_90 {d : ℕ} (hd : d.Prime) (hle : d ≤ 90) :
    d ∈ smallPrimes89 := by
  have h := List.all_eq_true.mp checkSmall90Complete_ok d (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, List.any_eq_true,
             Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (hmem | hlt2) | ⟨k, hk, hklt, hkdvd⟩
  · exact hmem
  · have := hd.two_le; omega
  · exfalso
    have hk2 : 2 ≤ k := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl <;> omega
    have hdiv : k ∣ d := Nat.dvd_of_mod_eq_zero hkdvd
    rcases (Nat.dvd_prime hd).mp hdiv with h1 | h2 <;> omega

theorem prime_of_isPrimeSmall {n : ℕ} (hle : n ≤ 8192) (h : isPrimeSmall n = true) : n.Prime := by
  simp only [isPrimeSmall, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
             List.contains_eq_mem, List.all_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨hn2, hmem | hndvd⟩
  · exact smallPrimes89_prime n hmem
  · by_contra hnp
    have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hmf_le90 : n.minFac ≤ 90 := by nlinarith
    have hmf_mem : n.minFac ∈ smallPrimes89 := mem_smallPrimes89_of_prime_le_90 hmf_prime hmf_le90
    exact hndvd n.minFac hmf_mem (Nat.mod_eq_zero_of_dvd hmf_dvd)

theorem not_prime_of_hasSmallDiv89 {n : ℕ} (h : hasSmallDiv89 n = true) : ¬ n.Prime := by
  simp only [hasSmallDiv89, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨d, hd_mem, hd_lt, hd_mod⟩
  intro hnp
  have hd_prime := smallPrimes89_prime d hd_mem
  have hd_dvd : d ∣ n := Nat.dvd_of_mod_eq_zero hd_mod
  rcases (Nat.dvd_prime hnp).mp hd_dvd with h1 | h2
  · have := hd_prime.two_le; omega
  · omega

theorem checkMidOne_sound {n : ℕ} {ps ps' : List ℕ} (hn : n ≤ 8192)
    (h : checkMidOne n ps = some ps') :
    (ps = n :: ps' ∧ n.Prime) ∨ (ps = ps' ∧ ¬ n.Prime) := by
  cases ps with
  | nil =>
    simp only [checkMidOne] at h
    split at h
    · next hd =>
      injection h with hps'; subst hps'
      right; exact ⟨rfl, not_prime_of_hasSmallDiv89 hd⟩
    · cases h
  | cons q qs =>
    simp only [checkMidOne] at h
    split at h
    · next hnq =>
      have hnq' : n = q := by simpa using hnq
      subst hnq'
      split at h
      · next hpr =>
        injection h with hps'; subst hps'
        left; exact ⟨rfl, prime_of_isPrimeSmall hn hpr⟩
      · cases h
    · split at h
      · next hd =>
        injection h with hps'; subst hps'
        right; exact ⟨rfl, not_prime_of_hasSmallDiv89 hd⟩
      · cases h

/-- Range-completeness predicate for a list of primes on `[lo, hi)`. -/
def IsMidRange (lo hi : ℕ) (ps : List ℕ) : Prop :=
  ps.Pairwise (· < ·) ∧
  (∀ q ∈ ps, q.Prime ∧ lo ≤ q ∧ q < hi) ∧
  (∀ m, lo ≤ m → m < hi → m.Prime → m ∈ ps)

theorem isMidRange_append_of_le {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) {l1 l2 : List ℕ}
    (h1 : IsMidRange a b l1) (h2 : IsMidRange b c l2) :
    IsMidRange a c (l1 ++ l2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_append]
    exact ⟨h1.1, h2.1, fun x hx y hy => by
      have := (h1.2.1 x hx).2.2; have := (h2.2.1 y hy).2.1; omega⟩
  · intro q hq
    rcases List.mem_append.mp hq with h | h
    · have := h1.2.1 q h; exact ⟨this.1, this.2.1, by omega⟩
    · have := h2.2.1 q h; exact ⟨this.1, by omega, this.2.2⟩
  · intro m hm1 hm2 hmp
    rw [List.mem_append]
    by_cases hmb : m < b
    · left; exact h1.2.2 m hm1 hmb hmp
    · right; exact h2.2.2 m (by omega) hm2 hmp

theorem checkMidSeq_sound : ∀ {k n : ℕ} {ps ps' : List ℕ},
    n + k ≤ 8193 → checkMidSeq k n ps = some ps' →
    ∃ pre : List ℕ, ps = pre ++ ps' ∧ IsMidRange n (n + k) pre
  | 0, n, ps, ps', _, h => by
    simp only [checkMidSeq, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, List.Pairwise.nil, fun _ hq => by simp at hq, fun m h1 h2 _ => by omega⟩
  | k + 1, n, ps, ps', hle, h => by
    unfold checkMidSeq at h
    cases h1 : checkMidOne n ps with
    | none => simp [h1] at h
    | some ps1 =>
      rw [h1] at h
      have hstep := checkMidOne_sound (by omega) h1
      obtain ⟨pre, hps1, hrange⟩ := checkMidSeq_sound (by omega : (n + 1) + k ≤ 8193) h
      have hrange' : IsMidRange (n + 1) (n + (k + 1)) pre := by
        simpa [show n + 1 + k = n + (k + 1) by omega] using hrange
      rcases hstep with ⟨rfl, hnp⟩ | ⟨rfl, hnnp⟩
      · refine ⟨n :: pre, by simp [hps1], ?_, ?_, ?_⟩
        · rw [List.pairwise_cons]
          exact ⟨fun x hx => by have := (hrange'.2.1 x hx).2.1; omega, hrange'.1⟩
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hp
          · exact ⟨hnp, le_refl q, by omega⟩
          · have := hrange'.2.1 q hp; exact ⟨this.1, by omega, this.2.2⟩
        · intro m hm1 hm2 hmp
          rcases eq_or_lt_of_le hm1 with rfl | hgt
          · simp
          · exact List.mem_cons_of_mem n (hrange'.2.2 m (by omega) hm2 hmp)
      · refine ⟨pre, hps1, hrange'.1, ?_, ?_⟩
        · intro q hq; have := hrange'.2.1 q hq; exact ⟨this.1, by omega, this.2.2⟩
        · intro m hm1 hm2 hmp
          rcases eq_or_lt_of_le hm1 with rfl | hgt
          · exact absurd hmp hnnp
          · exact hrange'.2.2 m (by omega) hm2 hmp

theorem checkMidBlocks_sound : ∀ {b n : ℕ} {ps ps' : List ℕ},
    n + 8 * b ≤ 8193 → checkMidBlocks b n ps = some ps' →
    ∃ pre : List ℕ, ps = pre ++ ps' ∧ IsMidRange n (n + 8 * b) pre
  | 0, n, ps, ps', _, h => by
    simp only [checkMidBlocks, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, List.Pairwise.nil, fun _ hq => by simp at hq, fun m h1 h2 _ => by omega⟩
  | b + 1, n, ps, ps', hle, h => by
    unfold checkMidBlocks at h
    cases h1 : checkMidSeq 8 n ps with
    | none => simp [h1] at h
    | some ps1 =>
      rw [h1] at h
      obtain ⟨pre1, hps1, hr1⟩ := checkMidSeq_sound (by omega) h1
      obtain ⟨pre2, hps2, hr2⟩ := checkMidBlocks_sound (by omega : (n + 8) + 8 * b ≤ 8193) h
      have hr2' : IsMidRange (n + 8) (n + 8 * (b + 1)) pre2 := by
        simpa [show n + 8 + 8 * b = n + 8 * (b + 1) by omega] using hr2
      refine ⟨pre1 ++ pre2, by rw [hps1, hps2, List.append_assoc],
              isMidRange_append_of_le (by omega) (by omega) hr1 hr2'⟩

theorem checkMidRange_sound {blocks rem start : ℕ} {ps : List ℕ}
    (hle : start + 8 * blocks + rem ≤ 8193)
    (h : checkMidRange blocks rem start ps = true) :
    IsMidRange start (start + 8 * blocks + rem) ps := by
  unfold checkMidRange at h
  cases h1 : checkMidBlocks blocks start ps with
  | none => simp [h1] at h
  | some ps1 =>
    simp only [h1] at h
    cases h2 : checkMidSeq rem (start + 8 * blocks) ps1 with
    | none => simp [h2] at h
    | some ps2 =>
      simp only [h2] at h
      cases ps2 with
      | cons _ _ => simp at h
      | nil =>
        obtain ⟨pre1, hps1, hr1⟩ := checkMidBlocks_sound (by omega) h1
        obtain ⟨pre2, hps2, hr2⟩ := checkMidSeq_sound (by omega) h2
        have hps_eq : ps = pre1 ++ pre2 := by rw [hps1, hps2, List.append_nil]
        rw [hps_eq]
        exact isMidRange_append_of_le (by omega) (by omega) hr1 hr2

theorem midPrimes_props :
    midPrimes.Pairwise (· < ·) ∧
    (∀ q, q ∈ midPrimes ↔ q.Prime ∧ 71 < q ∧ q ≤ 8192) := by
  have h0  := checkMidRange_sound (by decide) midChunk_0_complete
  have h1  := checkMidRange_sound (by decide) midChunk_1_complete
  have h2  := checkMidRange_sound (by decide) midChunk_2_complete
  have h3  := checkMidRange_sound (by decide) midChunk_3_complete
  have h4  := checkMidRange_sound (by decide) midChunk_4_complete
  have h5  := checkMidRange_sound (by decide) midChunk_5_complete
  have h6  := checkMidRange_sound (by decide) midChunk_6_complete
  have h7  := checkMidRange_sound (by decide) midChunk_7_complete
  have h8  := checkMidRange_sound (by decide) midChunk_8_complete
  have h9  := checkMidRange_sound (by decide) midChunk_9_complete
  have h10 := checkMidRange_sound (by decide) midChunk_10_complete
  have h11 := checkMidRange_sound (by decide) midChunk_11_complete
  have h12 := checkMidRange_sound (by decide) midChunk_12_complete
  have h13 := checkMidRange_sound (by decide) midChunk_13_complete
  have h14 := checkMidRange_sound (by decide) midChunk_14_complete
  have h15 := checkMidRange_sound (by decide) midChunk_15_complete
  have c1  := isMidRange_append_of_le (by decide) (by decide) h0  h1
  have c2  := isMidRange_append_of_le (by decide) (by decide) c1  h2
  have c3  := isMidRange_append_of_le (by decide) (by decide) c2  h3
  have c4  := isMidRange_append_of_le (by decide) (by decide) c3  h4
  have c5  := isMidRange_append_of_le (by decide) (by decide) c4  h5
  have c6  := isMidRange_append_of_le (by decide) (by decide) c5  h6
  have c7  := isMidRange_append_of_le (by decide) (by decide) c6  h7
  have c8  := isMidRange_append_of_le (by decide) (by decide) c7  h8
  have c9  := isMidRange_append_of_le (by decide) (by decide) c8  h9
  have c10 := isMidRange_append_of_le (by decide) (by decide) c9  h10
  have c11 := isMidRange_append_of_le (by decide) (by decide) c10 h11
  have c12 := isMidRange_append_of_le (by decide) (by decide) c11 h12
  have c13 := isMidRange_append_of_le (by decide) (by decide) c12 h13
  have c14 := isMidRange_append_of_le (by decide) (by decide) c13 h14
  have c15 := isMidRange_append_of_le (by decide) (by decide) c14 h15
  have hall : IsMidRange 72 8193 midPrimes := by simpa [midPrimes, List.append_assoc] using c15
  refine ⟨hall.1, fun q => ⟨fun hq => ?_, fun ⟨hp, h1, h2⟩ => hall.2.2 q (by omega) (by omega) hp⟩⟩
  have h := hall.2.1 q hq
  exact ⟨h.1, by omega, by omega⟩

theorem midPrimes_nodup : midPrimes.Nodup :=
  midPrimes_props.1.imp (fun h => ne_of_lt h)

/-- Helper: `sumListNat l = l.sum`. -/
theorem sumListNat_eq_sum : ∀ l : List ℕ, sumListNat l = l.sum
  | [] => rfl
  | x :: xs => by simp only [sumListNat, List.sum_cons, sumListNat_eq_sum xs]

/-- Soundness of a single `checkThetaChunk`: bounds sum of `log p` over primes in `(lo, hi]`. -/
theorem checkThetaChunk_sound {lo hi : ℕ} {pk : List (ℕ × ℕ)} (hhi : hi ≤ 8192)
    (h : checkThetaChunk lo hi pk = true) :
    ((sumListNat (pk.map Prod.snd) : ℕ) : ℝ) / 4 * Real.log 2 ≤
      ∑ p ∈ (Finset.Ioc lo hi).filter Nat.Prime, Real.log p := by
  simp only [checkThetaChunk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have hnd : (pk.map Prod.fst).Nodup := isSortedLt_nodup h.1
  have hsub : (pk.map Prod.fst).toFinset ⊆ (Finset.Ioc lo hi).filter Nat.Prime := by
    intro p hp
    rw [List.mem_toFinset, List.mem_map] at hp
    rcases hp with ⟨⟨p', k'⟩, hmem, rfl⟩
    have hitem := h.2 (p', k') hmem
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨hitem.1.1.1, hitem.1.1.2⟩, prime_of_isPrimeSmall (by omega) hitem.1.2⟩
  have hle_sum : ∑ p ∈ (pk.map Prod.fst).toFinset, Real.log p ≤
      ∑ p ∈ (Finset.Ioc lo hi).filter Nat.Prime, Real.log p := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
    intro p hp _
    exact Real.log_nonneg (by have := (Finset.mem_filter.mp hp).2.one_lt; exact_mod_cast (by omega : 1 ≤ p))
  -- Prove `(sumListNat (pk.map Prod.snd) : ℝ) / 4 * log 2 ≤ (pk.map (fun x => log x.1)).sum`
  have hlist : ∀ l : List (ℕ × ℕ),
      (∀ x ∈ l, lo < x.1 ∧ x.1 ≤ hi ∧ isPrimeSmall x.1 = true ∧ 2 ^ x.2 ≤ x.1 ^ 4) →
      ((sumListNat (l.map Prod.snd) : ℕ) : ℝ) / 4 * Real.log 2 ≤
        (l.map (fun x => Real.log (x.1 : ℝ))).sum := by
    intro l hl
    induction l with
    | nil => simp [sumListNat]
    | cons x xs ih =>
      have hx := hl x (by simp)
      have hxs := ih (fun y hy => hl y (by simp [hy]))
      simp only [List.map_cons, sumListNat, List.sum_cons, Nat.cast_add]
      have hterm : ((x.2 : ℕ) : ℝ) / 4 * Real.log 2 ≤ Real.log (x.1 : ℝ) := by
        have hpow_le : ((2 ^ x.2 : ℕ) : ℝ) ≤ ((x.1 ^ 4 : ℕ) : ℝ) := Nat.cast_le.mpr hx.2.2.2
        have hpos : (0 : ℝ) < ((2 ^ x.2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
        have hlog := Real.log_le_log hpos hpow_le
        push_cast at hlog
        rw [Real.log_pow, Real.log_pow] at hlog
        norm_num at hlog
        linarith
      linarith
  have hstep := hlist pk (fun x hx => by
    have hitem := h.2 x hx
    exact ⟨hitem.1.1.1, hitem.1.1.2, hitem.1.2, hitem.2⟩)
  have htofin : (pk.map (fun x => Real.log (x.1 : ℝ))).sum =
      ∑ p ∈ (pk.map Prod.fst).toFinset, Real.log p := by
    rw [List.sum_toFinset _ hnd, List.map_map]
    rfl
  linarith

/-- Certified lower bound on `Chebyshev.theta 8192`:
    `T₀ = (46012 / 4) * (6931471803 / 10^10) ≤ Chebyshev.theta 8192`! -/
noncomputable def CERT_T0 : ℝ :=
  ((CERT_SUM_K_THETA : ℝ) / 4) * ((6931471803 : ℝ) / 10000000000)

theorem theta_8192_ge : CERT_T0 ≤ Chebyshev.theta 8192 := by
  have splitIoc : ∀ a b c : ℕ, a ≤ b → b ≤ c →
      ∑ p ∈ (Finset.Ioc a c).filter Nat.Prime, Real.log p =
      (∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log p) +
      (∑ p ∈ (Finset.Ioc b c).filter Nat.Prime, Real.log p) := by
    intro a b c hab hbc
    have hunion : (Finset.Ioc a c).filter Nat.Prime =
        (Finset.Ioc a b).filter Nat.Prime ∪ (Finset.Ioc b c).filter Nat.Prime := by
      ext x; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hxb : x ≤ b
        · exact Or.inl ⟨⟨h1, hxb⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
    have hdisj : Disjoint ((Finset.Ioc a b).filter Nat.Prime) ((Finset.Ioc b c).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hx1 hx2; omega
    rw [hunion, Finset.sum_union hdisj]
  have chain : ∀ {a b c : ℕ} {s1 s2 : ℝ}, a ≤ b → b ≤ c →
      s1 ≤ ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log p →
      s2 ≤ ∑ p ∈ (Finset.Ioc b c).filter Nat.Prime, Real.log p →
      s1 + s2 ≤ ∑ p ∈ (Finset.Ioc a c).filter Nat.Prime, Real.log p := by
    intro a b c s1 s2 hab hbc h1 h2
    rw [splitIoc a b c hab hbc]; linarith
  have h0  := checkThetaChunk_sound (by decide) thetaChunk_0_ok;  rw [thetaChunk_0_sum]  at h0
  have h1  := checkThetaChunk_sound (by decide) thetaChunk_1_ok;  rw [thetaChunk_1_sum]  at h1
  have h2  := checkThetaChunk_sound (by decide) thetaChunk_2_ok;  rw [thetaChunk_2_sum]  at h2
  have h3  := checkThetaChunk_sound (by decide) thetaChunk_3_ok;  rw [thetaChunk_3_sum]  at h3
  have h4  := checkThetaChunk_sound (by decide) thetaChunk_4_ok;  rw [thetaChunk_4_sum]  at h4
  have h5  := checkThetaChunk_sound (by decide) thetaChunk_5_ok;  rw [thetaChunk_5_sum]  at h5
  have h6  := checkThetaChunk_sound (by decide) thetaChunk_6_ok;  rw [thetaChunk_6_sum]  at h6
  have h7  := checkThetaChunk_sound (by decide) thetaChunk_7_ok;  rw [thetaChunk_7_sum]  at h7
  have h8  := checkThetaChunk_sound (by decide) thetaChunk_8_ok;  rw [thetaChunk_8_sum]  at h8
  have h9  := checkThetaChunk_sound (by decide) thetaChunk_9_ok;  rw [thetaChunk_9_sum]  at h9
  have h10 := checkThetaChunk_sound (by decide) thetaChunk_10_ok; rw [thetaChunk_10_sum] at h10
  have h11 := checkThetaChunk_sound (by decide) thetaChunk_11_ok; rw [thetaChunk_11_sum] at h11
  have h12 := checkThetaChunk_sound (by decide) thetaChunk_12_ok; rw [thetaChunk_12_sum] at h12
  have h13 := checkThetaChunk_sound (by decide) thetaChunk_13_ok; rw [thetaChunk_13_sum] at h13
  have h14 := checkThetaChunk_sound (by decide) thetaChunk_14_ok; rw [thetaChunk_14_sum] at h14
  have h15 := checkThetaChunk_sound (by decide) thetaChunk_15_ok; rw [thetaChunk_15_sum] at h15
  have c1  := chain (by decide) (by decide) h0  h1
  have c2  := chain (by decide) (by decide) c1  h2
  have c3  := chain (by decide) (by decide) c2  h3
  have c4  := chain (by decide) (by decide) c3  h4
  have c5  := chain (by decide) (by decide) c4  h5
  have c6  := chain (by decide) (by decide) c5  h6
  have c7  := chain (by decide) (by decide) c6  h7
  have c8  := chain (by decide) (by decide) c7  h8
  have c9  := chain (by decide) (by decide) c8  h9
  have c10 := chain (by decide) (by decide) c9  h10
  have c11 := chain (by decide) (by decide) c10 h11
  have c12 := chain (by decide) (by decide) c11 h12
  have c13 := chain (by decide) (by decide) c12 h13
  have c14 := chain (by decide) (by decide) c13 h14
  have c15 := chain (by decide) (by decide) c14 h15
  have hlast_nn : 0 ≤ ∑ p ∈ (Finset.Ioc 8191 8192).filter Nat.Prime, Real.log p :=
    Finset.sum_nonneg fun p hp => Real.log_nonneg (by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1; exact_mod_cast (by omega : 1 ≤ p))
  have h8192 := chain (by decide : 0 ≤ 8191) (by decide : 8191 ≤ 8192) c15 hlast_nn
  have htheta_eq : Chebyshev.theta 8192 = ∑ p ∈ (Finset.Ioc 0 8192).filter Nat.Prime, Real.log p := by
    rw [Chebyshev.theta]; simp
  have hlog2_gt : (6931471803 : ℝ) / 10000000000 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hsum_theta : ((CERT_SUM_K_THETA : ℝ) / 4) * Real.log 2 ≤ Chebyshev.theta 8192 := by
    rw [htheta_eq]
    have hsum_eq : (CERT_SUM_K_THETA : ℝ) =
        (1665 : ℝ) + 2305 + 2539 + 2692 + 2803 + 2890 + 2962 + 3029 +
        3076 + 3120 + 3184 + 3205 + 3250 + 3274 + 3315 + 2703 := by
      norm_num [CERT_SUM_K_THETA]
    rw [hsum_eq]
    clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
    linarith [h8192]
  have hmono : CERT_T0 ≤ ((CERT_SUM_K_THETA : ℝ) / 4) * Real.log 2 := by
    unfold CERT_T0
    exact mul_le_mul_of_nonneg_left hlog2_gt (by norm_num [CERT_SUM_K_THETA])
  exact le_trans hmono hsum_theta

/-- Base 3-primary exclusion: any odd-order prime with `i_p ≤ 15` and `jointOrder p = 3^b` has `b ≥ 7`. -/
theorem base3_exp_ge_seven {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hodd : Odd (jointOrder p)) (hidx : subgroupIndex p ≤ 15)
    {b : ℕ} (hb : jointOrder p = 3 ^ b) : 7 ≤ b := by
  have hgt1 : 1 < jointOrder p := jointOrder_gt_one hp hp3
  by_contra hlt
  have hle6 : b ≤ 6 := by omega
  interval_cases b
  · rw [pow_zero] at hb; omega
  · exact not_valid_of_checkExclWit (by decide) base3_wit_1_ok hp hp3 hodd hidx hb
  · exact not_valid_of_checkExclWit (by decide) base3_wit_2_ok hp hp3 hodd hidx hb
  · exact not_valid_of_checkExclWit (by decide) base3_wit_3_ok hp hp3 hodd hidx hb
  · exact not_valid_of_checkExclWit (by decide) base3_wit_4_ok hp hp3 hodd hidx hb
  · exact not_valid_of_checkExclWit (by decide) base3_wit_5_ok hp hp3 hodd hidx hb
  · exact not_valid_of_checkExclWit (by decide) base3_wit_6_ok hp hp3 hodd hidx hb

theorem base3_charge_le : (1 : ℝ) / 1296 ≤ (CERT_BASE3_HI : ℝ) / (CERT_SCALE : ℝ) := by
  norm_num [CERT_BASE3_HI, CERT_SCALE]

-- ============================================================================
-- Factorization & Head-stage soundness
-- ============================================================================

theorem prodFac_pos {fac : List (ℕ × ℕ)} (hp : ∀ ra ∈ fac, ra.1.Prime) : 0 < prodFac fac := by
  induction fac with
  | nil => exact Nat.one_pos
  | cons ra rest ih =>
    simp only [prodFac]
    exact Nat.mul_pos (Nat.pow_pos (hp ra (by simp)).pos) (ih fun x hx => hp x (by simp [hx]))

theorem prodFac_factorization : ∀ {fac : List (ℕ × ℕ)},
    isSortedLt (fac.map Prod.fst) = true →
    (∀ ra ∈ fac, ra.1.Prime ∧ 0 < ra.2) →
    (∀ r, (prodFac fac).factorization r = lookupExp fac r)
  | [], _, _, r => by simp [prodFac, lookupExp]
  | (p, a) :: rest, hsort, hprops, r => by
    have hpw := isSortedLt_pairwise hsort
    rw [List.map_cons, List.pairwise_cons] at hpw
    have hp : p.Prime := (hprops (p, a) (by simp)).1
    have hrest_props : ∀ ra ∈ rest, ra.1.Prime ∧ 0 < ra.2 := fun x hx => hprops x (by simp [hx])
    have hrest_sort : isSortedLt (rest.map Prod.fst) = true := by
      cases rest with
      | nil => rfl
      | cons y ys =>
        simp only [List.map_cons, isSortedLt, Bool.and_eq_true] at hsort
        exact hsort.2
    have hih := prodFac_factorization hrest_sort hrest_props
    have hpos_rest : 0 < prodFac rest := prodFac_pos (fun x hx => (hrest_props x hx).1)
    simp only [prodFac, lookupExp]
    rw [Nat.factorization_mul (Nat.ne_of_gt (Nat.pow_pos hp.pos)) (Nat.ne_of_gt hpos_rest),
        Finsupp.add_apply, hih r, Nat.factorization_pow, Finsupp.smul_apply, hp.factorization]
    by_cases hpr : p = r
    · subst hpr
      have hnot_mem : p ∉ rest.map Prod.fst := fun hmem => lt_irrefl p (hpw.1 p hmem)
      have hlook0 : lookupExp rest p = 0 := by
        clear hih hsort hprops hrest_props hrest_sort hpos_rest hpw
        induction rest with
        | nil => rfl
        | cons y ys ih2 =>
          simp only [List.map_cons, List.mem_cons, not_or] at hnot_mem
          simp only [lookupExp, beq_iff_eq, Ne.symm hnot_mem.1, ↓reduceIte]
          exact ih2 hnot_mem.2
      simp [hlook0]
    · have hbeq : (p == r) = false := beq_false_of_ne hpr
      rw [hbeq, Finsupp.single_eq_of_ne (Ne.symm hpr)]
      simp

theorem prodFac_prime_dvd {fac : List (ℕ × ℕ)} (hp : ∀ ra ∈ fac, ra.1.Prime)
    {r : ℕ} (hr : r.Prime) (hdvd : r ∣ prodFac fac) : r ∈ fac.map Prod.fst := by
  induction fac with
  | nil =>
    simp only [prodFac] at hdvd
    have := hr.two_le; have := Nat.le_of_dvd (by decide) hdvd; omega
  | cons ra rest ih =>
    simp only [prodFac] at hdvd
    rcases hr.dvd_mul.mp hdvd with h1 | h2
    · have hd1 : r ∣ ra.1 := hr.dvd_of_dvd_pow h1
      have hreq : r = ra.1 := (Nat.dvd_prime (hp ra (by simp))).mp hd1 |>.resolve_left hr.ne_one
      simp [hreq]
    · exact List.mem_cons_of_mem _ (ih (fun x hx => hp x (by simp [hx])) h2)

theorem dvd_prodFac_of_mem {fac : List (ℕ × ℕ)} (hpos : ∀ ra ∈ fac, 0 < ra.2)
    {q : ℕ} (hq : q ∈ fac.map Prod.fst) : q ∣ prodFac fac := by
  induction fac with
  | nil => simp at hq
  | cons ra rest ih =>
    simp only [List.map_cons, List.mem_cons] at hq
    simp only [prodFac]
    rcases hq with rfl | hrest
    · have ha : 0 < ra.2 := hpos ra (by simp)
      exact dvd_mul_of_dvd_left (dvd_pow_self ra.1 (by omega)) _
    · exact dvd_mul_of_dvd_right (ih (fun x hx => hpos x (by simp [hx])) hrest) _

theorem rowStepLo_le {acc r a : ℕ} (hr : r = 3 ∨ r ∈ headPrimes) :
    (rowStepLo acc r a : ℝ) ≤ (acc : ℝ) * localRow (certLam r) r a := by
  have hr_gt1 : 1 < r := by
    rcases hr with rfl | hmem
    · decide
    · have := (headPrimes_props.2 r hmem).2.1; omega
  have hld_pos : 0 < lamDen r := by
    rcases hr with rfl | hmem
    · decide
    · have := (headPrimes_props.2 r hmem).2.2.2.2
      have hne3 : r ≠ 3 := by have := (headPrimes_props.2 r hmem).2.1; omega
      simp [lamDen, hne3]; omega
  rw [certLam_eq_head hr]
  unfold rowStepLo localRow
  have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (show 1 ≤ r by omega)]; simp
  have hrm1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (1 : ℝ) < r := Nat.one_lt_cast.mpr hr_gt1; linarith
  have hld_pos_r : (0 : ℝ) < (lamDen r : ℝ) := Nat.cast_pos.mpr hld_pos
  by_cases ha : a = 0
  · subst ha
    simp only [beq_self_eq_true, ↓reduceIte]
    have hden_pos : 0 < lamDen r * (r - 1) := Nat.mul_pos hld_pos (by omega)
    have hdiv : ((acc * (lamDen r * (r - 1) + lamNum r) / (lamDen r * (r - 1)) : ℕ) : ℝ) ≤
        ((acc * (lamDen r * (r - 1) + lamNum r) : ℕ) : ℝ) / ((lamDen r * (r - 1) : ℕ) : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hden_pos)]
      exact_mod_cast Nat.div_mul_le_self (acc * (lamDen r * (r - 1) + lamNum r)) (lamDen r * (r - 1))
    refine le_trans hdiv ?_
    push_cast
    rw [hr1_cast]
    have h1 : (acc : ℝ) * ((lamDen r : ℝ) * ((r : ℝ) - 1) + (lamNum r : ℝ)) /
        ((lamDen r : ℝ) * ((r : ℝ) - 1)) =
        (acc : ℝ) * (1 + (lamNum r : ℝ) / (lamDen r : ℝ) / ((r : ℝ) - 1)) := by
      field_simp
    rw [h1]
  · simp only [beq_iff_eq, ha, ↓reduceIte]
    have hr_pos : 0 < r := by omega
    have hden_pos : 0 < lamDen r * (r - 1) * r ^ a :=
      Nat.mul_pos (Nat.mul_pos hld_pos (by omega)) (Nat.pow_pos hr_pos)
    have hdiv : ((acc * (lamNum r * ((a + 1) * (r - 1) + 1)) / (lamDen r * (r - 1) * r ^ a) : ℕ) : ℝ) ≤
        ((acc * (lamNum r * ((a + 1) * (r - 1) + 1)) : ℕ) : ℝ) / ((lamDen r * (r - 1) * r ^ a : ℕ) : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hden_pos)]
      exact_mod_cast Nat.div_mul_le_self (acc * (lamNum r * ((a + 1) * (r - 1) + 1))) (lamDen r * (r - 1) * r ^ a)
    refine le_trans hdiv ?_
    push_cast
    rw [hr1_cast]
    have hra_pos : (0 : ℝ) < (r : ℝ) ^ a := pow_pos (Nat.cast_pos.mpr hr_pos) a
    have h1 : (acc : ℝ) * ((lamNum r : ℝ) * (((a : ℝ) + 1) * ((r : ℝ) - 1) + 1)) /
        ((lamDen r : ℝ) * ((r : ℝ) - 1) * (r : ℝ) ^ a) =
        (acc : ℝ) * ((lamNum r : ℝ) / (lamDen r : ℝ) * ((a : ℝ) + 1 + 1 / ((r : ℝ) - 1)) / (r : ℝ) ^ a) := by
      field_simp
    rw [h1]

theorem rowLLo_le_rowL {q : ℕ} (hq : q.Prime) (hq_gt1 : 1 < q) {prev : List ℕ}
    (hprev : ∀ r ∈ prev, r = 3 ∨ r ∈ headPrimes)
    {e : ℕ} {fac : List (ℕ × ℕ)} (hfac : ∀ r, e.factorization r = lookupExp fac r) :
    (rowLLo q prev fac : ℝ) / (CERT_SCALE : ℝ) ≤ rowL certLam q prev e := by
  have hfold : ∀ (l : List ℕ) (acc : ℕ),
      (∀ r ∈ l, r = 3 ∨ r ∈ headPrimes) →
      ((l.foldl (fun a r => rowStepLo a r (lookupExp fac r)) acc : ℕ) : ℝ) ≤
        (acc : ℝ) * (l.map (fun r => localRow (certLam r) r (e.factorization r))).prod := by
    intro l
    induction l with
    | nil => intro acc _; simp
    | cons r rs ih =>
      intro acc hl
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      have h1 := ih (rowStepLo acc r (lookupExp fac r)) (fun s hs => hl s (by simp [hs]))
      have h2 := rowStepLo_le (acc := acc) (a := lookupExp fac r) (hl r (by simp))
      have hprod_nn : 0 ≤ (rs.map (fun s => localRow (certLam s) s (e.factorization s))).prod := by
        apply List.prod_nonneg
        intro x hx
        rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
        have hs_p : s.Prime ∧ 3 ≤ s := by
          rcases hl s (by simp [hs]) with rfl | hmem
          · exact ⟨Nat.prime_three, le_refl 3⟩
          · have hp := headPrimes_props.2 s hmem; exact ⟨hp.1, by omega⟩
        exact localRow_nonneg (certLam_nonneg hs_p.1 hs_p.2) hs_p.1.one_lt _
      rw [hfac r]
      have h3 := mul_le_mul_of_nonneg_right h2 hprod_nn
      linarith
  have hacc := hfold prev CERT_SCALE hprev
  unfold rowLLo rowL
  set acc := prev.foldl (fun a r => rowStepLo a r (lookupExp fac r)) CERT_SCALE
  have hden_pos : 0 < q ^ lookupExp fac q * (q - 1) :=
    Nat.mul_pos (Nat.pow_pos hq.pos) (by omega)
  have hdiv : ((acc / (q ^ lookupExp fac q * (q - 1)) : ℕ) : ℝ) ≤
      (acc : ℝ) / ((q ^ lookupExp fac q * (q - 1) : ℕ) : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hden_pos)]
    exact_mod_cast Nat.div_mul_le_self acc (q ^ lookupExp fac q * (q - 1))
  have hscale_pos : (0 : ℝ) < (CERT_SCALE : ℝ) := by norm_num [CERT_SCALE]
  have hq1_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub (show 1 ≤ q by omega)]; simp
  have hdiv_s : ((acc / (q ^ lookupExp fac q * (q - 1)) : ℕ) : ℝ) / (CERT_SCALE : ℝ) ≤
      ((acc : ℝ) / (CERT_SCALE : ℝ)) / ((q : ℝ) ^ (e.factorization q) * ((q : ℝ) - 1)) := by
    rw [div_le_iff₀ hscale_pos]
    have hrew : ((acc : ℝ) / (CERT_SCALE : ℝ)) / ((q : ℝ) ^ (e.factorization q) * ((q : ℝ) - 1)) * (CERT_SCALE : ℝ) =
        (acc : ℝ) / ((q ^ lookupExp fac q * (q - 1) : ℕ) : ℝ) := by
      rw [hfac q]; push_cast; rw [hq1_cast]; field_simp
    rwa [hrew]
  refine le_trans hdiv_s ?_
  have hacc_s : (acc : ℝ) / (CERT_SCALE : ℝ) ≤
      (prev.map (fun r => localRow (certLam r) r (e.factorization r))).prod := by
    rw [div_le_iff₀ hscale_pos]
    linarith
  have hden_r_pos : 0 < (q : ℝ) ^ (e.factorization q) * ((q : ℝ) - 1) :=
    mul_pos (pow_pos (Nat.cast_pos.mpr hq.pos) _) (by have : (1 : ℝ) < q := Nat.one_lt_cast.mpr hq_gt1; linarith)
  have hq_div := div_le_div_of_nonneg_right hacc_s (le_of_lt hden_r_pos)
  have hrew2 : (prev.map (fun r => localRow (certLam r) r (e.factorization r))).prod /
      ((q : ℝ) ^ (e.factorization q) * ((q : ℝ) - 1)) =
      (((q : ℝ) ^ (e.factorization q))⁻¹ * ((q : ℝ) - 1)⁻¹) *
        (prev.map (fun r => localRow (certLam r) r (e.factorization r))).prod := by
    rw [div_eq_mul_inv, mul_inv, mul_comm]
  rwa [hrew2] at hq_div

theorem pairKAcc_eq : ∀ (prev : List ℕ) (f1 f2 : ℕ → ℕ) (num den : ℕ),
    (∀ r ∈ prev, r = 3 ∨ r ∈ headPrimes) → 0 < den →
    let nd := pairKAcc prev (prev.map f1) (prev.map f2) num den
    0 < nd.2 ∧
    ((nd.1 : ℝ) / (nd.2 : ℝ)) =
      ((num : ℝ) / (den : ℝ)) * (prev.map (fun r => localF (certLam r) r (f1 r) (f2 r))).prod
  | [], _, _, num, den, _, hden => by simp [pairKAcc, hden]
  | r :: rs, f1, f2, num, den, hprev, hden => by
    have hr := hprev r (by simp)
    have hld_pos : 0 < lamDen r := by
      rcases hr with rfl | hmem
      · decide
      · have := (headPrimes_props.2 r hmem).2.2.2.2
        have hne3 : r ≠ 3 := by have := (headPrimes_props.2 r hmem).2.1; omega
        simp [lamDen, hne3]; omega
    have hr_pos : 0 < r := by
      rcases hr with rfl | hmem
      · decide
      · exact (headPrimes_props.2 r hmem).1.pos
    simp only [List.map_cons, pairKAcc, List.prod_cons]
    by_cases h0 : f1 r = 0 ∧ f2 r = 0
    · have hcond : (f1 r == 0 && f2 r == 0) = true := by simp [h0]
      simp only [hcond, ↓reduceIte]
      have ih := pairKAcc_eq rs f1 f2 num den (fun s hs => hprev s (by simp [hs])) hden
      refine ⟨ih.1, ?_⟩
      rw [ih.2]
      simp [localF, h0]
    · have hcond : (f1 r == 0 && f2 r == 0) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; tauto
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      have hden' : 0 < den * (lamDen r * r ^ max (f1 r) (f2 r)) :=
        Nat.mul_pos hden (Nat.mul_pos hld_pos (Nat.pow_pos hr_pos))
      have ih := pairKAcc_eq rs f1 f2 (num * lamNum r) (den * (lamDen r * r ^ max (f1 r) (f2 r)))
        (fun s hs => hprev s (by simp [hs])) hden'
      refine ⟨ih.1, ?_⟩
      rw [ih.2]
      unfold localF
      rw [ite_eq_right_iff.mpr (fun h => absurd h h0), certLam_eq_head hr]
      push_cast
      have : ((num : ℝ) * (lamNum r : ℝ)) / ((den : ℝ) * ((lamDen r : ℝ) * (r : ℝ) ^ max (f1 r) (f2 r))) =
          ((num : ℝ) / (den : ℝ)) * (((lamNum r : ℝ) / (lamDen r : ℝ)) / (r : ℝ) ^ max (f1 r) (f2 r)) := by
        ring
      rw [this, mul_assoc]

theorem pairK_le_pairKHi {q : ℕ} (hq : q.Prime) {prev : List ℕ}
    (hprev : ∀ r ∈ prev, r = 3 ∨ r ∈ headPrimes)
    {e1 e2 : ℕ} {fac1 fac2 : List (ℕ × ℕ)}
    (hf1 : ∀ r, e1.factorization r = lookupExp fac1 r)
    (hf2 : ∀ r, e2.factorization r = lookupExp fac2 r) :
    pairK certLam q prev e1 e2 ≤
      (pairKHi q prev (lookupExp fac1 q) (lookupExp fac2 q)
        (prev.map (lookupExp fac1)) (prev.map (lookupExp fac2)) : ℝ) / (CERT_SCALE : ℝ) := by
  have hacc := pairKAcc_eq prev (lookupExp fac1) (lookupExp fac2) 1 1 hprev (by decide)
  unfold pairKHi pairK
  set nd := pairKAcc prev (prev.map (lookupExp fac1)) (prev.map (lookupExp fac2)) 1 1
  have hden_pos : 0 < q ^ (lookupExp fac1 q + lookupExp fac2 q) * nd.2 :=
    Nat.mul_pos (Nat.pow_pos hq.pos) hacc.1
  have hceil := div_le_ceilDiv_real (a := nd.1 * CERT_SCALE) (b := q ^ (lookupExp fac1 q + lookupExp fac2 q) * nd.2) hden_pos
  have hscale_pos : (0 : ℝ) < (CERT_SCALE : ℝ) := by norm_num [CERT_SCALE]
  have hpair_eq : pairK certLam q prev e1 e2 =
      ((nd.1 * CERT_SCALE : ℕ) : ℝ) / ((q ^ (lookupExp fac1 q + lookupExp fac2 q) * nd.2 : ℕ) : ℝ) / (CERT_SCALE : ℝ) := by
    unfold pairK
    have hprod_eq : (prev.map (fun r => localF (certLam r) r (e1.factorization r) (e2.factorization r))).prod =
        (nd.1 : ℝ) / (nd.2 : ℝ) := by
      have h2 := hacc.2
      simp only [Nat.cast_one, div_one, one_mul] at h2
      rw [h2]
      congr 1
      refine List.map_congr_left fun r _ => by rw [hf1 r, hf2 r]
    rw [hprod_eq, hf1 q, hf2 q]
    push_cast
    have hnd2_ne : (nd.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hacc.1)
    have hq_ne : (q : ℝ) ^ (lookupExp fac1 q + lookupExp fac2 q) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq.pos))
    have hs_ne : (CERT_SCALE : ℝ) ≠ 0 := ne_of_gt hscale_pos
    field_simp
  unfold pairK at hpair_eq
  rw [hpair_eq]
  exact div_le_div_of_nonneg_right hceil (le_of_lt hscale_pos)

/-- Master soundness theorem for each of the 18 verified head stages! -/
theorem checkHeadStage_sound {q : ℕ} (hq_mem : q ∈ headPrimes) {prev : List ℕ}
    (_hprev_nd : prev.Nodup) (hq_not : q ∉ prev)
    (hprev : ∀ r ∈ prev, r = 3 ∨ r ∈ headPrimes)
    {P_in P_out s_hi charge_hi : ℕ} {B : List (ℕ × ExclWit × List (ℕ × ℕ))}
    (hcheck : checkHeadStage q prev P_in P_out s_hi charge_hi B = true)
    (hPin : (prev.map (fun r => localE (certLam r) r)).prod ≤ (P_in : ℝ) / (CERT_SCALE : ℝ)) :
    let Bfin : Finset ℕ := (B.map Prod.fst).toFinset
    (∀ e ∈ Bfin, 0 < e ∧ q ∣ e ∧ (∀ r, r.Prime → r ∣ e → r = q ∨ r ∈ prev) ∧
      (∀ p, p.Prime → 3 < p → Odd (jointOrder p) → subgroupIndex p ≤ 15 → jointOrder p ≠ e)) ∧
    totalUU certLam q prev - 2 * (∑ b ∈ Bfin, rowL certLam q prev b) +
        ∑ b1 ∈ Bfin, ∑ b2 ∈ Bfin, pairK certLam q prev b1 b2 ≤
      ((s_hi : ℝ) / (CERT_SCALE : ℝ)) ^ 2 ∧
    (((s_hi : ℝ) / (CERT_SCALE : ℝ)) + ((q : ℝ) ^ 2)⁻¹) ^ 2 /
        (4 * certDelta q * (1 - certDelta q)) ≤
      (charge_hi : ℝ) / (CERT_SCALE : ℝ) ∧
    ((q :: prev).map (fun r => localE (certLam r) r)).prod ≤ (P_out : ℝ) / (CERT_SCALE : ℝ) := by
  have hqp := headPrimes_props.2 q hq_mem
  have hq : q.Prime := hqp.1
  have hq5 : 5 ≤ q := hqp.2.1
  have hq71 : q ≤ 71 := hqp.2.2.1
  have hd1 : 1 ≤ headDqNum q := hqp.2.2.2.1
  have hd50 : headDqNum q < CERT_DQ_DEN := hqp.2.2.2.2
  have hprev_prime : ∀ r ∈ prev, r.Prime := fun r hr => by
    rcases hprev r hr with rfl | hm
    · exact Nat.prime_three
    · exact (headPrimes_props.2 r hm).1
  simp only [checkHeadStage, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨hB_sort, hB_all⟩, hs_nat⟩, hch_nat⟩, hP_nat⟩
  have hB_nd : (B.map Prod.fst).Nodup := isSortedLt_nodup hB_sort
  have hentry : ∀ it ∈ B,
      1 < it.1 ∧ checkExclWit it.1 it.2.1 = true ∧
      0 < it.1 ∧ q ∣ it.1 ∧ (∀ r, r.Prime → r ∣ it.1 → r = q ∨ r ∈ prev) ∧
      (∀ r, it.1.factorization r = lookupExp it.2.2 r) := by
    intro it hit
    have hc := hB_all it hit
    simp only [checkExclEntry, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
               Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem] at hc
    rcases hc with ⟨⟨⟨⟨⟨h1lt, hwit⟩, hfsort⟩, hfall⟩, hfq⟩, hfprod⟩
    have hf_props : ∀ ra ∈ it.2.2, ra.1.Prime ∧ 0 < ra.2 := by
      intro ra hra
      have h1 := hfall ra hra
      refine ⟨?_, h1.1⟩
      rcases h1.2 with rfl | hm
      · exact hq
      · exact hprev_prime ra.1 hm
    have hfac_eq : ∀ r, it.1.factorization r = lookupExp it.2.2 r := by
      intro r; rw [← hfprod]; exact prodFac_factorization hfsort hf_props r
    refine ⟨h1lt, hwit, by omega, ?_, ?_, hfac_eq⟩
    · rw [← hfprod]; exact dvd_prodFac_of_mem (fun ra hra => (hf_props ra hra).2) hfq
    · intro r hr hdvd
      rw [← hfprod] at hdvd
      have hrmem := prodFac_prime_dvd (fun ra hra => (hf_props ra hra).1) hr hdvd
      rcases List.mem_map.mp hrmem with ⟨ra, hra, rfl⟩
      exact (hfall ra hra).2
  -- Property 1: every e ∈ Bfin is excluded and smooth
  have hprop1 : ∀ e ∈ (B.map Prod.fst).toFinset,
      0 < e ∧ q ∣ e ∧ (∀ r, r.Prime → r ∣ e → r = q ∨ r ∈ prev) ∧
      (∀ p, p.Prime → 3 < p → Odd (jointOrder p) → subgroupIndex p ≤ 15 → jointOrder p ≠ e) := by
    intro e he
    rw [List.mem_toFinset, List.mem_map] at he
    rcases he with ⟨it, hit, rfl⟩
    have h1 := hentry it hit
    exact ⟨h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, fun p hp hp3 hodd hidx =>
      not_valid_of_checkExclWit h1.1 h1.2.1 hp hp3 hodd hidx⟩
  -- Property 2: sumL_lo / SCALE ≤ ∑ b ∈ Bfin, rowL ... and ∑∑ pairK ≤ sumBB_hi / SCALE
  have hscale_pos : (0 : ℝ) < (CERT_SCALE : ℝ) := by norm_num [CERT_SCALE]
  have hsumL_le : ((sumListNat (B.map (fun it => rowLLo q prev it.2.2)) : ℕ) : ℝ) / (CERT_SCALE : ℝ) ≤
      ∑ b ∈ (B.map Prod.fst).toFinset, rowL certLam q prev b := by
    rw [sumListNat_eq_sum, List.sum_toFinset _ hB_nd]
    have hmap : ∀ l : List (ℕ × ExclWit × List (ℕ × ℕ)),
        (∀ it ∈ l, ∀ r, it.1.factorization r = lookupExp it.2.2 r) →
        ((l.map (fun it => rowLLo q prev it.2.2)).sum : ℝ) / (CERT_SCALE : ℝ) ≤
          (l.map (fun it => rowL certLam q prev it.1)).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons it rest ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
        have h1 := rowLLo_le_rowL hq hq.one_lt hprev (hl it (by simp))
        have h2 := ih (fun x hx => hl x (by simp [hx]))
        linarith
    have hres := hmap B (fun it hit => (hentry it hit).2.2.2.2.2)
    simpa [List.map_map, Function.comp_def] using hres
  have hsumBB_le :
      ∑ b1 ∈ (B.map Prod.fst).toFinset, ∑ b2 ∈ (B.map Prod.fst).toFinset, pairK certLam q prev b1 b2 ≤
        ((sumBBUpper q prev (B.map (fun it => (lookupExp it.2.2 q, prev.map (lookupExp it.2.2)))) : ℕ) : ℝ) /
          (CERT_SCALE : ℝ) := by
    have hupper : ∀ l : List (ℕ × ExclWit × List (ℕ × ℕ)),
        (∀ it ∈ l, ∀ r, it.1.factorization r = lookupExp it.2.2 r) →
        (l.map (fun it1 => (l.map (fun it2 => pairK certLam q prev it1.1 it2.1)).sum)).sum ≤
        ((sumBBUpper q prev (l.map (fun it => (lookupExp it.2.2 q, prev.map (lookupExp it.2.2)))) : ℕ) : ℝ) /
          (CERT_SCALE : ℝ) := by
      intro l
      induction l with
      | nil => intro _; simp [sumBBUpper]
      | cons it1 r1 ih =>
        intro hl
        have hdiag := pairK_le_pairKHi hq hprev (hl it1 (by simp)) (hl it1 (by simp))
        have hrow : (r1.map (fun it2 => pairK certLam q prev it1.1 it2.1)).sum ≤
            ((sumListNat ((r1.map (fun it => (lookupExp it.2.2 q, prev.map (lookupExp it.2.2)))).map
              (fun y => pairKHi q prev (lookupExp it1.2.2 q) y.1 (prev.map (lookupExp it1.2.2)) y.2)) : ℕ) : ℝ) /
              (CERT_SCALE : ℝ) := by
          clear ih hdiag
          induction r1 with
          | nil => simp [sumListNat]
          | cons it2 r2 ih2 =>
            simp only [List.map_cons, sumListNat, List.sum_cons, Nat.cast_add, add_div]
            have hp1 := pairK_le_pairKHi hq hprev (hl it1 (by simp)) (hl it2 (by simp))
            have hp2 := ih2 (fun z hz => by
              simp only [List.mem_cons] at hz
              rcases hz with rfl | hz'
              · exact hl z (by simp)
              · exact hl z (by simp [hz']))
            linarith
        have hcol : (r1.map (fun it2 => pairK certLam q prev it2.1 it1.1)).sum =
            (r1.map (fun it2 => pairK certLam q prev it1.1 it2.1)).sum := by
          congr 1; exact List.map_congr_left fun it2 _ => pairK_symm certLam q prev it2.1 it1.1
        have htail := ih (fun x hx => hl x (by simp [hx]))
        have hsplit : ((it1 :: r1).map (fun a => ((it1 :: r1).map (fun b => pairK certLam q prev a.1 b.1)).sum)).sum =
            pairK certLam q prev it1.1 it1.1 +
            (r1.map (fun b => pairK certLam q prev it1.1 b.1)).sum +
            (r1.map (fun a => pairK certLam q prev a.1 it1.1)).sum +
            (r1.map (fun a => (r1.map (fun b => pairK certLam q prev a.1 b.1)).sum)).sum := by
          simp only [List.map_cons, List.sum_cons]
          have hadd : ∀ l' : List (ℕ × ExclWit × List (ℕ × ℕ)),
              (l'.map (fun a => pairK certLam q prev a.1 it1.1 + (r1.map (fun b => pairK certLam q prev a.1 b.1)).sum)).sum =
              (l'.map (fun a => pairK certLam q prev a.1 it1.1)).sum +
              (l'.map (fun a => (r1.map (fun b => pairK certLam q prev a.1 b.1)).sum)).sum := by
            intro l'; induction l' with
            | nil => simp
            | cons z zs ihz => simp only [List.map_cons, List.sum_cons, ihz]; ring
          rw [hadd r1]; ring
        rw [hsplit, hcol]
        simp only [List.map_cons, sumBBUpper, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        have hdiv : ((pairKHi q prev (lookupExp it1.2.2 q) (lookupExp it1.2.2 q)
              (prev.map (lookupExp it1.2.2)) (prev.map (lookupExp it1.2.2)) : ℝ) +
            2 * (sumListNat ((r1.map (fun it => (lookupExp it.2.2 q, prev.map (lookupExp it.2.2)))).map
              (fun y => pairKHi q prev (lookupExp it1.2.2 q) y.1 (prev.map (lookupExp it1.2.2)) y.2)) : ℝ) +
            (sumBBUpper q prev (r1.map (fun it => (lookupExp it.2.2 q, prev.map (lookupExp it.2.2)))) : ℝ)) /
            (CERT_SCALE : ℝ) =
            (pairKHi q prev (lookupExp it1.2.2 q) (lookupExp it1.2.2 q)
              (prev.map (lookupExp it1.2.2)) (prev.map (lookupExp it1.2.2)) : ℝ) / (CERT_SCALE : ℝ) +
            2 * ((sumListNat ((r1.map (fun it => (lookupExp it.2.2 q, prev.map (lookupExp it.2.2)))).map
              (fun y => pairKHi q prev (lookupExp it1.2.2 q) y.1 (prev.map (lookupExp it1.2.2)) y.2)) : ℝ) / (CERT_SCALE : ℝ)) +
            (sumBBUpper q prev (r1.map (fun it => (lookupExp it.2.2 q, prev.map (lookupExp it.2.2)))) : ℝ) / (CERT_SCALE : ℝ) := by
          ring
        rw [hdiv]
        linarith
    have hmain := hupper B (fun it hit => (hentry it hit).2.2.2.2.2)
    have hlhs : ∑ b1 ∈ (B.map Prod.fst).toFinset, ∑ b2 ∈ (B.map Prod.fst).toFinset, pairK certLam q prev b1 b2 =
        (B.map (fun it1 => (B.map (fun it2 => pairK certLam q prev it1.1 it2.1)).sum)).sum := by
      rw [List.sum_toFinset _ hB_nd]
      simp only [List.map_map]
      congr 1
      refine List.map_congr_left fun it1 _ => ?_
      dsimp only [Function.comp_apply]
      rw [List.sum_toFinset _ hB_nd, List.map_map]
      rfl
    rw [hlhs]
    exact hmain
  have hqm1_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub (show 1 ≤ q by omega)]; simp
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (1 : ℝ) < q := Nat.one_lt_cast.mpr hq.one_lt; linarith
  have hDUU_le : totalUU certLam q prev ≤
      ((P_in : ℝ) / (CERT_SCALE : ℝ)) / ((q : ℝ) - 1) ^ 2 := by
    unfold totalUU
    have h1 := mul_le_mul_of_nonneg_left hPin (sq_nonneg ((q : ℝ) - 1)⁻¹)
    have h2 : ((q : ℝ) - 1)⁻¹ ^ 2 * ((P_in : ℝ) / (CERT_SCALE : ℝ)) =
        ((P_in : ℝ) / (CERT_SCALE : ℝ)) / ((q : ℝ) - 1) ^ 2 := by
      field_simp
    linarith
  have hprop2 : totalUU certLam q prev - 2 * (∑ b ∈ (B.map Prod.fst).toFinset, rowL certLam q prev b) +
      ∑ b1 ∈ (B.map Prod.fst).toFinset, ∑ b2 ∈ (B.map Prod.fst).toFinset, pairK certLam q prev b1 b2 ≤
      ((s_hi : ℝ) / (CERT_SCALE : ℝ)) ^ 2 := by
    have hs_r : ((P_in * CERT_SCALE +
        sumBBUpper q prev (B.map (fun it => (lookupExp it.2.2 q, prev.map (lookupExp it.2.2)))) *
          CERT_SCALE * ((q - 1) * (q - 1)) : ℕ) : ℝ) ≤
        ((s_hi * s_hi * ((q - 1) * (q - 1)) +
          2 * sumListNat (B.map (fun it => rowLLo q prev it.2.2)) * CERT_SCALE * ((q - 1) * (q - 1)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hs_nat
    push_cast at hs_r
    rw [hqm1_cast] at hs_r
    have hden_pos : (0 : ℝ) < (CERT_SCALE : ℝ) ^ 2 * ((q : ℝ) - 1) ^ 2 :=
      mul_pos (sq_pos_of_pos hscale_pos) (sq_pos_of_pos hqm1_pos)
    have hdiv := div_le_div_of_nonneg_right hs_r (le_of_lt hden_pos)
    have hlhs_eq :
        ((P_in : ℝ) * (CERT_SCALE : ℝ) +
          (sumBBUpper q prev (B.map (fun it => (lookupExp it.2.2 q, prev.map (lookupExp it.2.2)))) : ℝ) *
            (CERT_SCALE : ℝ) * (((q : ℝ) - 1) * ((q : ℝ) - 1))) /
        ((CERT_SCALE : ℝ) ^ 2 * ((q : ℝ) - 1) ^ 2) =
        ((P_in : ℝ) / (CERT_SCALE : ℝ)) / ((q : ℝ) - 1) ^ 2 +
        (sumBBUpper q prev (B.map (fun it => (lookupExp it.2.2 q, prev.map (lookupExp it.2.2)))) : ℝ) /
          (CERT_SCALE : ℝ) := by
      field_simp
    have hrhs_eq :
        ((s_hi : ℝ) * (s_hi : ℝ) * (((q : ℝ) - 1) * ((q : ℝ) - 1)) +
          2 * (sumListNat (B.map (fun it => rowLLo q prev it.2.2)) : ℝ) * (CERT_SCALE : ℝ) * (((q : ℝ) - 1) * ((q : ℝ) - 1))) /
        ((CERT_SCALE : ℝ) ^ 2 * ((q : ℝ) - 1) ^ 2) =
        ((s_hi : ℝ) / (CERT_SCALE : ℝ)) ^ 2 +
        2 * ((sumListNat (B.map (fun it => rowLLo q prev it.2.2)) : ℝ) / (CERT_SCALE : ℝ)) := by
      field_simp
    rw [hlhs_eq, hrhs_eq] at hdiv
    linarith
  -- Property 3: stage charge bound
  have hprop3 : (((s_hi : ℝ) / (CERT_SCALE : ℝ)) + ((q : ℝ) ^ 2)⁻¹) ^ 2 /
      (4 * certDelta q * (1 - certDelta q)) ≤ (charge_hi : ℝ) / (CERT_SCALE : ℝ) := by
    have hch_r : ((2500 * (s_hi * q * q + CERT_SCALE) ^ 2 : ℕ) : ℝ) ≤
        ((charge_hi * CERT_SCALE * q ^ 4 * 4 * headDqNum q * (CERT_DQ_DEN - headDqNum q) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hch_nat
    push_cast at hch_r
    have hsub : ((CERT_DQ_DEN - headDqNum q : ℕ) : ℝ) = (CERT_DQ_DEN : ℝ) - (headDqNum q : ℝ) :=
      Nat.cast_sub (le_of_lt hd50)
    rw [hsub] at hch_r
    have hdelta_eq : certDelta q = (headDqNum q : ℝ) / (CERT_DQ_DEN : ℝ) := by
      simp [certDelta, hq71]
    rw [hdelta_eq]
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
    have hd_pos : (0 : ℝ) < (headDqNum q : ℝ) := Nat.cast_pos.mpr (by omega)
    have h50d_pos : (0 : ℝ) < (CERT_DQ_DEN : ℝ) - (headDqNum q : ℝ) := by
      have : (headDqNum q : ℝ) < (CERT_DQ_DEN : ℝ) := Nat.cast_lt.mpr hd50; linarith
    have hden1 : 0 < 4 * ((headDqNum q : ℝ) / (CERT_DQ_DEN : ℝ)) * (1 - (headDqNum q : ℝ) / (CERT_DQ_DEN : ℝ)) := by
      have h50pos : (0 : ℝ) < (CERT_DQ_DEN : ℝ) := by norm_num [CERT_DQ_DEN]
      have : 0 < 1 - (headDqNum q : ℝ) / (CERT_DQ_DEN : ℝ) := by
        rw [sub_pos, div_lt_one h50pos]; exact_mod_cast hd50
      positivity
    rw [div_le_div_iff₀ hden1 hscale_pos]
    have h50 : (CERT_DQ_DEN : ℝ) = 50 := by norm_num [CERT_DQ_DEN]
    rw [h50] at hch_r ⊢
    have hrew_l : (((s_hi : ℝ) / (CERT_SCALE : ℝ)) + ((q : ℝ) ^ 2)⁻¹) ^ 2 * (CERT_SCALE : ℝ) =
        ((s_hi : ℝ) * (q : ℝ) * (q : ℝ) + (CERT_SCALE : ℝ)) ^ 2 / ((CERT_SCALE : ℝ) * (q : ℝ) ^ 4) := by
      field_simp
    have hrew_r : (charge_hi : ℝ) * (4 * ((headDqNum q : ℝ) / 50) * (1 - (headDqNum q : ℝ) / 50)) =
        (charge_hi : ℝ) * 4 * (headDqNum q : ℝ) * (50 - (headDqNum q : ℝ)) / 2500 := by ring
    rw [hrew_l, hrew_r, div_le_div_iff₀ (mul_pos hscale_pos (pow_pos hq_pos 4)) (by norm_num)]
    nlinarith
  -- Property 4: P_out bound
  have hprop4 : ((q :: prev).map (fun r => localE (certLam r) r)).prod ≤
      (P_out : ℝ) / (CERT_SCALE : ℝ) := by
    simp only [List.map_cons, List.prod_cons]
    have hP_r : ((P_in * (lamDen q * ((q - 1) * (q - 1)) + lamNum q * (3 * q - 1)) : ℕ) : ℝ) ≤
        ((P_out * (lamDen q * ((q - 1) * (q - 1))) : ℕ) : ℝ) := Nat.cast_le.mpr hP_nat
    push_cast at hP_r
    have h3q : ((3 * q - 1 : ℕ) : ℝ) = 3 * (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    rw [hqm1_cast, h3q] at hP_r
    have hld_pos : (0 : ℝ) < (lamDen q : ℝ) := by
      have hne3 : q ≠ 3 := by omega
      simp only [lamDen, beq_iff_eq, hne3, ↓reduceIte]
      exact Nat.cast_pos.mpr (by omega)
    have hE_eq : localE (certLam q) q =
        ((lamDen q : ℝ) * (((q : ℝ) - 1) * ((q : ℝ) - 1)) + (lamNum q : ℝ) * (3 * (q : ℝ) - 1)) /
        ((lamDen q : ℝ) * (((q : ℝ) - 1) * ((q : ℝ) - 1))) := by
      unfold localE
      rw [certLam_eq_head (Or.inr hq_mem)]
      field_simp
    have hE_nn : 0 ≤ localE (certLam q) q := localE_nonneg (certLam_nonneg hq (by omega)) hq.one_lt
    have hmul := mul_le_mul_of_nonneg_left hPin hE_nn
    refine le_trans hmul ?_
    rw [hE_eq]
    have hden_pos : 0 < (lamDen q : ℝ) * (((q : ℝ) - 1) * ((q : ℝ) - 1)) :=
      mul_pos hld_pos (mul_pos hqm1_pos hqm1_pos)
    have h1 : ((lamDen q : ℝ) * (((q : ℝ) - 1) * ((q : ℝ) - 1)) + (lamNum q : ℝ) * (3 * (q : ℝ) - 1)) /
        ((lamDen q : ℝ) * (((q : ℝ) - 1) * ((q : ℝ) - 1))) * ((P_in : ℝ) / (CERT_SCALE : ℝ)) =
        ((P_in : ℝ) * ((lamDen q : ℝ) * (((q : ℝ) - 1) * ((q : ℝ) - 1)) + (lamNum q : ℝ) * (3 * (q : ℝ) - 1))) /
        ((lamDen q : ℝ) * (((q : ℝ) - 1) * ((q : ℝ) - 1)) * (CERT_SCALE : ℝ)) := by
      rw [div_mul_div_comm, mul_comm _ (P_in : ℝ)]
    rw [h1, div_le_div_iff₀ (mul_pos hden_pos hscale_pos) hscale_pos]
    nlinarith
  exact ⟨hprop1, hprop2, hprop3, hprop4⟩

/-- Excluded set `B_q` for each head prime `q ∈ headPrimes`. -/
def headBFin : ℕ → Finset ℕ
  | 5 => (stageB_5.map Prod.fst).toFinset
  | 7 => (stageB_7.map Prod.fst).toFinset
  | 11 => (stageB_11.map Prod.fst).toFinset
  | 13 => (stageB_13.map Prod.fst).toFinset
  | 17 => (stageB_17.map Prod.fst).toFinset
  | 19 => (stageB_19.map Prod.fst).toFinset
  | 23 => (stageB_23.map Prod.fst).toFinset
  | 29 => (stageB_29.map Prod.fst).toFinset
  | 31 => (stageB_31.map Prod.fst).toFinset
  | 37 => (stageB_37.map Prod.fst).toFinset
  | 41 => (stageB_41.map Prod.fst).toFinset
  | 43 => (stageB_43.map Prod.fst).toFinset
  | 47 => (stageB_47.map Prod.fst).toFinset
  | 53 => (stageB_53.map Prod.fst).toFinset
  | 59 => (stageB_59.map Prod.fst).toFinset
  | 61 => (stageB_61.map Prod.fst).toFinset
  | 67 => (stageB_67.map Prod.fst).toFinset
  | 71 => (stageB_71.map Prod.fst).toFinset
  | _ => ∅

/-- Certified second-moment square-root bound `s_hi / SCALE` for each head prime `q`. -/
def headSNum : ℕ → ℕ
  | 5 => 24740494
  | 7 => 69972064
  | 11 => 106627459
  | 13 => 70997802
  | 17 => 86002488
  | 19 => 104298290
  | 23 => 118445510
  | 29 => 93281892
  | 31 => 100400062
  | 37 => 91351665
  | 41 => 91138048
  | 43 => 101061319
  | 47 => 93988742
  | 53 => 88599736
  | 59 => 82822393
  | 61 => 84705970
  | 67 => 80687058
  | 71 => 80424311
  | _ => 0

/-- Certified stage charge numerator `charge_hi` for each head prime `q`. -/
def headChargeNum : ℕ → ℕ
  | 5 => 27287315
  | 7 => 27746554
  | 11 => 36667094
  | 13 => 20094808
  | 17 => 22232150
  | 19 => 27139292
  | 23 => 26935866
  | 29 => 18531481
  | 31 => 19141006
  | 37 => 15772169
  | 41 => 15652774
  | 43 => 17484752
  | 47 => 15107021
  | 53 => 13402986
  | 59 => 11699216
  | 61 => 11282348
  | 67 => 10228750
  | 71 => 10156277
  | _ => 0

/-- Predecessors of each head prime `q` in `[3, 5, ..., 71]`. -/
def headPrev (q : ℕ) : List ℕ :=
  3 :: headPrimes.takeWhile (· < q)

/-- All 18 head stages certified in one clean theorem! -/
theorem headStages_certified :
    (∀ q ∈ headPrimes,
      (∀ e ∈ headBFin q, 0 < e ∧ q ∣ e ∧ (∀ r, r.Prime → r ∣ e → r = q ∨ r ∈ headPrev q) ∧
        (∀ p, p.Prime → 3 < p → Odd (jointOrder p) → subgroupIndex p ≤ 15 → jointOrder p ≠ e)) ∧
      totalUU certLam q (headPrev q) - 2 * (∑ b ∈ headBFin q, rowL certLam q (headPrev q) b) +
          ∑ b1 ∈ headBFin q, ∑ b2 ∈ headBFin q, pairK certLam q (headPrev q) b1 b2 ≤
        ((headSNum q : ℝ) / (CERT_SCALE : ℝ)) ^ 2 ∧
      (((headSNum q : ℝ) / (CERT_SCALE : ℝ)) + ((q : ℝ) ^ 2)⁻¹) ^ 2 /
          (4 * certDelta q * (1 - certDelta q)) ≤
        (headChargeNum q : ℝ) / (CERT_SCALE : ℝ)) ∧
    ((headPrimes.map headChargeNum).sum : ℝ) / (CERT_SCALE : ℝ) =
      (CERT_HEAD_CHARGE_HI : ℝ) / (CERT_SCALE : ℝ) ∧
    ((3 :: headPrimes).map (fun r => localE (certLam r) r)).prod ≤
      (CERT_P_HEAD_HI : ℝ) / (CERT_SCALE : ℝ) := by
  have hP0 : (([3] : List ℕ).map (fun r => localE (certLam r) r)).prod ≤
      (3250000000 : ℝ) / (CERT_SCALE : ℝ) := by
    norm_num [localE, certLam, CERT_SCALE]
  have stepPerm : ∀ (q : ℕ) (l : List ℕ) (P : ℝ),
      ((q :: l).map (fun r => localE (certLam r) r)).prod ≤ P →
      ((l ++ [q]).map (fun r => localE (certLam r) r)).prod ≤ P := by
    intro q l P h
    simpa [List.map_append, List.prod_append, mul_comm] using h
  have h5  := checkHeadStage_sound (by decide : 5 ∈ headPrimes) (by decide) (by decide) (by intro r hr; simp at hr; left; exact hr) stage_5_ok hP0
  have h7  := checkHeadStage_sound (by decide : 7 ∈ headPrimes) (by decide) (by decide) (by intro r hr; simp at hr; rcases hr with rfl | rfl; exact Or.inl rfl; exact Or.inr (by decide)) stage_7_ok (stepPerm 5 [3] _ h5.2.2.2)
  have h11 := checkHeadStage_sound (by decide : 11 ∈ headPrimes) (by decide) (by decide) (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (by decide)) stage_11_ok (stepPerm 7 [3, 5] _ h7.2.2.2)
  have h13 := checkHeadStage_sound (by decide : 13 ∈ headPrimes) (by decide) (by decide) (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (by decide)) stage_13_ok (stepPerm 11 [3, 5, 7] _ h11.2.2.2)
  have h17 := checkHeadStage_sound (by decide : 17 ∈ headPrimes) (by decide) (by decide) (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (by decide)) stage_17_ok (stepPerm 13 [3, 5, 7, 11] _ h13.2.2.2)
  have h19 := checkHeadStage_sound (by decide : 19 ∈ headPrimes) (by decide) (by decide) (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (by decide)) stage_19_ok (stepPerm 17 [3, 5, 7, 11, 13] _ h17.2.2.2)
  have h23 := checkHeadStage_sound (by decide : 23 ∈ headPrimes) (by decide) (by decide) (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (by decide)) stage_23_ok (stepPerm 19 [3, 5, 7, 11, 13, 17] _ h19.2.2.2)
  have h29 := checkHeadStage_sound (by decide : 29 ∈ headPrimes) (by decide) (by decide) (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (by decide)) stage_29_ok (stepPerm 23 [3, 5, 7, 11, 13, 17, 19] _ h23.2.2.2)
  have h31 := checkHeadStage_sound (by decide : 31 ∈ headPrimes) (by decide) (by decide) (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (by decide)) stage_31_ok (stepPerm 29 [3, 5, 7, 11, 13, 17, 19, 23] _ h29.2.2.2)
  have h37 := checkHeadStage_sound (by decide : 37 ∈ headPrimes) (by decide) (by decide) (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (by decide)) stage_37_ok (stepPerm 31 [3, 5, 7, 11, 13, 17, 19, 23, 29] _ h31.2.2.2)
  have h41 := checkHeadStage_sound (by decide : 41 ∈ headPrimes) (by decide) (by decide) (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (by decide)) stage_41_ok (stepPerm 37 [3, 5, 7, 11, 13, 17, 19, 23, 29, 31] _ h37.2.2.2)
  have h43 := checkHeadStage_sound (by decide : 43 ∈ headPrimes) (by decide) (by decide) (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (by decide)) stage_43_ok (stepPerm 41 [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] _ h41.2.2.2)
  have h47 := checkHeadStage_sound (by decide : 47 ∈ headPrimes) (by decide) (by decide) (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (by decide)) stage_47_ok (stepPerm 43 [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41] _ h43.2.2.2)
  have h53 := checkHeadStage_sound (by decide : 53 ∈ headPrimes) (by decide) (by decide) (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (by decide)) stage_53_ok (stepPerm 47 [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] _ h47.2.2.2)
  have h59 := checkHeadStage_sound (by decide : 59 ∈ headPrimes) (by decide) (by decide) (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (by decide)) stage_59_ok (stepPerm 53 [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] _ h53.2.2.2)
  have h61 := checkHeadStage_sound (by decide : 61 ∈ headPrimes) (by decide) (by decide) (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (by decide)) stage_61_ok (stepPerm 59 [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53] _ h59.2.2.2)
  have h67 := checkHeadStage_sound (by decide : 67 ∈ headPrimes) (by decide) (by decide) (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (by decide)) stage_67_ok (stepPerm 61 [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59] _ h61.2.2.2)
  have h71 := checkHeadStage_sound (by decide : 71 ∈ headPrimes) (by decide) (by decide) (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (by decide)) stage_71_ok (stepPerm 67 [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] _ h67.2.2.2)
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    simp only [headPrimes, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨h5.1, h5.2.1, h5.2.2.1⟩
    · exact ⟨h7.1, h7.2.1, h7.2.2.1⟩
    · exact ⟨h11.1, h11.2.1, h11.2.2.1⟩
    · exact ⟨h13.1, h13.2.1, h13.2.2.1⟩
    · exact ⟨h17.1, h17.2.1, h17.2.2.1⟩
    · exact ⟨h19.1, h19.2.1, h19.2.2.1⟩
    · exact ⟨h23.1, h23.2.1, h23.2.2.1⟩
    · exact ⟨h29.1, h29.2.1, h29.2.2.1⟩
    · exact ⟨h31.1, h31.2.1, h31.2.2.1⟩
    · exact ⟨h37.1, h37.2.1, h37.2.2.1⟩
    · exact ⟨h41.1, h41.2.1, h41.2.2.1⟩
    · exact ⟨h43.1, h43.2.1, h43.2.2.1⟩
    · exact ⟨h47.1, h47.2.1, h47.2.2.1⟩
    · exact ⟨h53.1, h53.2.1, h53.2.2.1⟩
    · exact ⟨h59.1, h59.2.1, h59.2.2.1⟩
    · exact ⟨h61.1, h61.2.1, h61.2.2.1⟩
    · exact ⟨h67.1, h67.2.1, h67.2.2.1⟩
    · exact ⟨h71.1, h71.2.1, h71.2.2.1⟩
  · have hsum : (headPrimes.map headChargeNum).sum = CERT_HEAD_CHARGE_HI := by decide
    rw [hsum]
  · simpa [CERT_P_HEAD_HI, headPrimes] using stepPerm 71 [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67] _ h71.2.2.2

-- ============================================================================
-- Mid-stage fold soundness
-- ============================================================================

/-- Running sum of mid-stage prime charges for a list `qs` starting from Euler product `P0`. -/
noncomputable def midPrimeCharge (P0 : ℝ) : List ℕ → ℝ
  | [] => 0
  | q :: qs =>
    (4 * certDelta q * (1 - certDelta q))⁻¹ * (((q : ℝ) - 1)⁻¹ ^ 2 * P0) +
      midPrimeCharge (P0 * localE (certLam q) q) qs

/-- Running sum of mid-stage algebraic charges `λ_q / q^2`. -/
noncomputable def midAlgCharge : List ℕ → ℝ
  | [] => 0
  | q :: qs => certLam q * ((q : ℝ) ^ 2)⁻¹ + midAlgCharge qs

theorem checkMidTrace_sound (tr : List (ℕ × ℕ × ℕ × ℕ))
    (hqs : ∀ q ∈ tr.map Prod.fst, q.Prime ∧ 71 < q ∧ q ≤ 8192) :
    ∀ {P0 : ℝ} {P_in mc_in ac_in P_out mc_out ac_out : ℕ},
    0 ≤ P0 → P0 ≤ (P_in : ℝ) / (CERT_SCALE : ℝ) →
    checkMidTrace P_in mc_in ac_in tr (P_out, mc_out, ac_out) = true →
    P0 * ((tr.map Prod.fst).map (fun q => localE (certLam q) q)).prod ≤ (P_out : ℝ) / (CERT_SCALE : ℝ) ∧
    (mc_in : ℝ) / (CERT_SCALE : ℝ) + midPrimeCharge P0 (tr.map Prod.fst) ≤ (mc_out : ℝ) / (CERT_SCALE : ℝ) ∧
    (ac_in : ℝ) / (CERT_SCALE : ℝ) + midAlgCharge (tr.map Prod.fst) ≤ (ac_out : ℝ) / (CERT_SCALE : ℝ) := by
  induction tr with
  | nil =>
    intro P0 P_in mc_in ac_in P_out mc_out ac_out _ hP0 hchk
    simp only [checkMidTrace, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨rfl, rfl⟩, rfl⟩
    simp [midPrimeCharge, midAlgCharge, hP0]
  | cons row rest ih =>
    rcases row with ⟨q, P', mc', ac'⟩
    intro P0 P_in mc_in ac_in P_out mc_out ac_out hP0_nn hP0 hchk
    have hq := hqs q (by simp)
    have hq_p : q.Prime := hq.1
    have hq71 : 71 < q := hq.2.1
    have hq8192 : q ≤ 8192 := hq.2.2
    simp only [checkMidTrace, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨hmc_le, hac_le⟩, hmc_nat⟩, hac_nat⟩, hP_nat⟩, hrest⟩
    have hscale_pos : (0 : ℝ) < (CERT_SCALE : ℝ) := by norm_num [CERT_SCALE]
    have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
      have : (1 : ℝ) < q := Nat.one_lt_cast.mpr hq_p.one_lt; linarith
    have hqm1_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub (show 1 ≤ q by omega)]; simp
    have h3q_cast : ((3 * q - 1 : ℕ) : ℝ) = 3 * (q : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ 3 * q by omega)]; push_cast; rfl
    have hE_nn : 0 ≤ localE (certLam q) q := localE_nonneg (certLam_nonneg hq_p (by omega)) hq_p.one_lt
    -- Step P'
    have hP1 : P0 * localE (certLam q) q ≤ (P' : ℝ) / (CERT_SCALE : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hP0 hE_nn
      refine le_trans h1 ?_
      have hPr : ((P_in * ((CERT_DQ_DEN - CERT_DQT_MID_NUM) * ((q - 1) * (q - 1)) +
          CERT_DQ_DEN * (3 * q - 1)) : ℕ) : ℝ) ≤
          ((P' * ((CERT_DQ_DEN - CERT_DQT_MID_NUM) * ((q - 1) * (q - 1))) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hP_nat
      push_cast at hPr
      rw [hqm1_cast, h3q_cast] at hPr
      unfold localE
      rw [certLam_eq_mid hq71 hq8192]
      have hld_pos : (0 : ℝ) < ((CERT_DQ_DEN - CERT_DQT_MID_NUM : ℕ) : ℝ) := by
        norm_num [CERT_DQ_DEN, CERT_DQT_MID_NUM]
      have hden_pos : 0 < ((CERT_DQ_DEN - CERT_DQT_MID_NUM : ℕ) : ℝ) * (((q : ℝ) - 1) * ((q : ℝ) - 1)) :=
        mul_pos hld_pos (mul_pos hqm1_pos hqm1_pos)
      have hrew : (P_in : ℝ) / (CERT_SCALE : ℝ) *
          (1 + (CERT_DQ_DEN : ℝ) / ((CERT_DQ_DEN - CERT_DQT_MID_NUM : ℕ) : ℝ) * (3 * (q : ℝ) - 1) / ((q : ℝ) - 1) ^ 2) =
          ((P_in : ℝ) * (((CERT_DQ_DEN - CERT_DQT_MID_NUM : ℕ) : ℝ) * (((q : ℝ) - 1) * ((q : ℝ) - 1)) +
            (CERT_DQ_DEN : ℝ) * (3 * (q : ℝ) - 1))) /
          (((CERT_DQ_DEN - CERT_DQT_MID_NUM : ℕ) : ℝ) * (((q : ℝ) - 1) * ((q : ℝ) - 1)) * (CERT_SCALE : ℝ)) := by
        field_simp
      rw [hrew, div_le_div_iff₀ (mul_pos hden_pos hscale_pos) hscale_pos]
      nlinarith
    -- Step mc'
    have hmc1 : (4 * certDelta q * (1 - certDelta q))⁻¹ * (((q : ℝ) - 1)⁻¹ ^ 2 * P0) ≤
        ((mc' - mc_in : ℕ) : ℝ) / (CERT_SCALE : ℝ) := by
      have hdelta_eq : certDelta q = (CERT_DQT_MID_NUM : ℝ) / (CERT_DQ_DEN : ℝ) := by
        simp [certDelta, show ¬ q ≤ 71 by omega, hq8192]
      have hcoef_nn : 0 ≤ (4 * certDelta q * (1 - certDelta q))⁻¹ * ((q : ℝ) - 1)⁻¹ ^ 2 := by
        rw [hdelta_eq]
        have : (0 : ℝ) < 4 * ((CERT_DQT_MID_NUM : ℝ) / (CERT_DQ_DEN : ℝ)) *
            (1 - (CERT_DQT_MID_NUM : ℝ) / (CERT_DQ_DEN : ℝ)) := by norm_num [CERT_DQT_MID_NUM, CERT_DQ_DEN]
        positivity
      have hstep := mul_le_mul_of_nonneg_left hP0 hcoef_nn
      have hmcr : ((CERT_DQ_DEN * CERT_DQ_DEN * P_in : ℕ) : ℝ) ≤
          (((mc' - mc_in) * (4 * CERT_DQT_MID_NUM * (CERT_DQ_DEN - CERT_DQT_MID_NUM) * ((q - 1) * (q - 1))) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hmc_nat
      push_cast at hmcr
      rw [hqm1_cast] at hmcr
      have hsub_cast : ((CERT_DQ_DEN - CERT_DQT_MID_NUM : ℕ) : ℝ) = 36 := by norm_num [CERT_DQ_DEN, CERT_DQT_MID_NUM]
      have hnum_cast : (CERT_DQ_DEN : ℝ) = 50 := by norm_num [CERT_DQ_DEN]
      have hdm_cast : (CERT_DQT_MID_NUM : ℝ) = 14 := by norm_num [CERT_DQT_MID_NUM]
      rw [hsub_cast, hnum_cast, hdm_cast] at hmcr
      refine le_trans (by linarith : _ ≤ _) (le_trans hstep ?_)
      rw [hdelta_eq, hnum_cast, hdm_cast]
      have hrew : (4 * (14 / 50 : ℝ) * (1 - 14 / 50))⁻¹ * ((q : ℝ) - 1)⁻¹ ^ 2 * ((P_in : ℝ) / (CERT_SCALE : ℝ)) =
          (50 * 50 * (P_in : ℝ)) / (4 * 14 * 36 * (((q : ℝ) - 1) * ((q : ℝ) - 1)) * (CERT_SCALE : ℝ)) := by
        field_simp; ring
      rw [hrew, div_le_div_iff₀ (by positivity) hscale_pos]
      nlinarith
    -- Step ac'
    have hac1 : certLam q * ((q : ℝ) ^ 2)⁻¹ ≤ ((ac' - ac_in : ℕ) : ℝ) / (CERT_SCALE : ℝ) := by
      have hacr : ((CERT_DQ_DEN * CERT_SCALE : ℕ) : ℝ) ≤
          (((ac' - ac_in) * ((CERT_DQ_DEN - CERT_DQT_MID_NUM) * q * q) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hac_nat
      push_cast at hacr
      rw [certLam_eq_mid hq71 hq8192]
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_p.pos
      have hld_pos : (0 : ℝ) < ((CERT_DQ_DEN - CERT_DQT_MID_NUM : ℕ) : ℝ) := by
        norm_num [CERT_DQ_DEN, CERT_DQT_MID_NUM]
      have hrew : (CERT_DQ_DEN : ℝ) / ((CERT_DQ_DEN - CERT_DQT_MID_NUM : ℕ) : ℝ) * ((q : ℝ) ^ 2)⁻¹ =
          ((CERT_DQ_DEN : ℝ) * (CERT_SCALE : ℝ)) /
          (((CERT_DQ_DEN - CERT_DQT_MID_NUM : ℕ) : ℝ) * (q : ℝ) * (q : ℝ) * (CERT_SCALE : ℝ)) := by
        field_simp
      rw [hrew, div_le_div_iff₀ (by positivity) hscale_pos]
      nlinarith
    have hih := ih (fun r hr => hqs r (by simp [hr])) (mul_nonneg hP0_nn hE_nn) hP1 hrest
    simp only [List.map_cons, List.prod_cons, midPrimeCharge, midAlgCharge]
    have hmc_add : (mc' : ℝ) = (mc_in : ℝ) + ((mc' - mc_in : ℕ) : ℝ) := by
      exact_mod_cast (Nat.add_sub_of_le hmc_le).symm
    have hac_add : (ac' : ℝ) = (ac_in : ℝ) + ((ac' - ac_in : ℕ) : ℝ) := by
      exact_mod_cast (Nat.add_sub_of_le hac_le).symm
    refine ⟨?_, ?_, ?_⟩
    · simpa [mul_assoc] using hih.1
    · have : (mc_in : ℝ) / (CERT_SCALE : ℝ) + ((mc' - mc_in : ℕ) : ℝ) / (CERT_SCALE : ℝ) =
          (mc' : ℝ) / (CERT_SCALE : ℝ) := by rw [← add_div, ← hmc_add]
      linarith [hih.2.1]
    · have : (ac_in : ℝ) / (CERT_SCALE : ℝ) + ((ac' - ac_in : ℕ) : ℝ) / (CERT_SCALE : ℝ) =
          (ac' : ℝ) / (CERT_SCALE : ℝ) := by rw [← add_div, ← hac_add]
      linarith [hih.2.2]

theorem midPrimeCharge_append (P0 : ℝ) (l1 l2 : List ℕ) :
    midPrimeCharge P0 (l1 ++ l2) =
      midPrimeCharge P0 l1 + midPrimeCharge (P0 * (l1.map (fun q => localE (certLam q) q)).prod) l2 := by
  induction l1 generalizing P0 with
  | nil => simp [midPrimeCharge]
  | cons q qs ih =>
    simp only [List.cons_append, midPrimeCharge, List.map_cons, List.prod_cons, ih, mul_assoc]
    ring

theorem midAlgCharge_append (l1 l2 : List ℕ) :
    midAlgCharge (l1 ++ l2) = midAlgCharge l1 + midAlgCharge l2 := by
  induction l1 with
  | nil => simp [midAlgCharge]
  | cons q qs ih => simp only [List.cons_append, midAlgCharge, ih]; ring

theorem midPrimes_certified {P0 : ℝ} (hP0_nn : 0 ≤ P0)
    (hP0 : P0 ≤ (CERT_P_HEAD_HI : ℝ) / (CERT_SCALE : ℝ)) :
    P0 * (midPrimes.map (fun q => localE (certLam q) q)).prod ≤ (CERT_P_MID_HI : ℝ) / (CERT_SCALE : ℝ) ∧
    midPrimeCharge P0 midPrimes ≤ (CERT_MID_CHARGE_HI : ℝ) / (CERT_SCALE : ℝ) ∧
    midAlgCharge midPrimes ≤ (CERT_ALG_MID_HI : ℝ) / (CERT_SCALE : ℝ) := by
  have step : ∀ {l1 : List ℕ} {tr : List (ℕ × ℕ × ℕ × ℕ)} {P1 mc1 ac1 P2 mc2 ac2 : ℕ},
      (∀ q ∈ tr.map Prod.fst, q.Prime ∧ 71 < q ∧ q ≤ 8192) →
      (P0 * (l1.map (fun q => localE (certLam q) q)).prod ≤ (P1 : ℝ) / (CERT_SCALE : ℝ) ∧
       midPrimeCharge P0 l1 ≤ (mc1 : ℝ) / (CERT_SCALE : ℝ) ∧
       midAlgCharge l1 ≤ (ac1 : ℝ) / (CERT_SCALE : ℝ)) →
      0 ≤ (l1.map (fun q => localE (certLam q) q)).prod →
      checkMidTrace P1 mc1 ac1 tr (P2, mc2, ac2) = true →
      (P0 * ((l1 ++ tr.map Prod.fst).map (fun q => localE (certLam q) q)).prod ≤ (P2 : ℝ) / (CERT_SCALE : ℝ) ∧
       midPrimeCharge P0 (l1 ++ tr.map Prod.fst) ≤ (mc2 : ℝ) / (CERT_SCALE : ℝ) ∧
       midAlgCharge (l1 ++ tr.map Prod.fst) ≤ (ac2 : ℝ) / (CERT_SCALE : ℝ)) ∧
      0 ≤ ((l1 ++ tr.map Prod.fst).map (fun q => localE (certLam q) q)).prod := by
    intro l1 tr P1 mc1 ac1 P2 mc2 ac2 hl2 hacc hl1_nn hchk
    have h2 := checkMidTrace_sound tr hl2 (mul_nonneg hP0_nn hl1_nn) hacc.1 hchk
    have hl2_nn : 0 ≤ ((tr.map Prod.fst).map (fun q => localE (certLam q) q)).prod :=
      List.prod_nonneg fun x hx => by
        rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
        have := hl2 q hq
        exact localE_nonneg (certLam_nonneg this.1 (by omega)) this.1.one_lt
    simp only [List.map_append, List.prod_append, midPrimeCharge_append, midAlgCharge_append]
    refine ⟨⟨by simpa [mul_assoc] using h2.1, by linarith [hacc.2.1, h2.2.1],
             by linarith [hacc.2.2, h2.2.2]⟩, mul_nonneg hl1_nn hl2_nn⟩
  have hmem : ∀ (ch : List ℕ), (∀ q ∈ ch, q ∈ midPrimes) → ∀ q ∈ ch, q.Prime ∧ 71 < q ∧ q ≤ 8192 :=
    fun ch hsub q hq => (midPrimes_props.2 q).mp (hsub q hq)
  have hinit :
      (P0 * (([] : List ℕ).map (fun q => localE (certLam q) q)).prod ≤ (71277127480 : ℝ) / (CERT_SCALE : ℝ) ∧
       midPrimeCharge P0 [] ≤ ((0 : ℕ) : ℝ) / (CERT_SCALE : ℝ) ∧
       midAlgCharge [] ≤ ((0 : ℕ) : ℝ) / (CERT_SCALE : ℝ)) ∧
      0 ≤ (([] : List ℕ).map (fun q => localE (certLam q) q)).prod := by
    refine ⟨⟨by simpa [CERT_P_HEAD_HI] using hP0, by simp [midPrimeCharge], by simp [midAlgCharge]⟩, by simp⟩
  have s0  := step (hmem midChunk_0  (by intro q hq; simp [midPrimes, hq])) hinit.1 hinit.2 midChunk_0_eval
  have s1  := step (hmem midChunk_1  (by intro q hq; simp [midPrimes, hq])) s0.1  s0.2  midChunk_1_eval
  have s2  := step (hmem midChunk_2  (by intro q hq; simp [midPrimes, hq])) s1.1  s1.2  midChunk_2_eval
  have s3  := step (hmem midChunk_3  (by intro q hq; simp [midPrimes, hq])) s2.1  s2.2  midChunk_3_eval
  have s4  := step (hmem midChunk_4  (by intro q hq; simp [midPrimes, hq])) s3.1  s3.2  midChunk_4_eval
  have s5  := step (hmem midChunk_5  (by intro q hq; simp [midPrimes, hq])) s4.1  s4.2  midChunk_5_eval
  have s6  := step (hmem midChunk_6  (by intro q hq; simp [midPrimes, hq])) s5.1  s5.2  midChunk_6_eval
  have s7  := step (hmem midChunk_7  (by intro q hq; simp [midPrimes, hq])) s6.1  s6.2  midChunk_7_eval
  have s8  := step (hmem midChunk_8  (by intro q hq; simp [midPrimes, hq])) s7.1  s7.2  midChunk_8_eval
  have s9  := step (hmem midChunk_9  (by intro q hq; simp [midPrimes, hq])) s8.1  s8.2  midChunk_9_eval
  have s10 := step (hmem midChunk_10 (by intro q hq; simp [midPrimes, hq])) s9.1  s9.2  midChunk_10_eval
  have s11 := step (hmem midChunk_11 (by intro q hq; simp [midPrimes, hq])) s10.1 s10.2 midChunk_11_eval
  have s12 := step (hmem midChunk_12 (by intro q hq; simp [midPrimes, hq])) s11.1 s11.2 midChunk_12_eval
  have s13 := step (hmem midChunk_13 (by intro q hq; simp [midPrimes, hq])) s12.1 s12.2 midChunk_13_eval
  have s14 := step (hmem midChunk_14 (by intro q hq; simp [midPrimes, hq])) s13.1 s13.2 midChunk_14_eval
  have s15 := step (hmem midChunk_15 (by intro q hq; simp [midPrimes, hq])) s14.1 s14.2 midChunk_15_eval
  simpa [midPrimes, midChunk_0, midChunk_1, midChunk_2, midChunk_3, midChunk_4, midChunk_5,
         midChunk_6, midChunk_7, midChunk_8, midChunk_9, midChunk_10, midChunk_11,
         midChunk_12, midChunk_13, midChunk_14, midChunk_15,
         List.nil_append, List.append_assoc, CERT_P_MID_HI, CERT_MID_CHARGE_HI, CERT_ALG_MID_HI] using s15.1

-- ============================================================================
-- Infinite tail numeric certification (`q > 8192`)
-- ============================================================================

theorem log_8193_ge : 13 * ((6931471803 : ℝ) / 10000000000) ≤ Real.log ((8193 : ℕ) : ℝ) := by
  have h1 : (2 : ℝ) ^ 13 ≤ ((8193 : ℕ) : ℝ) := by norm_num
  have hlog : Real.log ((2 : ℝ) ^ 13) ≤ Real.log ((8193 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at hlog
  have h2 : (6931471803 : ℝ) / 10000000000 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  push_cast at hlog
  linarith

theorem log_four_le_hi : Real.log 4 ≤ 2 * ((6931471808 : ℝ) / 10000000000) := by
  have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [h4, Real.log_pow]
  have h2 : Real.log 2 ≤ (6931471808 : ℝ) / 10000000000 := by
    have := Real.log_two_lt_d9; linarith
  push_cast
  linarith

theorem inf_prime_tail_certified {M : ℕ} (hM : 8192 < M) :
    let lam_i : ℝ := (CERT_DQ_DEN : ℝ) / ((CERT_DQ_DEN - CERT_DQT_INF_NUM : ℕ) : ℝ)
    let d_i : ℝ := (CERT_DQT_INF_NUM : ℝ) / (CERT_DQ_DEN : ℝ)
    (4 * d_i * (1 - d_i))⁻¹ * ((CERT_P_MID_HI : ℝ) / (CERT_SCALE : ℝ)) *
      ∑ q ∈ (Finset.Ioc 8192 M).filter Nat.Prime,
        (((q : ℝ) - 1)⁻¹ ^ 2) * (∏ r ∈ (Finset.Ioc 8192 q).filter Nat.Prime, localE lam_i r) ≤
      (CERT_INF_CHARGE_HI : ℝ) / (CERT_SCALE : ℝ) := by
  intro lam_i d_i
  have hL_ge : 13 * ((6931471803 : ℝ) / 10000000000) ≤ Real.log ((8192 + 1 : ℕ) : ℝ) := log_8193_ge
  have hlog4_hi := log_four_le_hi
  have hlog4_lo : 2 * ((6931471803 : ℝ) / 10000000000) ≤ Real.log 4 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]; push_cast
    have := Real.log_two_gt_d9; linarith
  have hlam_nn : 0 ≤ lam_i := by norm_num [lam_i, CERT_DQ_DEN, CERT_DQT_INF_NUM]
  have hK_ge : lam_i * 3 * (((8192 + 1 : ℕ) : ℝ) / (8192 : ℝ)) ^ 2 * Real.log 4 ≤ (CERT_K_EXP : ℝ) := by
    have h1 : lam_i * 3 * (((8192 + 1 : ℕ) : ℝ) / (8192 : ℝ)) ^ 2 ≥ 0 := by
      norm_num [lam_i, CERT_DQ_DEN, CERT_DQT_INF_NUM]
    have h2 := mul_le_mul_of_nonneg_left hlog4_hi h1
    norm_num [lam_i, CERT_DQ_DEN, CERT_DQT_INF_NUM, CERT_K_EXP] at h2 ⊢
    linarith
  have hm_cond : ((CERT_K_EXP - 1 : ℕ) : ℝ) ≤ 2 * Real.log ((8192 + 1 : ℕ) : ℝ) := by
    norm_num [CERT_K_EXP] at hL_ge ⊢; linarith
  have hCeff_nn : 0 ≤ Real.log 4 - CERT_T0 / ((8192 + 1 : ℕ) : ℝ) := by
    norm_num [CERT_T0, CERT_SUM_K_THETA] at hlog4_lo ⊢; linarith
  have hL_pos : 0 < Real.log ((8192 + 1 : ℕ) : ℝ) := lt_of_lt_of_le (by norm_num) hL_ge
  have hLlo_pos : (0 : ℝ) < 13 * ((6931471803 : ℝ) / 10000000000) := by norm_num
  set L := Real.log ((8192 + 1 : ℕ) : ℝ)
  set L_lo : ℝ := 13 * ((6931471803 : ℝ) / 10000000000)
  set ratioSq : ℝ := (((8192 + 1 : ℕ) : ℝ) / (8192 : ℝ)) ^ 2
  set cVal : ℝ := lam_i * 3 * ratioSq
  set C_hi : ℝ := 2 * ((6931471808 : ℝ) / 10000000000)
  set xExp : ℝ := cVal * (Real.log 4 - CERT_T0 / ((8192 + 1 : ℕ) : ℝ)) / L
  set xExp_hi : ℝ := cVal * (C_hi - CERT_T0 / ((8192 + 1 : ℕ) : ℝ)) / L_lo
  have hcVal_nn : 0 ≤ cVal := by norm_num [cVal, lam_i, ratioSq, CERT_DQ_DEN, CERT_DQT_INF_NUM]
  have hxExp_le : xExp ≤ xExp_hi := by
    have hsub_le : Real.log 4 - CERT_T0 / ((8192 + 1 : ℕ) : ℝ) ≤ C_hi - CERT_T0 / ((8192 + 1 : ℕ) : ℝ) :=
      sub_le_sub_right hlog4_hi _
    have hnum : cVal * (Real.log 4 - CERT_T0 / ((8192 + 1 : ℕ) : ℝ)) ≤
        cVal * (C_hi - CERT_T0 / ((8192 + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hsub_le hcVal_nn
    have hnum_nn : 0 ≤ cVal * (C_hi - CERT_T0 / ((8192 + 1 : ℕ) : ℝ)) :=
      mul_nonneg hcVal_nn (le_trans hCeff_nn hsub_le)
    calc xExp ≤ cVal * (C_hi - CERT_T0 / ((8192 + 1 : ℕ) : ℝ)) / L :=
          div_le_div_of_nonneg_right hnum (le_of_lt hL_pos)
      _ ≤ xExp_hi := div_le_div_of_nonneg_left hnum_nn hLlo_pos hL_ge
  have hxExp_hi_lt8 : xExp_hi < 8 := by
    norm_num [xExp_hi, cVal, lam_i, ratioSq, C_hi, CERT_T0, CERT_SUM_K_THETA, L_lo,
              CERT_DQ_DEN, CERT_DQT_INF_NUM]
  have hx_lt8 : xExp < 8 := lt_of_le_of_lt hxExp_le hxExp_hi_lt8
  have hmain := tail_prime_charge_le (N₁ := 8192) (M := M) (K := CERT_K_EXP)
    (by decide) hM (by decide) hlam_nn theta_8192_ge hK_ge hm_cond hCeff_nn hx_lt8
  -- Now bound each factor on the RHS monotonically using log 4 ≤ C_hi and L ≥ L_lo!
  have hA_mono : ((1 - xExp / 8)⁻¹) ^ 8 ≤ ((1 - xExp_hi / 8)⁻¹) ^ 8 := by
    apply pow_le_pow_left₀ (inv_nonneg.mpr (by linarith))
    exact inv_anti₀ (by linarith) (by linarith)
  have hterm1_mono : (Real.log 4 * ((8192 + 1 : ℕ) : ℝ) - CERT_T0) / (((8192 + 1 : ℕ) : ℝ) ^ 2 * L) ≤
      (C_hi * ((8192 + 1 : ℕ) : ℝ) - CERT_T0) / (((8192 + 1 : ℕ) : ℝ) ^ 2 * L_lo) := by
    have hnum_le : Real.log 4 * ((8192 + 1 : ℕ) : ℝ) - CERT_T0 ≤ C_hi * ((8192 + 1 : ℕ) : ℝ) - CERT_T0 := by
      nlinarith
    have hnum_nn : 0 ≤ C_hi * ((8192 + 1 : ℕ) : ℝ) - CERT_T0 := by
      norm_num [C_hi, CERT_T0, CERT_SUM_K_THETA]
    calc (Real.log 4 * ((8192 + 1 : ℕ) : ℝ) - CERT_T0) / (((8192 + 1 : ℕ) : ℝ) ^ 2 * L)
        ≤ (C_hi * ((8192 + 1 : ℕ) : ℝ) - CERT_T0) / (((8192 + 1 : ℕ) : ℝ) ^ 2 * L) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ ≤ (C_hi * ((8192 + 1 : ℕ) : ℝ) - CERT_T0) / (((8192 + 1 : ℕ) : ℝ) ^ 2 * L_lo) :=
          div_le_div_of_nonneg_left hnum_nn (by positivity) (mul_le_mul_of_nonneg_left hL_ge (by positivity))
  have hpoly_mono :
      ∑ j ∈ Finset.range CERT_K_EXP, (((CERT_K_EXP - 1).factorial : ℝ) / (j.factorial : ℝ)) / L ^ (CERT_K_EXP - j) ≤
      ∑ j ∈ Finset.range CERT_K_EXP, (((CERT_K_EXP - 1).factorial : ℝ) / (j.factorial : ℝ)) / L_lo ^ (CERT_K_EXP - j) := by
    refine Finset.sum_le_sum fun j _ => ?_
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hLlo_pos _)
      (pow_le_pow_left₀ (le_of_lt hLlo_pos) hL_ge _)
  have hterm2_mono :
      (Real.log 4 / ((8192 + 1 : ℕ) : ℝ)) *
        ∑ j ∈ Finset.range CERT_K_EXP, (((CERT_K_EXP - 1).factorial : ℝ) / (j.factorial : ℝ)) / L ^ (CERT_K_EXP - j) ≤
      (C_hi / ((8192 + 1 : ℕ) : ℝ)) *
        ∑ j ∈ Finset.range CERT_K_EXP, (((CERT_K_EXP - 1).factorial : ℝ) / (j.factorial : ℝ)) / L_lo ^ (CERT_K_EXP - j) := by
    apply mul_le_mul
    · exact div_le_div_of_nonneg_right hlog4_hi (by positivity)
    · exact hpoly_mono
    · exact Finset.sum_nonneg fun _ _ => by positivity
    · norm_num [C_hi]
  have hsum_nn : 0 ≤ (Real.log 4 * ((8192 + 1 : ℕ) : ℝ) - CERT_T0) / (((8192 + 1 : ℕ) : ℝ) ^ 2 * L) +
      (Real.log 4 / ((8192 + 1 : ℕ) : ℝ)) *
        ∑ j ∈ Finset.range CERT_K_EXP, (((CERT_K_EXP - 1).factorial : ℝ) / (j.factorial : ℝ)) / L ^ (CERT_K_EXP - j) := by
    have hnum_nn : 0 ≤ Real.log 4 * ((8192 + 1 : ℕ) : ℝ) - CERT_T0 := by
      norm_num [CERT_T0, CERT_SUM_K_THETA] at hlog4_lo ⊢; linarith
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    apply add_nonneg (div_nonneg hnum_nn (by positivity))
    exact mul_nonneg (div_nonneg hlog4_nn (by positivity)) (Finset.sum_nonneg fun _ _ => by positivity)
  have hrhs_le :
      (((1 - xExp / 8)⁻¹) ^ 8) * ratioSq *
        ((Real.log 4 * ((8192 + 1 : ℕ) : ℝ) - CERT_T0) / (((8192 + 1 : ℕ) : ℝ) ^ 2 * L) +
          (Real.log 4 / ((8192 + 1 : ℕ) : ℝ)) *
            ∑ j ∈ Finset.range CERT_K_EXP, (((CERT_K_EXP - 1).factorial : ℝ) / (j.factorial : ℝ)) / L ^ (CERT_K_EXP - j)) ≤
      (((1 - xExp_hi / 8)⁻¹) ^ 8) * ratioSq *
        ((C_hi * ((8192 + 1 : ℕ) : ℝ) - CERT_T0) / (((8192 + 1 : ℕ) : ℝ) ^ 2 * L_lo) +
          (C_hi / ((8192 + 1 : ℕ) : ℝ)) *
            ∑ j ∈ Finset.range CERT_K_EXP, (((CERT_K_EXP - 1).factorial : ℝ) / (j.factorial : ℝ)) / L_lo ^ (CERT_K_EXP - j)) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_right hA_mono (sq_nonneg _)) (add_le_add hterm1_mono hterm2_mono) hsum_nn
    exact mul_nonneg (pow_nonneg (inv_nonneg.mpr (by linarith)) _) (sq_nonneg _)
  have hcoef_nn : 0 ≤ (4 * d_i * (1 - d_i))⁻¹ * ((CERT_P_MID_HI : ℝ) / (CERT_SCALE : ℝ)) := by
    norm_num [d_i, CERT_DQT_INF_NUM, CERT_DQ_DEN, CERT_P_MID_HI, CERT_SCALE]
  have hcomb := mul_le_mul_of_nonneg_left (le_trans hmain hrhs_le) hcoef_nn
  refine le_trans hcomb ?_
  -- Pure rational arithmetic closure (ZERO real transcendental functions left!)
  norm_num [Finset.sum_range_succ, d_i, lam_i, ratioSq, cVal, C_hi, xExp_hi, L_lo,
            CERT_T0, CERT_SUM_K_THETA, CERT_K_EXP, CERT_DQ_DEN, CERT_DQT_INF_NUM,
            CERT_P_MID_HI, CERT_INF_CHARGE_HI, CERT_SCALE, Nat.factorial]

theorem inf_alg_tail_certified {M : ℕ} (hM : 8192 < M) :
    let lam_i : ℝ := (CERT_DQ_DEN : ℝ) / ((CERT_DQ_DEN - CERT_DQT_INF_NUM : ℕ) : ℝ)
    lam_i * ∑ q ∈ (Finset.Ioc 8192 M).filter Nat.Prime, ((q : ℝ) ^ 2)⁻¹ ≤
      (CERT_ALG_INF_HI : ℝ) / (CERT_SCALE : ℝ) := by
  intro lam_i
  have hL_ge : 13 * ((6931471803 : ℝ) / 10000000000) ≤ Real.log ((8192 + 1 : ℕ) : ℝ) := log_8193_ge
  have hlog4_hi := log_four_le_hi
  have hL_pos : 0 < Real.log ((8192 + 1 : ℕ) : ℝ) := lt_of_lt_of_le (by norm_num) hL_ge
  have hLlo_pos : (0 : ℝ) < 13 * ((6931471803 : ℝ) / 10000000000) := by norm_num
  have hmain := sum_prime_inv_sq_Ioc_le (N₁ := 8192) (M := M) (by decide) hM theta_8192_ge
  set C_hi : ℝ := 2 * ((6931471808 : ℝ) / 10000000000)
  set L_lo : ℝ := 13 * ((6931471803 : ℝ) / 10000000000)
  have hnum_le :
      (Real.log 4 * ((8192 + 1 : ℕ) : ℝ) - CERT_T0) / ((8192 + 1 : ℕ) : ℝ) ^ 2 +
        Real.log 4 / ((8192 + 1 : ℕ) : ℝ) ≤
      (C_hi * ((8192 + 1 : ℕ) : ℝ) - CERT_T0) / ((8192 + 1 : ℕ) : ℝ) ^ 2 +
        C_hi / ((8192 + 1 : ℕ) : ℝ) := by
    apply add_le_add
    · exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    · exact div_le_div_of_nonneg_right hlog4_hi (by positivity)
  have hnum_nn : 0 ≤ (C_hi * ((8192 + 1 : ℕ) : ℝ) - CERT_T0) / ((8192 + 1 : ℕ) : ℝ) ^ 2 +
      C_hi / ((8192 + 1 : ℕ) : ℝ) := by
    norm_num [C_hi, CERT_T0, CERT_SUM_K_THETA]
  have hstep :
      ((Real.log 4 * ((8192 + 1 : ℕ) : ℝ) - CERT_T0) / ((8192 + 1 : ℕ) : ℝ) ^ 2 +
        Real.log 4 / ((8192 + 1 : ℕ) : ℝ)) / Real.log ((8192 + 1 : ℕ) : ℝ) ≤
      ((C_hi * ((8192 + 1 : ℕ) : ℝ) - CERT_T0) / ((8192 + 1 : ℕ) : ℝ) ^ 2 +
        C_hi / ((8192 + 1 : ℕ) : ℝ)) / L_lo :=
    le_trans (div_le_div_of_nonneg_right hnum_le (le_of_lt hL_pos))
      (div_le_div_of_nonneg_left hnum_nn hLlo_pos hL_ge)
  have hlam_nn : 0 ≤ lam_i := by norm_num [lam_i, CERT_DQ_DEN, CERT_DQT_INF_NUM]
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans hmain hstep) hlam_nn) ?_
  norm_num [lam_i, C_hi, L_lo, CERT_T0, CERT_SUM_K_THETA, CERT_DQ_DEN, CERT_DQT_INF_NUM,
            CERT_ALG_INF_HI, CERT_SCALE]

theorem cert_budget_lt_one :
    (CERT_BASE3_HI : ℝ) / (CERT_SCALE : ℝ) +
    (CERT_HEAD_CHARGE_HI : ℝ) / (CERT_SCALE : ℝ) +
    (CERT_MID_CHARGE_HI : ℝ) / (CERT_SCALE : ℝ) +
    (CERT_INF_CHARGE_HI : ℝ) / (CERT_SCALE : ℝ) +
    (CERT_ALG_MID_HI : ℝ) / (CERT_SCALE : ℝ) +
    (CERT_ALG_INF_HI : ℝ) / (CERT_SCALE : ℝ) < 1 := by
  norm_num [CERT_BASE3_HI, CERT_HEAD_CHARGE_HI, CERT_MID_CHARGE_HI,
            CERT_INF_CHARGE_HI, CERT_ALG_MID_HI, CERT_ALG_INF_HI, CERT_SCALE]

end Erdos203
