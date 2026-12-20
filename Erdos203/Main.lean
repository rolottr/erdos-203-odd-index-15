import Erdos203.Defs
import Erdos203.BBMST
import Erdos203.GroupSlice
import Erdos203.EulerKernel
import Erdos203.ChebyshevTail
import Erdos203.CertificateData
import Erdos203.Certificate

open scoped BigOperators

namespace Erdos203

-- ============================================================================
-- Section 1: Elementary Finset sum helpers & Torus Fintype / algebraic cells
-- ============================================================================

private theorem sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

private theorem sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact le_trans (sum_union_le_of_nonneg hf) (add_le_add (le_refl _) ih)

/-- Explicit `Fintype` instance on `Torus exp rs` avoiding diamond issues when prepending stages. -/
@[instance_reducible]
def torusFintype (exp : ℕ → ℕ) : (rs : List ℕ) → (∀ r ∈ rs, 0 < r) → Fintype (Torus exp rs)
  | [], _ => inferInstanceAs (Fintype Unit)
  | r :: rs, hpos =>
    letI : Fintype (Torus exp rs) := torusFintype exp rs (fun s hs => hpos s (by simp [hs]))
    letI : NeZero (r ^ exp r) := ⟨Nat.ne_of_gt (Nat.pow_pos (hpos r (by simp)))⟩
    inferInstanceAs (Fintype (Torus exp rs × Cell (r ^ exp r)))

instance torusDecidableEq (exp : ℕ → ℕ) : (rs : List ℕ) → DecidableEq (Torus exp rs)
  | [] => inferInstanceAs (DecidableEq Unit)
  | r :: rs =>
    letI := torusDecidableEq exp rs
    inferInstanceAs (DecidableEq (Torus exp rs × Cell (r ^ exp r)))

/-- Algebraic locus `{(u, v) : Cell (q^C) | q ∣ u.val ∧ q ∣ v.val}` corresponding to `(q ℤ)^2`. -/
def algCell (q C : ℕ) [NeZero (q ^ C)] : Finset (Cell (q ^ C)) :=
  (Finset.univ : Finset (Cell (q ^ C))).filter fun xy => q ∣ xy.1.val ∧ q ∣ xy.2.val

theorem mem_algCell_of_dvd {q C k l : ℕ} (_hq : 0 < q) (hC : 1 ≤ C)
    [NeZero (q ^ C)] (hk : q ∣ k) (hl : q ∣ l) :
    ((k : ZMod (q ^ C)), (l : ZMod (q ^ C))) ∈ algCell q C := by
  unfold algCell
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_natCast]
  have hq_dvd_pow : q ∣ q ^ C := dvd_pow_self q (by omega)
  exact ⟨(Nat.dvd_mod_iff hq_dvd_pow).mpr hk, (Nat.dvd_mod_iff hq_dvd_pow).mpr hl⟩

theorem algCell_card {q C : ℕ} (hq : 0 < q) (hC : 1 ≤ C) [NeZero (q ^ C)] :
    (algCell q C).card = (q ^ (C - 1)) ^ 2 := by
  let S1 : Finset (ZMod (q ^ C)) := Finset.univ.filter fun u : ZMod (q ^ C) => q ∣ u.val
  have hprod : algCell q C = S1 ×ˢ S1 := by
    ext ⟨u, v⟩; simp [algCell, S1]
  rw [hprod, Finset.card_product, ← sq]
  congr 1
  have hpow : q * q ^ (C - 1) = q ^ C := by
    conv_rhs => rw [show C = (C - 1) + 1 by omega, pow_succ, mul_comm]
  let f : Fin (q ^ (C - 1)) → ZMod (q ^ C) := fun i => ((q * i.val : ℕ) : ZMod (q ^ C))
  have hS1_eq : S1 = (Finset.univ : Finset (Fin (q ^ (C - 1)))).image f := by
    ext u
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
    constructor
    · rintro ⟨t, ht⟩
      have hu_lt : u.val < q ^ C := ZMod.val_lt u
      have hmul_lt : q * t < q * q ^ (C - 1) := by rw [← ht, hpow]; exact hu_lt
      have ht_lt : t < q ^ (C - 1) := Nat.lt_of_mul_lt_mul_left hmul_lt
      refine ⟨⟨t, ht_lt⟩, ?_⟩
      rw [← ht, ZMod.natCast_zmod_val]
    · rintro ⟨i, rfl⟩
      have hlt : q * i.val < q ^ C := by
        rw [← hpow]; exact Nat.mul_lt_mul_of_pos_left i.isLt hq
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      exact dvd_mul_right q i.val
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hi : q * i.val < q ^ C := by rw [← hpow]; exact Nat.mul_lt_mul_of_pos_left i.isLt hq
    have hj : q * j.val < q ^ C := by rw [← hpow]; exact Nat.mul_lt_mul_of_pos_left j.isLt hq
    have hval := congrArg ZMod.val hij
    simp only [f, ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hq hval)
  rw [hS1_eq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

theorem algCell_density {q C : ℕ} (hq : 0 < q) (hC : 1 ≤ C) [NeZero (q ^ C)] :
    ((algCell q C).card : ℝ) / (Fintype.card (Cell (q ^ C)) : ℝ) = ((q : ℝ) ^ 2)⁻¹ := by
  rw [algCell_card hq hC]
  have hcard : Fintype.card (Cell (q ^ C)) = (q ^ C) ^ 2 := by
    simp [Cell, ZMod.card, sq]
  rw [hcard]
  have hpow : q ^ C = q * q ^ (C - 1) := by
    conv_lhs => rw [show C = (C - 1) + 1 by omega, pow_succ, mul_comm]
  rw [hpow]
  push_cast
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have hp_ne : (q : ℝ) ^ (C - 1) ≠ 0 := pow_ne_zero _ hq_ne
  field_simp

/-- Box slice of prime `p` at prime coordinate `r`: `univ` if `v_r(jointOrder p) = 0`, else `primeSlice`. -/
noncomputable def boxSlice (p : ℕ) (cp : ZMod p) (r C : ℕ) [NeZero (r ^ C)] : Finset (Cell (r ^ C)) :=
  if (jointOrder p).factorization r = 0 then Finset.univ else primeSlice p cp r C

theorem mem_boxSlice_of_hit {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (cp : ZMod p)
    {r C : ℕ} (hr : r.Prime) (hC : (jointOrder p).factorization r ≤ C) [NeZero (r ^ C)]
    {k l : ℕ} (hhit : (2 : ZMod p) ^ k * (3 : ZMod p) ^ l = cp) :
    ((k : ZMod (r ^ C)), (l : ZMod (r ^ C))) ∈ boxSlice p cp r C := by
  unfold boxSlice
  split_ifs
  · exact Finset.mem_univ _
  · exact mem_primeSlice_of_hit hp hp3 cp hr hC hhit

theorem boxSlice_inter_density_le {p₁ p₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₁3 : 3 < p₁) (c₁ : ZMod p₁)
    (hp₂ : p₂.Prime) (hp₂3 : 3 < p₂) (c₂ : ZMod p₂)
    {r C : ℕ} (hr : r.Prime)
    (hC₁ : (jointOrder p₁).factorization r ≤ C) (hC₂ : (jointOrder p₂).factorization r ≤ C)
    [NeZero (r ^ C)] :
    ((boxSlice p₁ c₁ r C ∩ boxSlice p₂ c₂ r C).card : ℝ) / (Fintype.card (Cell (r ^ C)) : ℝ) ≤
      ((r : ℝ) ^ max ((jointOrder p₁).factorization r) ((jointOrder p₂).factorization r))⁻¹ := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (Cell (r ^ C)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  set a₁ := (jointOrder p₁).factorization r
  set a₂ := (jointOrder p₂).factorization r
  rcases le_total a₁ a₂ with hle | hle
  · rw [max_eq_right hle]
    by_cases ha₂ : a₂ = 0
    · rw [ha₂, pow_zero, inv_one]
      rw [div_le_one hcard_pos]
      exact_mod_cast Finset.card_le_univ _
    · have hsub : (boxSlice p₁ c₁ r C ∩ boxSlice p₂ c₂ r C).card ≤ (primeSlice p₂ c₂ r C).card := by
        have h2 : boxSlice p₂ c₂ r C = primeSlice p₂ c₂ r C := by unfold boxSlice; simp [a₂, ha₂]
        have h1 : boxSlice p₁ c₁ r C ∩ boxSlice p₂ c₂ r C ⊆ primeSlice p₂ c₂ r C := by
          rw [← h2]; exact Finset.inter_subset_right
        exact Finset.card_le_card h1
      have hdiv : ((boxSlice p₁ c₁ r C ∩ boxSlice p₂ c₂ r C).card : ℝ) / (Fintype.card (Cell (r ^ C)) : ℝ) ≤
          ((primeSlice p₂ c₂ r C).card : ℝ) / (Fintype.card (Cell (r ^ C)) : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hsub) (le_of_lt hcard_pos)
      have hps := primeSlice_card_le hp₂ hp₂3 c₂ hr hC₂
      push_cast at hps
      exact le_trans hdiv hps
  · rw [max_eq_left hle]
    by_cases ha₁ : a₁ = 0
    · rw [ha₁, pow_zero, inv_one]
      rw [div_le_one hcard_pos]
      exact_mod_cast Finset.card_le_univ _
    · have hsub : (boxSlice p₁ c₁ r C ∩ boxSlice p₂ c₂ r C).card ≤ (primeSlice p₁ c₁ r C).card := by
        have h2 : boxSlice p₁ c₁ r C = primeSlice p₁ c₁ r C := by unfold boxSlice; simp [a₁, ha₁]
        have h1 : boxSlice p₁ c₁ r C ∩ boxSlice p₂ c₂ r C ⊆ primeSlice p₁ c₁ r C := by
          rw [← h2]; exact Finset.inter_subset_left
        exact Finset.card_le_card h1
      have hdiv : ((boxSlice p₁ c₁ r C ∩ boxSlice p₂ c₂ r C).card : ℝ) / (Fintype.card (Cell (r ^ C)) : ℝ) ≤
          ((primeSlice p₁ c₁ r C).card : ℝ) / (Fintype.card (Cell (r ^ C)) : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hsub) (le_of_lt hcard_pos)
      have hps := primeSlice_card_le hp₁ hp₁3 c₁ hr hC₁
      push_cast at hps
      exact le_trans hdiv hps

/-- Direct product `Finset` of torus points lying in `boxSlice p cp r (exp r)` for all `r ∈ rs`
    (completely avoids `Finset.filter` / `Classical.propDecidable` diamonds!). -/
noncomputable def boxFinset (exp : ℕ → ℕ) (p : ℕ) (cp : ZMod p) :
    (rs : List ℕ) → (∀ r ∈ rs, 0 < r) → Finset (Torus exp rs)
  | [], _ => ({()} : Finset Unit)
  | r :: rs, hpos =>
    letI : NeZero (r ^ exp r) := ⟨Nat.ne_of_gt (Nat.pow_pos (hpos r (by simp)))⟩
    boxFinset exp p cp rs (fun s hs => hpos s (by simp [hs])) ×ˢ boxSlice p cp r (exp r)

theorem mem_boxFinset_cons {exp : ℕ → ℕ} {p : ℕ} {cp : ZMod p}
    {r : ℕ} {rs : List ℕ} {hpos : ∀ s ∈ r :: rs, 0 < s}
    (x1 : Torus exp rs) (x2 : Cell (r ^ exp r)) :
    letI : NeZero (r ^ exp r) := ⟨Nat.ne_of_gt (Nat.pow_pos (hpos r (by simp)))⟩
    ((x1, x2) : Torus exp (r :: rs)) ∈ boxFinset exp p cp (r :: rs) hpos ↔
      x1 ∈ boxFinset exp p cp rs (fun s hs => hpos s (by simp [hs])) ∧ x2 ∈ boxSlice p cp r (exp r) := by
  let : NeZero (r ^ exp r) := ⟨Nat.ne_of_gt (Nat.pow_pos (hpos r (by simp)))⟩
  exact Finset.mem_product

theorem projTorus_mem_boxFinset_of_hit {exp : ℕ → ℕ} {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (cp : ZMod p)
    {rs : List ℕ} (hprime : ∀ r ∈ rs, r.Prime) (hpos : ∀ r ∈ rs, 0 < r)
    (hC : ∀ r ∈ rs, (jointOrder p).factorization r ≤ exp r)
    {k l : ℕ} (hhit : (2 : ZMod p) ^ k * (3 : ZMod p) ^ l = cp) :
    projTorus exp rs k l ∈ boxFinset exp p cp rs hpos := by
  induction rs with
  | nil => exact Finset.mem_singleton_self ()
  | cons r rs ih =>
    let : NeZero (r ^ exp r) := ⟨Nat.ne_of_gt (Nat.pow_pos (hpos r (by simp)))⟩
    exact (mem_boxFinset_cons (projTorus exp rs k l) ((k : ZMod (r ^ exp r)), (l : ZMod (r ^ exp r)))).mpr
      ⟨ih (fun s hs => hprime s (by simp [hs])) (fun s hs => hpos s (by simp [hs]))
          (fun s hs => hC s (by simp [hs])),
       mem_boxSlice_of_hit hp hp3 cp (hprime r (by simp)) (hC r (by simp)) hhit⟩

/-- Predicate: `x ∈ Torus exp rs` hits the algebraic locus `(q ℤ)^2` at coordinate `q ∈ rs`. -/
def algHit (exp : ℕ → ℕ) (q : ℕ) :
    (rs : List ℕ) → (∀ r ∈ rs, 0 < r) → Torus exp rs → Prop
  | [], _, _ => False
  | r :: rs, hpos, (x_rest, xy) =>
    letI : NeZero (r ^ exp r) := ⟨Nat.ne_of_gt (Nat.pow_pos (hpos r (by simp)))⟩
    (r = q ∧ xy ∈ algCell r (exp r)) ∨ algHit exp q rs (fun s hs => hpos s (by simp [hs])) x_rest

theorem not_algHit_of_not_mem {exp : ℕ → ℕ} {q : ℕ} :
    ∀ {rs : List ℕ} (hpos : ∀ r ∈ rs, 0 < r) (x : Torus exp rs),
    q ∉ rs → ¬ algHit exp q rs hpos x
  | [], _, _, _ => fun h => h
  | r :: rs, hpos, (x_rest, _), hnot => by
    simp only [List.mem_cons, not_or] at hnot
    rintro (⟨rfl, _⟩ | htail)
    · exact hnot.1 rfl
    · exact not_algHit_of_not_mem (fun s hs => hpos s (by simp [hs])) x_rest hnot.2 htail

theorem algHit_projTorus_of_dvd {exp : ℕ → ℕ} (hexp : ∀ r, 1 ≤ exp r)
    {q : ℕ} {rs : List ℕ} (hpos : ∀ r ∈ rs, 0 < r) (hq_mem : q ∈ rs)
    {k l : ℕ} (hk : q ∣ k) (hl : q ∣ l) :
    algHit exp q rs hpos (projTorus exp rs k l) := by
  induction rs with
  | nil => simp at hq_mem
  | cons r rs ih =>
    simp only [List.mem_cons] at hq_mem
    simp only [projTorus, algHit]
    rcases hq_mem with rfl | htail
    · left
      have : NeZero (q ^ exp q) := ⟨Nat.ne_of_gt (Nat.pow_pos (hpos q (by simp)))⟩
      exact ⟨rfl, mem_algCell_of_dvd (hpos q (by simp)) (hexp q) hk hl⟩
    · right
      exact ih (fun s hs => hpos s (by simp [hs])) htail

-- ============================================================================
-- Section 2: Reverse-list invariances & headPrev helper
-- ============================================================================

theorem pairK_reverse (lam : ℕ → ℝ) (q : ℕ) (prev : List ℕ) (e1 e2 : ℕ) :
    pairK lam q prev.reverse e1 e2 = pairK lam q prev e1 e2 := by
  unfold pairK
  rw [List.map_reverse, List.prod_reverse]

theorem totalUU_reverse (lam : ℕ → ℝ) (q : ℕ) (prev : List ℕ) :
    totalUU lam q prev.reverse = totalUU lam q prev := by
  unfold totalUU
  rw [List.map_reverse, List.prod_reverse]

private theorem takeWhile_mem_sub {l : List ℕ} {p : ℕ → Bool} {x : ℕ} (hx : x ∈ l.takeWhile p) :
    x ∈ l ∧ p x = true := by
  induction l with
  | nil => simp [List.takeWhile] at hx
  | cons a t ih =>
    simp only [List.takeWhile] at hx
    split at hx
    · rename_i hpa
      simp only [List.mem_cons] at hx ⊢
      rcases hx with rfl | ht
      · exact ⟨Or.inl rfl, hpa⟩
      · exact ⟨Or.inr (ih ht).1, (ih ht).2⟩
    · simp at hx

private theorem takeWhile_nodup {l : List ℕ} {p : ℕ → Bool} (hnd : l.Nodup) :
    (l.takeWhile p).Nodup := by
  induction l with
  | nil => simp [List.takeWhile]
  | cons a t ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, ht⟩
    simp only [List.takeWhile]
    split
    · exact List.nodup_cons.mpr ⟨fun hm => ha (takeWhile_mem_sub hm).1, ih ht⟩
    · exact List.nodup_nil

private theorem takeWhile_lt_of_pairwise_append {a b : List ℕ} {q : ℕ}
    (hpw : (a ++ q :: b).Pairwise (· < ·)) :
    (a ++ q :: b).takeWhile (· < q) = a := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append, List.pairwise_cons] at hpw
    have hxq : x < q := hpw.1 q (by simp)
    simp only [List.cons_append, List.takeWhile, decide_eq_true hxq]
    congr 1
    exact ih hpw.2

private theorem pairwise_lt_of_nodup_le {l : List ℕ} (hnd : l.Nodup) (hle : l.Pairwise (· ≤ ·)) :
    l.Pairwise (· < ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at hle ⊢
    exact ⟨fun b hb => lt_of_le_of_ne (hle.1 b hb) (fun heq => hnd.1 (heq ▸ hb)),
           ih hnd.2 hle.2⟩

theorem headPrev_props {q : ℕ} (hq : q ∈ headPrimes) :
    (headPrev q).Nodup ∧ q ∉ headPrev q ∧ ∀ r ∈ headPrev q, r.Prime ∧ 3 ≤ r := by
  have h3nd : (3 :: headPrimes).Nodup := by decide
  rcases List.nodup_cons.mp h3nd with ⟨h3not, hhp_nd⟩
  refine ⟨?_, ?_, ?_⟩
  · exact List.nodup_cons.mpr ⟨fun hm => h3not (takeWhile_mem_sub hm).1, takeWhile_nodup hhp_nd⟩
  · simp only [headPrev, List.mem_cons, not_or]
    refine ⟨by have := (headPrimes_props.2 q hq).2.1; omega, fun hm => ?_⟩
    have hlt := of_decide_eq_true (takeWhile_mem_sub hm).2
    omega
  · intro r hr
    simp only [headPrev, List.mem_cons] at hr
    rcases hr with rfl | hm
    · exact ⟨Nat.prime_three, le_refl 3⟩
    · have hp := headPrimes_props.2 r (takeWhile_mem_sub hm).1
      exact ⟨hp.1, by omega⟩

-- ============================================================================
-- Section 3: Inductive BBMST stage state & generic step theorems
-- ============================================================================

/-- Complete invariant maintained across all BBMST distortion stages (base `3`, head `5..71`,
    mid `73..8191`, and arbitrary finite tail `> 8192`). -/
structure StageState (exp : ℕ → ℕ) (S : Finset ℕ) (c : ∀ p, ZMod p)
    (rs : List ℕ) (hpos : ∀ r ∈ rs, 0 < r) where
  μ : Torus exp rs → ℝ
  hnonneg : ∀ x, 0 ≤ μ x
  hsum : @Finset.sum (Torus exp rs) ℝ _ (@Finset.univ _ (torusFintype exp rs hpos)) μ = 1
  hpair : ∀ p₁ ∈ S, ∀ p₂ ∈ S,
    ∑ x ∈ boxFinset exp p₁ (c p₁) rs hpos ∩ boxFinset exp p₂ (c p₂) rs hpos, μ x ≤
      (rs.map (fun r => localF (certLam r) r
        ((jointOrder p₁).factorization r) ((jointOrder p₂).factorization r))).prod
  bad : Finset (Torus exp rs)
  hbad_alg : ∀ q ∈ rs, ∀ x : Torus exp rs, algHit exp q rs hpos x → x ∈ bad
  hbad_prime : ∀ p ∈ S, (∀ r, r.Prime → r ∣ jointOrder p → r ∈ rs) →
    ∀ x : Torus exp rs, x ∈ boxFinset exp p (c p) rs hpos → x ∈ bad
  budget : ℝ
  hbad_le : ∑ x ∈ bad, μ x ≤ budget

def StageState.castList {exp : ℕ → ℕ} {S : Finset ℕ} {c : ∀ p, ZMod p}
    {l1 l2 : List ℕ} (h : l1 = l2) {hp1 : ∀ r ∈ l1, 0 < r} (hp2 : ∀ r ∈ l2, 0 < r)
    (st : StageState exp S c l1 hp1) : StageState exp S c l2 hp2 := by
  subst h; exact st

theorem StageState.castList_budget {exp : ℕ → ℕ} {S : Finset ℕ} {c : ∀ p, ZMod p}
    {l1 l2 : List ℕ} (h : l1 = l2) {hp1 : ∀ r ∈ l1, 0 < r} (hp2 : ∀ r ∈ l2, 0 < r)
    (st : StageState exp S c l1 hp1) :
    (st.castList h hp2).budget = st.budget := by
  subst h; rfl

/-- Base stage `rs = [3]`: punctured uniform measure on `Cell (3 ^ exp 3)` avoiding `(3 ℤ)^2`,
    handling all $3$-primary odd-order primes (`jointOrder p = 3^b`, `b ≥ 7`) with total measure
    `≤ 1 / 1296 ≤ CERT_BASE3_HI / CERT_SCALE`. -/
noncomputable def baseStage (exp : ℕ → ℕ) (hexp : ∀ r, 1 ≤ exp r)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 3 < p ∧ Odd (jointOrder p) ∧ subgroupIndex p ≤ 15)
    (hC : ∀ p ∈ S, ∀ r, (jointOrder p).factorization r ≤ exp r)
    (c : ∀ p, ZMod p) :
    StageState exp S c [3] (fun r hr => by simp at hr; omega) := by
  classical
  let hpos3 : ∀ r ∈ ([3] : List ℕ), 0 < r := fun r hr => by simp at hr; omega
  letI : NeZero (3 ^ exp 3) := ⟨Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 3))⟩
  letI : Fintype (Torus exp []) := inferInstanceAs (Fintype Unit)
  letI : Fintype (Torus exp [3]) := torusFintype exp [3] hpos3
  let C3 := exp 3
  let alg0 : Finset (Torus exp [3]) := (Finset.univ : Finset Unit) ×ˢ algCell 3 C3
  let U0 : Finset (Torus exp [3]) := alg0ᶜ
  have hcard_tot : Fintype.card (Torus exp [3]) = (3 ^ C3) ^ 2 := by
    have : Fintype.card (Torus exp [3]) = Fintype.card (Unit × Cell (3 ^ C3)) := rfl
    rw [this, Fintype.card_prod, Fintype.card_unit, one_mul]
    simp [Cell, ZMod.card, sq]
  have hcard_alg : alg0.card = (3 ^ (C3 - 1)) ^ 2 := by
    change ((Finset.univ : Finset Unit) ×ˢ algCell 3 C3).card = (3 ^ (C3 - 1)) ^ 2
    rw [Finset.card_product, Finset.card_univ, Fintype.card_unit, one_mul]
    exact algCell_card (by decide) (hexp 3)
  have hcard_U0 : U0.card = 8 * (3 ^ (C3 - 1)) ^ 2 := by
    have hadd := Finset.card_add_card_compl alg0
    rw [hcard_tot, hcard_alg] at hadd
    have hpow : 3 ^ C3 = 3 * 3 ^ (C3 - 1) := by
      conv_lhs => rw [show C3 = (C3 - 1) + 1 by have := hexp 3; omega, pow_succ, mul_comm]
    rw [hpow, mul_pow] at hadd
    change (3 ^ (C3 - 1)) ^ 2 + U0.card = 3 ^ 2 * (3 ^ (C3 - 1)) ^ 2 at hadd
    omega
  have hU0_pos : (0 : ℝ) < (U0.card : ℝ) := by
    rw [hcard_U0]; positivity
  let μ0 : Torus exp [3] → ℝ := fun x => if x ∈ alg0 then 0 else ((U0.card : ℝ))⁻¹
  have hμ0_nn : ∀ x, 0 ≤ μ0 x := fun x => by
    dsimp only [μ0]; split_ifs
    · exact le_refl 0
    · exact inv_nonneg.mpr (le_of_lt hU0_pos)
  have hμ0_sum : ∑ x : Torus exp [3], μ0 x = 1 := by
    rw [← Finset.sum_add_sum_compl alg0]
    have h1 : ∑ x ∈ alg0, μ0 x = 0 := Finset.sum_eq_zero fun x hx => by simp [μ0, hx]
    have h2 : ∑ x ∈ alg0ᶜ, μ0 x = ∑ _x ∈ U0, ((U0.card : ℝ))⁻¹ :=
      Finset.sum_congr rfl fun x hx => by
        have : x ∉ alg0 := Finset.mem_compl.mp hx
        simp [μ0, this]
    rw [h1, zero_add, h2, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hU0_pos)]
  have hμ0_le : ∀ x, μ0 x ≤ ((9 : ℝ) / 8) / (Fintype.card (Cell (3 ^ C3)) : ℝ) := by
    intro x
    have hcard_cell : (Fintype.card (Cell (3 ^ C3)) : ℝ) = ((3 : ℝ) ^ C3) ^ 2 := by
      simp [Cell, ZMod.card, sq]
    have hU0_eq : (U0.card : ℝ) = ((8 : ℝ) / 9) * (Fintype.card (Cell (3 ^ C3)) : ℝ) := by
      rw [hcard_U0, hcard_cell]
      have hpow : (3 : ℝ) ^ C3 = 3 * (3 : ℝ) ^ (C3 - 1) := by
        conv_lhs => rw [show C3 = (C3 - 1) + 1 by have := hexp 3; omega, pow_succ, mul_comm]
      rw [hpow]; push_cast; ring
    dsimp only [μ0]
    split_ifs
    · positivity
    · rw [hU0_eq]; field_simp; exact le_refl _
  have hμ0_slice : ∀ A : Finset (Cell (3 ^ C3)),
      ∑ x ∈ ((Finset.univ : Finset Unit) ×ˢ A : Finset (Torus exp [3])), μ0 x ≤
        ((9 : ℝ) / 8) * ((A.card : ℝ) / (Fintype.card (Cell (3 ^ C3)) : ℝ)) := by
    intro A
    have h1 : ∑ x ∈ ((Finset.univ : Finset Unit) ×ˢ A : Finset (Torus exp [3])), μ0 x ≤
        ∑ _x ∈ ((Finset.univ : Finset Unit) ×ˢ A : Finset (Torus exp [3])),
          ((9 : ℝ) / 8) / (Fintype.card (Cell (3 ^ C3)) : ℝ) :=
      Finset.sum_le_sum fun x _ => hμ0_le x
    have hcard_f : (((Finset.univ : Finset Unit) ×ˢ A : Finset (Torus exp [3]))).card = A.card := by
      change ((Finset.univ : Finset Unit) ×ˢ A).card = A.card
      rw [Finset.card_product, Finset.card_univ, Fintype.card_unit, one_mul]
    rw [Finset.sum_const, hcard_f, nsmul_eq_mul] at h1
    have hrhs : (A.card : ℝ) * (((9 : ℝ) / 8) / (Fintype.card (Cell (3 ^ C3)) : ℝ)) =
        ((9 : ℝ) / 8) * ((A.card : ℝ) / (Fintype.card (Cell (3 ^ C3)) : ℝ)) := by ring
    linarith
  -- Pair bound on `[3]`
  have hpair3 : ∀ p₁ ∈ S, ∀ p₂ ∈ S,
      ∑ x ∈ boxFinset exp p₁ (c p₁) [3] hpos3 ∩ boxFinset exp p₂ (c p₂) [3] hpos3, μ0 x ≤
      (([3] : List ℕ).map (fun r => localF (certLam r) r
        ((jointOrder p₁).factorization r) ((jointOrder p₂).factorization r))).prod := by
    intro p₁ hp₁ p₂ hp₂
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, certLam, ↓reduceIte]
    have hinter : boxFinset exp p₁ (c p₁) [3] hpos3 ∩ boxFinset exp p₂ (c p₂) [3] hpos3 =
        ((Finset.univ : Finset Unit) ×ˢ (boxSlice p₁ (c p₁) 3 C3 ∩ boxSlice p₂ (c p₂) 3 C3) :
          Finset (Torus exp [3])) := by
      have hu : ({()} : Finset Unit) = (Finset.univ : Finset Unit) := by
        ext u; cases u; simp
      change ({()} : Finset Unit) ×ˢ boxSlice p₁ (c p₁) 3 C3 ∩
             ({()} : Finset Unit) ×ˢ boxSlice p₂ (c p₂) 3 C3 =
             (Finset.univ : Finset Unit) ×ˢ (boxSlice p₁ (c p₁) 3 C3 ∩ boxSlice p₂ (c p₂) 3 C3)
      rw [hu]
      ext ⟨u, xy⟩
      simp only [Finset.mem_inter, Finset.mem_product, Finset.mem_univ, true_and]
    rw [hinter]
    by_cases h0 : (jointOrder p₁).factorization 3 = 0 ∧ (jointOrder p₂).factorization 3 = 0
    · unfold localF
      simp only [h0, and_self, ↓reduceIte]
      have huniv : ((Finset.univ : Finset Unit) ×ˢ (boxSlice p₁ (c p₁) 3 C3 ∩ boxSlice p₂ (c p₂) 3 C3) :
          Finset (Torus exp [3])) = @Finset.univ (Torus exp [3]) (torusFintype exp [3] hpos3) := by
        ext ⟨u, xy⟩
        constructor
        · intro _; exact @Finset.mem_univ (Torus exp [3]) (torusFintype exp [3] hpos3) (u, xy)
        · intro _
          change (u, xy) ∈ (Finset.univ : Finset Unit) ×ˢ (boxSlice p₁ (c p₁) 3 C3 ∩ boxSlice p₂ (c p₂) 3 C3)
          exact Finset.mem_product.mpr ⟨Finset.mem_univ (u : Unit), by simp [boxSlice, h0.1, h0.2]⟩
      rw [huniv]
      exact le_of_eq hμ0_sum
    · unfold localF
      rw [ite_eq_right_iff.mpr (fun h => absurd h h0)]
      have h1 := hμ0_slice (boxSlice p₁ (c p₁) 3 C3 ∩ boxSlice p₂ (c p₂) 3 C3)
      have h2 := boxSlice_inter_density_le (hS p₁ hp₁).1 (hS p₁ hp₁).2.1 (c p₁)
        (hS p₂ hp₂).1 (hS p₂ hp₂).2.1 (c p₂) Nat.prime_three (hC p₁ hp₁ 3) (hC p₂ hp₂ 3)
      have hmul := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 9 / 8)
      have hrhs : (9 : ℝ) / 8 * (((3 : ℕ) : ℝ) ^ max ((jointOrder p₁).factorization 3) ((jointOrder p₂).factorization 3))⁻¹ =
          (9 : ℝ) / 8 / (((3 : ℕ) : ℝ) ^ max ((jointOrder p₁).factorization 3) ((jointOrder p₂).factorization 3)) := by
        ring
      exact le_trans h1 (le_trans hmul (le_of_eq hrhs))
  -- Base-3 bad set: alg0 ∪ biUnion of primeSlices for 3-primary p ∈ S
  let S3 : Finset ℕ := S.filter fun p => ∀ r, r.Prime → r ∣ jointOrder p → r = 3
  let bad0 : Finset (Torus exp [3]) :=
    alg0 ∪ S3.biUnion (fun p => ((Finset.univ : Finset Unit) ×ˢ primeSlice p (c p) 3 C3 : Finset (Torus exp [3])))
  have hbad_alg0 : ∀ q ∈ ([3] : List ℕ), ∀ x : Torus exp [3], algHit exp q [3] hpos3 x → x ∈ bad0 := by
    intro q hq ⟨u, xy⟩ hhit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    simp only [algHit, or_false] at hhit
    exact Finset.mem_union_left _
      (show (u, xy) ∈ (Finset.univ : Finset Unit) ×ˢ algCell 3 C3 from
        Finset.mem_product.mpr ⟨Finset.mem_univ (u : Unit), hhit.2⟩)
  have hbad_prime0 : ∀ p ∈ S, (∀ r, r.Prime → r ∣ jointOrder p → r ∈ ([3] : List ℕ)) →
      ∀ x : Torus exp [3], x ∈ boxFinset exp p (c p) [3] hpos3 → x ∈ bad0 := by
    intro p hp hall ⟨u, xy⟩ hin
    have hpS3 : p ∈ S3 := Finset.mem_filter.mpr ⟨hp, fun r hr hd => by simpa using hall r hr hd⟩
    have hgt1 : 1 < jointOrder p := jointOrder_gt_one (hS p hp).1 (hS p hp).2.1
    have h3dvd : 3 ∣ jointOrder p := by
      have hmf := Nat.minFac_prime (by omega : jointOrder p ≠ 1)
      have hd := Nat.minFac_dvd (jointOrder p)
      have heq3 : (jointOrder p).minFac = 3 := by simpa using hall _ hmf hd
      rwa [← heq3]
    have hv3_ne : (jointOrder p).factorization 3 ≠ 0 :=
      Nat.ne_of_gt (Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by omega) h3dvd)
    have hxy : xy ∈ primeSlice p (c p) 3 C3 := by
      have h := ((mem_boxFinset_cons u xy).mp hin).2
      unfold boxSlice at h; simp [hv3_ne] at h; exact h
    exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨p, hpS3,
        show (u, xy) ∈ (Finset.univ : Finset Unit) ×ˢ primeSlice p (c p) 3 C3 from
          Finset.mem_product.mpr ⟨Finset.mem_univ (u : Unit), hxy⟩⟩)
  -- Bound μ0(bad0) ≤ 1 / 1296 ≤ CERT_BASE3_HI / CERT_SCALE!
  have hbad0_le : ∑ x ∈ bad0, μ0 x ≤ (CERT_BASE3_HI : ℝ) / (CERT_SCALE : ℝ) := by
    have hle1 : ∑ x ∈ bad0, μ0 x ≤
        (∑ x ∈ alg0, μ0 x) +
        ∑ p ∈ S3, ∑ x ∈ ((Finset.univ : Finset Unit) ×ˢ primeSlice p (c p) 3 C3 : Finset (Torus exp [3])), μ0 x := by
      calc ∑ x ∈ bad0, μ0 x
          ≤ (∑ x ∈ alg0, μ0 x) +
            ∑ x ∈ S3.biUnion (fun p => ((Finset.univ : Finset Unit) ×ˢ primeSlice p (c p) 3 C3 : Finset (Torus exp [3]))), μ0 x :=
            sum_union_le_of_nonneg hμ0_nn
        _ ≤ (∑ x ∈ alg0, μ0 x) +
            ∑ p ∈ S3, ∑ x ∈ ((Finset.univ : Finset Unit) ×ˢ primeSlice p (c p) 3 C3 : Finset (Torus exp [3])), μ0 x := by
            gcongr; exact sum_biUnion_le_of_nonneg hμ0_nn
    have halg0_zero : ∑ x ∈ alg0, μ0 x = 0 :=
      Finset.sum_eq_zero fun x hx => by simp [μ0, hx]
    have hS3_pow : ∀ p ∈ S3, jointOrder p = 3 ^ ((jointOrder p).factorization 3) ∧
        7 ≤ (jointOrder p).factorization 3 := by
      intro p hpS3
      have hp := (Finset.mem_filter.mp hpS3).1
      have hall := (Finset.mem_filter.mp hpS3).2
      have hgt1 := jointOrder_gt_one (hS p hp).1 (hS p hp).2.1
      have hprod := Nat.prod_factorization_pow_eq_self (by omega : jointOrder p ≠ 0)
      have h3dvd : 3 ∣ jointOrder p := by
        have hmf := Nat.minFac_prime (by omega : jointOrder p ≠ 1)
        have heq3 := hall _ hmf (Nat.minFac_dvd _)
        rw [← heq3]; exact Nat.minFac_dvd _
      have hsupp : (jointOrder p).factorization.support = {3} := by
        ext r; simp only [Nat.support_factorization, Nat.mem_primeFactors, Finset.mem_singleton]
        constructor
        · rintro ⟨hrp, hrd, _⟩; exact hall r hrp hrd
        · rintro rfl; exact ⟨Nat.prime_three, h3dvd, by omega⟩
      have heq_pow : jointOrder p = 3 ^ ((jointOrder p).factorization 3) := by
        conv_lhs => rw [← hprod]
        rw [Finsupp.prod, hsupp, Finset.prod_singleton]
      have hge7 := base3_exp_ge_seven (hS p hp).1 (hS p hp).2.1 (hS p hp).2.2.1 (hS p hp).2.2.2 heq_pow
      exact ⟨heq_pow, hge7⟩
    have hinj_S3 : Set.InjOn (fun p => (jointOrder p).factorization 3) (S3 : Set ℕ) := by
      intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      have h1 := (hS3_pow p₁ hp₁).1
      have h2 := (hS3_pow p₂ hp₂).1
      have hj : jointOrder p₁ = jointOrder p₂ := by rw [h1, h2, heq]
      have hp₁S := (Finset.mem_filter.mp hp₁).1
      have hp₂S := (Finset.mem_filter.mp hp₂).1
      exact eq_of_jointOrder_eq_of_odd_index_le_15
        (hS p₁ hp₁S).1 (hS p₁ hp₁S).2.1 (hS p₁ hp₁S).2.2.1 (hS p₁ hp₁S).2.2.2
        (hS p₂ hp₂S).1 (hS p₂ hp₂S).2.1 (hS p₂ hp₂S).2.2.1 (hS p₂ hp₂S).2.2.2 hj
    let Bmax := S3.sup (fun p => (jointOrder p).factorization 3)
    have hS3_le : ∑ p ∈ S3, ∑ x ∈ ((Finset.univ : Finset Unit) ×ˢ primeSlice p (c p) 3 C3 : Finset (Torus exp [3])), μ0 x ≤
        ((9 : ℝ) / 8) * ∑ b ∈ Finset.Icc 7 Bmax, ((3 : ℝ) ^ b)⁻¹ := by
      have h1 : ∑ p ∈ S3, ∑ x ∈ ((Finset.univ : Finset Unit) ×ˢ primeSlice p (c p) 3 C3 : Finset (Torus exp [3])), μ0 x ≤
          ∑ p ∈ S3, ((9 : ℝ) / 8) * ((3 : ℝ) ^ ((jointOrder p).factorization 3))⁻¹ := by
        refine Finset.sum_le_sum fun p hpS3 => ?_
        have hp := (Finset.mem_filter.mp hpS3).1
        have hs1 := hμ0_slice (primeSlice p (c p) 3 C3)
        have hs2 := primeSlice_card_le (hS p hp).1 (hS p hp).2.1 (c p) Nat.prime_three (hC p hp 3)
        push_cast at hs2
        have hmul := mul_le_mul_of_nonneg_left hs2 (by norm_num : (0 : ℝ) ≤ 9 / 8)
        linarith
      rw [← Finset.mul_sum] at h1
      refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      have himg : ∑ p ∈ S3, ((3 : ℝ) ^ ((jointOrder p).factorization 3))⁻¹ =
          ∑ b ∈ S3.image (fun p => (jointOrder p).factorization 3), ((3 : ℝ) ^ b)⁻¹ :=
        (Finset.sum_image (f := fun b => ((3 : ℝ) ^ b)⁻¹) hinj_S3).symm
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨p, hpS3, rfl⟩
      exact Finset.mem_Icc.mpr ⟨(hS3_pow p hpS3).2,
        Finset.le_sup (f := fun p => (jointOrder p).factorization 3) hpS3⟩
    have hgeo : ∑ b ∈ Finset.Icc 7 Bmax, ((3 : ℝ) ^ b)⁻¹ ≤ (1 : ℝ) / 1458 := by
      have hshift : ∑ b ∈ Finset.Icc 7 Bmax, ((3 : ℝ) ^ b)⁻¹ =
          ((3 : ℝ) ^ 6)⁻¹ * ∑ k ∈ Finset.Icc 1 (Bmax - 6), ((3 : ℝ) ^ k)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun b => b - 6) ?_ ?_ ?_ ?_
        · intro b hb; simp only [Finset.mem_Icc] at hb ⊢; omega
        · intro a ha b hb h; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at h; omega
        · intro k hk; simp only [Finset.mem_coe, Finset.mem_Icc] at hk
          refine ⟨k + 6, ?_, by dsimp only; omega⟩
          simp only [Finset.mem_coe, Finset.mem_Icc]; omega
        · intro b hb
          have hb7 : 7 ≤ b := (Finset.mem_Icc.mp hb).1
          have : b = 6 + (b - 6) := by omega
          conv_lhs => rw [this, pow_add, mul_inv]
      rw [hshift]
      have hle := sum_inv_pow_Icc_le (r := 3) (by decide) (Bmax - 6)
      have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ ((3 : ℝ) ^ 6)⁻¹)
      norm_num at hmul ⊢
      linarith
    have h1296 : ((9 : ℝ) / 8) * ∑ b ∈ Finset.Icc 7 Bmax, ((3 : ℝ) ^ b)⁻¹ ≤ (1 : ℝ) / 1296 := by
      have := mul_le_mul_of_nonneg_left hgeo (by norm_num : (0 : ℝ) ≤ 9 / 8)
      linarith
    linarith [base3_charge_le]
  exact ⟨μ0, hμ0_nn, hμ0_sum, hpair3, bad0, hbad_alg0, hbad_prime0,
         (CERT_BASE3_HI : ℝ) / (CERT_SCALE : ℝ), hbad0_le⟩

theorem baseStage_budget (exp : ℕ → ℕ) (hexp : ∀ r, 1 ≤ exp r)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 3 < p ∧ Odd (jointOrder p) ∧ subgroupIndex p ≤ 15)
    (hC : ∀ p ∈ S, ∀ r, (jointOrder p).factorization r ≤ exp r) (c : ∀ p, ZMod p) :
    (baseStage exp hexp S hS hC c).budget = (CERT_BASE3_HI : ℝ) / (CERT_SCALE : ℝ) := rfl

/-- Second-moment upper bound for the active stage-`q` prime slices on `Torus exp rs`! -/
theorem stage_prime_second_moment_le {exp : ℕ → ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ 3 < p ∧ Odd (jointOrder p) ∧ subgroupIndex p ≤ 15)
    (hC : ∀ p ∈ S, ∀ r, (jointOrder p).factorization r ≤ exp r)
    {c : ∀ p, ZMod p} {rs : List ℕ} {hpos : ∀ r ∈ rs, 0 < r}
    (st : StageState exp S c rs hpos)
    {q : ℕ} (hq : q.Prime) (A_q : Finset ℕ) (hAq_sub : A_q ⊆ S) :
    letI : Fintype (Torus exp rs) := torusFintype exp rs hpos
    letI : NeZero (q ^ exp q) := ⟨Nat.ne_of_gt (Nat.pow_pos hq.pos)⟩
    let fiberPrimeBad : Torus exp rs → Finset (Cell (q ^ exp q)) := fun x =>
      (A_q.filter (fun p => x ∈ boxFinset exp p (c p) rs hpos)).biUnion
        (fun p => primeSlice p (c p) q (exp q))
    let a : Torus exp rs → ℝ := fun x =>
      ∑ p ∈ A_q, if x ∈ boxFinset exp p (c p) rs hpos then ((q : ℝ) ^ ((jointOrder p).factorization q))⁻¹ else 0
    (∀ x, 0 ≤ a x) ∧
    (∀ x, ((fiberPrimeBad x).card : ℝ) / (Fintype.card (Cell (q ^ exp q)) : ℝ) ≤ a x) ∧
    ∑ x : Torus exp rs, st.μ x * (a x) ^ 2 ≤
      ∑ e1 ∈ A_q.image jointOrder, ∑ e2 ∈ A_q.image jointOrder, pairK certLam q rs.reverse e1 e2 := by
  let : Fintype (Torus exp rs) := torusFintype exp rs hpos
  let : NeZero (q ^ exp q) := ⟨Nat.ne_of_gt (Nat.pow_pos hq.pos)⟩
  intro fiberPrimeBad a
  have ha_nn : ∀ x, 0 ≤ a x := fun x => by
    dsimp only [a]
    refine Finset.sum_nonneg fun p _ => ?_
    split_ifs <;> positivity
  have hcard_le : ∀ x, ((fiberPrimeBad x).card : ℝ) / (Fintype.card (Cell (q ^ exp q)) : ℝ) ≤ a x := by
    intro x
    have hcard_pos : (0 : ℝ) < (Fintype.card (Cell (q ^ exp q)) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hbi : (fiberPrimeBad x).card ≤
        ∑ p ∈ A_q.filter (fun p => x ∈ boxFinset exp p (c p) rs hpos), (primeSlice p (c p) q (exp q)).card :=
      Finset.card_biUnion_le
    have hdiv : ((fiberPrimeBad x).card : ℝ) / (Fintype.card (Cell (q ^ exp q)) : ℝ) ≤
        ∑ p ∈ A_q.filter (fun p => x ∈ boxFinset exp p (c p) rs hpos),
          ((primeSlice p (c p) q (exp q)).card : ℝ) / (Fintype.card (Cell (q ^ exp q)) : ℝ) := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hbi) (le_of_lt hcard_pos)
    refine le_trans hdiv ?_
    dsimp only [a]
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpS := hAq_sub (Finset.mem_filter.mp hp).1
    have hps := primeSlice_card_le (hS p hpS).1 (hS p hpS).2.1 (c p) hq (hC p hpS q)
    simpa using hps
  have hexp : ∑ x : Torus exp rs, st.μ x * (a x) ^ 2 =
      ∑ p₁ ∈ A_q, ∑ p₂ ∈ A_q,
        ((q : ℝ) ^ ((jointOrder p₁).factorization q + (jointOrder p₂).factorization q))⁻¹ *
        ∑ x ∈ boxFinset exp p₁ (c p₁) rs hpos ∩ boxFinset exp p₂ (c p₂) rs hpos, st.μ x := by
    have hsq : ∀ x : Torus exp rs, st.μ x * (a x) ^ 2 =
        ∑ p₁ ∈ A_q, ∑ p₂ ∈ A_q,
          if x ∈ boxFinset exp p₁ (c p₁) rs hpos ∩ boxFinset exp p₂ (c p₂) rs hpos then
            ((q : ℝ) ^ ((jointOrder p₁).factorization q + (jointOrder p₂).factorization q))⁻¹ * st.μ x
          else 0 := by
      intro x
      dsimp only [a]
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₂ _ => ?_
      simp only [Finset.mem_inter]
      by_cases h1 : x ∈ boxFinset exp p₁ (c p₁) rs hpos <;>
        by_cases h2 : x ∈ boxFinset exp p₂ (c p₂) rs hpos
      · simp only [h1, h2, and_self, ↓reduceIte, pow_add, mul_inv]; ring
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hfilt : (Finset.univ : Finset (Torus exp rs)).filter
        (fun x => x ∈ boxFinset exp p₁ (c p₁) rs hpos ∩ boxFinset exp p₂ (c p₂) rs hpos) =
        boxFinset exp p₁ (c p₁) rs hpos ∩ boxFinset exp p₂ (c p₂) rs hpos := by
      ext x; simp
    rw [hfilt]
  have hpair_sum : ∑ x : Torus exp rs, st.μ x * (a x) ^ 2 ≤
      ∑ p₁ ∈ A_q, ∑ p₂ ∈ A_q, pairK certLam q rs (jointOrder p₁) (jointOrder p₂) := by
    rw [hexp]
    refine Finset.sum_le_sum fun p₁ hp₁ => Finset.sum_le_sum fun p₂ hp₂ => ?_
    unfold pairK
    exact mul_le_mul_of_nonneg_left (st.hpair p₁ (hAq_sub hp₁) p₂ (hAq_sub hp₂)) (by positivity)
  have hinj : Set.InjOn jointOrder (A_q : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 := hS p₁ (hAq_sub hp₁)
    have h2 := hS p₂ (hAq_sub hp₂)
    exact eq_of_jointOrder_eq_of_odd_index_le_15 h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
      h2.1 h2.2.1 h2.2.2.1 h2.2.2.2 heq
  have hreidx : ∑ p₁ ∈ A_q, ∑ p₂ ∈ A_q, pairK certLam q rs (jointOrder p₁) (jointOrder p₂) =
      ∑ e1 ∈ A_q.image jointOrder, ∑ e2 ∈ A_q.image jointOrder, pairK certLam q rs.reverse e1 e2 := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [pairK_reverse]
  rw [← hreidx]
  exact ⟨ha_nn, hcard_le, hpair_sum⟩

/-- Generic distortion extension `rs → q :: rs` preserving `hnonneg`, `hsum`, and `hpair`
    for ANY fiber bad sets `B : Torus exp rs → Finset (Cell (q ^ exp q))`! -/
theorem distortStep_preserves_pair {exp : ℕ → ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ 3 < p ∧ Odd (jointOrder p) ∧ subgroupIndex p ≤ 15)
    (hC : ∀ p ∈ S, ∀ r, (jointOrder p).factorization r ≤ exp r)
    {c : ∀ p, ZMod p} {rs : List ℕ} {hpos : ∀ r ∈ rs, 0 < r}
    (st : StageState exp S c rs hpos)
    {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (B : Torus exp rs → Finset (Cell (q ^ exp q))) :
    let hpos' : ∀ r ∈ q :: rs, 0 < r := fun r hr => by
      simp only [List.mem_cons] at hr; rcases hr with rfl | h; exact hq.pos; exact hpos r h
    letI : Fintype (Torus exp rs) := torusFintype exp rs hpos
    letI : NeZero (q ^ exp q) := ⟨Nat.ne_of_gt (Nat.pow_pos hq.pos)⟩
    let μ' : Torus exp (q :: rs) → ℝ := distortStep st.μ B (certDelta q)
    (∀ x, 0 ≤ μ' x) ∧
    (@Finset.sum (Torus exp (q :: rs)) ℝ _ (@Finset.univ _ (torusFintype exp (q :: rs) hpos')) μ' = 1) ∧
    (∀ p₁ ∈ S, ∀ p₂ ∈ S,
      ∑ x ∈ boxFinset exp p₁ (c p₁) (q :: rs) hpos' ∩ boxFinset exp p₂ (c p₂) (q :: rs) hpos', μ' x ≤
        ((q :: rs).map (fun r => localF (certLam r) r
          ((jointOrder p₁).factorization r) ((jointOrder p₂).factorization r))).prod) := by
  intro hpos'
  let : Fintype (Torus exp rs) := torusFintype exp rs hpos
  let : NeZero (q ^ exp q) := ⟨Nat.ne_of_gt (Nat.pow_pos hq.pos)⟩
  have hδ0 : 0 < certDelta q := certDelta_pos hq hq5
  have hδ1 : certDelta q < 1 := certDelta_lt_one hq hq5
  refine ⟨fun x => distortStep_nonneg st.hnonneg B hδ0 hδ1 x,
          distortStep_sum_one st.hsum B hδ0 hδ1, ?_⟩
  intro p₁ hp₁ p₂ hp₂
  let A_rs : Finset (Torus exp rs) := boxFinset exp p₁ (c p₁) rs hpos ∩ boxFinset exp p₂ (c p₂) rs hpos
  let C_q : Finset (Cell (q ^ exp q)) := boxSlice p₁ (c p₁) q (exp q) ∩ boxSlice p₂ (c p₂) q (exp q)
  have hinter : boxFinset exp p₁ (c p₁) (q :: rs) hpos' ∩ boxFinset exp p₂ (c p₂) (q :: rs) hpos' =
      (A_rs ×ˢ C_q : Finset (Torus exp rs × Cell (q ^ exp q))) := by
    ext ⟨x1, x2⟩
    change (x1, x2) ∈ (boxFinset exp p₁ (c p₁) rs hpos ×ˢ boxSlice p₁ (c p₁) q (exp q)) ∩
                      (boxFinset exp p₂ (c p₂) rs hpos ×ˢ boxSlice p₂ (c p₂) q (exp q)) ↔
           (x1, x2) ∈ A_rs ×ˢ C_q
    simp only [Finset.mem_inter, Finset.mem_product, A_rs, C_q]
    tauto
  rw [hinter]
  simp only [List.map_cons, List.prod_cons]
  have hA_le : ∑ x ∈ A_rs, st.μ x ≤
      (rs.map (fun r => localF (certLam r) r
        ((jointOrder p₁).factorization r) ((jointOrder p₂).factorization r))).prod :=
    st.hpair p₁ hp₁ p₂ hp₂
  by_cases h0 : (jointOrder p₁).factorization q = 0 ∧ (jointOrder p₂).factorization q = 0
  · have hCq_univ : C_q = Finset.univ := by
      ext xy; simp [C_q, boxSlice, h0.1, h0.2]
    rw [hCq_univ]
    change ∑ p ∈ A_rs ×ˢ (Finset.univ : Finset (Cell (q ^ exp q))), distortStep st.μ B (certDelta q) p ≤ _
    rw [distortStep_sum_fst_set B hδ0 hδ1 A_rs]
    have hloc1 : localF (certLam q) q ((jointOrder p₁).factorization q) ((jointOrder p₂).factorization q) = 1 := by
      unfold localF; simp [h0]
    rw [hloc1, one_mul]
    exact hA_le
  · have hloc : localF (certLam q) q ((jointOrder p₁).factorization q) ((jointOrder p₂).factorization q) =
        certLam q / ((q : ℝ) ^ max ((jointOrder p₁).factorization q) ((jointOrder p₂).factorization q)) := by
      unfold localF
      exact ite_eq_right_iff.mpr (fun h => absurd h h0)
    rw [hloc]
    have hstep := distortStep_sum_product_le st.hnonneg B hδ0 hδ1 A_rs C_q
    have hdens := boxSlice_inter_density_le (hS p₁ hp₁).1 (hS p₁ hp₁).2.1 (c p₁)
      (hS p₂ hp₂).1 (hS p₂ hp₂).2.1 (c p₂) hq (hC p₁ hp₁ q) (hC p₂ hp₂ q)
    have hlam_eq : (1 - certDelta q)⁻¹ = certLam q := by
      unfold certLam; simp [show q ≠ 3 by omega]
    rw [hlam_eq] at hstep
    have hlam_nn : 0 ≤ certLam q := certLam_nonneg hq (by omega)
    have hA_nn : 0 ≤ ∑ x ∈ A_rs, st.μ x := Finset.sum_nonneg fun x _ => st.hnonneg x
    have hfac_le : certLam q * ((C_q.card : ℝ) / (Fintype.card (Cell (q ^ exp q)) : ℝ)) ≤
        certLam q / ((q : ℝ) ^ max ((jointOrder p₁).factorization q) ((jointOrder p₂).factorization q)) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hdens hlam_nn
    have hprod_nn : 0 ≤ (rs.map (fun r => localF (certLam r) r
        ((jointOrder p₁).factorization r) ((jointOrder p₂).factorization r))).prod :=
      le_trans hA_nn hA_le
    have hcomb := mul_le_mul hA_le hfac_le
      (mul_nonneg hlam_nn (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hprod_nn
    have hstep' : ∑ p ∈ (A_rs ×ˢ C_q : Finset (Torus exp rs × Cell (q ^ exp q))),
        distortStep st.μ B (certDelta q) p ≤
        (rs.map (fun r => localF (certLam r) r
          ((jointOrder p₁).factorization r) ((jointOrder p₂).factorization r))).prod *
        (certLam q / ((q : ℝ) ^ max ((jointOrder p₁).factorization q) ((jointOrder p₂).factorization q))) :=
      le_trans hstep hcomb
    rw [mul_comm]
    exact hstep'

/-- Head stage step (`q ∈ headPrimes`): combines prime slices AND `algCell q` inside BBMST,
    using `headStages_certified` + `pairK_sum_le_excl` + `weighted_add_const_sq_le`! -/
noncomputable def headStep {exp : ℕ → ℕ} (hexp : ∀ r, 1 ≤ exp r)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 3 < p ∧ Odd (jointOrder p) ∧ subgroupIndex p ≤ 15)
    (hC : ∀ p ∈ S, ∀ r, (jointOrder p).factorization r ≤ exp r)
    {c : ∀ p, ZMod p} {rs : List ℕ} {hpos : ∀ r ∈ rs, 0 < r}
    (st : StageState exp S c rs hpos)
    {q : ℕ} (hq_mem : q ∈ headPrimes) (hrs_eq : rs.reverse = headPrev q) :
    StageState exp S c (q :: rs) (fun r hr => by
      simp only [List.mem_cons] at hr; rcases hr with rfl | h
      · exact (headPrimes_props.2 r hq_mem).1.pos
      · exact hpos r h) := by
  classical
  have hqp := headPrimes_props.2 q hq_mem
  have hq : q.Prime := hqp.1
  have hq5 : 5 ≤ q := hqp.2.1
  have hprev_props := headPrev_props hq_mem
  let hpos' : ∀ r ∈ q :: rs, 0 < r := fun r hr => by
    simp only [List.mem_cons] at hr; rcases hr with rfl | h; exact hq.pos; exact hpos r h
  letI : Fintype (Torus exp rs) := torusFintype exp rs hpos
  letI : NeZero (q ^ exp q) := ⟨Nat.ne_of_gt (Nat.pow_pos hq.pos)⟩
  letI : Fintype (Torus exp (q :: rs)) := torusFintype exp (q :: rs) hpos'
  let A_q : Finset ℕ := S.filter fun p => q ∣ jointOrder p ∧ ∀ r, r.Prime → r ∣ jointOrder p → r = q ∨ r ∈ rs
  have hAq_sub : A_q ⊆ S := Finset.filter_subset _ _
  let fiberPrimeBad : Torus exp rs → Finset (Cell (q ^ exp q)) := fun x =>
    (A_q.filter (fun p => x ∈ boxFinset exp p (c p) rs hpos)).biUnion (fun p => primeSlice p (c p) q (exp q))
  let B_step : Torus exp rs → Finset (Cell (q ^ exp q)) := fun x => fiberPrimeBad x ∪ algCell q (exp q)
  have hpres := distortStep_preserves_pair hS hC st hq hq5 B_step
  let μ' : Torus exp (q :: rs) → ℝ := distortStep st.μ B_step (certDelta q)
  let badPrev : Finset (Torus exp (q :: rs)) := st.bad ×ˢ (Finset.univ : Finset (Cell (q ^ exp q)))
  let badCur : Finset (Torus exp (q :: rs)) :=
    (@Finset.univ _ (torusFintype exp (q :: rs) hpos')).filter (fun x => x.2 ∈ B_step x.1)
  let bad' : Finset (Torus exp (q :: rs)) := badPrev ∪ badCur
  have hbad_alg' : ∀ r ∈ q :: rs, ∀ x : Torus exp (q :: rs), algHit exp r (q :: rs) hpos' x → x ∈ bad' := by
    intro r hr ⟨x1, x2⟩ hhit
    simp only [algHit] at hhit
    rcases hhit with ⟨rfl, hx2⟩ | htail
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_union_right _ hx2⟩)
    · simp only [List.mem_cons] at hr
      rcases hr with heq | hr_rs
      · subst heq
        have hq_not_rs : r ∉ rs := by rw [← List.mem_reverse, hrs_eq]; exact hprev_props.2.1
        exact absurd htail (not_algHit_of_not_mem hpos x1 hq_not_rs)
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨st.hbad_alg r hr_rs x1 htail, Finset.mem_univ _⟩)
  have hbad_prime' : ∀ p ∈ S, (∀ r, r.Prime → r ∣ jointOrder p → r ∈ q :: rs) →
      ∀ x : Torus exp (q :: rs), x ∈ boxFinset exp p (c p) (q :: rs) hpos' → x ∈ bad' := by
    intro p hp hall ⟨x1, x2⟩ hin
    have hin' := (mem_boxFinset_cons x1 x2).mp hin
    by_cases hqdvd : q ∣ jointOrder p
    · have hpAq : p ∈ A_q := Finset.mem_filter.mpr ⟨hp, hqdvd, fun r hr hd => by simpa using hall r hr hd⟩
      have hv_ne : (jointOrder p).factorization q ≠ 0 :=
        Nat.ne_of_gt (Nat.Prime.factorization_pos_of_dvd hq
          (Nat.ne_of_gt (jointOrder_pos (hS p hp).1 (hS p hp).2.1)) hqdvd)
      have hx2_ps : x2 ∈ primeSlice p (c p) q (exp q) := by
        have h := hin'.2; unfold boxSlice at h; simp [hv_ne] at h; exact h
      have hx2_B : x2 ∈ B_step x1 :=
        Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hpAq, hin'.1⟩, hx2_ps⟩)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2_B⟩)
    · have hx1_bad : x1 ∈ st.bad := st.hbad_prime p hp (fun r hr hd => by
        have hmem := hall r hr hd
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hrs
        · exact absurd hd hqdvd
        · exact hrs) x1 hin'.1
      exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hx1_bad, Finset.mem_univ _⟩)
  have hδ0 : 0 < certDelta q := certDelta_pos hq hq5
  have hδ1 : certDelta q < 1 := certDelta_lt_one hq hq5
  have hbad_le' : ∑ x ∈ bad', μ' x ≤ st.budget + (headChargeNum q : ℝ) / (CERT_SCALE : ℝ) := by
    have hunion : ∑ x ∈ bad', μ' x ≤ (∑ x ∈ badPrev, μ' x) + ∑ x ∈ badCur, μ' x :=
      sum_union_le_of_nonneg hpres.1
    have hfst : ∑ x ∈ badPrev, μ' x = ∑ x ∈ st.bad, st.μ x :=
      distortStep_sum_fst_set B_step hδ0 hδ1 st.bad
    have hstep_le : ∑ x ∈ badCur, μ' x ≤
        (4 * certDelta q * (1 - certDelta q))⁻¹ *
          ∑ x : Torus exp rs, st.μ x * ((B_step x).card / (Fintype.card (Cell (q ^ exp q)) : ℝ)) ^ 2 :=
      distortStep_bad_le st.hnonneg B_step hδ0 hδ1
    have hsm := stage_prime_second_moment_le hS hC st hq A_q hAq_sub
    have hcert := headStages_certified.1 q hq_mem
    have hdisj : Disjoint (A_q.image jointOrder) (headBFin q) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨p, hpAq, rfl⟩
      have hpS := hAq_sub hpAq
      have h1 := hS p hpS
      exact (hcert.1 (jointOrder p) he2).2.2.2 p h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 rfl
    have hA_smooth : ∀ e ∈ A_q.image jointOrder,
        0 < e ∧ q ∣ e ∧ ∀ r, r.Prime → r ∣ e → r = q ∨ r ∈ headPrev q := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨p, hpAq, rfl⟩
      have h1 := Finset.mem_filter.mp hpAq
      refine ⟨jointOrder_pos (hS p h1.1).1 (hS p h1.1).2.1, h1.2.1, fun r hr hd => ?_⟩
      rcases h1.2.2 r hr hd with rfl | hrs
      · left; rfl
      · right; rw [← hrs_eq, List.mem_reverse]; exact hrs
    have hB_smooth : ∀ e ∈ headBFin q,
        0 < e ∧ q ∣ e ∧ ∀ r, r.Prime → r ∣ e → r = q ∨ r ∈ headPrev q :=
      fun e he => let h := hcert.1 e he; ⟨h.1, h.2.1, h.2.2.1⟩
    have hexcl := pairK_sum_le_excl
      (fun r hr => certLam_nonneg (hprev_props.2.2 r hr).1 (hprev_props.2.2 r hr).2)
      hq hprev_props.1 hprev_props.2.1 (fun r hr => (hprev_props.2.2 r hr).1)
      hdisj hA_smooth hB_smooth
    rw [hrs_eq] at hsm
    have hsm_le_s2 : ∑ x : Torus exp rs, st.μ x *
        (∑ p ∈ A_q, if x ∈ boxFinset exp p (c p) rs hpos then ((q : ℝ) ^ ((jointOrder p).factorization q))⁻¹ else 0) ^ 2 ≤
        ((headSNum q : ℝ) / (CERT_SCALE : ℝ)) ^ 2 :=
      le_trans hsm.2.2 (le_trans hexcl hcert.2.1)
    have hB_dens : ∀ x, ((B_step x).card : ℝ) / (Fintype.card (Cell (q ^ exp q)) : ℝ) ≤
        (∑ p ∈ A_q, if x ∈ boxFinset exp p (c p) rs hpos then ((q : ℝ) ^ ((jointOrder p).factorization q))⁻¹ else 0) +
        ((q : ℝ) ^ 2)⁻¹ := by
      intro x
      have hcard_pos : (0 : ℝ) < (Fintype.card (Cell (q ^ exp q)) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have hu : ((B_step x).card : ℝ) ≤ ((fiberPrimeBad x).card : ℝ) + ((algCell q (exp q)).card : ℝ) := by
        exact_mod_cast Finset.card_union_le _ _
      have hd := div_le_div_of_nonneg_right hu (le_of_lt hcard_pos)
      rw [add_div, algCell_density hq.pos (hexp q)] at hd
      linarith [hsm.2.1 x]
    have hsq_step : ∑ x : Torus exp rs, st.μ x * ((B_step x).card / (Fintype.card (Cell (q ^ exp q)) : ℝ)) ^ 2 ≤
        ((headSNum q : ℝ) / (CERT_SCALE : ℝ) + ((q : ℝ) ^ 2)⁻¹) ^ 2 := by
      have h1 : ∑ x : Torus exp rs, st.μ x * ((B_step x).card / (Fintype.card (Cell (q ^ exp q)) : ℝ)) ^ 2 ≤
          ∑ x : Torus exp rs, st.μ x *
            ((∑ p ∈ A_q, if x ∈ boxFinset exp p (c p) rs hpos then ((q : ℝ) ^ ((jointOrder p).factorization q))⁻¹ else 0) +
             ((q : ℝ) ^ 2)⁻¹) ^ 2 := by
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (st.hnonneg x)
        exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hB_dens x) 2
      have h2 := weighted_add_const_sq_le (c := ((q : ℝ) ^ 2)⁻¹) st.hnonneg st.hsum hsm.1
        (inv_nonneg.mpr (sq_nonneg _))
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hsm_le_s2
      exact le_trans h1 h2
    have hcoef_nn : 0 ≤ (4 * certDelta q * (1 - certDelta q))⁻¹ := by
      have : 0 < 4 * certDelta q * (1 - certDelta q) := mul_pos (mul_pos (by norm_num) hδ0) (by linarith)
      exact inv_nonneg.mpr (le_of_lt this)
    have hbad_q : ∑ x ∈ badCur, μ' x ≤ (headChargeNum q : ℝ) / (CERT_SCALE : ℝ) := by
      have h1 := le_trans hstep_le (mul_le_mul_of_nonneg_left hsq_step hcoef_nn)
      have h2 := hcert.2.2
      rw [div_eq_mul_inv, mul_comm] at h2
      exact le_trans h1 h2
    linarith [st.hbad_le]
  exact ⟨μ', hpres.1, hpres.2.1, hpres.2.2, bad', hbad_alg', hbad_prime',
         st.budget + (headChargeNum q : ℝ) / (CERT_SCALE : ℝ), hbad_le'⟩

theorem headStep_budget {exp : ℕ → ℕ} (hexp : ∀ r, 1 ≤ exp r)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 3 < p ∧ Odd (jointOrder p) ∧ subgroupIndex p ≤ 15)
    (hC : ∀ p ∈ S, ∀ r, (jointOrder p).factorization r ≤ exp r)
    {c : ∀ p, ZMod p} {rs : List ℕ} {hpos : ∀ r ∈ rs, 0 < r}
    (st : StageState exp S c rs hpos)
    {q : ℕ} (hq_mem : q ∈ headPrimes) (hrs_eq : rs.reverse = headPrev q) :
    (headStep hexp hS hC st hq_mem hrs_eq).budget =
      st.budget + (headChargeNum q : ℝ) / (CERT_SCALE : ℝ) := rfl

/-- Generic unconditioned stage step (`q > 71`, used for both mid and tail primes):
    BBMST distorts ONLY prime slices (bounded via `pairK_sum_le_excl` with `B = ∅`),
    and adds `algCell q` directly to `bad` with measure `≤ certLam q / q^2`! -/
noncomputable def plainStep {exp : ℕ → ℕ} (hexp : ∀ r, 1 ≤ exp r)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 3 < p ∧ Odd (jointOrder p) ∧ subgroupIndex p ≤ 15)
    (hC : ∀ p ∈ S, ∀ r, (jointOrder p).factorization r ≤ exp r)
    {c : ∀ p, ZMod p} {rs : List ℕ} {hpos : ∀ r ∈ rs, 0 < r}
    (hrs_nd : rs.Nodup) (hrs_prime : ∀ r ∈ rs, r.Prime ∧ 3 ≤ r)
    (st : StageState exp S c rs hpos)
    {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (hq_not : q ∉ rs) :
    StageState exp S c (q :: rs) (fun r hr => by
      simp only [List.mem_cons] at hr; rcases hr with rfl | h
      · exact hq.pos
      · exact hpos r h) := by
  classical
  let hpos' : ∀ r ∈ q :: rs, 0 < r := fun r hr => by
    simp only [List.mem_cons] at hr; rcases hr with rfl | h; exact hq.pos; exact hpos r h
  letI : Fintype (Torus exp rs) := torusFintype exp rs hpos
  letI : NeZero (q ^ exp q) := ⟨Nat.ne_of_gt (Nat.pow_pos hq.pos)⟩
  letI : Fintype (Torus exp (q :: rs)) := torusFintype exp (q :: rs) hpos'
  let A_q : Finset ℕ := S.filter fun p => q ∣ jointOrder p ∧ ∀ r, r.Prime → r ∣ jointOrder p → r = q ∨ r ∈ rs
  have hAq_sub : A_q ⊆ S := Finset.filter_subset _ _
  let B_step : Torus exp rs → Finset (Cell (q ^ exp q)) := fun x =>
    (A_q.filter (fun p => x ∈ boxFinset exp p (c p) rs hpos)).biUnion (fun p => primeSlice p (c p) q (exp q))
  have hpres := distortStep_preserves_pair hS hC st hq hq5 B_step
  let μ' : Torus exp (q :: rs) → ℝ := distortStep st.μ B_step (certDelta q)
  let badPrev : Finset (Torus exp (q :: rs)) := st.bad ×ˢ (Finset.univ : Finset (Cell (q ^ exp q)))
  let badCur : Finset (Torus exp (q :: rs)) :=
    (@Finset.univ _ (torusFintype exp (q :: rs) hpos')).filter (fun x => x.2 ∈ B_step x.1)
  let badAlg : Finset (Torus exp (q :: rs)) := (Finset.univ : Finset (Torus exp rs)) ×ˢ algCell q (exp q)
  let bad' : Finset (Torus exp (q :: rs)) := (badPrev ∪ badCur) ∪ badAlg
  have hbad_alg' : ∀ r ∈ q :: rs, ∀ x : Torus exp (q :: rs), algHit exp r (q :: rs) hpos' x → x ∈ bad' := by
    intro r hr ⟨x1, x2⟩ hhit
    simp only [algHit] at hhit
    rcases hhit with ⟨rfl, hx2⟩ | htail
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, hx2⟩)
    · simp only [List.mem_cons] at hr
      rcases hr with rfl | hr_rs
      · exact absurd htail (not_algHit_of_not_mem hpos x1 hq_not)
      · exact Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨st.hbad_alg r hr_rs x1 htail, Finset.mem_univ _⟩))
  have hbad_prime' : ∀ p ∈ S, (∀ r, r.Prime → r ∣ jointOrder p → r ∈ q :: rs) →
      ∀ x : Torus exp (q :: rs), x ∈ boxFinset exp p (c p) (q :: rs) hpos' → x ∈ bad' := by
    intro p hp hall ⟨x1, x2⟩ hin
    have hin' := (mem_boxFinset_cons x1 x2).mp hin
    by_cases hqdvd : q ∣ jointOrder p
    · have hpAq : p ∈ A_q := Finset.mem_filter.mpr ⟨hp, hqdvd, fun r hr hd => by simpa using hall r hr hd⟩
      have hv_ne : (jointOrder p).factorization q ≠ 0 :=
        Nat.ne_of_gt (Nat.Prime.factorization_pos_of_dvd hq
          (Nat.ne_of_gt (jointOrder_pos (hS p hp).1 (hS p hp).2.1)) hqdvd)
      have hx2_ps : x2 ∈ primeSlice p (c p) q (exp q) := by
        have h := hin'.2; unfold boxSlice at h; simp [hv_ne] at h; exact h
      have hx2_B : x2 ∈ B_step x1 :=
        Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hpAq, hin'.1⟩, hx2_ps⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2_B⟩))
    · have hx1_bad : x1 ∈ st.bad := st.hbad_prime p hp (fun r hr hd => by
        have hmem := hall r hr hd
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hrs
        · exact absurd hd hqdvd
        · exact hrs) x1 hin'.1
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hx1_bad, Finset.mem_univ _⟩))
  have hδ0 : 0 < certDelta q := certDelta_pos hq hq5
  have hδ1 : certDelta q < 1 := certDelta_lt_one hq hq5
  have hbad_le' : ∑ x ∈ bad', μ' x ≤
      st.budget + (4 * certDelta q * (1 - certDelta q))⁻¹ * totalUU certLam q rs +
      certLam q * ((q : ℝ) ^ 2)⁻¹ := by
    have hu1 : ∑ x ∈ bad', μ' x ≤ (∑ x ∈ badPrev ∪ badCur, μ' x) + ∑ x ∈ badAlg, μ' x :=
      sum_union_le_of_nonneg hpres.1
    have hu2 : ∑ x ∈ badPrev ∪ badCur, μ' x ≤ (∑ x ∈ badPrev, μ' x) + ∑ x ∈ badCur, μ' x :=
      sum_union_le_of_nonneg hpres.1
    have hfst : ∑ x ∈ badPrev, μ' x = ∑ x ∈ st.bad, st.μ x :=
      distortStep_sum_fst_set B_step hδ0 hδ1 st.bad
    have halg_q : ∑ x ∈ badAlg, μ' x ≤ certLam q * ((q : ℝ) ^ 2)⁻¹ := by
      have h1 := distortStep_sum_product_le st.hnonneg B_step hδ0 hδ1 Finset.univ (algCell q (exp q))
      rw [st.hsum, one_mul, algCell_density hq.pos (hexp q)] at h1
      have hlam_eq : (1 - certDelta q)⁻¹ = certLam q := by unfold certLam; simp [show q ≠ 3 by omega]
      rwa [hlam_eq] at h1
    have hstep_le : ∑ x ∈ badCur, μ' x ≤
        (4 * certDelta q * (1 - certDelta q))⁻¹ *
          ∑ x : Torus exp rs, st.μ x * ((B_step x).card / (Fintype.card (Cell (q ^ exp q)) : ℝ)) ^ 2 :=
      distortStep_bad_le st.hnonneg B_step hδ0 hδ1
    have hsm := stage_prime_second_moment_le hS hC st hq A_q hAq_sub
    have hexcl := pairK_sum_le_excl
      (prev := rs.reverse)
      (fun r hr => certLam_nonneg (hrs_prime r (List.mem_reverse.mp hr)).1 (hrs_prime r (List.mem_reverse.mp hr)).2)
      hq (List.nodup_reverse.mpr hrs_nd) (fun h => hq_not (List.mem_reverse.mp h))
      (fun r hr => (hrs_prime r (List.mem_reverse.mp hr)).1)
      (A := A_q.image jointOrder) (B := ∅) (Finset.disjoint_empty_right _)
      (fun e he => by
        rcases Finset.mem_image.mp he with ⟨p, hpAq, rfl⟩
        have h1 := Finset.mem_filter.mp hpAq
        exact ⟨jointOrder_pos (hS p h1.1).1 (hS p h1.1).2.1, h1.2.1, fun r hr hd => by
          rcases h1.2.2 r hr hd with rfl | hrs; left; rfl; right; exact List.mem_reverse.mpr hrs⟩)
      (fun e he => by simp at he)
    simp only [Finset.sum_empty, mul_zero, sub_zero, add_zero, totalUU_reverse] at hexcl
    have hsq_le : ∑ x : Torus exp rs, st.μ x * ((B_step x).card / (Fintype.card (Cell (q ^ exp q)) : ℝ)) ^ 2 ≤
        totalUU certLam q rs := by
      have h1 : ∑ x : Torus exp rs, st.μ x * ((B_step x).card / (Fintype.card (Cell (q ^ exp q)) : ℝ)) ^ 2 ≤
          ∑ x : Torus exp rs, st.μ x *
            (∑ p ∈ A_q, if x ∈ boxFinset exp p (c p) rs hpos then ((q : ℝ) ^ ((jointOrder p).factorization q))⁻¹ else 0) ^ 2 := by
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (st.hnonneg x)
        exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hsm.2.1 x) 2
      exact le_trans h1 (le_trans hsm.2.2 hexcl)
    have hcoef_nn : 0 ≤ (4 * certDelta q * (1 - certDelta q))⁻¹ := by
      have : 0 < 4 * certDelta q * (1 - certDelta q) := mul_pos (mul_pos (by norm_num) hδ0) (by linarith)
      exact inv_nonneg.mpr (le_of_lt this)
    have hprime_q := le_trans hstep_le (mul_le_mul_of_nonneg_left hsq_le hcoef_nn)
    linarith [st.hbad_le]
  exact ⟨μ', hpres.1, hpres.2.1, hpres.2.2, bad', hbad_alg', hbad_prime',
         st.budget + (4 * certDelta q * (1 - certDelta q))⁻¹ * totalUU certLam q rs +
           certLam q * ((q : ℝ) ^ 2)⁻¹, hbad_le'⟩

theorem plainStep_budget {exp : ℕ → ℕ} (hexp : ∀ r, 1 ≤ exp r)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 3 < p ∧ Odd (jointOrder p) ∧ subgroupIndex p ≤ 15)
    (hC : ∀ p ∈ S, ∀ r, (jointOrder p).factorization r ≤ exp r)
    {c : ∀ p, ZMod p} {rs : List ℕ} {hpos : ∀ r ∈ rs, 0 < r}
    (hrs_nd : rs.Nodup) (hrs_prime : ∀ r ∈ rs, r.Prime ∧ 3 ≤ r)
    (st : StageState exp S c rs hpos)
    {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (hq_not : q ∉ rs) :
    (plainStep hexp hS hC hrs_nd hrs_prime st hq hq5 hq_not).budget =
      st.budget + (4 * certDelta q * (1 - certDelta q))⁻¹ * totalUU certLam q rs +
        certLam q * ((q : ℝ) ^ 2)⁻¹ := rfl

-- ============================================================================
-- Section 4: Chaining head, mid, and arbitrary finite tail stages
-- ============================================================================

/-- Fold `plainStep` over a list `qs` of new distinct primes `≥ 5`. -/
noncomputable def runPlainSteps {exp : ℕ → ℕ} (hexp : ∀ r, 1 ≤ exp r)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 3 < p ∧ Odd (jointOrder p) ∧ subgroupIndex p ≤ 15)
    (hC : ∀ p ∈ S, ∀ r, (jointOrder p).factorization r ≤ exp r)
    {c : ∀ p, ZMod p} :
    (qs : List ℕ) → {rs : List ℕ} → {hpos : ∀ r ∈ rs, 0 < r} →
    rs.Nodup → (∀ r ∈ rs, r.Prime ∧ 3 ≤ r) →
    qs.Nodup → (hqs_p : ∀ q ∈ qs, q.Prime ∧ 5 ≤ q ∧ q ∉ rs) →
    StageState exp S c rs hpos →
    StageState exp S c (qs.reverse ++ rs) (fun r hr => by
      simp only [List.mem_append, List.mem_reverse] at hr
      rcases hr with hq | h
      · exact (hqs_p r hq).1.pos
      · exact hpos r h)
  | [], _, _, _, _, _, _, st => st
  | q :: qs, rs, hpos, hrs_nd, hrs_p, hqs_nd, hqs_p, st =>
    let hq := hqs_p q (by simp)
    let st1 := plainStep hexp hS hC hrs_nd hrs_p st hq.1 hq.2.1 hq.2.2
    let stNext := runPlainSteps hexp hS hC qs (rs := q :: rs)
      (List.nodup_cons.mpr ⟨hq.2.2, hrs_nd⟩)
      (fun r hr => by
        simp only [List.mem_cons] at hr; rcases hr with rfl | h
        · exact ⟨hq.1, by omega⟩
        · exact hrs_p r h)
      (List.nodup_cons.mp hqs_nd).2
      (fun r hr => by
        have hr' := hqs_p r (by simp [hr])
        refine ⟨hr'.1, hr'.2.1, ?_⟩
        simp only [List.mem_cons, not_or]
        exact ⟨fun heq => (List.nodup_cons.mp hqs_nd).1 (heq ▸ hr), hr'.2.2⟩)
      st1
    stNext.castList (by simp [List.reverse_cons, List.append_assoc]) (fun r hr => by
      simp only [List.mem_append, List.mem_reverse] at hr
      rcases hr with hq' | h
      · exact (hqs_p r hq').1.pos
      · exact hpos r h)

theorem runPlainSteps_budget {exp : ℕ → ℕ} (hexp : ∀ r, 1 ≤ exp r)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 3 < p ∧ Odd (jointOrder p) ∧ subgroupIndex p ≤ 15)
    (hC : ∀ p ∈ S, ∀ r, (jointOrder p).factorization r ≤ exp r)
    {c : ∀ p, ZMod p}
    (qs : List ℕ) {rs : List ℕ} {hpos : ∀ r ∈ rs, 0 < r}
    (hrs_nd : rs.Nodup) (hrs_p : ∀ r ∈ rs, r.Prime ∧ 3 ≤ r)
    (hqs_nd : qs.Nodup) (hqs_p : ∀ q ∈ qs, q.Prime ∧ 5 ≤ q ∧ q ∉ rs)
    (st : StageState exp S c rs hpos) :
    (runPlainSteps hexp hS hC qs hrs_nd hrs_p hqs_nd hqs_p st).budget =
      st.budget +
      midPrimeCharge (rs.map (fun r => localE (certLam r) r)).prod qs +
      midAlgCharge qs := by
  induction qs generalizing rs with
  | nil => simp [runPlainSteps, midPrimeCharge, midAlgCharge]
  | cons q qs ih =>
    have hq := hqs_p q (by simp)
    simp only [runPlainSteps, StageState.castList_budget, midPrimeCharge, midAlgCharge]
    rw [ih, plainStep_budget]
    have hprod_cons : ((q :: rs).map (fun r => localE (certLam r) r)).prod =
        (rs.map (fun r => localE (certLam r) r)).prod * localE (certLam q) q := by
      simp [mul_comm]
    rw [hprod_cons]
    unfold totalUU
    ring

/-- Fold `headStep` over a suffix `qs` of `headPrimes` maintaining `rs.reverse ++ qs = 3 :: headPrimes`. -/
noncomputable def runHeadList {exp : ℕ → ℕ} (hexp : ∀ r, 1 ≤ exp r)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 3 < p ∧ Odd (jointOrder p) ∧ subgroupIndex p ≤ 15)
    (hC : ∀ p ∈ S, ∀ r, (jointOrder p).factorization r ≤ exp r)
    {c : ∀ p, ZMod p} :
    (qs : List ℕ) → {rs : List ℕ} → {hpos : ∀ r ∈ rs, 0 < r} →
    (hqs_mem : ∀ q ∈ qs, q ∈ headPrimes) →
    (hinv : rs.reverse ++ qs = 3 :: headPrimes) →
    StageState exp S c rs hpos →
    StageState exp S c (qs.reverse ++ rs) (fun r hr => by
      simp only [List.mem_append, List.mem_reverse] at hr
      rcases hr with hq | h
      · exact (headPrimes_props.2 r (hqs_mem r hq)).1.pos
      · exact hpos r h)
  | [], _, _, _, _, st => st
  | q :: qs, rs, hpos, hqs_mem, hinv, st =>
    let hq_mem : q ∈ headPrimes := hqs_mem q (by simp)
    let hrs_eq : rs.reverse = headPrev q := by
      have hpw3 : (3 :: headPrimes).Pairwise (· < ·) := by decide
      have htw := takeWhile_lt_of_pairwise_append (hinv ▸ hpw3)
      rw [hinv] at htw
      have h3q : 3 < q := by have := (headPrimes_props.2 q hq_mem).2.1; omega
      have h3tw : (3 :: headPrimes).takeWhile (· < q) = headPrev q := by
        simp [headPrev, List.takeWhile, decide_eq_true h3q]
      rw [h3tw] at htw
      exact htw.symm
    let st1 := headStep hexp hS hC st hq_mem hrs_eq
    let stNext := runHeadList hexp hS hC qs (rs := q :: rs)
      (fun r hr => hqs_mem r (by simp [hr]))
      (by simpa [List.reverse_cons, List.append_assoc] using hinv)
      st1
    stNext.castList (by simp [List.reverse_cons, List.append_assoc]) (fun r hr => by
      simp only [List.mem_append, List.mem_reverse] at hr
      rcases hr with hq' | h
      · exact (headPrimes_props.2 r (hqs_mem r hq')).1.pos
      · exact hpos r h)

theorem runHeadList_budget {exp : ℕ → ℕ} (hexp : ∀ r, 1 ≤ exp r)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 3 < p ∧ Odd (jointOrder p) ∧ subgroupIndex p ≤ 15)
    (hC : ∀ p ∈ S, ∀ r, (jointOrder p).factorization r ≤ exp r)
    {c : ∀ p, ZMod p}
    (qs : List ℕ) {rs : List ℕ} {hpos : ∀ r ∈ rs, 0 < r}
    (hqs_mem : ∀ q ∈ qs, q ∈ headPrimes)
    (hinv : rs.reverse ++ qs = 3 :: headPrimes)
    (st : StageState exp S c rs hpos) :
    (runHeadList hexp hS hC qs hqs_mem hinv st).budget =
      st.budget + ((qs.map headChargeNum).sum : ℝ) / (CERT_SCALE : ℝ) := by
  induction qs generalizing rs with
  | nil => simp [runHeadList]
  | cons q qs ih =>
    simp only [runHeadList, StageState.castList_budget, List.map_cons, List.sum_cons, Nat.cast_add]
    rw [ih, headStep_budget]
    ring

/-- Apply all 18 certified head stages `5..71` starting from `baseStage`! -/
noncomputable def runHeadStages {exp : ℕ → ℕ} (hexp : ∀ r, 1 ≤ exp r)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 3 < p ∧ Odd (jointOrder p) ∧ subgroupIndex p ≤ 15)
    (hC : ∀ p ∈ S, ∀ r, (jointOrder p).factorization r ≤ exp r)
    (c : ∀ p, ZMod p) :
    StageState exp S c (headPrimes.reverse ++ [3])
      (fun r hr => by
        simp only [List.mem_append, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with hm | rfl
        · exact (headPrimes_props.2 r hm).1.pos
        · decide) :=
  runHeadList hexp hS hC headPrimes (fun _ h => h)
    (by decide : [3].reverse ++ headPrimes = 3 :: headPrimes)
    (baseStage exp hexp S hS hC c)

theorem runHeadStages_budget {exp : ℕ → ℕ} (hexp : ∀ r, 1 ≤ exp r)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 3 < p ∧ Odd (jointOrder p) ∧ subgroupIndex p ≤ 15)
    (hC : ∀ p ∈ S, ∀ r, (jointOrder p).factorization r ≤ exp r)
    (c : ∀ p, ZMod p) :
    (runHeadStages hexp hS hC c).budget =
      (CERT_BASE3_HI : ℝ) / (CERT_SCALE : ℝ) + (CERT_HEAD_CHARGE_HI : ℝ) / (CERT_SCALE : ℝ) := by
  unfold runHeadStages
  rw [runHeadList_budget, baseStage_budget, headStages_certified.2.1]

/-- Bound `midPrimeCharge P0 tailPrimes` for ANY strictly sorted list of primes `> 8192`
    using `inf_prime_tail_certified`! -/
theorem tail_prime_charge_list_le {P0 : ℝ} (_hP0_nn : 0 ≤ P0)
    (hP0 : P0 ≤ (CERT_P_MID_HI : ℝ) / (CERT_SCALE : ℝ))
    {tailPrimes : List ℕ} {M : ℕ} (hM : 8192 < M)
    (htail_pw : tailPrimes.Pairwise (· < ·))
    (htail_p : ∀ q ∈ tailPrimes, q.Prime ∧ 8192 < q ∧ q ≤ M) :
    midPrimeCharge P0 tailPrimes ≤ (CERT_INF_CHARGE_HI : ℝ) / (CERT_SCALE : ℝ) := by
  let lam_i : ℝ := (CERT_DQ_DEN : ℝ) / ((CERT_DQ_DEN - CERT_DQT_INF_NUM : ℕ) : ℝ)
  let d_i : ℝ := (CERT_DQT_INF_NUM : ℝ) / (CERT_DQ_DEN : ℝ)
  have hlam_nn : 0 ≤ lam_i := by norm_num [lam_i, CERT_DQ_DEN, CERT_DQT_INF_NUM]
  have hE_ge1 : ∀ r : ℕ, r.Prime → 1 ≤ localE lam_i r := fun r hr => by
    unfold localE
    have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (1 : ℝ) < r := Nat.one_lt_cast.mpr hr.one_lt; linarith
    have : 0 ≤ lam_i * (3 * (r : ℝ) - 1) / ((r : ℝ) - 1) ^ 2 :=
      div_nonneg (mul_nonneg hlam_nn (by linarith)) (sq_nonneg _)
    linarith
  have hgen : ∀ (qs pref : List ℕ),
      qs.Pairwise (· < ·) →
      (∀ q ∈ qs, q.Prime ∧ 8192 < q ∧ q ≤ M) →
      pref.Nodup →
      (∀ r ∈ pref, r.Prime ∧ 8192 < r) →
      (∀ r ∈ pref, ∀ q ∈ qs, r < q) →
      midPrimeCharge (P0 * (pref.map (fun r => localE lam_i r)).prod) qs ≤
        (4 * d_i * (1 - d_i))⁻¹ * ((CERT_P_MID_HI : ℝ) / (CERT_SCALE : ℝ)) *
          ∑ q ∈ qs.toFinset, (((q : ℝ) - 1)⁻¹ ^ 2) *
            (∏ r ∈ (Finset.Ioc 8192 q).filter Nat.Prime, localE lam_i r) := by
    intro qs
    induction qs with
    | nil =>
      intro pref _ _ _ _ _
      simp [midPrimeCharge]
    | cons q qs ih =>
      intro pref hpw hqp hpref_nd hpref_p hlt
      rw [List.pairwise_cons] at hpw
      have hq := hqp q (by simp)
      have hqs_p : ∀ r ∈ qs, r.Prime ∧ 8192 < r ∧ r ≤ M := fun r hr => hqp r (by simp [hr])
      have hq_not_qs : q ∉ qs := fun hm => lt_irrefl q (hpw.1 q hm)
      have hq_not_pref : q ∉ pref := fun hm => lt_irrefl q (hlt q hm q (by simp))
      have hlam_q : certLam q = lam_i := certLam_eq_inf hq.2.1
      have hd_q : certDelta q = d_i := by
        simp [certDelta, d_i, show ¬ q ≤ 71 by omega, show ¬ q ≤ 8192 by omega]
      simp only [midPrimeCharge, hlam_q, hd_q]
      have hih := ih (q :: pref) hpw.2 hqs_p (List.nodup_cons.mpr ⟨hq_not_pref, hpref_nd⟩)
        (fun r hr => by simp only [List.mem_cons] at hr; rcases hr with rfl | h; exact ⟨hq.1, hq.2.1⟩; exact hpref_p r h)
        (fun r hr s hs => by
          simp only [List.mem_cons] at hr; rcases hr with rfl | h
          · exact hpw.1 s hs
          · exact hlt r h s (by simp [hs]))
      have hprod_eq : P0 * (pref.map (fun r => localE lam_i r)).prod * localE lam_i q =
          P0 * ((q :: pref).map (fun r => localE lam_i r)).prod := by
        simp only [List.map_cons, List.prod_cons]; ring
      rw [hprod_eq]
      have hpref_sub : pref.toFinset ⊆ (Finset.Ioc 8192 q).filter Nat.Prime := by
        intro r hr
        rw [List.mem_toFinset] at hr
        have hrp := hpref_p r hr
        have hrq := hlt r hr q (by simp)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hrp.2, le_of_lt hrq⟩, hrp.1⟩
      have hpref_prod_le : (pref.map (fun r => localE lam_i r)).prod ≤
          ∏ r ∈ (Finset.Ioc 8192 q).filter Nat.Prime, localE lam_i r := by
        rw [← List.prod_toFinset _ hpref_nd]
        exact Finset.prod_le_prod_of_subset_of_one_le₀ hpref_sub
          (fun r hr => le_trans zero_le_one (hE_ge1 r (hpref_p r (List.mem_toFinset.mp hr)).1))
          (fun r hr _ => hE_ge1 r (Finset.mem_filter.mp hr).2)
      have hpref_nn : 0 ≤ (pref.map (fun r => localE lam_i r)).prod :=
        List.prod_nonneg fun z hz => by
          rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
          exact le_trans zero_le_one (hE_ge1 r (hpref_p r hr).1)
      have hP0_mul : P0 * (pref.map (fun r => localE lam_i r)).prod ≤
          ((CERT_P_MID_HI : ℝ) / (CERT_SCALE : ℝ)) *
            ∏ r ∈ (Finset.Ioc 8192 q).filter Nat.Prime, localE lam_i r :=
        mul_le_mul hP0 hpref_prod_le hpref_nn (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hcoef_nn : 0 ≤ (4 * d_i * (1 - d_i))⁻¹ * ((q : ℝ) - 1)⁻¹ ^ 2 := by
        have : (0 : ℝ) < 4 * d_i * (1 - d_i) := by norm_num [d_i, CERT_DQT_INF_NUM, CERT_DQ_DEN]
        exact mul_nonneg (inv_nonneg.mpr (le_of_lt this)) (sq_nonneg _)
      have hhead_le : (4 * d_i * (1 - d_i))⁻¹ * (((q : ℝ) - 1)⁻¹ ^ 2 * (P0 * (pref.map (fun r => localE lam_i r)).prod)) ≤
          (4 * d_i * (1 - d_i))⁻¹ * ((CERT_P_MID_HI : ℝ) / (CERT_SCALE : ℝ)) *
            ((((q : ℝ) - 1)⁻¹ ^ 2) * ∏ r ∈ (Finset.Ioc 8192 q).filter Nat.Prime, localE lam_i r) := by
        have h1 := mul_le_mul_of_nonneg_left hP0_mul hcoef_nn
        linarith
      have htofin : (q :: qs).toFinset = insert q qs.toFinset := by simp
      rw [htofin, Finset.sum_insert (by simp [hq_not_qs]), mul_add]
      linarith
  have h1 := hgen tailPrimes [] htail_pw htail_p List.nodup_nil (fun _ h => by simp at h) (fun _ h => by simp at h)
  simp only [List.map_nil, List.prod_nil, mul_one] at h1
  have hsub_fin : tailPrimes.toFinset ⊆ (Finset.Ioc 8192 M).filter Nat.Prime := by
    intro q hq
    rw [List.mem_toFinset] at hq
    have hp := htail_p q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp.2.1, hp.2.2⟩, hp.1⟩
  have hsum_le : ∑ q ∈ tailPrimes.toFinset, (((q : ℝ) - 1)⁻¹ ^ 2) *
        (∏ r ∈ (Finset.Ioc 8192 q).filter Nat.Prime, localE lam_i r) ≤
      ∑ q ∈ (Finset.Ioc 8192 M).filter Nat.Prime, (((q : ℝ) - 1)⁻¹ ^ 2) *
        (∏ r ∈ (Finset.Ioc 8192 q).filter Nat.Prime, localE lam_i r) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub_fin ?_
    intro q _ _
    exact mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun r hr => le_trans zero_le_one (hE_ge1 r (Finset.mem_filter.mp hr).2))
  have hcoef_nn : 0 ≤ (4 * d_i * (1 - d_i))⁻¹ * ((CERT_P_MID_HI : ℝ) / (CERT_SCALE : ℝ)) :=
    mul_nonneg (inv_nonneg.mpr (by norm_num [d_i, CERT_DQT_INF_NUM, CERT_DQ_DEN]))
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have h2 := le_trans h1 (mul_le_mul_of_nonneg_left hsum_le hcoef_nn)
  exact le_trans h2 (inf_prime_tail_certified hM)

theorem tail_alg_charge_list_le {tailPrimes : List ℕ} {M : ℕ} (hM : 8192 < M)
    (htail_nd : tailPrimes.Nodup)
    (htail_p : ∀ q ∈ tailPrimes, q.Prime ∧ 8192 < q ∧ q ≤ M) :
    midAlgCharge tailPrimes ≤ (CERT_ALG_INF_HI : ℝ) / (CERT_SCALE : ℝ) := by
  let lam_i : ℝ := (CERT_DQ_DEN : ℝ) / ((CERT_DQ_DEN - CERT_DQT_INF_NUM : ℕ) : ℝ)
  have hrew : midAlgCharge tailPrimes = lam_i * ∑ q ∈ tailPrimes.toFinset, ((q : ℝ) ^ 2)⁻¹ := by
    induction tailPrimes with
    | nil => simp [midAlgCharge]
    | cons q qs ih =>
      rcases List.nodup_cons.mp htail_nd with ⟨hq_not, hqs_nd⟩
      have hq := htail_p q (by simp)
      simp only [midAlgCharge, List.toFinset_cons]
      rw [Finset.sum_insert (by simp [hq_not]), mul_add, certLam_eq_inf hq.2.1,
          ih hqs_nd (fun r hr => htail_p r (by simp [hr]))]
  rw [hrew]
  have hsub : tailPrimes.toFinset ⊆ (Finset.Ioc 8192 M).filter Nat.Prime := by
    intro q hq; rw [List.mem_toFinset] at hq
    have hp := htail_p q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp.2.1, hp.2.2⟩, hp.1⟩
  have hsum_le : ∑ q ∈ tailPrimes.toFinset, ((q : ℝ) ^ 2)⁻¹ ≤
      ∑ q ∈ (Finset.Ioc 8192 M).filter Nat.Prime, ((q : ℝ) ^ 2)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hlam_nn : 0 ≤ lam_i := by norm_num [lam_i, CERT_DQ_DEN, CERT_DQT_INF_NUM]
  exact le_trans (mul_le_mul_of_nonneg_left hsum_le hlam_nn) (inf_alg_tail_certified hM)

-- ============================================================================
-- Section 5: The 4 Top-Level Unconditional Theorems for Erdős Problem #203
-- ============================================================================

/-- **Theorem 1 (Unconditional Odd-Order Index-`≤ 15` Pure & Full Polynomial-Coset Hybrid Exclusion):**
    For EVERY finite set `S` of primes `p > 3` of odd joint order `e_p` and subgroup index `i_p ≤ 15`,
    EVERY target assignment `c : ∀ p, ZMod p`, and EVERY finite set `Q` of odd primes,
    there exist `k, l : ℕ` with `k % 4 = 1`, `l % 4 = 1`, avoiding EVERY `(q ℤ)^2` (`q ∈ Q`)
    and EVERY prime coset `(2^k * 3^l = c p)` (`p ∈ S`) simultaneously. -/
theorem erdos203_no_odd_order_index_le_15_hybrid
    (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ 3 < p ∧ Odd (jointOrder p) ∧ subgroupIndex p ≤ 15)
    (c : ∀ p, ZMod p)
    (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime ∧ Odd q) :
    ∃ k l : ℕ, k % 4 = 1 ∧ l % 4 = 1 ∧
      (∀ q ∈ Q, ¬ (q ∣ k ∧ q ∣ l)) ∧
      (∀ p ∈ S, (2 : ZMod p) ^ k * (3 : ZMod p) ^ l ≠ c p) := by
  classical
  let exp : ℕ → ℕ := fun r => max 1 (S.sup fun p => (jointOrder p).factorization r)
  have hexp : ∀ r, 1 ≤ exp r := fun r => le_max_left _ _
  have hC : ∀ p ∈ S, ∀ r, (jointOrder p).factorization r ≤ exp r := fun p hp r =>
    le_trans (Finset.le_sup (f := fun p => (jointOrder p).factorization r) hp) (le_max_right _ _)
  let tailSet : Finset ℕ :=
    (Q ∪ S.biUnion (fun p => (jointOrder p).primeFactors)).filter (fun r => 8192 < r)
  let tailPrimes : List ℕ := tailSet.sort (· ≤ ·)
  have htail_mem : ∀ q, q ∈ tailPrimes ↔ q ∈ tailSet := fun q => Finset.mem_sort (· ≤ ·)
  have htail_nd : tailPrimes.Nodup := Finset.sort_nodup tailSet (· ≤ ·)
  have htail_pw : tailPrimes.Pairwise (· < ·) :=
    pairwise_lt_of_nodup_le htail_nd (Finset.pairwise_sort tailSet (· ≤ ·))
  have htail_prime : ∀ q ∈ tailPrimes, q.Prime ∧ 8192 < q := by
    intro q hq
    rw [htail_mem] at hq
    rcases Finset.mem_filter.mp hq with ⟨hu, hgt⟩
    refine ⟨?_, hgt⟩
    rcases Finset.mem_union.mp hu with hqQ | hqS
    · exact (hQ q hqQ).1
    · rcases Finset.mem_biUnion.mp hqS with ⟨p, _, hr⟩
      exact Nat.prime_of_mem_primeFactors hr
  let M : ℕ := max 8193 (tailSet.sup id)
  have hM : 8192 < M := by omega
  have htail_leM : ∀ q ∈ tailPrimes, q.Prime ∧ 8192 < q ∧ q ≤ M := fun q hq =>
    ⟨(htail_prime q hq).1, (htail_prime q hq).2,
     le_trans (Finset.le_sup (f := id) ((htail_mem q).mp hq)) (le_max_right _ _)⟩
  let stHead := runHeadStages hexp hS hC c
  let rsHead : List ℕ := headPrimes.reverse ++ [3]
  have hrsHead_nd : rsHead.Nodup := by decide
  have hrsHead_p : ∀ r ∈ rsHead, r.Prime ∧ 3 ≤ r := by
    intro r hr
    simp only [rsHead, List.mem_append, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hm | rfl
    · have hp := headPrimes_props.2 r hm; exact ⟨hp.1, by omega⟩
    · exact ⟨Nat.prime_three, le_refl 3⟩
  have hmid_p : ∀ q ∈ midPrimes, q.Prime ∧ 5 ≤ q ∧ q ∉ rsHead := by
    intro q hq
    have hm := (midPrimes_props.2 q).mp hq
    refine ⟨hm.1, by omega, ?_⟩
    simp only [rsHead, List.mem_append, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun hh => by have := (headPrimes_props.2 q hh).2.2.1; omega, by omega⟩
  let stMid := runPlainSteps hexp hS hC midPrimes hrsHead_nd hrsHead_p midPrimes_nodup hmid_p stHead
  let rsMid : List ℕ := midPrimes.reverse ++ rsHead
  have hrsMid_nd : rsMid.Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_reverse.mpr midPrimes_nodup, hrsHead_nd, ?_⟩
    intro a ha b hb heq; subst heq
    exact (hmid_p a (List.mem_reverse.mp ha)).2.2 hb
  have hrsMid_p : ∀ r ∈ rsMid, r.Prime ∧ 3 ≤ r := by
    intro r hr
    simp only [rsMid, List.mem_append, List.mem_reverse] at hr
    rcases hr with hm | hh
    · have hp := (midPrimes_props.2 r).mp hm; exact ⟨hp.1, by omega⟩
    · exact hrsHead_p r hh
  have htail_step_p : ∀ q ∈ tailPrimes, q.Prime ∧ 5 ≤ q ∧ q ∉ rsMid := by
    intro q hq
    have ht := htail_prime q hq
    refine ⟨ht.1, by omega, ?_⟩
    simp only [rsMid, rsHead, List.mem_append, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨fun hm => by have := ((midPrimes_props.2 q).mp hm).2.2; omega,
            fun hh => by have := (headPrimes_props.2 q hh).2.2.1; omega, by omega⟩
  let stFinal := runPlainSteps hexp hS hC tailPrimes hrsMid_nd hrsMid_p htail_nd htail_step_p stMid
  let rsFinal : List ℕ := tailPrimes.reverse ++ rsMid
  have hPhead_eq : (rsHead.map (fun r => localE (certLam r) r)).prod =
      ((3 :: headPrimes).map (fun r => localE (certLam r) r)).prod := by
    simp only [rsHead, List.map_append, List.prod_append, List.map_reverse, List.prod_reverse,
               List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_comm]
  have hPhead_nn : 0 ≤ (rsHead.map (fun r => localE (certLam r) r)).prod :=
    List.prod_nonneg fun z hz => by
      rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
      exact localE_nonneg (certLam_nonneg (hrsHead_p r hr).1 (hrsHead_p r hr).2) (hrsHead_p r hr).1.one_lt
  have hPhead_le : (rsHead.map (fun r => localE (certLam r) r)).prod ≤
      (CERT_P_HEAD_HI : ℝ) / (CERT_SCALE : ℝ) := by
    rw [hPhead_eq]; exact headStages_certified.2.2
  have hmid_cert := midPrimes_certified hPhead_nn hPhead_le
  have hPmid_eq : (rsMid.map (fun r => localE (certLam r) r)).prod =
      (rsHead.map (fun r => localE (certLam r) r)).prod *
        (midPrimes.map (fun r => localE (certLam r) r)).prod := by
    simp only [rsMid, List.map_append, List.prod_append, List.map_reverse, List.prod_reverse, mul_comm]
  have hPmid_nn : 0 ≤ (rsMid.map (fun r => localE (certLam r) r)).prod :=
    List.prod_nonneg fun z hz => by
      rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
      exact localE_nonneg (certLam_nonneg (hrsMid_p r hr).1 (hrsMid_p r hr).2) (hrsMid_p r hr).1.one_lt
  have hPmid_le : (rsMid.map (fun r => localE (certLam r) r)).prod ≤
      (CERT_P_MID_HI : ℝ) / (CERT_SCALE : ℝ) := by
    rw [hPmid_eq]; exact hmid_cert.1
  have htail_prime_le := tail_prime_charge_list_le hPmid_nn hPmid_le hM htail_pw htail_leM
  have htail_alg_le := tail_alg_charge_list_le hM htail_nd htail_leM
  have hbudget_lt : stFinal.budget < 1 := by
    have hbFinal := runPlainSteps_budget hexp hS hC tailPrimes hrsMid_nd hrsMid_p htail_nd htail_step_p stMid
    have hbMid := runPlainSteps_budget hexp hS hC midPrimes hrsHead_nd hrsHead_p midPrimes_nodup hmid_p stHead
    have hbHead := runHeadStages_budget hexp hS hC c
    have hlt := cert_budget_lt_one
    linarith [hmid_cert.2.1, hmid_cert.2.2]
  have hbad_lt : ∑ x ∈ stFinal.bad, stFinal.μ x < 1 := lt_of_le_of_lt stFinal.hbad_le hbudget_lt
  let hposFinal : ∀ r ∈ rsFinal, 0 < r := fun r hr => by
    simp only [rsFinal, List.mem_append, List.mem_reverse] at hr
    rcases hr with ht | hm
    · exact (htail_prime r ht).1.pos
    · exact (hrsMid_p r hm).1.pos
  let : Fintype (Torus exp rsFinal) := torusFintype exp rsFinal hposFinal
  obtain ⟨x, hx_not_bad⟩ := exists_not_mem_of_prob_lt_one stFinal.hsum hbad_lt
  have hrsFinal_nd : rsFinal.Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_reverse.mpr htail_nd, hrsMid_nd, ?_⟩
    intro a ha b hb heq; subst heq
    exact (htail_step_p a (List.mem_reverse.mp ha)).2.2 hb
  have hrsFinal_odd : ∀ r ∈ rsFinal, r.Prime ∧ 2 < r := by
    intro r hr
    simp only [rsFinal, List.mem_append, List.mem_reverse] at hr
    rcases hr with ht | hm
    · have hp := htail_prime r ht; exact ⟨hp.1, by omega⟩
    · have hp := hrsMid_p r hm; exact ⟨hp.1, by omega⟩
  obtain ⟨k, l, hproj, hk4, hl4⟩ := exists_lift_odd_primes hrsFinal_nd hrsFinal_odd x
  have hmem_rsFinal : ∀ r : ℕ, r.Prime → Odd r → (r ≤ 8192 ∨ r ∈ tailSet) → r ∈ rsFinal := by
    intro r hr hrodd hcase
    simp only [rsFinal, rsMid, rsHead, List.mem_append, List.mem_reverse, List.mem_cons,
               List.not_mem_nil, or_false]
    by_cases h8192 : 8192 < r
    · left
      rcases hcase with hle | hts
      · omega
      · exact (htail_mem r).mpr hts
    · right
      by_cases h71 : 71 < r
      · left; exact (midPrimes_props.2 r).mpr ⟨hr, h71, by omega⟩
      · right
        have hr_ge3 : 3 ≤ r := by
          have := hr.two_le
          rcases hrodd with ⟨t, ht⟩; omega
        by_cases h3 : r = 3
        · right; exact h3
        · left
          have hr_ge5 : 5 ≤ r := by rcases hrodd with ⟨t, ht⟩; omega
          interval_cases r <;> first | decide | (exfalso; exact absurd hr (by norm_num))
  refine ⟨k, l, hk4, hl4, ?_, ?_⟩
  · intro q hq ⟨hqk, hql⟩
    have hq_in : q ∈ rsFinal := hmem_rsFinal q (hQ q hq).1 (hQ q hq).2 (by
      by_cases h : q ≤ 8192
      · left; exact h
      · right; exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hq, by omega⟩)
    have hhit := algHit_projTorus_of_dvd hexp hposFinal hq_in hqk hql
    rw [hproj] at hhit
    exact hx_not_bad (stFinal.hbad_alg q hq_in x hhit)
  · intro p hp hhit_p
    have hall : ∀ r, r.Prime → r ∣ jointOrder p → r ∈ rsFinal := by
      intro r hr hdvd
      have hodd_r : Odd r := by
        rcases (hS p hp).2.2.1 with ⟨t, ht⟩
        by_contra hev
        rw [Nat.not_odd_iff_even] at hev
        have h2r : 2 ∣ r := even_iff_two_dvd.mp hev
        have h2e : 2 ∣ jointOrder p := dvd_trans h2r hdvd
        omega
      refine hmem_rsFinal r hr hodd_r ?_
      by_cases h : r ≤ 8192
      · left; exact h
      · right
        refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ ?_, by omega⟩
        refine Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩
        exact Nat.mem_primeFactors.mpr ⟨hr, hdvd, Nat.ne_of_gt (jointOrder_pos (hS p hp).1 (hS p hp).2.1)⟩
    have hin := projTorus_mem_boxFinset_of_hit (hS p hp).1 (hS p hp).2.1 (c p)
      (fun r hr => (hrsFinal_odd r hr).1) hposFinal (fun r _ => hC p hp r) hhit_p
    rw [hproj] at hin
    exact hx_not_bad (stFinal.hbad_prime p hp hall x hin)

/-- **Theorem 2 (Unconditional Odd-Order Index-`≤ 15` Pure Arbitrary-Offset Exclusion):** -/
theorem erdos203_no_odd_order_index_le_15_pure
    (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ 3 < p ∧ Odd (jointOrder p) ∧ subgroupIndex p ≤ 15)
    (c : ∀ p, ZMod p) :
    ∃ k l : ℕ, ∀ p ∈ S, (2 : ZMod p) ^ k * (3 : ZMod p) ^ l ≠ c p := by
  obtain ⟨k, l, _, _, _, havoid⟩ :=
    erdos203_no_odd_order_index_le_15_hybrid S hS c ∅ (fun _ h => by simp at h)
  exact ⟨k, l, havoid⟩

/-- **Theorem 3 (Unconditional Odd-Order Index-`≤ 15` Multiplier Exclusion for `2^k 3^l m + 1`):** -/
theorem erdos203_no_odd_order_index_le_15_multiplier
    (m : ℕ)
    (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ 3 < p ∧ Odd (jointOrder p) ∧ subgroupIndex p ≤ 15) :
    ∃ k l : ℕ, k % 4 = 1 ∧ l % 4 = 1 ∧
      ∀ p ∈ S, ¬ p ∣ 2 ^ k * 3 ^ l * m + 1 := by
  let c : ∀ p, ZMod p := fun p => -((m : ZMod p)⁻¹)
  obtain ⟨k, l, hk4, hl4, _, havoid⟩ :=
    erdos203_no_odd_order_index_le_15_hybrid S hS c ∅ (fun _ h => by simp at h)
  refine ⟨k, l, hk4, hl4, fun p hp hdvd => ?_⟩
  have : Fact p.Prime := ⟨(hS p hp).1⟩
  have hz : ((2 ^ k * 3 ^ l * m + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  push_cast at hz
  by_cases hm0 : (m : ZMod p) = 0
  · rw [hm0, mul_zero, zero_add] at hz
    exact one_ne_zero hz
  · have hmul : (2 : ZMod p) ^ k * (3 : ZMod p) ^ l * (m : ZMod p) = -1 := eq_neg_of_add_eq_zero_left hz
    have hhit : (2 : ZMod p) ^ k * (3 : ZMod p) ^ l = c p := by
      dsimp only [c]
      calc (2 : ZMod p) ^ k * (3 : ZMod p) ^ l
          = ((2 : ZMod p) ^ k * (3 : ZMod p) ^ l * (m : ZMod p)) * (m : ZMod p)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hm0, mul_one]
        _ = (-1) * (m : ZMod p)⁻¹ := by rw [hmul]
        _ = -((m : ZMod p)⁻¹) := by ring
    exact havoid p hp hhit

/-- **Theorem 4 (Unconditional Odd-Order Index-`≤ 15` Power-Hybrid Exclusion for `2^k 3^l t^R + 1`):**
    Simultaneously avoids the Sophie Germain locus `(k ≡ 2, l ≡ 0 mod 4)`, EVERY odd-prime
    power-factorization locus `(q ∣ k ∧ q ∣ l)` for `q ∣ R`, AND EVERY prime `p ∈ S`! -/
theorem erdos203_no_odd_order_index_le_15_power_hybrid
    (R t : ℕ) (hR : R ≠ 0)
    (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ 3 < p ∧ Odd (jointOrder p) ∧ subgroupIndex p ≤ 15) :
    ∃ k l : ℕ, k % 4 = 1 ∧ l % 4 = 1 ∧
      (∀ q : ℕ, q.Prime → Odd q → q ∣ R → ¬ (q ∣ k ∧ q ∣ l)) ∧
      (∀ p ∈ S, ¬ p ∣ 2 ^ k * 3 ^ l * t ^ R + 1) := by
  classical
  let Q : Finset ℕ := R.primeFactors.filter Odd
  have hQ : ∀ q ∈ Q, q.Prime ∧ Odd q := fun q hq => by
    rcases Finset.mem_filter.mp hq with ⟨hpf, hodd⟩
    exact ⟨Nat.prime_of_mem_primeFactors hpf, hodd⟩
  let c : ∀ p, ZMod p := fun p => -(((t ^ R : ℕ) : ZMod p)⁻¹)
  obtain ⟨k, l, hk4, hl4, havoidQ, havoidS⟩ :=
    erdos203_no_odd_order_index_le_15_hybrid S hS c Q hQ
  refine ⟨k, l, hk4, hl4, ?_, ?_⟩
  · intro q hq hodd hdvd
    exact havoidQ q (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq, hdvd, hR⟩, hodd⟩)
  · intro p hp hdvd
    have : Fact p.Prime := ⟨(hS p hp).1⟩
    have hz : ((2 ^ k * 3 ^ l * t ^ R + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    push_cast at hz
    by_cases hm0 : ((t ^ R : ℕ) : ZMod p) = 0
    · have hm0' : (t : ZMod p) ^ R = 0 := by simpa using hm0
      rw [hm0', mul_zero, zero_add] at hz
      exact one_ne_zero hz
    · have hm0' : (t : ZMod p) ^ R ≠ 0 := by simpa using hm0
      have hmul : (2 : ZMod p) ^ k * (3 : ZMod p) ^ l * (t : ZMod p) ^ R = -1 := eq_neg_of_add_eq_zero_left hz
      have hhit : (2 : ZMod p) ^ k * (3 : ZMod p) ^ l = c p := by
        dsimp only [c]
        have hcast : ((t ^ R : ℕ) : ZMod p) = (t : ZMod p) ^ R := by push_cast; rfl
        rw [hcast]
        calc (2 : ZMod p) ^ k * (3 : ZMod p) ^ l
            = ((2 : ZMod p) ^ k * (3 : ZMod p) ^ l * (t : ZMod p) ^ R) * ((t : ZMod p) ^ R)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hm0', mul_one]
          _ = (-1) * ((t : ZMod p) ^ R)⁻¹ := by rw [hmul]
          _ = -(((t : ZMod p) ^ R)⁻¹) := by ring
      exact havoidS p hp hhit

end Erdos203
