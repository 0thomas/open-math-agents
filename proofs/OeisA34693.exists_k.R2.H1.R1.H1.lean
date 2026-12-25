import OMAReductions.R_OeisA34693_exists_k_R2_H1_R1

-- Credit: @para1lel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/42d9ed9072788bc32b19a9ed061c1988bf901a4e/reductions/OeisA34693.exists_k.R2.H1.R1.lean#L202-L257 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/42d9ed9072788bc32b19a9ed061c1988bf901a4e/reductions/OeisA34693.exists_k.R2.H1.R1.lean#L402-L491 (via LTS Wiki)
/-!
# Lower tail for random forbidden classes

Strengthen the parent reduction's majority bound. For mean μ the proportion
of choices with at most 3 floor(√n)/2 survivors is at most 361/(361+16μ),
hence at most 95/(95+8 floor(√n)). Use both identities from moments.
Center at μ + 19/4. On the lower tail we gain a factor of at least
1 + 16μ/361 after canceling one factor of μ + (19/4)². A second shift lowers the sufficient gap for the
sibling median comparison from √(2μ) to √μ.
-/

open Finset OMA.R_OeisA34693_exists_k_R2_H1_R1

namespace ForbiddenTail

lemma translate {α : Type} [Fintype α] (A : α → ℕ) (μ c : ℝ)
    (he : (∑ r, (A r : ℝ)) = Fintype.card α * μ)
    (hv : ∑ r, ((A r : ℝ) - μ)^2 ≤ Fintype.card α * μ) :
    (∑ r, (c + μ - (A r : ℝ))^2) ≤ Fintype.card α * (μ + c^2) := by
  have h (r : α) : (c + μ - (A r : ℝ))^2 =
      ((A r:ℝ) - μ)^2 + (2*c) * (μ - (A r:ℝ)) + c^2 := by ring
  simp_rw [h]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_sub_distrib, he]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  linarith

lemma shifted {α : Type} [Fintype α] (A : α → ℕ) (μ : ℝ) (b : ℕ)
    (hm : 19/10 * (b:ℝ) ≤ μ)
    (he : (∑ r, (A r : ℝ)) = Fintype.card α * μ)
    (hv : ∑ r, ((A r : ℝ) - μ)^2 ≤ Fintype.card α * μ) :
    let S := univ.filter (fun r => 2 * A r ≤ 3*b)
    (361 + 16 * μ) * S.card ≤ 361 * Fintype.card α := by
  intro S
  have hμ : 0 ≤ μ := le_trans (by positivity) hm
  have hsum := translate A μ (19/4) he hv
  have htail : (S.card : ℝ) * (19/4 + 4/19*μ)^2 ≤
      Fintype.card α * (μ + (19/4:ℝ)^2) := by
    refine le_trans ?_ hsum
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans (b := ∑ r ∈ S, (19/4 + μ - (A r:ℝ))^2) ?_
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
    refine sum_le_sum fun r hr => pow_le_pow_left₀ (by positivity) ?_ 2
    have h : 2*A r ≤ 3*b := (mem_filter.mp hr).2
    have h' : 2*(A r:ℝ) ≤ 3*b := by exact_mod_cast h
    linarith
  apply le_of_mul_le_mul_left _ (show 0 < (μ + (19/4:ℝ)^2) by positivity)
  linarith

theorem quantitative {n : ℕ} (hn : 840 < n) {s : Finset ℕ}
    (hs : s ⊆ Nat.primesBelow n) :
    let A (r : (p : s) → Fin p.val) := ((range (n-1)).filter
      (fun x => ∀ p : s, x % p.val ≠ (r p).val)).card
    (95 + 8*n.sqrt) * (univ.filter (fun r => 2 * A r ≤ 3*n.sqrt)).card ≤
      95 * Fintype.card ((p : s) → Fin p.val) := by
  intro A
  have hpr (p : ℕ) (hp : p ∈ s) := Nat.prime_of_mem_primesBelow (hs hp)
  obtain ⟨he,hv⟩ := moments hpr (n-1)
  have hb := mean_bound hn hs
  have h := shifted A _ n.sqrt hb he hv
  let S := univ.filter (fun r => 2 * A r ≤ 3*n.sqrt)
  have h' : (95 + 8*(n.sqrt:ℝ)) * S.card ≤
      95 * (Fintype.card ((p : s) → Fin p.val):ℝ) := by
    change _ * (S.card : ℝ) ≤ _ at h
    linarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) S.card)]
  exact_mod_cast h'

/-- For the sibling comparison H2, a gap of sqrt μ in place of
sqrt (2μ) now suffices. This does not settle H2. -/
lemma median_test {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (L C : ℕ) (μ : ℝ) (he : μ = (L:ℝ) * ∏ p ∈ s, ((p:ℝ)-1) / p)
    (hc : 2*μ < 3*C) (ht : 4*μ ≤ (3*C - 2*μ)^2) :
    let A (r : (p : s) → Fin p.val) := ((range L).filter
      (fun x => ∀ p : s, x % p.val ≠ (r p).val)).card
    Fintype.card ((p : s) → Fin p.val) ≤
      2 * (univ.filter (fun r => 2 * A r ≤ 3 * C)).card := by
  intro A
  let good := univ.filter (fun r => 2 * A r ≤ 3 * C)
  let bad := univ \ good
  let d := (3*(C:ℝ) - 2*μ)/2
  have hd : 0 < d := by unfold d; linarith
  have hμ : μ ≤ d^2 := by unfold d; linarith
  have hv : (∑ r, (-d + μ - (A r:ℝ))^2) ≤
      Fintype.card ((p : s) → Fin p.val) * (μ + (-d)^2) := by
    apply translate
    · rw [he]
      exact (moments hs L).1
    rw [he]
    exact (moments hs L).2
  have hb : (bad.card:ℝ) * (2*d)^2 ≤
      Fintype.card ((p : s) → Fin p.val) * (μ + (-d)^2) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans ?_ hv
    refine le_trans (b := ∑ r ∈ bad, (-d + μ - (A r:ℝ))^2) ?_
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
    apply sum_le_sum
    intro r hr
    have h : ¬ 2 * A r ≤ 3*C :=
      fun h => (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hh : 3*(C:ℝ) < 2*A r := by exact_mod_cast not_le.mp h
    rw [← neg_sq (-d + μ - (A r:ℝ))]
    apply pow_le_pow_left₀ (by positivity)
    unfold d
    linarith
  have hnr : (2:ℝ) * bad.card ≤ Fintype.card ((p : s) → Fin p.val) := by
    apply le_of_mul_le_mul_left _ (show 0 < d^2 by positivity)
    linarith [mul_le_mul_of_nonneg_left hμ
      (Nat.cast_nonneg (α := ℝ) (Fintype.card ((p : s) → Fin p.val)))]
  have hn : 2 * bad.card ≤ Fintype.card ((p : s) → Fin p.val) := by exact_mod_cast hnr
  have hb' : bad.card + good.card = Fintype.card ((p : s) → Fin p.val) := by
    rw [← card_univ]
    exact card_sdiff_add_card_eq_card (subset_univ _)
  change _ ≤ 2 * good.card
  omega

end ForbiddenTail

theorem OMA.solution : OMA.R_OeisA34693_exists_k_R2_H1_R1.H1 := by
  intro n hn s hs A
  have hpr (p : ℕ) (hp : p ∈ s) := Nat.prime_of_mem_primesBelow (hs hp)
  have ha : 0 < Fintype.card ((p : s) → Fin p.val) :=
    Fintype.card_pos_iff.mpr ⟨fun p => ⟨0, (hpr p.val p.property).pos⟩⟩
  have h := ForbiddenTail.quantitative hn hs
  have hh : 29 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have h' := Nat.mul_le_mul_right (univ.filter (fun r => 2 * A r ≤ 3*n.sqrt)).card
    (show 327 ≤ 95 + 8*n.sqrt by omega)
  have h'' := h'.trans h
  omega

