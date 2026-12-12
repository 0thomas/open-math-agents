import OMAReductions.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R2

namespace OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R2_H2_R1

open Filter Asymptotics Finset

private def blocks (A : ℕ → ℕ) (N : ℕ) :=
  ((range (N + 1) ×ˢ range (N + 1)).filter fun ij =>
    ij.1 < ij.2 ∧ ∑ t ∈ Icc ij.1 ij.2, A t ≤ N)

private noncomputable def mean (A : ℕ → ℕ) (N : ℕ) : ℝ :=
  ((blocks A N).card : ℝ) / (N * Real.log 2)

/-- Number of positive integers left after sieving by lengths 2 through j+1. -/
private noncomputable def s (A : ℕ → ℕ) (N j : ℕ) : ℝ :=
  ((Icc 1 N \ (((blocks A N).filter fun p => p.2 ≤ p.1 + j).image
    fun p => ∑ t ∈ Icc p.1 p.2, A t)).card : ℝ)

/-- Fraction removed at each stage, summed over stages. -/
private noncomputable def loss (A : ℕ → ℕ) (N : ℕ) : ℝ :=
  ∑ j ∈ range N, (1 - s A N (j+1) / s A N j)

private theorem bounds (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    1 - y / x ≤ Real.log x - Real.log y ∧ Real.log x - Real.log y ≤ x / y - 1 := by
  have a := Real.log_le_sub_one_of_pos (div_pos hy hx)
  have b := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hy.ne' hx.ne'] at a
  rw [Real.log_div hx.ne' hy.ne'] at b
  exact ⟨by linarith, b⟩

/-- Finite greedy coverage. The integer 1 always survives, and at the end
the survivors are exactly the selected terms, counted without repetition. -/
def H1 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 → ∀ N : ℕ, 0 < N →
    s A N 0 = N ∧ (∀ j : ℕ, 0 < s A N j) ∧
    s A N N = (((range (N+1)).filter fun i => A i ≤ N).card : ℝ)

/-- Estimate the cumulative conditional hit rate from the raw block count. -/
def H2 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 → mean A ~[atTop] loss A

/-- Large individual deletions have negligible aggregate effect.
Each summand is the square of the deleted fraction divided by the retained fraction. -/
def H3 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 →
    (fun N : ℕ => ∑ j ∈ range N,
      (s A N j / s A N (j+1) - 1 - (1 - s A N (j+1) / s A N j))) =o[atTop] loss A

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R2.H2 := by
  intro h₁ h₂ h₃ A hA
  let g (N : ℕ) := Real.log ((N : ℝ) / ((range (N+1)).filter fun i => A i ≤ N).card)
  change mean A ~[atTop] g
  have small : (g - loss A) =o[atTop] loss A := by
    refine IsLittleO.of_bound fun c hc => ?_
    filter_upwards [(h₃ A hA).bound hc, eventually_gt_atTop (0 : ℕ)] with N hN hn
    obtain ⟨hzero, hp, hend⟩ := h₁ A hA N hn
    let u (j : ℕ) := Real.log (s A N j)
    have tel : g N = ∑ j ∈ range N, (u j - u (j+1)) := by
      unfold g
      rw [← hend, ← hzero, Real.log_div (hp 0).ne' (hp N).ne',
        Finset.sum_sub_distrib, ← neg_sub (∑ j ∈ range N, u (j+1)) (∑ j ∈ range N, u j), ← Finset.sum_sub_distrib,
        Finset.sum_range_sub u]
      simp [u]
    rw [Pi.sub_apply, tel, loss, ← Finset.sum_sub_distrib, Real.norm_eq_abs]
    have hb (j : ℕ) := bounds _ _ (hp j) (hp (j+1))
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hb j).1)]
    refine le_trans ?_ hN
    rw [Real.norm_eq_abs]
    exact le_trans (Finset.sum_le_sum fun j _ => sub_le_sub (hb j).2 le_rfl) (le_abs_self _)
  apply (h₂ A hA).trans
  exact ((IsEquivalent.refl.add_isLittleO small).congr_left
    (Eventually.of_forall fun N => by simp)).symm

end OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R2_H2_R1
