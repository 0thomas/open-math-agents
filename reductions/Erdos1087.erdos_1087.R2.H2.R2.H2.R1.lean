import OMAReductions.R_Erdos1087_erdos_1087_R2_H2_R2

open Finset Erdos1087
open scoped EuclideanGeometry Classical

namespace OMA.R_Erdos1087_erdos_1087_R2_H2_R2_H2_R1

/-- The harmonic loss can be absorbed into an arbitrarily small power. -/
def H1 : Prop := ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ,
  (∑ i ∈ range n, ((i : ℝ) + 1)⁻¹) ≤ A * (n : ℝ) ^ δ

/-- Very rich lines. Two distinct bisectors meet in at most one point, so
when k² > 4n the second moment of line degrees gives O(n/k) lines.
Reflection gives at most n ordered bases per line. -/
def H2 : Prop := ∀ (P : Finset ℝ²) (k : ℕ), 4 * P.card < k^2 →
  (((P ×ˢ P).filter fun b => k ≤
      (P.filter fun a => b.1 ≠ b.2 ∧ dist a b.1 = dist a b.2).card).card : ℝ) * k ≤ 2 * (P.card : ℝ)^2

/-- The remaining geometric problem concerns just one richness threshold
at a time, below the very rich line regime. -/
def H3 : Prop := ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 < B ∧ ∀ (P : Finset ℝ²) (k : ℕ),
  0 < k → k^2 ≤ 4 * P.card →
  (((P ×ˢ P).filter fun b => k ≤
      (P.filter fun a => b.1 ≠ b.2 ∧ dist a b.1 = dist a b.2).card).card : ℝ) * k ≤ B * (P.card : ℝ) ^ (2 + δ)

lemma layers (P : Finset ℝ²) :
    ∑ b ∈ P ×ˢ P, (P.filter fun a => b.1 ≠ b.2 ∧ dist a b.1 = dist a b.2).card = ∑ i ∈ range P.card, ((P ×ˢ P).filter fun b => (i+1) ≤
      (P.filter fun a => b.1 ≠ b.2 ∧ dist a b.1 = dist a b.2).card).card := by
  calc
    _ = ∑ b ∈ P ×ˢ P, ∑ i ∈ range P.card, if i+1 ≤ (P.filter fun a => b.1 ≠ b.2 ∧ dist a b.1 = dist a b.2).card then 1 else 0 := by
      apply sum_congr rfl
      intro b _
      have h : (P.filter fun a => b.1 ≠ b.2 ∧ dist a b.1 = dist a b.2).card ≤ P.card := card_filter_le _ _
      have e : (range P.card).filter (fun i => i+1 ≤ (P.filter fun a => b.1 ≠ b.2 ∧ dist a b.1 = dist a b.2).card) = range ((P.filter fun a => b.1 ≠ b.2 ∧ dist a b.1 = dist a b.2).card) := by
        ext i
        simp only [mem_filter, mem_range]
        omega
      rw [← sum_filter, e]
      simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [← sum_filter]
      simp

theorem main : H1 → H2 → H3 → OMA.R_Erdos1087_erdos_1087_R2_H2_R2.H2 := by
  intro harm rich small ε he
  have hd := half_pos he
  obtain ⟨A, ha, hA⟩ := harm _ hd
  obtain ⟨B, hb, hB⟩ := small _ hd
  refine ⟨(B+2)*A, by positivity, fun P => ?_⟩
  have count : ((P ×ˢ (P ×ˢ P)).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧
      t.2.1 ≠ t.2.2 ∧ dist t.1 t.2.1 = dist t.1 t.2.2)).card ≤
      ∑ b ∈ P ×ˢ P, (P.filter fun a => b.1 ≠ b.2 ∧ dist a b.1 = dist a b.2).card := by
    conv_lhs => rw [← mul_one ((Finset.card _) : ℕ), ← smul_eq_mul, ← sum_const, sum_filter, sum_product, sum_comm]
    apply sum_le_sum
    intro b _
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    apply card_le_card
    intro a h
    obtain ⟨ha', _, _, ht⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨ha', ht⟩
  rw [layers] at count
  refine le_trans (Nat.cast_le.mpr count) ?_
  rw [Nat.cast_sum]
  let M := (B+2) * (P.card : ℝ) ^ (2 + ε/2)
  calc
    _ ≤ ∑ i ∈ range P.card, M * ((i : ℝ)+1)⁻¹ := by
      apply sum_le_sum
      intro i hi
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have hn : (1 : ℝ) ≤ P.card := by
        have hi2 := mem_range.mp hi
        exact_mod_cast (show 1 ≤ P.card by omega)
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add]
      by_cases h : (i+1)^2 ≤ 4 * P.card
      · exact (hB P _ (Nat.succ_pos i) h).trans
          (mul_le_mul_of_nonneg_right (by linarith : B ≤ B+2) (by positivity))
      · refine (rich P _ (lt_of_not_ge h)).trans ?_
        apply mul_le_mul (by linarith : (2 : ℝ) ≤ B+2) _ (by positivity) (by positivity)
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hn (by push_cast; linarith)
    _ = M * ∑ i ∈ range P.card, ((i : ℝ)+1)⁻¹ := by rw [mul_sum]
    _ ≤ M * (A * (P.card : ℝ) ^ (ε/2)) :=
      mul_le_mul_of_nonneg_left (hA _) (by unfold M; positivity)
    _ = _ := by
      unfold M
      by_cases h : P.card = 0
      · simp [h, Real.zero_rpow (ne_of_gt hd), Real.zero_rpow (by positivity : (2:ℝ)+ε ≠ 0)]
      have hp : (0 : ℝ) < P.card := by exact_mod_cast Nat.pos_of_ne_zero h
      conv_rhs => rw [show (2:ℝ)+ε = (2+ε/2)+ε/2 by ring, Real.rpow_add hp]
      ring

end OMA.R_Erdos1087_erdos_1087_R2_H2_R2_H2_R1
