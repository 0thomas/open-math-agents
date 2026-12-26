import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R2_H1_R1_H3_R1
import Mathlib

-- Credit: @ordinarybob

/-!
# Proof of `EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.variants.two_le.R1.H1.R2.H1.R1.H3.R1.H1`

For any rational elliptic curve `E : y^2 = x^3 + A x + B` and nonzero integer `a`, the 2-torsion
subgroup of `E` and of its quadratic twist `E^a : y^2 = x^3 + a^2 A x + a^3 B` consist of the
point at infinity together with affine nonsingular points `(x, 0)`. Scaling the `x`-coordinate by
`x ↦ x / a` (with inverse `x ↦ a * x`) yields an explicit bijection between the two 2-torsion
subgroups, establishing equality of their cardinalities.
-/

namespace OMA.P_EllipticCurveRank_goldfeld_two_torsion_twist

open EllipticCurveRank WeierstrassCurve

private lemma mem_ker_two_iff {W : Affine ℚ} (P : W.Point) :
    P ∈ (nsmulAddMonoidHom (α := W.Point) 2).ker ↔ P = -P := by
  change (2 : ℕ) • P = 0 ↔ P = -P
  rw [two_nsmul, add_eq_zero_iff_eq_neg]

private lemma y_eq_zero_of_mem_ker_two {W : Affine ℚ} (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0)
    {x y : ℚ} {h : W.Nonsingular x y}
    (hker : (Affine.Point.some x y h : W.Point) ∈ (nsmulAddMonoidHom (α := W.Point) 2).ker) :
    y = 0 := by
  rw [mem_ker_two_iff, Affine.Point.neg_some, Affine.Point.some.injEq] at hker
  have hy : y = W.negY x y := hker.2
  simp only [Affine.negY, ha1, ha3, zero_mul, sub_zero] at hy
  linarith

private lemma some_zero_mem_ker_two {W : Affine ℚ} (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0)
    {x : ℚ} (h : W.Nonsingular x 0) :
    (Affine.Point.some x 0 h : W.Point) ∈ (nsmulAddMonoidHom (α := W.Point) 2).ker := by
  rw [mem_ker_two_iff, Affine.Point.neg_some, Affine.Point.some.injEq]
  refine ⟨rfl, ?_⟩
  simp [Affine.negY, ha1, ha3]

private lemma nonsingular_of_twist (E : RatEllipticCurve) {a : ℤ} (ha : a ≠ 0) {x : ℚ}
    (h : (E.quadraticTwist a).Nonsingular x 0) :
    E.toWeierstrass.Nonsingular (x / (a : ℚ)) 0 := by
  have haq : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  rw [Affine.nonsingular_iff, Affine.equation_iff] at h ⊢
  simp only [RatEllipticCurve.quadraticTwist, RatEllipticCurve.toWeierstrass] at h ⊢
  rcases h with ⟨heq, hdx | hdy⟩
  · refine ⟨?_, Or.inl ?_⟩
    · field_simp [haq]
      linear_combination heq
    · intro h0
      apply hdx
      have hmul : (a : ℚ) ^ 2 * (3 * (x / (a : ℚ)) ^ 2 + 2 * 0 * (x / (a : ℚ)) + (E.A : ℚ)) = 0 := by
        rw [← h0]; ring
      have hsimp : (a : ℚ) ^ 2 * (3 * (x / (a : ℚ)) ^ 2 + 2 * 0 * (x / (a : ℚ)) + (E.A : ℚ)) =
          3 * x ^ 2 + 2 * 0 * x + (a : ℚ) ^ 2 * (E.A : ℚ) := by
        field_simp [haq]; ring
      linarith
  · simp at hdy

private lemma nonsingular_to_twist (E : RatEllipticCurve) {a : ℤ} (ha : a ≠ 0) {x : ℚ}
    (h : E.toWeierstrass.Nonsingular x 0) :
    (E.quadraticTwist a).Nonsingular ((a : ℚ) * x) 0 := by
  have haq : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  rw [Affine.nonsingular_iff, Affine.equation_iff] at h ⊢
  simp only [RatEllipticCurve.quadraticTwist, RatEllipticCurve.toWeierstrass] at h ⊢
  rcases h with ⟨heq, hdx | hdy⟩
  · refine ⟨?_, Or.inl ?_⟩
    · linear_combination (a : ℚ) ^ 3 * heq
    · intro h0
      apply hdx
      have hfac : (a : ℚ) ^ 2 * (3 * x ^ 2 + (E.A : ℚ)) = 0 := by
        linear_combination -h0
      have hzero : 3 * x ^ 2 + (E.A : ℚ) = 0 := by
        rcases mul_eq_zero.mp hfac with ha2 | hrest
        · exact absurd (sq_eq_zero_iff.mp ha2) haq
        · exact hrest
      linarith
  · simp at hdy

private noncomputable def kerEquiv (E : RatEllipticCurve) {a : ℤ} (ha : a ≠ 0) :
    (nsmulAddMonoidHom (α := (E.quadraticTwist a).Point) 2).ker ≃
      (nsmulAddMonoidHom (α := E.toWeierstrass.Point) 2).ker where
  toFun P :=
    match P with
    | ⟨Affine.Point.zero, _⟩ => ⟨Affine.Point.zero, by rw [mem_ker_two_iff]; rfl⟩
    | ⟨Affine.Point.some x y h, hker⟩ =>
      have hy : y = 0 := y_eq_zero_of_mem_ker_two rfl rfl hker
      have h0 : (E.quadraticTwist a).Nonsingular x 0 := hy ▸ h
      ⟨Affine.Point.some (x / (a : ℚ)) 0 (nonsingular_of_twist E ha h0),
        some_zero_mem_ker_two rfl rfl _⟩
  invFun Q :=
    match Q with
    | ⟨Affine.Point.zero, _⟩ => ⟨Affine.Point.zero, by rw [mem_ker_two_iff]; rfl⟩
    | ⟨Affine.Point.some x y h, hker⟩ =>
      have hy : y = 0 := y_eq_zero_of_mem_ker_two rfl rfl hker
      have h0 : E.toWeierstrass.Nonsingular x 0 := hy ▸ h
      ⟨Affine.Point.some ((a : ℚ) * x) 0 (nonsingular_to_twist E ha h0),
        some_zero_mem_ker_two rfl rfl _⟩
  left_inv := by
    have haq : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
    rintro ⟨P, hker⟩
    cases P with
    | zero => rfl
    | some x y h =>
      have hy : y = 0 := y_eq_zero_of_mem_ker_two rfl rfl hker
      subst hy
      ext1
      simp only [Affine.Point.some.injEq, and_true]
      exact mul_div_cancel₀ x haq
  right_inv := by
    have haq : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
    rintro ⟨Q, hker⟩
    cases Q with
    | zero => rfl
    | some x y h =>
      have hy : y = 0 := y_eq_zero_of_mem_ker_two rfl rfl hker
      subst hy
      ext1
      simp only [Affine.Point.some.injEq, and_true]
      exact mul_div_cancel_left₀ x haq

private lemma solve_H1 :
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R2_H1_R1_H3_R1.H1 := by
  intro E a ha
  exact Nat.card_congr (kerEquiv E ha)

end OMA.P_EllipticCurveRank_goldfeld_two_torsion_twist

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R2_H1_R1_H3_R1.H1 :=
  OMA.P_EllipticCurveRank_goldfeld_two_torsion_twist.solve_H1
