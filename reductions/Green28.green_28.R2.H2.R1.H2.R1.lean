import OMAReductions.R_Green28_green_28_R2_H2_R1

/-!
# Unconditional Coefficient Bound (`P.coeff i ≤ 1`, `Q.coeff i ≤ 1`) and Support-Size Split (`|supp P| = 4` vs. `≥ 5`) for `Green28.green_28.R2.H2.R1.H2`

Unconditionally proves that whenever `P, Q : ℝ[X]` have nonnegative coefficients, `P.coeff 0 = 1`,
`Q.coeff 0 = 1`, and `(P * Q).coeff i ∈ {0, 1}` for all `i`, every coefficient satisfies
`P.coeff i ≤ 1` and `Q.coeff i ≤ 1` (by isolating the `(i, 0)` and `(0, i)` terms in
`Polynomial.coeff_mul`).

Splits `Green28.green_28.R2.H2.R1.H2` cleanly by the support cardinality of `P` into:
- `H1`: four-term polynomials (`P.support.card = 4`);
- `H2`: polynomials with at least five nonzero coefficients (`5 ≤ P.support.card`).
-/

namespace OMA.R_Green28_green_28_R2_H2_R1_H2_R1

open Polynomial

private lemma coeff_le_one_left {P Q : ℝ[X]}
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) (i : ℕ) :
    P.coeff i ≤ 1 := by
  have hle : P.coeff i * Q.coeff 0 ≤ (P * Q).coeff i := by
    rw [Polynomial.coeff_mul]
    exact Finset.single_le_sum (f := fun x : ℕ × ℕ => P.coeff x.1 * Q.coeff x.2)
      (fun x _ => mul_nonneg (hp x.1) (hq x.2)) (a := (i, 0)) (by simp)
  rw [hq0, mul_one] at hle
  rcases hR i with h0 | h1 <;> linarith

private lemma coeff_le_one_right {P Q : ℝ[X]}
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i) (hp0 : P.coeff 0 = 1)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) (i : ℕ) :
    Q.coeff i ≤ 1 := by
  have hle : P.coeff 0 * Q.coeff i ≤ (P * Q).coeff i := by
    rw [Polynomial.coeff_mul]
    exact Finset.single_le_sum (f := fun x : ℕ × ℕ => P.coeff x.1 * Q.coeff x.2)
      (fun x _ => mul_nonneg (hp x.1) (hq x.2)) (a := (0, i)) (by simp)
  rw [hp0, one_mul] at hle
  rcases hR i with h0 | h1 <;> linarith

/-- Four-term polynomials (`P.support.card = 4`) with unit-interval coefficients. -/
def H1 : Prop :=
  ∀ P Q : ℝ[X], P.Monic → Q.Monic →
    (∀ i, 0 ≤ P.coeff i ∧ P.coeff i ≤ 1) → (∀ i, 0 ≤ Q.coeff i ∧ Q.coeff i ≤ 1) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → 6 ≤ P.natDegree →
    P.natDegree < Q.natDegree →
    (∃ k ≤ P.natDegree, (P * Q).reverse.coeff k ≠ (P * Q).coeff k) →
    (∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) →
    P.support.card = 4 →
    (∃ n, ∃ z : ℂ, aeval z (minpoly ℚ (P.coeff n)) = 0 ∧ z.im ≠ 0) →
    ∀ i, P.coeff i = 0 ∨ P.coeff i = 1

/-- Polynomials with at least five nonzero coefficients (`5 ≤ P.support.card`) and unit-interval
coefficients. -/
def H2 : Prop :=
  ∀ P Q : ℝ[X], P.Monic → Q.Monic →
    (∀ i, 0 ≤ P.coeff i ∧ P.coeff i ≤ 1) → (∀ i, 0 ≤ Q.coeff i ∧ Q.coeff i ≤ 1) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → 6 ≤ P.natDegree →
    P.natDegree < Q.natDegree →
    (∃ k ≤ P.natDegree, (P * Q).reverse.coeff k ≠ (P * Q).coeff k) →
    (∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) →
    5 ≤ P.support.card →
    (∃ n, ∃ z : ℂ, aeval z (minpoly ℚ (P.coeff n)) = 0 ∧ z.im ≠ 0) →
    ∀ i, P.coeff i = 0 ∨ P.coeff i = 1

theorem main : H1 → H2 → OMA.R_Green28_green_28_R2_H2_R1.H2 := by
  intro h1 h2 P Q hP hQ hp hq hp0 hq0 h6 hlt hrev hR hsupp hnonreal
  have hp01 : ∀ i, 0 ≤ P.coeff i ∧ P.coeff i ≤ 1 :=
    fun i => ⟨hp i, coeff_le_one_left hp hq hq0 hR i⟩
  have hq01 : ∀ i, 0 ≤ Q.coeff i ∧ Q.coeff i ≤ 1 :=
    fun i => ⟨hq i, coeff_le_one_right hp hq hp0 hR i⟩
  by_cases h4 : P.support.card = 4
  · exact h1 P Q hP hQ hp01 hq01 hp0 hq0 h6 hlt hrev hR h4 hnonreal
  · exact h2 P Q hP hQ hp01 hq01 hp0 hq0 h6 hlt hrev hR (by omega) hnonreal

end OMA.R_Green28_green_28_R2_H2_R1_H2_R1
