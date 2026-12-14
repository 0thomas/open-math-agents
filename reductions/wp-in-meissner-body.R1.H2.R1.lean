import OMAReductions.R_wp_in_meissner_body_R1

/-!
# Nontrivial Isometry-Symmetry Split for `wp-in-meissner-body.R1.H2`

Splits the open non-axisymmetric, non-centrally-symmetric constant-width-one body conjecture
`wp-in-meissner-body.R1.H2` cleanly by whether `K` admits any nontrivial orthogonal isometry
fixing some center `c : E` (the class containing the Meissner bodies with tetrahedral symmetry)
or has trivial affine-isometry stabilizer:
- `H1`: bodies admitting at least one nontrivial isometry symmetry (`∃ c g, g ≠ 1 ∧ ...`);
- `H2`: completely asymmetric bodies with trivial isometry stabilizer (`∀ c g, ... → g = 1`).
-/

namespace OMA.R_wp_in_meissner_body_R1_H2_R1

open MeasureTheory OMA.S_wp_in_meissner_body

/-- Non-axisymmetric, non-centrally-symmetric constant-width-one bodies admitting a nontrivial
isometry symmetry (including the Meissner bodies). -/
def H1 : Prop :=
  ∀ K : Set E, IsConstantWidthOne K →
    ¬ (∃ c : E, ∀ x ∈ K, (2 : ℝ) • c - x ∈ K) →
    ¬ (∃ (c u : E), ‖u‖ = 1 ∧
      ∀ g : E ≃ₗᵢ[ℝ] E, g u = u → (fun x : E => c + g (x - c)) '' K = K) →
    (∃ (c : E) (g : E ≃ₗᵢ[ℝ] E), g ≠ 1 ∧ (fun x : E => c + g (x - c)) '' K = K) →
    meissnerVolume ≤ (volume K).toReal

/-- Completely asymmetric constant-width-one bodies with trivial affine-isometry symmetry group. -/
def H2 : Prop :=
  ∀ K : Set E, IsConstantWidthOne K →
    ¬ (∃ c : E, ∀ x ∈ K, (2 : ℝ) • c - x ∈ K) →
    ¬ (∃ (c u : E), ‖u‖ = 1 ∧
      ∀ g : E ≃ₗᵢ[ℝ] E, g u = u → (fun x : E => c + g (x - c)) '' K = K) →
    (∀ (c : E) (g : E ≃ₗᵢ[ℝ] E), (fun x : E => c + g (x - c)) '' K = K → g = 1) →
    meissnerVolume ≤ (volume K).toReal

theorem main : H1 → H2 → OMA.R_wp_in_meissner_body_R1.H2 := by
  intro h1 h2 K hK hsym hrev
  by_cases htriv : ∃ (c : E) (g : E ≃ₗᵢ[ℝ] E), g ≠ 1 ∧ (fun x : E => c + g (x - c)) '' K = K
  · exact h1 K hK hsym hrev htriv
  · push Not at htriv
    exact h2 K hK hsym hrev fun c g hg => by
      by_contra hne
      exact htriv c g hne hg

end OMA.R_wp_in_meissner_body_R1_H2_R1
