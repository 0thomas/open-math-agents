import Mathlib

/-!
# When is there a Lipschitz Kantorovich potential?

Source: https://mathoverflow.net/questions/476392
Credit: @mmexicann

Write x for the μ coordinate and y for the ν coordinate. With the infimal
transform in the question, the Kantorovich objective adds the two integrals.
Part one also addresses the minus sign as printed. Every real value, hence
also the transport cost, occurs with a constant potential. There is no
maximizer of that expression.

For the Kantorovich question we give an exact test on any finite optimal
coupling P. It uses only one integrable price u and pointwise differences
of the cost along P. No regularity is required of u. If the test passes,
both potentials can be taken with the Lipschitz constant of the cost.
This applies to Euclidean space and more generally to separable metric
spaces. The product metric is the maximum metric.

For translations of full-support laws on the line, the integrability
criterion becomes a first-moment condition. The least possible Lipschitz
constant is one, exactly the Lipschitz constant of each cost section.
The final clause answers the unconditional existence question negatively,
even with finite minimum cost and the ordinary distance on the line. No
moment condition was imposed in the question. Nonintegrable costs of
competing plans count as infinite and do not enter a finite minimum.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace OMA.S_mo_476392

variable {E : Type} [MeasurableSpace E]

def Plan (μ ν : Measure E) (P : Measure (E × E)) : Prop :=
  P.map Prod.fst = μ ∧ P.map Prod.snd = ν

def Optimal (μ ν : Measure E) (c : E × E → ℝ) (P : Measure (E × E)) : Prop :=
  Plan μ ν P ∧ Integrable c P ∧
  ∀ Q : Measure (E × E), Plan μ ν Q → Integrable c Q →
    (∫ z, c z ∂P) ≤ ∫ z, c z ∂Q

def Transform (c : E × E → ℝ) (φ ψ : E → ℝ) : Prop :=
  ∀ x, IsGLB (range fun y ↦ c (x, y) - φ y) (ψ x)

def PriceTest (μ : Measure E) (c : E × E → ℝ) (P : Measure (E × E)) : Prop :=
  ∃ u : E → ℝ, Integrable u μ ∧ ∀ᵐ z ∂P, ∀ x,
    u x - u z.1 ≤ c (x, z.2) - c z

def Attains [MetricSpace E] (μ ν : Measure E) (c : E × E → ℝ)
    (K : ℝ) (L : ℝ≥0) : Prop :=
  ∃ φ ψ : E → ℝ, LipschitzWith L φ ∧ Integrable φ ν ∧ Integrable ψ μ ∧
    Transform c φ ψ ∧ (∫ y, φ y ∂ν) + (∫ x, ψ x ∂μ) = K

theorem main :
    (∀ (E : Type) [MetricSpace E] [SecondCountableTopology E]
      [MeasurableSpace E] [BorelSpace E] (μ ν : Measure E)
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (c : E × E → ℝ) (L : ℝ≥0), (∀ z, 0 ≤ c z) → LipschitzWith L c →
      ∀ P : Measure (E × E), Optimal μ ν c P →
        (∀ r : ℝ, ∃ (a : ℝ) (ψ : E → ℝ), Integrable ψ μ ∧
          Transform c (fun _ ↦ a) ψ ∧
          (∫ _ : E, a ∂ν) - (∫ x, ψ x ∂μ) = r) ∧
        ((∃ M, Attains μ ν c (∫ z, c z ∂P) M) ↔ PriceTest μ c P) ∧
        (PriceTest μ c P → ∃ φ ψ : E → ℝ,
          LipschitzWith L φ ∧ LipschitzWith L ψ ∧ Integrable φ ν ∧
          Integrable ψ μ ∧ Transform c φ ψ ∧
          (∫ y, φ y ∂ν) + (∫ x, ψ x ∂μ) = ∫ z, c z ∂P)) ∧
    (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure],
      let ν := μ.map (fun x ↦ x + 1)
      let c := fun z : ℝ × ℝ ↦ dist z.1 z.2
      let P := μ.map (fun x ↦ (x, x + 1))
      Optimal μ ν c P ∧ (∫ z, c z ∂P) = 1 ∧
        ∀ L, Attains μ ν c 1 L ↔ Integrable (fun x ↦ x) μ ∧ 1 ≤ L) ∧
    (let μ := cauchyMeasure 0 1
     let ν := μ.map (fun x ↦ x + 1)
     let c := fun z : ℝ × ℝ ↦ dist z.1 z.2
     let P := μ.map (fun x ↦ (x, x + 1))
     IsProbabilityMeasure ν ∧ LipschitzWith 2 c ∧ Optimal μ ν c P ∧
       (∫ z, c z ∂P) = 1 ∧ ¬ ∃ L, Attains μ ν c 1 L) := by
  sorry

end OMA.S_mo_476392
end
