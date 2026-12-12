import Mathlib

/-!
# Zeros and maximum of a Gaussian field sampled along its gradient flow

Source: https://mathoverflow.net/questions/372292
Credit: @MMexicann

We give a regularized Kac–Rice formula without any joint density assumption.
The integral uses the Cauchy approximation to the delta mass at zero, with
inverse width n. Each zero at an endpoint contributes an extra half. The
limit gives the probability of hitting zero, hence the expected count when
the event of a whole interval of zeros is null. Otherwise the expected count
is infinite. This distinction matters even for smooth Gaussian fields.

The endpoint test in the quadratic example in the MathOverflow answer
motivates the hit event. Here it applies to arbitrary regular gradient
flows. In fact only the one-point law at the deterministic starting point
is needed for the Gaussian assertion. We use the usual finite linear
combination definition of a centered Gaussian field. The initial point
belongs to the field domain, reading m and n in the question as the same
dimension. The regularity assumptions are continuous sample gradients,
classical paths and measurable observations at each fixed time.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace OMA.S_mo_372292

noncomputable section

variable {Ω : Type*}

abbrev Domain (m : ℕ) := EuclideanSpace ℝ (Fin m)

def hit (T : ℝ) (u : Ω → ℝ → ℝ) : Set Ω :=
  {ω | 0 ≤ u ω 0 ∧ u ω T ≤ 0}

def zeros (T : ℝ) (f : ℝ → ℝ) : Set ℝ :=
  {t | t ∈ Icc 0 T ∧ f t = 0}

def plateau (T : ℝ) (u : Ω → ℝ → ℝ) : Set Ω :=
  {ω | (zeros T (u ω)).Infinite}

def rice (T : ℝ) (f speed : ℝ → ℝ) (n : ℕ) : ℝ :=
  (∫ t in (0 : ℝ)..T, ((n : ℝ) / Real.pi) * speed t ^ 2 / (1 + (n * f t) ^ 2)) +
    (if f 0 = 0 then 1 / 2 else 0) + (if f T = 0 then 1 / 2 else 0)

theorem main : ∀ [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : ℝ) (m : ℕ) (x₀ : Domain m) (g : Ω → Domain m → ℝ)
    (G : Ω → Domain m → Domain m) (X : Ω → ℝ → Domain m),
    0 ≤ T →
    (∀ ω, X ω 0 = x₀) →
    (∀ ω x, HasGradientAt (g ω) (G ω x) x) →
    (∀ ω, Continuous (G ω)) →
    (∀ ω t, t ∈ Icc 0 T →
      HasDerivWithinAt (X ω) (-G ω (X ω t)) (Icc 0 T) t) →
    (∀ t, t ∈ Icc 0 T → Measurable (fun ω => g ω (X ω t))) →
    (∀ k : ℕ, ∀ (x : Fin k → Domain m) (c : Fin k → ℝ),
      ∃ v : ℝ≥0, HasLaw (fun ω => ∑ i, c i * g ω (x i)) (gaussianReal 0 v) P) →
    let u := fun ω t => g ω (X ω t)
    let M := fun ω => sSup (u ω '' Icc 0 T)
    MeasurableSet (plateau T u) ∧
    (∫⁻ ω, (zeros T (u ω)).encard.toENNReal ∂P) =
      P (hit T u) + ⊤ * P (plateau T u) ∧
    Tendsto (fun n => ∫ ω, rice T (u ω) (fun t => ‖G ω (X ω t)‖) n ∂P)
      atTop (𝓝 (P.real (hit T u))) ∧
    (∀ ω, M ω = g ω x₀) ∧
    ∃ v : ℝ≥0, HasLaw (fun ω => g ω x₀) (gaussianReal 0 v) P ∧
      HasLaw M (gaussianReal 0 v) P ∧
    ∀ r : ℝ, 0 ≤ r → P.real {ω | r ≤ M ω} ≤ Real.exp (-r ^ 2 / (2 * v)) := by
  sorry

end

end OMA.S_mo_372292
