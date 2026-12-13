import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.Prod
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# A random least-squares problem on a fixed Euclidean ball

Source: https://mathoverflow.net/questions/393815
Question by dohmatob on MathOverflow, CC BY-SA.
Credit: @yuanli19960805

The post uses a fixed radius r ≥ 0 and variance 1/d for each matrix entry.
We use its stated independent uniform ±1 responses. The requested limiting
value is expressed by convergence in probability along any dimensions tending
to infinity with aspect ratio tending to any fixed positive finite γ.
The proof uses positive moments of the zero-temperature partition function.
-/

namespace OMA.S_mo_393815

/-- A matrix indexed by row and column. -/
abbrev DataMatrix (n d : ℕ) := (Fin n × Fin d) → ℝ

/-- The two values of one Rademacher spin. -/
noncomputable def spin (b : Bool) : ℝ := if b then 1 else -1

/-- The squared Euclidean norm of Xw − y. -/
noncomputable def loss {n d : ℕ} (X : DataMatrix n d) (y : Fin n → Bool)
    (w : Fin d → ℝ) : ℝ :=
  ∑ i, ((∑ j, X (i,j) * w j) - spin (y i)) ^ 2

/-- Minimum residual energy on the closed Euclidean ball of radius r. -/
noncomputable def energy {n d : ℕ} (r : ℝ) (X : DataMatrix n d) (y : Fin n → Bool) : ℝ :=
  sInf (loss X y '' {w : Fin d → ℝ | ∑ j, w j ^ 2 ≤ r ^ 2})

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal

/-- All nd entries are independent centered real Gaussians of variance 1/d. -/
noncomputable def matrixLaw (n d : ℕ) : Measure (DataMatrix n d) :=
  Measure.pi fun _ : Fin n × Fin d => gaussianReal 0 (d : ℝ≥0)⁻¹

/-- Joint tail probability. Averaging the Gaussian probabilities over all spin
vectors gives independent uniform signs independent of X. -/
noncomputable def errorProbability (r ε : ℝ) (n d : ℕ) : ℝ :=
  (∑ y : Fin n → Bool, (matrixLaw n d).real
    {X | ε ≤ |energy r X y / (n : ℝ) - 1|}) / (Fintype.card (Fin n → Bool) : ℝ)

/-- At every fixed ball radius, the normalized ground state energy tends to one
in probability in the proportional regime. -/
theorem main :
    ∀ r γ : ℝ, 0 ≤ r → 0 < γ → ∀ n d : ℕ → ℕ,
      (∀ k, 0 < n k) → (∀ k, 0 < d k) →
      Tendsto n atTop atTop → Tendsto d atTop atTop →
      Tendsto (fun k => (n k : ℝ) / (d k : ℝ)) atTop (nhds γ) →
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun k => errorProbability r ε (n k) (d k)) atTop (nhds 0) := by
  sorry

end OMA.S_mo_393815
