import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Confusing definition of homogeneous Sobolev norm of order -1

Source: https://mathoverflow.net/questions/389625
Credit: @yuanli19960805

The question proposes an equality for arbitrary subsets of Euclidean space and asks
whether L² hypotheses are needed. Dimension one already gives a negative answer.
We use the printed frequency domain and also cover the full-frequency interpretation
with the signed density extended by zero. We use the angular-frequency kernel exp(-iξx).
The comparison is between squares, so no square roots are needed.

The signed density is the indicator of [10,11] minus that of [12,13]. It is the
difference of two strictly positive L¹ and L² densities of equal mass, by adding 1
to both indicators. On (9,14), the C¹ test x/3 has squared gradient norm 5/9 and
pairing -2/3. The printed frequency integral is at most 20/81. Removing the single
point 23/2 leaves the transform unchanged. On this open set the dual values are
unbounded, although the full-line Fourier integral is finite. Both counterexamples
use only L² test functions.

The theorem also proves the necessary zero-mass condition from constant tests,
as noted in the MathOverflow discussion. It shows why square integrability is
not intrinsic to the test class or to both terms in a density decomposition.
Constant tests on the line need not be L². Adding the same nonnegative L¹ spike
to both nonnegative densities preserves their difference while destroying L²
membership of each. This does not preclude using Plancherel under appropriate
whole-space assumptions.

The disconnected-set idea is related to the earlier desk plan #2381052 by
@PianothShaveck. Here both examples use the same elementary density, and the
frequency estimates use only the boundedness and first-order cancellation of
the two interval integrals.
-/

namespace OMA.S_mo_389625

open MeasureTheory Set

/-- C¹ tests of homogeneous seminorm at most one with an integrable pairing.
No constant modes are removed. -/
def Test (D : Set ℝ) (ρ h : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 h D ∧ IntegrableOn (fun x => deriv h x ^ 2) D ∧
    (∫ x in D, deriv h x ^ 2) ≤ 1 ∧ IntegrableOn (fun x => ρ x * h x) D

noncomputable def pairing (D : Set ℝ) (ρ h : ℝ → ℝ) : ℝ := ∫ x in D, ρ x * h x

/-- A zero-mass signed density written as a difference of positive L¹ ∩ L² densities. -/
def Data (D : Set ℝ) (ρ : ℝ → ℝ) : Prop :=
  IntegrableOn ρ D ∧ (∫ x in D, ρ x) = 0 ∧
  ∃ f g : ℝ → ℝ, (∀ x ∈ D, 0 < f x ∧ 0 < g x ∧ ρ x = f x - g x) ∧
    IntegrableOn f D ∧ IntegrableOn g D ∧
    IntegrableOn (fun x => f x ^ 2) D ∧ IntegrableOn (fun x => g x ^ 2) D ∧
    (∫ x in D, f x) = ∫ x in D, g x

noncomputable def wave (ξ x : ℝ) : ℂ := Complex.exp (((-ξ * x : ℝ) : ℂ) * Complex.I)

/-- Fourier transform of the zero extension, with angular frequency ξ. -/
noncomputable def transform (D : Set ℝ) (ρ : ℝ → ℝ) (ξ : ℝ) : ℂ :=
  ∫ x in D, ρ x • wave ξ x

noncomputable def weight (D : Set ℝ) (ρ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ‖transform D ρ ξ‖ ^ 2 / ξ ^ 2

def interval : Set ℝ := Ioo 9 14

def punctured : Set ℝ := interval \ {23 / 2}

theorem main :
    (∀ (D : Set ℝ) (ρ : ℝ → ℝ), IntegrableOn ρ D →
      (∃ C : ℝ, ∀ h, Test D ρ h → |pairing D ρ h| ≤ C) →
        (∫ x in D, ρ x) = 0) ∧
    (∀ ρ : ℝ → ℝ, Integrable ρ → ∃ h, Test univ ρ h ∧ ¬ Integrable (fun x => h x ^ 2)) ∧
    (∀ f g : ℝ → ℝ, Integrable f → Integrable g → (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
      ∃ F G : ℝ → ℝ, Integrable F ∧ Integrable G ∧
        (∀ x, 0 ≤ F x ∧ 0 ≤ G x ∧ F x - G x = f x - g x) ∧
        ¬ Integrable (fun x => F x ^ 2) ∧ ¬ Integrable (fun x => G x ^ 2)) ∧
    (∃ ρ : ℝ → ℝ, Data interval ρ ∧ Data punctured ρ ∧
      transform interval ρ = transform punctured ρ ∧
      Integrable (weight interval ρ) ∧ Integrable (weight punctured ρ) ∧
      (∃ h, Test interval ρ h ∧ IntegrableOn (fun x => h x ^ 2) interval ∧
        (∫ ξ in interval, weight interval ρ ξ) < pairing interval ρ h ^ 2) ∧
      (∀ C : ℝ, ∃ h, Test punctured ρ h ∧ IntegrableOn (fun x => h x ^ 2) punctured ∧
        C < |pairing punctured ρ h|)) := by
  sorry

end OMA.S_mo_389625
