import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# On submodules of vector fields

Source: https://mathoverflow.net/questions/360367
Credit: @yuanli19960805

We give a local answer, so work in an arbitrary finite-dimensional real
coordinate space. The frame criterion applies even to continuous families
over any base space. A smooth module determines a smooth singular distribution
generated pointwise by its members. Membership in the module need not be
recoverable from the distribution, and differential forms can lose even the
pointwise distribution. In the pairing statement one may take any form of
any degree, since neither alternation nor smoothness is needed for the identity.

Two modules on the plane illustrate the obstructions. The fields vanishing at
the origin are bracket closed but have no commuting family of local generators
there, even allowing infinitely many generators. Fields horizontal at the
origin have the very same vanishing ideal of positive-degree forms, namely
zero, but fail involutivity and have no integral curve through the singular
point with the required tangent spaces. In particular the differential ideal
condition alone is insufficient. Exact one-forms cannot cut out either
distribution near the origin.
-/

namespace OMA.S_mo_360367
open Filter Topology Set
open scoped ContDiff
noncomputable section

variable {B E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def fiber (M : Submodule ℝ (B → E)) (p : B) : Submodule ℝ E :=
  M.map (LinearMap.proj p)

def FrameAt [TopologicalSpace B] (M : Submodule ℝ (B → E)) (p : B) (k : ℕ) : Prop :=
  ∃ V : Fin k → B → E, (∀ i, V i ∈ M) ∧
    ∀ᶠ y in 𝓝 p, LinearIndependent ℝ (fun i => V i y) ∧
      Submodule.span ℝ (range fun i => V i y) = fiber M y

abbrev P := ℝ × ℝ

/-- Smooth fields satisfying a pointwise condition at zero. -/
def atZero (W : Submodule ℝ P) : Submodule ℝ (P → P) where
  carrier := {X | ContDiff ℝ ∞ X ∧ X 0 ∈ W}
  zero_mem' := ⟨contDiff_const, W.zero_mem⟩
  add_mem' := fun h k => ⟨h.1.add k.1, W.add_mem h.2 k.2⟩
  smul_mem' := fun c _ h => ⟨contDiff_const.smul h.1, W.smul_mem c h.2⟩

def horizontal : Submodule ℝ P := LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)

def Involutive (M : Submodule ℝ (P → P)) : Prop :=
  ∀ X ∈ M, ∀ Y ∈ M, VectorField.lieBracket ℝ X Y ∈ M

/-- Generation as germs by an arbitrary family with pairwise commuting germs.
All smoothness hypotheses on the local sections are only at the base point. -/
def CommutingGerms (M : Submodule ℝ (P → P)) : Prop :=
  ∃ (ι : Type) (X : ι → P → P),
    (∀ i, ContDiffAt ℝ ∞ (X i) 0 ∧ X i 0 ∈ fiber M 0) ∧
    (∀ i j, VectorField.lieBracket ℝ (X i) (X j) =ᶠ[𝓝 0] 0) ∧
    ∀ Y ∈ M, ∃ (s : Finset ι) (a : ι → P → ℝ), (∀ i ∈ s, ContDiffAt ℝ ∞ (a i) 0) ∧
      Y =ᶠ[𝓝 0] fun x => ∑ i ∈ s, a i x • X i x

def IntegralCurve (M : Submodule ℝ (P → P)) : Prop :=
  ∃ c : ℝ → P, c 0 = 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ c t ∧
    range (fderiv ℝ c t) = (fiber M (c t) : Set P)

def SmoothModule (M : Submodule ℝ (P → P)) : Prop :=
  (∀ X ∈ M, ContDiff ℝ ∞ X) ∧
  (∀ (a : P → ℝ), ContDiff ℝ ∞ a → ∀ X ∈ M, (fun x => a x • X x) ∈ M)

theorem main :
    (∀ (B E : Type*) [TopologicalSpace B] [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] (M : Submodule ℝ (B → E)), (∀ X ∈ M, Continuous X) →
      ∀ p k, FrameAt M p k ↔ ∀ᶠ y in 𝓝 p, Module.finrank ℝ (fiber M y) = k) ∧
    (∀ (B E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (M : Submodule ℝ (B → E))
      (n : ℕ) (w : B → (Fin n → E) → ℝ),
      (∀ X : Fin n → B → E, (∀ i, X i ∈ M) → ∀ p, w p (fun i => X i p) = 0) ↔
      (∀ p (v : Fin n → E), (∀ i, v i ∈ fiber M p) → w p v = 0)) ∧
    (∃ N : Submodule ℝ (P → P), SmoothModule N ∧ N < atZero ⊥ ∧
      ∀ x, fiber N x = fiber (atZero ⊥) x) ∧
    (∀ W : Submodule ℝ P, SmoothModule (atZero W) ∧ fiber (atZero W) 0 = W ∧
      (∀ x ≠ 0, fiber (atZero W) x = ⊤) ∧
      ∀ (n : ℕ) (w : P → (Fin n → P) → ℝ),
        (∀ v, ContinuousAt (fun x => w x v) 0) →
        (∀ᶠ x in 𝓝 (0 : P), ∀ v, (∀ i, v i ∈ fiber (atZero W) x) → w x v = 0) →
        ∀ v, w 0 v = 0) ∧
    Involutive (atZero ⊥) ∧ ¬ CommutingGerms (atZero ⊥) ∧
    ¬ Involutive (atZero horizontal) ∧ ¬ IntegralCurve (atZero horizontal) := by
  sorry

end
end OMA.S_mo_360367
