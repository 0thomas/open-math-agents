import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.Bialgebra.Basic

/-!
# A crossed product of two tensor algebras

Source: https://mathoverflow.net/questions/242143
Credit: @yuanli19960805
The left matrix convention for the positive answer also occurs in
@kent234535's proposed statement https://github.com/lefttosolve2/open-math-agents/pull/258493.
Marco Farinati discusses the right comodule in https://mathoverflow.net/a/332390.

Fix a finite basis I of V over R. The tensor algebras on V and V* ⊗ V
have word bases on I and I × I respectively. A basis indexed by pairs
of words, given by their ordered products, exhibits the desired underlying
tensor product and both embeddings, including when the basis is empty.
We ask for an actual Mathlib bialgebra. We also test the formulas of the
question separately. In the notation eᵢⱼ = vᵢ* ⊗ vⱼ they use a different
crossing and put the coefficients of a right coaction into the left tensor
factor. With those formulas even multiplicativity fails in dimension ≥ 2.
-/

namespace OMA.S_mo_242143

open scoped TensorProduct

abbrev Words (I : Type) := List I × List (I × I)

/-- Ordered products first in the vector generators and then in the matrix generators. -/
def normal {I A : Type} [Monoid A] (x : I → A) (e : I → I → A) (w : Words I) : A :=
  (w.1.map x).prod * (w.2.map (Function.uncurry e)).prod

/-- A matrix crossed product with a compatible left coaction exists over every
commutative ring. The formulas with the original indices are incompatible over
every nonzero base as soon as there are two distinct basis vectors. -/
theorem main :
    ∀ (R I : Type) [CommRing R] [Fintype I] [DecidableEq I],
    (∃ (A : Type) (_ : Ring A) (_ : Bialgebra R A)
       (b : Module.Basis (Words I) R A) (x : I → A) (e : I → I → A),
      (∀ w, b w = normal x e w) ∧
      (∀ i j r, e i j * x r = x i * e r j) ∧
      (∀ i j, Coalgebra.comul (R := R) (e i j) =
        ∑ k, e i k ⊗ₜ[R] e k j) ∧
      (∀ i j, Coalgebra.counit (R := R) (e i j) = if i = j then 1 else 0) ∧
      (∀ i, Coalgebra.comul (R := R) (x i) =
        x i ⊗ₜ[R] (1 : A) + ∑ k, e i k ⊗ₜ[R] x k) ∧
      (∀ i, Coalgebra.counit (R := R) (x i) = 0) ∧
      (Nontrivial R → ∀ i j r, i ≠ r → e i j * x r ≠ x r * e i j)) ∧
    (Nontrivial R → Nontrivial I →
      ∀ (A : Type) [Ring A] [Bialgebra R A]
        (b : Module.Basis (Words I) R A) (x : I → A) (e : I → I → A),
      (∀ w, b w = normal x e w) →
      (∀ i j r, e i j * x r = if i = r then ∑ k, x k * e k j else 0) →
      (∀ i j, Coalgebra.comul (R := R) (e i j) =
        ∑ k, e i k ⊗ₜ[R] e k j) →
      (∀ i, Coalgebra.comul (R := R) (x i) =
        x i ⊗ₜ[R] (1 : A) + ∑ k, e k i ⊗ₜ[R] x k) →
      False) := by
  sorry

end OMA.S_mo_242143
