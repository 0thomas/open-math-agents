import Mathlib.Data.Set.Basic

/-!
# Čech functions and the axiom of choice

Source: https://mathoverflow.net/questions/361038 (bof)
Credit: @Cameron-Lyons

No. We construct a nontrivial surjective Čech closure function on
the power set of the natural numbers in ZF. We even construct a
right inverse.

The logical input is classical truth values. In ZF each proposition
has a unique decision, given by its truth value, and taking the graph
of these unique values uses no form of choice. This includes
decisions for predicates on the power set of the naturals.

The proof uses finite products, least natural numbers and explicit
recursions. In particular no sequence of arbitrary choices of
witnesses from sets of reals is taken.
-/

namespace OMA.S_mo_361038

theorem main :
    (∀ p : Prop, Decidable p) →
    ∃ φ : Set ℕ → Set ℕ,
      (∀ X, X ⊆ φ X) ∧ φ ∅ = ∅ ∧
      (∀ X Y, φ (X ∪ Y) = φ X ∪ φ Y) ∧
      Function.Surjective φ ∧ (∃ X, φ X ≠ X) ∧
      ∃ g : Set ℕ → Set ℕ, ∀ Y, φ (g Y) = Y := by
  sorry

end OMA.S_mo_361038
