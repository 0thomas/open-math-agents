import Mathlib.Data.Nat.Basic

/-!
# Ultrafilters on the poset of dense sets

Source: https://mathoverflow.net/questions/249885 (Will Brian)

A sufficient combinatorial criterion, including the motivating example.
Consider the inclusion order on sets meeting every member of a countable
family of nonempty tests. Each test must be refinable to avoid any one
point. On the real line use the nonempty bounded rational open intervals.

In ZF, if the underlying set is a countable union of countable sets, a
maximal filter on this poset yields a two-colouring of subsets of the
naturals that reverses on eventual complements. The first conclusion is local. If
such a colouring is unavailable, every natural-valued map is bounded on
some smaller intersection of a filter member with a test.

In a symmetric collapse model the reals are a countable union of countable
sets and no such colouring exists. Conversely Zorn's lemma gives a maximal
filter in ZFC. The relative consistency argument and the real-line
specialization are given in the accompanying text. The formal theorem is
the general combinatorial implication, with classical logic explicit.
-/

namespace OMA.S_mo_249885

abbrev Pred (X : Type) := X → Prop
abbrev Family (X : Type) := Pred X → Prop

def Sub {X : Type} (A B : Pred X) : Prop := ∀ x, A x → B x

def Tests {X : Type} (B : ℕ → Pred X) : Prop :=
  (∀ i, ∃ x, B i x) ∧ ∀ i x, ∃ j, Sub (B j) (B i) ∧ ¬ B j x

def Dense {X : Type} (B : ℕ → Pred X) (A : Pred X) : Prop :=
  ∀ i, ∃ x, A x ∧ B i x

/-- Nonempty upward closed downward directed subset of the poset. -/
structure PosetFilter {X : Type} (B : ℕ → Pred X) (U : Family X) : Prop where
  inhabited : ∃ A, U A
  members : ∀ A, U A → Dense B A
  up : ∀ A C, U A → Dense B C → Sub A C → U C
  directed : ∀ A C, U A → U C → ∃ D, U D ∧ Sub D A ∧ Sub D C

def Ultra {X : Type} (B : ℕ → Pred X) (U : Family X) : Prop :=
  PosetFilter B U ∧ ∀ V, PosetFilter B V → Sub U V → Sub V U

/-- A countable cover by countable sets, given in increasing form.
No sequence of enumerations of the pieces is assumed. -/
def Layered (X : Type) : Prop :=
  ∃ r : X → ℕ, ∀ n, ∃ e : X → ℕ, ∀ x y, r x < n → r y < n → e x = e y → x = y

def Opposite (a b : Pred ℕ) : Prop :=
  ∃ N, ∀ k, N ≤ k → (a k ↔ ¬ b k)

def Colouring : Prop :=
  ∃ C : Pred (Pred ℕ), ∀ a b, Opposite a b → (C a ↔ ¬ C b)

def LocalBounds {X : Type} (B : ℕ → Pred X) (U : Family X) : Prop :=
  ∀ (r : X → ℕ) (F : Pred X), U F → ∀ i,
    ∃ (n j : ℕ) (G : Pred X), U G ∧
      ∀ x, G x → B j x → F x ∧ B i x ∧ r x < n

theorem main :
    (∀ p : Prop, p ∨ ¬ p) →
    ∀ (X : Type) (B : ℕ → Pred X) (U : Family X), Ultra B U →
      (¬ Colouring → LocalBounds B U) ∧
      (Tests B → Layered X → Colouring) := by
  sorry

end OMA.S_mo_249885
