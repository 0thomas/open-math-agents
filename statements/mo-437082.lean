import Mathlib.Data.Set.Basic
import Mathlib.Data.Nat.Pairing

/-!
# On the division paradox

Source: https://mathoverflow.net/questions/437082 (Andrés E. Caicedo)
Credit: @Cameron-Lyons

No. Under determinacy in L(R), even P(R), the example asked
about explicitly, has no partition into strictly more pieces
than elements. In fact every quotient injects into P(R).

R is Baire space. A strategy is coded by a real and takes the
opponent's visible finite history as input. AD quantifies over
all payoffs on the pair of streams. Rows is the consequence of
V=L(R) that P(R) can be enumerated by a wellorder times R.
The accompanying proof explains the L(R) coding. We need
neither a bound on the length of this enumeration nor a
wellordered choice of Wadge-complete sets.

All partitions are represented by surjections onto their sets
of parts. The conclusion also treats equivalence relations.
The final equivalences are for AD alone. Cutoff describes
Theta by the defining Lindenbaum property. We prove directly
that Theta is an image of P(R), using codes of prewellorders,
and that P(R) has no paradoxical partition exactly when
Theta injects into P(R).

The direction from Rows to the bound on quotients works even
without AD. See Trevor Wilson, https://mathoverflow.net/a/103118,
for the earlier argument behind this direction.

Use excluded middle and collection of uniquely specified values
as function graphs, both valid in ZF.
-/

namespace OMA.S_mo_437082

abbrev R := ℕ → ℕ
abbrev X := Set R

def hist (x : R) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.pair (hist x n) (x n) + 1

def first (s y : R) : R := fun n => s (hist y n)
def second (t x : R) : R := fun n => t (hist x (n+1))

def AD : Prop := ∀ P : R → R → Prop,
  (∃ s, ∀ y, P (first s y) y) ∨ (∃ t, ∀ x, ¬ P x (second t x))

structure Well {I : Type} (r : I → I → Prop) : Prop where
  irrefl : ∀ i, ¬ r i i
  trans : ∀ {a b c}, r a b → r b c → r a c
  tri : ∀ i j, r i j ∨ i = j ∨ r j i
  least : ∀ S : I → Prop, (∃ i, S i) → ∃ i, S i ∧ ∀ j, S j → ¬ r j i

def WO (I : Type) := ∃ r : I → I → Prop, Well r

def Rows := ∃ I : Type, WO I ∧ ∃ u : I → R → X, ∀ A, ∃ i s, u i s = A

def UniqueValues := ∀ (I J : Type) (p : I → J → Prop),
  (∀ i, ∃! j, p i j) → ∃ f : I → J, ∀ i, p i (f i)

def Embeds (A B : Type) := ∃ f : A → B, Function.Injective f

def Paradox (A : Type) :=
  ∃ E : Setoid A, Embeds A (Quotient E) ∧ ¬ Embeds (Quotient E) A

def ImageOf (A B : Type) := ∃ f : A → B, Function.Surjective f

def Cutoff (I : Type) := Nonempty I ∧ ¬ ImageOf R I ∧
  ∃ r : I → I → Prop, Well r ∧
    ∀ i, ∃ g : R → I, ∀ j, r j i → ∃ z, g z = j

theorem main :
    (∀ p : Prop, p ∨ ¬p) → UniqueValues →
    (Rows → ∀ (Y : Type) (f : X → Y), Function.Surjective f → Embeds Y X) ∧
    (AD → Rows → Embeds R X ∧ ¬ WO X ∧ ¬ Paradox X) ∧
    ∀ I : Type, Cutoff I →
      ImageOf X I ∧ (¬ Paradox X → Embeds I X) ∧
      (AD → (Embeds I X ↔ Rows) ∧ (Rows ↔ ¬ Paradox X)) := by
  sorry

end OMA.S_mo_437082
