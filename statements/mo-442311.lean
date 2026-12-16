import Mathlib.Data.Set.Basic
import Mathlib.Order.WellFounded

/-!
# Weak trichotomy from small violations of choice

Source: https://mathoverflow.net/questions/442311 (Holo)
Credit: @Cameron-Lyons

An affirmative answer using Blass's small violations of choice.
Let A witness SVC. There is one explicit bound B depending only on A
for every family of pairwise incomparable cardinals. Both the injection
and the dual surjection forms of trichotomy hold for any index set not
injecting into B, in particular P(B). This implies the example about
proper classes, by restricting to arbitrarily many ranks. SVC is known
to hold in symmetric extensions of models of choice, including models
where choice fails.

The proof codes the entire disjoint union at once into W times P(A)
for a wellorder W. For each possible row shape, record the order type
of its occurrences in a given member, represented by an initial segment
of W. A coordinatewise nondecrease would give an injection. Within
wellordered parts of the index set we build the Erdos-Rado tree with
colors recording the coordinates of decrease. A color occurs only
finitely often on any one path. This bounds the possible paths even
without a wellordering of the colors. Use excluded middle and collection
of unique values, ordinary principles of ZF.
-/

namespace OMA.S_mo_442311

def EM := ∀ p : Prop, p ∨ ¬p

def UniqueValues := ∀ (I J : Type) (p : I → J → Prop),
  (∀ i, ∃! j, p i j) → ∃ f : I → J, ∀ i, p i (f i)

structure Well {I : Type} (r : I → I → Prop) : Prop where
  irrefl : ∀ i, ¬ r i i
  trans : ∀ {a b c}, r a b → r b c → r a c
  tri : ∀ i j, r i j ∨ i = j ∨ r j i
  least : ∀ S : I → Prop, (∃ i, S i) → ∃ i, S i ∧ ∀ j, S j → ¬ r j i

def WO (I : Type) := ∃ r : I → I → Prop, Well r

def SVC (A : Type) := ∀ Z : Type, Nonempty Z →
  ∃ W : Type, WO W ∧ ∃ u : W → A → Z, ∀ z, ∃ w a, u w a = z

def Embeds (X Y : Type) := ∃ f : X → Y, Function.Injective f
def Dual (X Y : Type) := (X → False) ∨ ∃ f : Y → X, Function.Surjective f

def Trichotomy (I : Type) (le : Type → Type → Prop) :=
  ∀ F : I → Type, ∃ i j, i ≠ j ∧ le (F i) (F j)

abbrev Shape (A : Type) := Set (Set A)
abbrev Label (T : Type) := Set T × Set ℕ
abbrev History (T : Type) := Set (Label T) × Set (Label T × Label T)
abbrev Bound (A : Type) := Set A × History (Shape A)

theorem main :
    EM → UniqueValues → ∀ A : Type, SVC A →
      (∀ (I : Type) (F : I → Type),
        (∀ i j, i ≠ j → ¬ Embeds (F i) (F j)) → Embeds I (Bound A)) ∧
      (∀ I : Type, ¬ Embeds I (Bound A) → Trichotomy I Embeds ∧ Trichotomy I Dual) ∧
      (Trichotomy (Set (Bound A)) Embeds ∧ Trichotomy (Set (Bound A)) Dual) := by
  sorry

end OMA.S_mo_442311
