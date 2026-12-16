import Mathlib.ModelTheory.Semantics
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases

/-!
# Uniformly choosing models of complete theories

Source: https://mathoverflow.net/questions/356801 (James E Hanson)
Credit: @Cameron-Lyons

Question 1: independent. In L use its canonical well-order.
There is also a model with no selector even with a set parameter.
Question 2: no for the formula without new parameters in the question.
A single definable E0 class of generators can give a definable model
selector even in the presence of a definable pair without definable
members.

First construction. The complete theory used in the obstruction is
that of a directed four-cycle with two named alternating colors.
Use an unordered pair of objects as the names of the two predicates.
Interchanging the labels preserves the theory by a one-step rotation.
Every model is a four-cycle of this form, by its finite diagram
including an assertion that the four vertices exhaust the universe.

Over a fresh Cohen block take the Stone space X of the forcing
algebra. Act by flips of sets of coordinates. The unordered pair is
invariant, with every singleton flip exchanging the two labels.
Any uniformly defined model would be invariant. In a chosen forcing
enumeration of its four elements the transports are permutations of
the standard cycle. They preserve the arrows, exchange the colors
for singleton flips, square to one over a double flip and commute
over each square of commuting flips. Each transport table depends
on few coordinates, since only finitely many Boolean values need
be decided. The first result rules out these data. The free set
needed for this is proved here, with K of size mu-plus-plus,
all its proper initial segments of size at most mu-plus = #C.

Second construction. Take an E0 class of binary sequences. Index copies
of a fixed isomorphism type by a sequence in the class and a natural
number. Each edge erases one more initial bit. Each index supplies
its own well-order of the universe, so the copy there and the
isomorphism to the next copy may be specified locally. For complete
theories use special models on the same ordinal. No global origin
is chosen. The set of all compatible sections carries a unique
pointwise first-order structure, and evaluation at any index is an
isomorphism. All function and relation symbols, including nullary
ones, are allowed.

The accompanying proof gives the forcing and definability arguments
using these results, including the external set-theoretic background
for the two models.
-/

namespace OMA.S_mo_356801

open Cardinal

abbrev Square := Bool × Bool

def tick (a : Square) : Square := if a.1 then (false,!a.2) else (true,a.2)

structure Flips (K X : Type) where
  act : Set K → X → X
  empty : ∀ x, act ∅ x = x
  twice : ∀ i x, act {i} (act {i} x) = x
  commute : ∀ i J x, act {i} (act J x) = act J (act {i} x)

variable {K X : Type}

def sameOn (D J H : Set K) := ∀ i ∈ D, i ∈ J ↔ i ∈ H

structure Transport (F : Flips K X) (μ : Cardinal.{0}) where
  move : Set K → X → Equiv.Perm Square
  edge : ∀ J x a, move J x (tick a) = tick (move J x a)
  odd : ∀ i x a, (move {i} x a).1 = !(a.1)
  twice : ∀ i x a, move {i} (F.act {i} x) (move {i} x a) = a
  square : ∀ i J x a, move J (F.act {i} x) (move {i} x a) =
    move {i} (F.act J x) (move J x a)
  small : ∀ J, ∃ D : Set K, #D ≤ μ ∧ ∀ H H', sameOn D H H' → ∀ x,
    move J (F.act H x) = move J (F.act H' x)

abbrev Ray := ℕ → Bool

def E0 (x y : Ray) : Prop := ∃ n : ℕ, ∀ k ≥ n, x k = y k

structure Base where
  S : Set Ray
  inhabited : S.Nonempty
  classOf : ∀ x ∈ S, ∀ y, y ∈ S ↔ E0 x y

abbrev Index (B : Base) := ℕ × B.S

def clear (n : ℕ) (x : Ray) : Ray := fun k => if k < n then false else x k

def next (B : Base) (i : Index B) : Index B :=
  (i.1+1,⟨clear (i.1+1) i.2.val,(B.classOf _ i.2.property _).mpr
    ⟨i.1+1,fun _ h => (if_neg (not_lt.mpr h)).symm⟩⟩)

open FirstOrder

variable {B : Base} {L : Language.{0,0}} {D : Type}

structure Copies (B : Base) (L : Language.{0,0}) (D : Type) where
  localModel : Index B → L.Structure D
  along : ∀ i, @Language.Equiv L D D (localModel i) (localModel (next B i))

def Sections (A : Copies B L D) :=
  {u : Index B → D // ∀ i, u (next B i) = A.along i (u i)}

def point (A : Copies B L D) (i : Index B) (u : Sections A) := u.val i

def Correct (A : Copies B L D) (M : L.Structure (Sections A)) :=
  ∀ i, ∃ e : @Language.Equiv L (Sections A) D M (A.localModel i),
    ∀ u, e u = point A i u

def models {E : Type} (M : L.Structure E) (T : L.Theory) :=
  @Language.Theory.Model L E M T

theorem main :
    (∀ (K C X : Type) [LinearOrder K] [WellFoundedLT K] [Nonempty X]
      (μ : Cardinal.{0}), ℵ₀ ≤ μ → μ < #C → #C < #K → (∀ i : K, #(Set.Iio i) ≤ #C) →
      ∀ F : Flips K X, IsEmpty (Transport F μ)) ∧
    ∀ (B : Base) (L : Language.{0,0}) (D : Type) (A : Copies B L D),
      (∀ i, Function.Bijective (point A i)) ∧
      ∃! M : L.Structure (Sections A), Correct A M ∧
        ∀ T : L.Theory, (∀ i, models (A.localModel i) T) → models M T := by
  sorry

end OMA.S_mo_356801
