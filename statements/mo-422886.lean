import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Nat.GCD.Basic

/-!
# Can field automorphisms act on projective space without a basis?

Source: https://mathoverflow.net/questions/422886 (THC)
Credit: @Cameron-Lyons

The answer in ZF is negative in general. Even an injective map of points
acting on every projective line with the prescribed companion automorphism
would choose from a certain countable family of cyclic torsors.

Take K to be the countable field of algebraic numbers with conjugation σ.
For X i use cyclic torsors of distinct odd prime orders p i. The ratio of
two elements is the root of unity corresponding to the unique rotation
taking the second to the first. These ratios require no choice of origins.
The product of the resulting one-dimensional spaces is given explicitly
below. Each ray is represented by the subspace through the origin.
The function F matters only on rays of nonzero vectors.

The conclusion is a selector written as its graph. The proof of the
reduction uses no choice, with excluded middle supplied explicitly.
For the standard metatheoretic step, a family of disjoint cycles of
these orders with no selector exists in a permutation model with
independent rotations and finite supports. Transfer the cycles and
their rotations to ZF by the Jech–Sochor embedding theorem.
-/

namespace OMA.S_mo_422886

variable {K : Type} [Field K]

structure Cycles (σ : K ≃+* K) (X : ℕ → Type) where
  inhabited : ∀ i, Nonempty (X i)
  p : ℕ → ℕ
  odd : ∀ i, Nat.Coprime (p i) 2
  separate : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)
  ratio : ∀ i, X i → X i → K
  diagonal : ∀ i x, ratio i x x = 1
  faithful : ∀ i x y, ratio i x y = 1 → x = y
  compose : ∀ i x y z, ratio i x y * ratio i y z = ratio i x z
  roots : ∀ i x y, ratio i x y ^ p i = 1
  invert : ∀ i x y, σ (ratio i x y) * ratio i x y = 1

variable {σ : K ≃+* K} {X : ℕ → Type}

/-- Values in the i-th factor are coordinates relative to the different
possible origins in X i. -/
def Space (C : Cycles σ X) : Submodule K ((i : ℕ) → X i → K) where
  carrier := {v | ∀ i x y, v i y = v i x * C.ratio i x y}
  zero_mem' := by
    intro i x y
    exact (zero_mul _).symm
  add_mem' := by
    intro v w hv hw i x y
    change v i y + w i y = (v i x + w i x) * _
    rw [hv i x y, hw i x y, add_mul]
  smul_mem' := by
    intro a v hv i x y
    change a * v i y = (a * v i x) * _
    rw [hv i x y, mul_assoc]

variable {V : Type} [AddCommGroup V] [Module K V]

def ray (K : Type) [Field K] [Module K V] (v : V) : V → Prop :=
  fun w => ∃ a : K, w = a • v

/-- A projective injection with companion σ, expressed on each line
without choosing a global lift or a basis. -/
structure Companion (σ : K ≃+* K) (F : (V → Prop) → V → Prop) : Prop where
  points : ∀ v : V, v ≠ 0 → ∃ u : V, u ≠ 0 ∧ F (ray K v) = ray K u
  injective : ∀ v w : V, v ≠ 0 → w ≠ 0 → ray K v ≠ ray K w →
    F (ray K v) ≠ F (ray K w)
  lines : ∀ v w : V, v ≠ 0 → w ≠ 0 → ray K v ≠ ray K w →
    ∃ u z : V, ∀ a b : K, a ≠ 0 ∨ b ≠ 0 →
      F (ray K (a • v + b • w)) = ray K (σ a • u + σ b • z)

theorem main :
    ∀ (K : Type) [Field K] (σ : K ≃+* K) (X : ℕ → Type),
    (∀ P : Prop, P ∨ ¬ P) → ∀ code : K → ℕ, Function.Injective code →
    ∀ C : Cycles σ X,
      (∃ F : (Space C → Prop) → Space C → Prop, Companion σ F) →
      ∃ S : ∀ i, X i → Prop, ∀ i, ∃! x, S i x := by
  sorry

end OMA.S_mo_422886
