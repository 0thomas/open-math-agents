import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A recurrence for the trace moments of the GOE

Source: https://mathoverflow.net/questions/403309
Credit: @yuanli19960805

The question asks for a recurrence analogous to the Harer–Zagier recursion.
We give a coupled one, using products of traces as auxiliary moments. The
requested single trace is the singleton case. Every nonzero term on the right
of the positive-degree recurrence has total degree two less. This formulation
also covers odd moments, and keeps multiplicity when equal powers occur.
-/

namespace OMA.S_mo_403309

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- Coordinates indexed by unordered pairs, including diagonal entries. -/
abbrev Sample (N : ℕ) := Sym2 (Fin N) → ℝ

variable {N : ℕ}

/-- The unscaled GOE convention, with variance two on the diagonal. -/
def varianceAt (e : Sym2 (Fin N)) : ℝ≥0 := if e.IsDiag then 2 else 1

def law (N : ℕ) : Measure (Sample N) :=
  Measure.pi (fun e : Sym2 (Fin N) => gaussianReal 0 (varianceAt e))

def X (z : Sample N) : Matrix (Fin N) (Fin N) ℝ := fun i j => z s(i, j)

def traces : List ℕ → Sample N → ℝ
  | [], _ => 1
  | k :: L, z => Matrix.trace (X z ^ k) * traces L z

def moment (N : ℕ) (L : List ℕ) : ℝ := ∫ z, traces L z ∂law N

/-- Sum over one marked trace of exponent k in L. Merge it with the
distinguished power n, leaving the other traces untouched. -/
def joins (n : ℕ) : List ℕ → (List ℕ → ℝ) → ℝ
  | [], _ => 0
  | k :: L, M => 2 * (k : ℝ) * M ((n + (k - 1)) :: L) +
      joins n L (fun K => M (k :: K))

theorem main :
    ∀ N : ℕ, 1 ≤ N →
      (∀ L, Integrable (traces L) (law N)) ∧
      moment N [] = 1 ∧
      (∀ L, moment N (0 :: L) = N * moment N L) ∧
      (∀ n L, moment N ((n + 1) :: L) =
        (n : ℝ) * moment N ((n - 1) :: L) +
        (∑ r ∈ Finset.range n, moment N (r :: (n - 1 - r) :: L)) +
        joins n L (moment N)) ∧
      (∀ n : ℕ, (∫ z, Matrix.trace (X z ^ (n + 1)) ∂law N) =
        (n : ℝ) * moment N [n - 1] +
        ∑ r ∈ Finset.range n, moment N [r, n - 1 - r]) := by
  sorry

end

end OMA.S_mo_403309
