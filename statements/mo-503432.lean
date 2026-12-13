import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Algebra.ProperAction.CompactlyGenerated
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Constant curvature rank one and Iitaka dimension zero

Source https://mathoverflow.net/questions/503432
Credit: @asternberg

Work on a diagonal Hopf surface. The punctured plane modulo the change
of coordinates (z,w) ↦ (2z,2uw) has an explicit complex quotient atlas.
The bundle is specified in this atlas by the constant factors (2v)^n
of automorphy, with u,v on the unit circle. Local squared norm of a
fibre coordinate c is |c|²/ρ, with ρ=|z|²+|w|². The Levi form of log ρ
is computed by its directional Laplacian, giving one positive eigenvalue
everywhere. A section in power m is a holomorphic function on the cover
with the indicated transition law.

For u of infinite order and v=1, all sections in strictly positive
degree m are multiples of the mth power of z. Thus even with nonzero
sections the curvature condition does not imply Iitaka dimension one.
For u=1 we also compare two bundles on precisely the same surface with
identical curvature. One has a nonconstant ratio of sections, the other
has no positive-degree sections.
-/

namespace OMA.S_mo_503432
noncomputable section
open Set
abbrev V := ℂ × ℂ
def U : Set V := {x | x ≠ 0}
def move (u : ℂ) (n : ℤ) (x : V) : V :=
  ((2:ℂ)^n*x.1, (2:ℂ)^n*(u^n*x.2))
def factor (v : ℂ) (n : ℤ) : ℂ := (2*v)^n
def rho (x : V) : ℝ := Complex.normSq x.1 + Complex.normSq x.2
def weight (x : V) := Real.log (rho x)

def levi (x d : V) :=
  (deriv (deriv fun t : ℝ => weight (x + t • d)) 0 +
    deriv (deriv fun t : ℝ => weight (x + t • (Complex.I • d))) 0)/4

def atlas (u : ℂ) (r : Setoid U) : Prop :=
  let π := Quotient.mk r
  IsOpen U ∧ T2Space (Quotient r) ∧ SecondCountableTopology (Quotient r) ∧
  CompactSpace (Quotient r) ∧ ConnectedSpace (Quotient r) ∧
  Continuous π ∧ IsOpenMap π ∧ (∀ x, ∃ W, IsOpen W ∧ x ∈ W ∧ InjOn π W) ∧
  (∀ x y, π x = π y ↔ ∃! n : ℤ, move u n x.val = y.val) ∧
  (∀ n : ℤ, Differentiable ℂ (move u n) ∧
    (∀ x ∈ U, move u n x ∈ U) ∧ ∀ x, move u (-n) (move u n x) = x)

def lineMetric (u v : ℂ) : Prop :=
  (∀ n, factor v n ≠ 0) ∧ factor v 0 = 1 ∧
  (∀ j k, factor v (j+k) = factor v j * factor v k) ∧
  (∀ j k x, move u (j+k) x = move u j (move u k x)) ∧
  ContDiffOn ℝ ⊤ weight U ∧ (∀ x ∈ U, 0 < rho x) ∧
  ∀ n x, rho (move u n x) = ‖factor v n‖^2 * rho x

def sec (u v : ℂ) (m : ℕ) (f : V → ℂ) : Prop :=
  DifferentiableOn ℂ f U ∧
    ∀ n : ℤ, ∀ x ∈ U, f (move u n x) = factor v n ^ m * f x

theorem main :
    (∀ u : ℂ, ‖u‖ = 1 → (∃ r : Setoid U, atlas u r) ∧
      ∀ v : ℂ, ‖v‖ = 1 → lineMetric u v) ∧
    (∀ x ∈ U, (∀ d, levi x d = Complex.normSq (x.1*d.2-x.2*d.1) / rho x ^ 2 ∧
      0 ≤ levi x d) ∧ levi x x = 0 ∧ ∃ d, 0 < levi x d) ∧
    ∃ u : ℂ, ‖u‖ = 1 ∧ (∀ n : ℕ, 0 < n → u^n ≠ 1) ∧
      (∀ m : ℕ, 0 < m → sec u 1 m (fun x => x.1^m) ∧
        ∀ f, sec u 1 m f → ∃ c : ℂ, ∀ x ∈ U, f x = c*x.1^m) ∧
      (∀ m : ℕ, 0 < m → ∀ f, sec 1 u m f → ∀ x ∈ U, f x = 0) ∧
      sec 1 1 1 Prod.fst ∧ sec 1 1 1 Prod.snd ∧
      ∀ t : ℂ, ∃ x ∈ U, x.1 ≠ 0 ∧ x.2/x.1 = t := by
  sorry
end
end OMA.S_mo_503432
