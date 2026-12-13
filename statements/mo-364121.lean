import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Interpreting the probability statements about the edge metric dimension of G(n,p)

Source: https://mathoverflow.net/questions/364121
Credit: @yuanli19960805
Reference: N. Zubrilina, *Asymptotic behavior of the edge metric dimension of the
random graph*, Discuss. Math. Graph Theory 41 (2021), DOI 10.7151/dmgt.2210.

The post asks for the probability quantifiers, not for a proof of the quoted
random graph asymptotic. The first equivalence spells out the upper bound in
the post. The vanishing slack is deterministic. The second part draws G first,
then takes W uniform among all k-subsets for this fixed G. Thus only pairs of
distinct edges present in G are tested. With these quantifiers the proposed
implication can fail on an individual outcome, including the triangle with
p = 1/6 and k = 1. But the probability that *any* k in the prescribed range
is an exception is at most 2/(n²p), hence tends to zero at fixed 0 < p < 1.

All probabilities are finite sums. A graph has the G(n,p) law when for each
set T of possible edges its inclusion probability is p^|T|, the joint
Bernoulli independence condition. Graph distances use infinity between
components so the quantities are defined even on disconnected outcomes.
-/

namespace OMA.S_mo_364121

open Filter Topology Finset
open scoped Classical ENat

noncomputable section

abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
abbrev Edge (n : ℕ) := Sym2 (Fin n)

variable {n : ℕ}

/-- Probability of an event for a mass function on labelled graphs. -/
def prob (μ : Graph n → ℝ) (A : Graph n → Prop) : ℝ :=
  ∑ G, if A G then μ G else 0

/-- Each collection of distinct possible edges is independent, with marginal p. -/
def IsGnp (μ : Graph n → ℝ) (p : ℝ) : Prop :=
  (∀ G, 0 ≤ μ G) ∧ (∑ G, μ G) = 1 ∧
  ∀ T : Finset (Edge n), T ⊆ (⊤ : Graph n).edgeFinset →
    prob μ (fun G => T ⊆ G.edgeFinset) = p ^ T.card

/-- Distance from a vertex to an unordered edge. -/
def edgeDist (G : Graph n) (x : Fin n) : Edge n → ℕ∞ :=
  Sym2.lift ⟨fun u v => min (G.edist x u) (G.edist x v), fun _ _ => min_comm _ _⟩

/-- The event that W misses a distinct pair. Equal edges never count as a failure. -/
def miss (G : Graph n) (e f : Edge n) (W : Finset (Fin n)) : Prop :=
  e ≠ f ∧ ∀ x ∈ W, edgeDist G x e = edgeDist G x f

/-- The event edim(G) ≤ t, expressed by existence of an edge resolving set. -/
def edimLE (G : Graph n) (t : ℝ) : Prop :=
  ∃ W : Finset (Fin n), (W.card : ℝ) ≤ t ∧
    ∀ e ∈ G.edgeFinset, ∀ f ∈ G.edgeFinset, ¬miss G e f W

/-- All possible choices for the uniform subset W. -/
def samples (n k : ℕ) : Finset (Finset (Fin n)) :=
  powersetCard k univ

/-- The conditional failure probability bound 1/(n⁴p²), with denominators cleared. -/
def pairTest (G : Graph n) (p : ℝ) (k : ℕ) : Prop :=
  ∀ e ∈ G.edgeFinset, ∀ f ∈ G.edgeFinset,
    (((samples n k).filter (miss G e f)).card : ℝ) * ((n : ℝ) ^ 4 * p ^ 2)
      ≤ ((samples n k).card : ℝ)

/-- Failure of the implication in the quoted lemma for at least one admissible k. -/
def exceptional (p : ℝ) (G : Graph n) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ pairTest G p k ∧ ¬ edimLE G k

/-- The deterministic comparison scale with q as in the post. -/
def scale (p : ℝ) (n : ℕ) : ℝ :=
  4 * Real.log n / Real.log (1 / (1 - 2 * p * (1 - p)^2 * (2 - p)))

def success (p : ℝ) (μ : ∀ n, Graph n → ℝ) (n : ℕ) (ε : ℝ) : ℝ :=
  prob (μ n) (fun G => edimLE G ((1 + ε) * scale p n))

theorem main :
    (∀ (p : ℝ), 0 < p → p < 1 →
      ∀ μ : ∀ n, Graph n → ℝ, (∀ n, IsGnp (μ n) p) →
        ((∀ ε : ℝ, 0 < ε → Tendsto (fun n => success p μ n ε) atTop (𝓝 1)) ↔
          ∃ δ : ℕ → ℝ, (∀ n, 0 ≤ δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
            Tendsto (fun n => success p μ n (δ n)) atTop (𝓝 1)) ∧
        (∀ n, 0 < n → prob (μ n) (exceptional p) ≤ 2 / ((n : ℝ)^2 * p)) ∧
        Tendsto (fun n => prob (μ n) (exceptional p)) atTop (𝓝 0)) ∧
    (pairTest (⊤ : Graph 3) (1/6) 1 ∧ ¬ edimLE (⊤ : Graph 3) 1) ∧
    (∀ μ : Graph 3 → ℝ, IsGnp μ (1/6) →
      (1/6 : ℝ)^3 ≤ prob μ (exceptional (1/6))) := by
  sorry

end

end OMA.S_mo_364121
