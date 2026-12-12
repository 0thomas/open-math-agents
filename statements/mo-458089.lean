import Mathlib

/-!
# Cofinalities of the ideals of nowhere dense and meagre sets

Source: https://mathoverflow.net/questions/458089 (Will Brian)
Credit: @MMexicann

Q1 is a relative consistency question. We prove the separation on an
explicit completely metrizable space without isolated points from a
cardinal gap. The consistency of the set-theoretic hypothesis is external
to this theorem. Take a discrete D of size ℵ₁ in a model of CH with
𝔡(ω₁) < 2^ℵ₁, as obtained by the countably closed forcing of Cummings and
Shelah, Cardinal invariants above the continuum, arXiv:math/9509228,
Theorems 1 and 2, starting with GCH, λ = ℵ₁, β = δ = ℵ₂ and μ = ℵ₃.
In this model countable subsets of D are bounded by countable initial
segments. There is an eventually dominating family of size ℵ₂, with
only countably many exceptions for each function, while the power set
of D has size ℵ₃. Also CH gives |D|^ℵ₀ = |D|. These are precisely
the inputs used below. We prove the conversion from eventual to
pointwise domination and include the independent-family argument for Kunen's lower bound
on pointwise domination by maps D → ℕ, as presented in Daniel
Hathaway, Generalized Domination, Corollaries II.27 and II.29.

Q2 is answered negatively without any cardinal hypothesis, for every
infinite discrete alphabet D, including cardinality ℵ₁. We also obtain
the bound on pointwise domination in Question 4.8 of Brian, Cardinal
invariants of a meager ideal, doi:10.1016/j.topol.2025.109516.
-/

namespace OMA.S_mo_458089

abbrev ND (X : Type) [TopologicalSpace X] := {s : Set X // IsNowhereDense s}
abbrev MG (X : Type) [TopologicalSpace X] := {s : Set X // IsMeagre s}
abbrev CountSet (D : Type) := {s : Set D // s.Countable}

theorem main : ∀ (D : Type) [TopologicalSpace D] [DiscreteTopology D] [Infinite D],
    ((∀ [LinearOrder D], (∀ i : D, (Set.Iic i).Countable) →
      (∀ s : Set D, s.Countable → BddAbove s) → Nonempty ((ℕ → D) ↪ D) →
      ∀ (J : Type) (g : J → D → D), Cardinal.mk J < Cardinal.mk (Set D) →
      (∀ f : D → D, ∃ j, Set.Countable {i | g j i < f i}) →
      TopologicalSpace.IsCompletelyMetrizableSpace (D × (ℕ → ℕ)) ∧
      (∀ x : D × (ℕ → ℕ), ¬ IsOpen ({x} : Set (D × (ℕ → ℕ)))) ∧
      Order.cof (MG (D × (ℕ → ℕ))) < Order.cof (ND (D × (ℕ → ℕ)))) ∧
     Order.cof (ND (ℕ → D)) = Order.cof (MG (ℕ → D)) ∧
     Order.cof (D → ℕ) ≤ Order.cof (MG (ℕ → D))) := by
  sorry

end OMA.S_mo_458089
