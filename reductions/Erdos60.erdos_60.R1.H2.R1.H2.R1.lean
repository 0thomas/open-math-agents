import OMAReductions.R_Erdos60_erdos_60_R1_H2_R1

/-!
# Bipartite vs. Non-Bipartite Split for `Erdos60.erdos_60.R1.H2.R1.H2`

Using monotonicity of the target bound `n ≤ K * T ^ 2` in `K` and `N`, splits the
one-edge-above-extremal residual range of `Erdos60.erdos_60.R1.H2.R1.H2` cleanly by
bipartiteness (`G.Colorable 2`):
- `H1`: bipartite graphs (`G.Colorable 2`);
- `H2`: non-bipartite graphs (`¬ G.Colorable 2`).
-/

namespace OMA.R_Erdos60_erdos_60_R1_H2_R1_H2_R1

open Finset SimpleGraph
open scoped BigOperators

/-- Bipartite graphs (`G.Colorable 2`) in the one-edge-above-extremal residual regime. -/
def H1 : Prop :=
  ∃ K N : ℕ, 1 ≤ K ∧ ∀ n : ℕ, N ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Colorable 2 →
      let U := ((univ : Finset (Fin n)).offDiag.filter fun p =>
        (G.neighborFinset p.1 ∩ G.neighborFinset p.2).Nonempty).card
      let P := ∑ y, (G.degree y * G.degree y - G.degree y)
      let T := (Finset.univ.filter fun t : Fin n × Fin n × Fin n × Fin n =>
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
        t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 ∧
        G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2.1 ∧
        G.Adj t.2.2.1 t.2.2.2 ∧ G.Adj t.2.2.2 t.1).card
      G.edgeFinset.card = extremalNumber n (cycleGraph 4) + 1 →
      P ≤ U + n.sqrt / 2 → n ≤ K * T ^ 2

/-- Non-bipartite graphs (`¬ G.Colorable 2`) in the one-edge-above-extremal residual regime. -/
def H2 : Prop :=
  ∃ K N : ℕ, 1 ≤ K ∧ ∀ n : ℕ, N ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      ¬ G.Colorable 2 →
      let U := ((univ : Finset (Fin n)).offDiag.filter fun p =>
        (G.neighborFinset p.1 ∩ G.neighborFinset p.2).Nonempty).card
      let P := ∑ y, (G.degree y * G.degree y - G.degree y)
      let T := (Finset.univ.filter fun t : Fin n × Fin n × Fin n × Fin n =>
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
        t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 ∧
        G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2.1 ∧
        G.Adj t.2.2.1 t.2.2.2 ∧ G.Adj t.2.2.2 t.1).card
      G.edgeFinset.card = extremalNumber n (cycleGraph 4) + 1 →
      P ≤ U + n.sqrt / 2 → n ≤ K * T ^ 2

theorem main : H1 → H2 → OMA.R_Erdos60_erdos_60_R1_H2_R1.H2 := by
  rintro ⟨K₁, N₁, hK₁, h₁⟩ ⟨K₂, N₂, _, h₂⟩
  refine ⟨max K₁ K₂, max N₁ N₂, le_trans hK₁ (le_max_left K₁ K₂), ?_⟩
  intro n hn G inst
  dsimp only
  intro hedge hPU
  by_cases hbip : G.Colorable 2
  · exact le_trans (h₁ n (le_trans (le_max_left N₁ N₂) hn) G hbip hedge hPU)
      (Nat.mul_le_mul_right _ (le_max_left K₁ K₂))
  · exact le_trans (h₂ n (le_trans (le_max_right N₁ N₂) hn) G hbip hedge hPU)
      (Nat.mul_le_mul_right _ (le_max_right K₁ K₂))

end OMA.R_Erdos60_erdos_60_R1_H2_R1_H2_R1
