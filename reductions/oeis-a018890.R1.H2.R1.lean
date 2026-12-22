import OMAReductions.R_oeis_a018890_R1

namespace OMA.R_oeis_a018890_R1_H2_R1

/-- Cube-peeling assembly: combining one positive cube `c^3 ≤ n` with a representation of
    `n - c^3` as a sum of at most six positive cubes produces a representation of `n`
    of length at most seven. -/
def H1 : Prop :=
  ∀ (n c : ℕ) (l : List ℕ), 1 ≤ c → c ^ 3 ≤ n →
    l.length ≤ 6 → (∀ x ∈ l, 1 ≤ x) → (l.map (· ^ 3)).sum = n - c ^ 3 →
    ∃ l' : List ℕ, l'.length ≤ 7 ∧ (∀ x ∈ l', 1 ≤ x) ∧ (l'.map (· ^ 3)).sum = n

/-- Six-cube residual after peeling off one positive cube `c^3 ≤ n` for `n > 20000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 20000 < n →
    ∃ (c : ℕ) (l : List ℕ), 1 ≤ c ∧ c ^ 3 ≤ n ∧
      l.length ≤ 6 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n - c ^ 3

theorem main : H1 → H2 → OMA.R_oeis_a018890_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨c, l, hc1, hcle, hlen, hpos, hsum⟩ := h2 n hn
  exact h1 n c l hc1 hcle hlen hpos hsum

end OMA.R_oeis_a018890_R1_H2_R1
