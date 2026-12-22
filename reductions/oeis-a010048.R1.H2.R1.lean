import OMAReductions.R_oeis_a010048_R1
import Mathlib

namespace OMA.R_oeis_a010048_R1_H2_R1

open OMA.S_oeis_a010048 Polynomial

/-- Exact boundary Fibonomial evaluations establishing monicity, exact degree `n`, and unit
    constant term of `fibPoly n` for every `n ≥ 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (fibPoly n).Monic ∧ (fibPoly n).natDegree = n ∧ (fibPoly n).coeff 0 = 1

/-- Irreducibility of `fibPoly n` for even `n ≥ 4` given its monic degree-`n` structure
    with unit constant term. -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → 4 ≤ n →
    (fibPoly n).Monic → (fibPoly n).natDegree = n → (fibPoly n).coeff 0 = 1 →
    Irreducible (fibPoly n)

theorem main : H1 → H2 → OMA.R_oeis_a010048_R1.H2 := by
  intro h1 h2 n heven hn4
  obtain ⟨hmon, hdeg, h0⟩ := h1 n (by omega)
  exact h2 n heven hn4 hmon hdeg h0

end OMA.R_oeis_a010048_R1_H2_R1
