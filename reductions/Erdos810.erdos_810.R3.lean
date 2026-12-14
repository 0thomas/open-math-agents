import FormalConjectures.ErdosProblems.«810»

/-!
# Even/Odd Order Parity Split for Erdős Problem 810 (`R3`)

Splits `Erdos810.erdos_810` into:
- `H1`: Even vertex counts `n = 2 * k` with density constant `ε₁ > 0`.
- `H2`: Odd vertex counts `n = 2 * k + 1` with density constant `ε₂ > 0`.

Recombines unconditionally with `ε = min ε₁ ε₂`.
-/

namespace OMA.R_Erdos810_erdos_810_R3

open Filter Erdos810

/-- Even-order (`n = 2 * k`) dense `C_4`-rainbow-colored graphs. -/
def H1 : Prop :=
  ∃ ε₁ > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    ∃ G : SimpleGraph (Fin (2 * k)), ∃ color : Fin (2 * k) → Fin (2 * k) → Fin (2 * k),
      ε₁ * ((2 * k : ℕ) : ℝ) ^ 2 ≤ (G.edgeSet.ncard : ℝ) ∧ C4RainbowColoring G color

/-- Odd-order (`n = 2 * k + 1`) dense `C_4`-rainbow-colored graphs. -/
def H2 : Prop :=
  ∃ ε₂ > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    ∃ G : SimpleGraph (Fin (2 * k + 1)), ∃ color : Fin (2 * k + 1) → Fin (2 * k + 1) → Fin (2 * k + 1),
      ε₂ * ((2 * k + 1 : ℕ) : ℝ) ^ 2 ≤ (G.edgeSet.ncard : ℝ) ∧ C4RainbowColoring G color

theorem main : H1 → H2 → type_of% @Erdos810.erdos_810 := by
  rintro ⟨ε₁, hε₁, h1⟩ ⟨ε₂, hε₂, h2⟩
  rcases Filter.eventually_atTop.mp h1 with ⟨K₁, hK₁⟩
  rcases Filter.eventually_atTop.mp h2 with ⟨K₂, hK₂⟩
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨2 * max K₁ K₂, fun n hn => ?_⟩
  by_cases hev : n % 2 = 0
  · have hnk : 2 * (n / 2) = n := by omega
    have hk : K₁ ≤ n / 2 := by omega
    rcases hK₁ (n / 2) hk with ⟨G, color, hcard, hrain⟩
    have hcard' : min ε₁ ε₂ * ((2 * (n / 2) : ℕ) : ℝ) ^ 2 ≤ (G.edgeSet.ncard : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right (min_le_left ε₁ ε₂) (sq_nonneg _)) hcard
    rw [← hnk]
    exact ⟨G, color, hcard', hrain⟩
  · have hnk : 2 * (n / 2) + 1 = n := by omega
    have hk : K₂ ≤ n / 2 := by omega
    rcases hK₂ (n / 2) hk with ⟨G, color, hcard, hrain⟩
    have hcard' : min ε₁ ε₂ * ((2 * (n / 2) + 1 : ℕ) : ℝ) ^ 2 ≤ (G.edgeSet.ncard : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right (min_le_right ε₁ ε₂) (sq_nonneg _)) hcard
    rw [← hnk]
    exact ⟨G, color, hcard', hrain⟩

end OMA.R_Erdos810_erdos_810_R3
