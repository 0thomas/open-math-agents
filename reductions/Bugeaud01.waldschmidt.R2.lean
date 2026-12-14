import FormalConjectures.Books.BugeaudDistributionModuloOne.IntDistanceDistribution

/-!
# Even/Odd Parity Split with Exponent Recombination for Waldschmidt's Conjecture (`R2`)

Splits `Bugeaud01.waldschmidt` (`∃ c > 0, ∀ n ≥ 2, n^(-c) < distToNearestInt (exp n)`) into:
- `H1`: Even integers `n = 2 * k` (`1 ≤ k`).
- `H2`: Odd integers `n = 2 * k + 1` (`1 ≤ k`).

Recombines unconditionally with `c = max c₁ c₂` via monotonicity of `x ↦ n ^ x` for `n ≥ 1`.
-/

namespace OMA.R_Bugeaud01_waldschmidt_R2

/-- Even-index (`n = 2 * k`, `1 ≤ k`) regime of Waldschmidt's conjecture. -/
def H1 : Prop :=
  ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ k : ℕ, 1 ≤ k →
    ((2 * k : ℕ) : ℝ) ^ (-c₁) < distToNearestInt (Real.exp (2 * k : ℕ))

/-- Odd-index (`n = 2 * k + 1`, `1 ≤ k`) regime of Waldschmidt's conjecture. -/
def H2 : Prop :=
  ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ k : ℕ, 1 ≤ k →
    ((2 * k + 1 : ℕ) : ℝ) ^ (-c₂) < distToNearestInt (Real.exp (2 * k + 1 : ℕ))

theorem main : H1 → H2 → type_of% @Bugeaud01.waldschmidt := by
  rintro ⟨c₁, hc₁, h1⟩ ⟨c₂, hc₂, h2⟩
  refine ⟨max c₁ c₂, lt_of_lt_of_le hc₁ (le_max_left _ _), fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  by_cases hev : n % 2 = 0
  · have hnk : 2 * (n / 2) = n := by omega
    have hk : 1 ≤ n / 2 := by omega
    have hpow : (n : ℝ) ^ (-(max c₁ c₂)) ≤ (n : ℝ) ^ (-c₁) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (le_max_left c₁ c₂))
    have hres : (n : ℝ) ^ (-c₁) < distToNearestInt (Real.exp n) := by
      simpa [hnk] using h1 (n / 2) hk
    exact lt_of_le_of_lt hpow hres
  · have hnk : 2 * (n / 2) + 1 = n := by omega
    have hk : 1 ≤ n / 2 := by omega
    have hpow : (n : ℝ) ^ (-(max c₁ c₂)) ≤ (n : ℝ) ^ (-c₂) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (le_max_right c₁ c₂))
    have hres : (n : ℝ) ^ (-c₂) < distToNearestInt (Real.exp n) := by
      simpa [hnk] using h2 (n / 2) hk
    exact lt_of_le_of_lt hpow hres

end OMA.R_Bugeaud01_waldschmidt_R2
