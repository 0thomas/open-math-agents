import FormalConjectures.ErdosProblems.«18»

/-!
# Even/Odd Parity Split with Exponent Recombination for Erdős Problem 18c (`R2`)

Splits `Erdos18.erdos_18c` into:
- `H1`: Even indices `n = 2 * k` with exponent `C₁ > 0`.
- `H2`: Odd indices `n = 2 * k + 1` with exponent `C₂ > 0`.

Recombines with `C = max C₁ C₂` using `1 ≤ Real.log n` for `n ≥ 3` (from `Real.exp_one_lt_d9`).
-/

namespace OMA.R_Erdos18_erdos_18c_R2

open Filter Real Erdos18

/-- Even-index (`n = 2 * k`) regime of Erdős Problem 18c. -/
def H1 : Prop :=
  ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ k : ℕ in atTop,
    (practicalH (2 * k).factorial : ℝ) < (log (2 * k : ℕ)) ^ C₁

/-- Odd-index (`n = 2 * k + 1`) regime of Erdős Problem 18c. -/
def H2 : Prop :=
  ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ᶠ k : ℕ in atTop,
    (practicalH (2 * k + 1).factorial : ℝ) < (log (2 * k + 1 : ℕ)) ^ C₂

theorem main : H1 → H2 → type_of% @Erdos18.erdos_18c := by
  rintro ⟨C₁, hC₁, h1⟩ ⟨C₂, hC₂, h2⟩
  rcases Filter.eventually_atTop.mp h1 with ⟨K₁, hK₁⟩
  rcases Filter.eventually_atTop.mp h2 with ⟨K₂, hK₂⟩
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max (2 * max K₁ K₂) 3, fun n hn => ?_⟩
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by
    have : 3 ≤ n := le_trans (le_max_right _ _) hn
    exact_mod_cast this
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have he3 : Real.exp 1 ≤ (n : ℝ) := le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) hn3
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) he3
  have hgeK : 2 * max K₁ K₂ ≤ n := le_trans (le_max_left _ _) hn
  by_cases hev : n % 2 = 0
  · have hnk : 2 * (n / 2) = n := by omega
    have hk : K₁ ≤ n / 2 := by omega
    have hres : (practicalH n.factorial : ℝ) < (log n) ^ C₁ := by
      simpa [hnk] using hK₁ (n / 2) hk
    exact lt_of_lt_of_le hres (Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left C₁ C₂))
  · have hnk : 2 * (n / 2) + 1 = n := by omega
    have hk : K₂ ≤ n / 2 := by omega
    have hres : (practicalH n.factorial : ℝ) < (log n) ^ C₂ := by
      simpa [hnk] using hK₂ (n / 2) hk
    exact lt_of_lt_of_le hres (Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right C₁ C₂))

end OMA.R_Erdos18_erdos_18c_R2
