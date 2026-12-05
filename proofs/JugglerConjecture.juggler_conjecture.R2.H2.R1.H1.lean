import OMAReductions.R_JugglerConjecture_juggler_conjecture_R2_H2_R1

-- Step JugglerConjecture.juggler_conjecture.R2.H2.R1.H1
/-! An odd step from x ≥ 3 strictly increases (x^3 > (x+1)^2), so one step from odd n > 1 gives m > n.
On a second step, if m is even then ⌊√m⌋ < n because m ≤ n^(3/2) < n^2; if m is odd the value
increases again. Either way the orbit does not return to n within two steps. -/
open JugglerConjecture

theorem OMA.solution : OMA.R_JugglerConjecture_juggler_conjecture_R2_H2_R1.H1 := by
  have sq32 : ∀ x : ℝ, 0 ≤ x → (x ^ (3/2 : ℝ)) ^ 2 = x ^ 3 := by
    intro x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  -- an odd step strictly increases from x ≥ 3
  have up : ∀ x : ℕ, 3 ≤ x → x < ⌊(x : ℝ) ^ (3/2 : ℝ)⌋₊ := by
    intro x hx
    show x + 1 ≤ _
    apply Nat.le_floor
    have hx' : (3 : ℝ) ≤ x := by exact_mod_cast hx
    have h0 : (0 : ℝ) ≤ (x : ℝ) ^ (3/2 : ℝ) := by positivity
    have key : ((x : ℝ) + 1) ^ 2 < ((x : ℝ) ^ (3/2 : ℝ)) ^ 2 := by
      rw [sq32 _ (by positivity)]
      have h3 : 3 * (x : ℝ) ^ 2 ≤ (x : ℝ) ^ 3 := by
        have := mul_le_mul_of_nonneg_left hx' (sq_nonneg (x : ℝ)); nlinarith
      nlinarith
    push_cast
    exact (lt_of_pow_lt_pow_left₀ 2 h0 key).le
  -- the odd step stays below x^2
  have below : ∀ x : ℕ, 2 ≤ x → ⌊(x : ℝ) ^ (3/2 : ℝ)⌋₊ < x ^ 2 := by
    intro x hx
    rw [Nat.floor_lt (by positivity)]
    have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
    have h0 : (0 : ℝ) ≤ (x : ℝ) ^ (3/2 : ℝ) := by positivity
    have key : ((x : ℝ) ^ (3/2 : ℝ)) ^ 2 < (((x ^ 2 : ℕ) : ℝ)) ^ 2 := by
      rw [sq32 _ (by positivity)]; push_cast; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) key
  intro n k hn hodd hk hk2
  have hstep : jugglerStep n = ⌊(n : ℝ) ^ (3/2 : ℝ)⌋₊ := by
    rw [jugglerStep, if_neg (Nat.not_even_iff_odd.mpr hodd)]
  set m := ⌊(n : ℝ) ^ (3/2 : ℝ)⌋₊ with hm
  have hn3 : 3 ≤ n := by obtain ⟨j, rfl⟩ := hodd; omega
  have hnm : n < m := up n hn3
  interval_cases k
  · simp only [Function.iterate_one, hstep]; omega
  · simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id, hstep]
    by_cases he : Even m
    · rw [jugglerStep, if_pos he]
      have hm2 : m < n ^ 2 := below n (by omega)
      apply Nat.ne_of_lt
      rw [Nat.floor_lt (by positivity)]
      have hm2' : (m : ℝ) < (n : ℝ) ^ 2 := by exact_mod_cast hm2
      rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' (by positivity)]
      exact hm2'
    · rw [jugglerStep, if_neg he]
      have := up m (by omega)
      omega
