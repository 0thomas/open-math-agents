import OMAReductions.R_Erdos68_erdos_68_R1_H1_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos68_erdos_68_R1_H1_R1_H2_R1.H1 := by
  intro n m hm hc
  let c (j : ℕ) : ℚ :=
    1 / (((j + 2).factorial : ℚ) * ((j + 2).factorial - 1 : ℚ))
  change (n + 1 : ℚ) * ((n.factorial : ℚ) * ∑ j ∈ range n, c j -
    (n.factorial : ℚ) * ∑ j ∈ range m, c j) ≤ 1
  rw [← mul_sub, ← sum_sdiff (range_mono hm.le), add_sub_cancel_right, ← mul_assoc]
  let d := ((m + 2).factorial : ℚ) ^ 2
  have hd : 0 < d := by unfold d; positivity
  have bound (j : ℕ) (hj : j ∈ range n \ range m) : c j ≤ 2 / d := by
    have hmj := le_of_not_gt (mt mem_range.mpr (mem_sdiff.mp hj).2)
    have htwo : (2 : ℚ) ≤ (j + 2).factorial := by
      exact_mod_cast (show 2 ≤ (j + 2).factorial from
        Nat.factorial_le (show 2 ≤ j + 2 by omega))
    have hp : 0 < ((j + 2).factorial : ℚ) - 1 := by linarith
    unfold c
    apply (div_le_div_iff₀ (by positivity) hd).mpr
    rw [one_mul]
    calc
      d ≤ ((j + 2).factorial : ℚ) ^ 2 := by
        unfold d
        exact_mod_cast Nat.pow_le_pow_left
          (Nat.factorial_le (Nat.add_le_add_right hmj 2)) 2
      _ ≤ _ := by nlinarith
  have hcard : (range n \ range m).card ≤ n := by
    exact (card_le_card sdiff_subset).trans (card_range n).le
  have hs : ∑ j ∈ range n \ range m, c j ≤ (n : ℚ) * (2 / d) := by
    refine (sum_le_sum bound).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  refine (mul_le_mul_of_nonneg_left hs (show 0 ≤ (n + 1 : ℚ) * n.factorial by positivity)).trans ?_
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hd, one_mul]
  have hc' : 2 * (n : ℚ) * ((n + 1).factorial : ℚ) ≤ d := by
    unfold d
    exact_mod_cast hc
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hc'
  linarith
