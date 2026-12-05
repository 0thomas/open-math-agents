import OMAReductions.R_oeis_a000928_R1_H2_R1

-- Step oeis-a000928.R1.H2.R1.H2
/-! `primeCounting x = primeCounting' (x+1) = count Prime (x+1)`, and `Nat.count` is the card of the filter over `range`. -/

theorem OMA.solution : OMA.R_oeis_a000928_R1_H2_R1.H2 := by
  intro x
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
