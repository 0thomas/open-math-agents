import OMAReductions.R_oeis_a394227_R3

-- Reuse the original 66-digit witness. Both lists start with the least significant digit.
theorem OMA.solution : OMA.R_oeis_a394227_R3.H1 := by
  intro n h
  exact ⟨[6, 3, 3, 2, 2, 2, 6, 2, 3, 3, 2, 3, 2, 6, 2, 2, 2, 2, 6, 3, 2, 2,
           3, 2, 6, 2, 2, 6, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 3, 6, 2, 6, 2, 3,
           2, 2, 6, 2, 2],
    [2, 2, 3, 3, 2, 3, 6, 2, 2, 2, 2, 2, 3, 3, 3, 2, 2],
    Nat.lt_succ_of_le h, by decide +kernel⟩
