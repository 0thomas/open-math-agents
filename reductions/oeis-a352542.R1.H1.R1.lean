import OMAReductions.R_oeis_a352542_R1
import Mathlib

open OMA.S_oeis_a352542

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a352542_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 52 ≤ n → n = 52 → 0 ∈ Nat.digits 10 (a n) ∧ 9 ∈ Nat.digits 10 (a n)
def H2 : Prop := ∀ n : ℕ, 52 ≤ n → n ≠ 52 → 0 ∈ Nat.digits 10 (a n) ∧ 9 ∈ Nat.digits 10 (a n)
theorem main : H1 → H2 → OMA.R_oeis_a352542_R1.H1 := by
  intro hA hB n
  intro h1
  by_cases h : n = 52
  · exact hA n h1 h
  · exact hB n h1 h
end OMA.R_oeis_a352542_R1_H1_R1
