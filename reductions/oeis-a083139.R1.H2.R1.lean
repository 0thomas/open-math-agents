import OMAReductions.R_oeis_a083139_R1

namespace OMA.R_oeis_a083139_R1_H2_R1

open OMA.S_oeis_a083139

/-- Equivalence between decimal length `(Nat.digits 10 p).length = L` and `10 ^ (L - 1) ≤ p < 10 ^ L` for odd `L`. -/
def H1 : Prop :=
  ∀ L p : ℕ, Odd L → (10 ^ (L - 1) ≤ p ∧ p < 10 ^ L ↔ (Nat.digits 10 p).length = L)

/-- `Nat.digits`-length-free cofinal palindromic prime condition. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ L > B, Odd L ∧ ∃ p : ℕ,
    p.Prime ∧ palindrome p ∧ (10 ^ (L - 1) ≤ p ∧ p < 10 ^ L) ∧ L ∣ p - 1

theorem main : H1 → H2 → OMA.R_oeis_a083139_R1.H2 := by
  intro h1 h2 B
  obtain ⟨L, hLB, hodd, p, hp, hpal, hrange, hdvd⟩ := h2 B
  exact ⟨L, hLB, hodd, p, hp, hpal, (h1 L p hodd).mp hrange, hdvd⟩

end OMA.R_oeis_a083139_R1_H2_R1
