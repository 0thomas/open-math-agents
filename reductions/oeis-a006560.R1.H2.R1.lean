import OMAReductions.R_oeis_a006560_R1
import Mathlib

namespace OMA.R_oeis_a006560_R1_H2_R1

/-- Index-free characterization: any gap-free arithmetic progression of primes `p₀ + k * d`
    with composite open intervals `(p₀ + k * d, p₀ + (k + 1) * d)` consists of consecutive primes
    indexed via `Nat.nth Nat.Prime`. -/
def H1 : Prop :=
  ∀ (n p₀ d : ℕ), 0 < d →
    (∀ k < n, (p₀ + k * d).Prime) →
    (∀ k, k + 1 < n → ∀ m, p₀ + k * d < m → m < p₀ + (k + 1) * d → ¬ m.Prime) →
    ∃ i : ℕ, ∀ k < n, Nat.nth Nat.Prime (i + k) = Nat.nth Nat.Prime i + k * d

/-- Index-free existence of gap-free prime arithmetic progressions of every length `n > 4`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 < n →
    ∃ p₀ d : ℕ, 0 < d ∧
      (∀ k < n, (p₀ + k * d).Prime) ∧
      (∀ k, k + 1 < n → ∀ m, p₀ + k * d < m → m < p₀ + (k + 1) * d → ¬ m.Prime)

theorem main : H1 → H2 → OMA.R_oeis_a006560_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨p₀, d, hd, hpr, hgap⟩ := h2 n hn
  obtain ⟨i, hi⟩ := h1 n p₀ d hd hpr hgap
  exact ⟨i, d, hd, hi⟩

end OMA.R_oeis_a006560_R1_H2_R1
