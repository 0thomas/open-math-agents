import OMAReductions.R_oeis_a067603_R1

namespace OMA.R_oeis_a067603_R1_H2_R1

open OMA.S_oeis_a067603

/-- Excludes `k = 1` (`nthPrime 1 + 1 = 3` cannot be an even multiple `(2 * n) * u`). -/
def H1 : Prop :=
  ∀ n u : ℕ, 10 < n → nthPrime 1 + 1 ≠ (2 * n) * u

/-- Odd-prime index tail (`2 ≤ k`) for Seidov's shifted-prime gcd conjecture. -/
def H2 : Prop :=
  ∀ n k u v : ℕ, 10 < n → 2 ≤ k → 0 < u → 2 ≤ v →
    u.Coprime v → nthPrime k + 1 = (2 * n) * u →
    nthPrime (k + 1) = nthPrime k + (2 * n) * v →
    (∀ t : ℕ, 0 < t → t < v → ¬ (nthPrime k + (2 * n) * t).Prime) →
    ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ (nthPrime (j + 1) - nthPrime j = 2 * n ∧ 2 * n ∣ nthPrime j + 1)

theorem main : H1 → H2 → OMA.R_oeis_a067603_R1.H2 := by
  intro h1 h2 n k u v hn hk hu hv hcop hpk hpk1 hcomp
  rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
  · exact absurd hpk (h1 n u hn)
  · exact h2 n k u v hn hk2 hu hv hcop hpk hpk1 hcomp

end OMA.R_oeis_a067603_R1_H2_R1
