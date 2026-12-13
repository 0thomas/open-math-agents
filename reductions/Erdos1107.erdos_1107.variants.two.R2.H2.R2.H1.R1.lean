import OMAReductions.R_Erdos1107_erdos_1107_variants_two_R2_H2_R2
import Mathlib.FieldTheory.Finite.Basic

/-!
The fixed ternary form X² + Y² + 125 Z² has powerful summands.
At odd primes a unit in either of the first two coordinates gives a
simple root. At 2 an odd first coordinate permits square lifting from
modulo 8. The remaining global input is a squarefree representation
theorem of Duke–Schulze-Pillot type for this single positive form.
-/

namespace OMA.R_Erdos1107_erdos_1107_variants_two_R2_H2_R2_H1_R1

open Filter
open OMA.R_Erdos1107_erdos_1107_variants_two_R2 (full_sq full_cube_mul_sq)

/-- Odd-prime local universality, including targets divisible by the prime. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ n : ℕ, ∃ x y z : ZMod p, (x ≠ 0 ∨ y ≠ 0) ∧ x ^ 2 + y ^ 2 + 125 * z ^ 2 = n

/-- Squarefree local-to-global principle for the lattice with diagonal (1,1,125). -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, Squarefree n →
    (∃ x y z : ℕ, x % 2 = 1 ∧ (x ^ 2 + y ^ 2 + 125 * z ^ 2) % 8 = n % 8) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → ∃ x y z : ZMod p, (x ≠ 0 ∨ y ≠ 0) ∧ x ^ 2 + y ^ 2 + 125 * z ^ 2 = n) →
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + 125 * z ^ 2 = n

/-- Choose the third coordinate so that the binary target is nonzero. -/
lemma good_of_shift (p n : ℕ) [Fact p.Prime] (z : ZMod p)
    (h : (n : ZMod p) - 125 * z ^ 2 ≠ 0) : ∃ x y z : ZMod p, (x ≠ 0 ∨ y ≠ 0) ∧ x ^ 2 + y ^ 2 + 125 * z ^ 2 = n := by
  obtain ⟨x, y, he⟩ := ZMod.sq_add_sq p ((n : ZMod p) - 125 * z ^ 2)
  refine ⟨x, y, z, ?_, ?_⟩
  · by_contra! hz
    exact h (by rw [← he, hz.1, hz.2]; simp)
  · rw [he, sub_add_cancel]

lemma five_zero : (1 : ZMod 5) ^ 2 + 2 ^ 2 + 125 * 0 ^ 2 = 0 := by decide

/-- Only at 5 can the cubic coefficient vanish. There 1² + 2² vanishes too. -/
theorem odd_local : H1 := by
  intro p hp _ n
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hn : (n : ZMod p) = 0
  · by_cases h5 : p = 5
    · subst p
      exact ⟨1, 2, 0, Or.inl one_ne_zero, by rw [hn]; exact five_zero⟩
    have hu : (5 : ZMod p) ≠ 0 := by
      intro he
      have hd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using he)
      exact h5 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd)
    apply good_of_shift p n 1
    rw [hn, show (125 : ZMod p) = 5 ^ 3 by norm_num]
    simp [hu]
  · apply good_of_shift p n 0
    simpa using hn

theorem main : H1 → H2 → OMA.R_Erdos1107_erdos_1107_variants_two_R2_H2_R2.H1 := by
  intro localOdd globalRep
  filter_upwards [globalRep] with n hn
  intro hsf hmod _
  obtain ⟨x, y, z, he⟩ := hn hsf ⟨1, 1, 1, rfl, by rw [hmod]; decide⟩
    (fun p hp hne => localOdd p hp hne n)
  exact ⟨_, _, _, full_sq x, full_sq y, full_cube_mul_sq 5 z, he⟩

end OMA.R_Erdos1107_erdos_1107_variants_two_R2_H2_R2_H1_R1
