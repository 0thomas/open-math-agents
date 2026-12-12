import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R4
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith

open Filter Finset Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R4_H1_R1

/-- Higman's lower bound, in exactly the form of R3.H2.R2.H3. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop, 2^(2*m^3) ≤ g (2^m)^27 * 2^(13*m^2)

/-- A weak Sims bound for the Sylow two-subgroup. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ a : ℕ, g (2^a)^27 ≤ 2^(2*a^3 + A*(a+1)^2)

/-- Cost of adjoining an odd part of at most d bits. This allows a quadratic
assembly cost and a cubic term for odd groups at half the dyadic rate.
It only compares with the Sylow two-subgroup count at the same valuation. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ a d q : ℕ, Odd q → q < 2^d →
    g (2^a*q)^27 ≤ g (2^a)^27 * 2^(d^3 + B*(a+d)^2)

/-- The missing d bits save at least d times the square of the total bit budget. -/
lemma budget (a d A B : ℕ) (hd : A + B + 40 ≤ d) :
    (a+d)*27 + ((2*a^3 + A*(a+1)^2) + (d^3 + B*(a+d)^2)) + 13*(a+d)^2
      ≤ 2*(a+d)^3 := by
  have h₁ := Nat.mul_le_mul_left A (Nat.pow_le_pow_left
    (show a+1 ≤ a+d by omega) 2)
  have h₂ := Nat.mul_le_mul_right ((a+d)^2) hd
  have h₃ : a+d ≤ (a+d)^2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_right _ (by omega)
  nlinarith only [h₁, h₂, h₃, Nat.zero_le (a^2*d), Nat.zero_le (a*d^2)]

theorem main : H1 → H2 → H3 → OMA.R_Erdos1160_erdos_1160_variants_sum_R4.H1 := by
  rintro lower ⟨A, upper⟩ ⟨B, mixed⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp lower
  let r := A+B+40
  refine ⟨r, by unfold r; omega, eventually_atTop.mpr ⟨K, ?_⟩⟩
  intro k hk n hn hdiv _hs
  obtain ⟨hn₁, hn₂⟩ := mem_Ico.mp hn
  obtain ⟨a, q, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have ha : a < k := by
    by_contra! h
    exact hdiv ((Nat.pow_dvd_pow 2 h).trans (dvd_mul_right _ _))
  let d := k+r-a
  have he : a+d = k+r := by unfold d; omega
  rw [← he] at hn₂ ⊢
  rw [pow_add] at hn₂
  have hq : q < 2^d := Nat.lt_of_mul_lt_mul_left hn₂
  have hu := (mixed a d q ho hq).trans (Nat.mul_le_mul_right _ (upper a))
  rw [← pow_add] at hu
  have hb := budget a d A B (by change r ≤ d; omega)
  apply (Nat.pow_le_pow_iff_left (by decide : 27 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (13*(a+d)^2))
  rw [mul_pow, ← pow_mul]
  refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)) ?_
  rw [← pow_add, ← pow_add]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hb).trans (hK (a+d) (by omega))

end OMA.R_Erdos1160_erdos_1160_variants_sum_R4_H1_R1
