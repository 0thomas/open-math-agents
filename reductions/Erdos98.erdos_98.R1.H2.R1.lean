import OMAReductions.R_Erdos98_erdos_98_R1

namespace OMA.R_Erdos98_erdos_98_R1_H2_R1

open Finset EuclideanGeometry

/-- Realizability ensures that the natural infimum is attained. -/
def H1 : Prop :=
  ∀ n : ℕ, ∃ s : Finset ℝ², s.card = n ∧ InGeneralPosition s

/-- For any fixed linear threshold n/L, the classes above it together
account for at most n²/2 pairs. Individual large classes are allowed. -/
def H2 : Prop :=
  ∀ L : ℕ, ∃ N : ℕ, ∀ s : Finset ℝ², N ≤ s.card → InGeneralPosition s →
    let mult := fun r : ℝ => (s.offDiag.filter fun p => dist p.1 p.2 = r).card
    2 * (∑ r ∈ distanceSet s, if s.card < L * mult r then mult r else 0)
      ≤ s.card * s.card

theorem main : H1 → H2 → OMA.R_Erdos98_erdos_98_R1.H2 := by
  intro hex hmass K
  obtain ⟨N, hN⟩ := hmass (4 * K)
  refine ⟨max N 4, fun n hn => ?_⟩
  obtain ⟨t, ht, hgt⟩ := hex n
  unfold Erdos98.h
  apply le_csInf
  · exact ⟨distinctDistances t, t, ht, hgt, rfl⟩
  rintro k ⟨s, hs, hg, rfl⟩
  clear ht
  subst n
  obtain ⟨hNs, h4⟩ := max_le_iff.mp hn
  let mult := fun r : ℝ => (s.offDiag.filter fun p => dist p.1 p.2 = r).card
  let heavy (r : ℝ) := if s.card < 4 * K * mult r then mult r else 0
  have hm : 2 * (∑ r ∈ distanceSet s, heavy r) ≤ s.card * s.card :=
    hN s hNs hg
  have total : (∑ r ∈ distanceSet s, mult r) = s.card * s.card - s.card := by
    exact (card_eq_sum_card_image (fun p : ℝ² × ℝ² => dist p.1 p.2) s.offDiag).symm.trans
      s.offDiag_card
  have bound : 4 * K * (∑ r ∈ distanceSet s, mult r) ≤
      (distanceSet s).card * s.card + 4 * K * (∑ r ∈ distanceSet s, heavy r) := by
    rw [mul_sum, mul_sum, ← Nat.nsmul_eq_mul (distanceSet s).card s.card, ← sum_const, ← sum_add_distrib]
    apply sum_le_sum
    intro r _
    unfold heavy
    split <;> omega
  rw [total, Nat.mul_sub] at bound
  rw [Nat.sub_le_iff_le_add] at bound
  unfold distinctDistances
  apply le_of_mul_le_mul_right _ (show 0 < s.card by omega)
  have hsmall : 4 * s.card ≤ s.card * s.card := Nat.mul_le_mul_right _ h4
  nlinarith only [bound, Nat.mul_le_mul_left (2 * K) hm, Nat.mul_le_mul_left K hsmall]

end OMA.R_Erdos98_erdos_98_R1_H2_R1
