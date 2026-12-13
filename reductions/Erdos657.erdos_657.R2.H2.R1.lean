import OMAReductions.R_Erdos657_erdos_657_R2

/-!
# Distances occurring at many points

Let m(r) count ordered pairs of distinct points at distance r. In an
isosceles-free set, m(r) also counts the points incident to such a pair.
For a positive integer L, call r popular if L m(r) ≥ n.

If R distances are popular and D distances occur, summing the bounds
m(r) ≤ n on popular distances and L m(r) < n on the rest gives
L (n - 1) ≤ D + L R. Thus any fixed proportional gap between R and n
suffices, provided the gap works for every fixed L as n grows.
-/

namespace OMA.R_Erdos657_erdos_657_R2_H2_R1

open EuclideanGeometry

/-- The distance classes partition the ordered pairs, and each has at most
one pair per first coordinate. -/
def H1 : Prop :=
  ∀ A : Finset ℝ², (A : Set ℝ²).IsIsoscelesFree →
    (∑ r ∈ distanceSet A, (A.offDiag.filter fun p => dist p.1 p.2 = r).card) =
      A.card * (A.card - 1) ∧
    ∀ r ∈ distanceSet A, (A.offDiag.filter fun p => dist p.1 p.2 = r).card ≤ A.card

/-- For some fixed C, at most (1 - 1/C)n distances occur at n/L or more
points. The size threshold may depend on L. -/
def H2 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ L : ℕ, 0 < L → ∃ N : ℕ, ∀ A : Finset ℝ², N ≤ A.card →
    (A : Set ℝ²).IsIsoscelesFree →
    C * ((distanceSet A).filter fun r =>
      A.card ≤ L * (A.offDiag.filter fun p => dist p.1 p.2 = r).card).card +
      A.card ≤ C * A.card

lemma count_pairs : H1 := by
  intro A hf
  constructor
  · unfold distanceSet
    rw [← Finset.card_eq_sum_card_image (fun p : ℝ² × ℝ² => dist p.1 p.2) A.offDiag,
      Finset.offDiag_card, Nat.mul_sub_one]
  · intro r _
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      exact (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1).1
    · rintro ⟨x, y⟩ hp ⟨u, z⟩ hq he
      change x = u at he
      subst u
      obtain ⟨hp', hy⟩ := Finset.mem_filter.mp hp
      obtain ⟨hq', hz⟩ := Finset.mem_filter.mp hq
      obtain ⟨hx, hyA, hxy⟩ := Finset.mem_offDiag.mp hp'
      obtain ⟨_, hzA, hxz⟩ := Finset.mem_offDiag.mp hq'
      apply Prod.ext
      · rfl
      change y = z
      by_contra hyz
      exact hf hyA hx hzA (Ne.symm hxy) hxz hyz
        (Or.inl ((dist_comm y x).trans (hy.trans hz.symm)))

theorem main : H1 → H2 → OMA.R_Erdos657_erdos_657_R2.H2 := by
  intro count gap K
  obtain ⟨C, hC, rich⟩ := gap
  let L := (K + 1) * C
  have hL : 0 < L := Nat.mul_pos (Nat.succ_pos K) hC
  obtain ⟨N, hN⟩ := rich L hL
  refine ⟨max N L, ?_⟩
  intro n hn A hA hf
  subst n
  obtain ⟨hs, hb⟩ := count A hf
  let S := distanceSet A
  let P := fun r : ℝ => A.card ≤ L * (A.offDiag.filter fun p => dist p.1 p.2 = r).card
  let R := (S.filter P).card
  have hr : C * R + A.card ≤ C * A.card := hN A (max_le_iff.mp hn).1 hf
  have hsize : L ≤ A.card := (max_le_iff.mp hn).2
  have hu : L * (A.card - 1) ≤ S.card + L * R := by
    apply Nat.le_of_mul_le_mul_right _ (lt_of_lt_of_le hL hsize)
    calc
      _ = L * (A.card * (A.card - 1)) := by
        rw [Nat.mul_assoc, Nat.mul_comm (A.card - 1)]
      _ = ∑ r ∈ S, L * (A.offDiag.filter fun p => dist p.1 p.2 = r).card := by
        rw [← Finset.mul_sum, hs]
      _ ≤ ∑ r ∈ S, (A.card + if P r then L * A.card else 0) := by
        apply Finset.sum_le_sum
        intro r hr'
        split
        · exact le_trans (Nat.mul_le_mul_left L (hb r hr')) (Nat.le_add_left _ _)
        · rename_i h
          rw [Nat.add_zero]
          exact le_of_not_ge h
      _ = S.card * A.card + R * (L * A.card) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp [R]
      _ = _ := by rw [Nat.add_mul, Nat.mul_assoc L R, Nat.mul_left_comm L R]
  have hg := Nat.mul_le_mul_left (K + 1) hr
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc] at hg
  change L * R + (K + 1) * A.card ≤ L * A.card at hg
  rw [Nat.succ_mul] at hg
  rw [Nat.mul_sub_one] at hu
  change K * A.card ≤ S.card
  omega

end OMA.R_Erdos657_erdos_657_R2_H2_R1
