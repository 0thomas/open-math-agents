import OMAReductions.R_Erdos1087_erdos_1087_R2_H2_R2_H2_R1

open Finset Erdos1087 EuclideanGeometry
open scoped EuclideanGeometry Classical

private lemma rich_row (P : Finset ℝ²) (k : ℕ) (hk : 4 * P.card < k^2) (x : ℝ²) :
    (P.filter fun y => k ≤
      (P.filter fun a => x ≠ y ∧ dist a x = dist a y).card).card * k ≤ 2 * P.card := by
  let F := fun y : ℝ² => P.filter fun a => x ≠ y ∧ dist a x = dist a y
  have overlap (y z : ℝ²) (hne : y ≠ z) : (F y ∩ F z).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    by_contra hab
    simp only [F, mem_inter, mem_filter] at ha hb
    obtain ⟨⟨_, hxy, hay⟩, _, hxz, haz⟩ := ha
    obtain ⟨⟨_, _, hby⟩, _, _, hbz⟩ := hb
    have hd : Module.finrank ℝ ℝ² = 2 := by simp
    have h := eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hd hab hxy
      (dist_comm x a) ((dist_comm y a).trans hay.symm) ((dist_comm z a).trans haz.symm)
      (dist_comm x b) ((dist_comm y b).trans hby.symm) ((dist_comm z b).trans hbz.symm)
    exact h.elim hxz.symm hne.symm
  let S := P.filter fun y => k ≤ (F y).card
  have bound (T : Finset ℝ²) (ht : T ⊆ S) (hs : T.card ≤ k / 2 + 1) :
      T.card * k ≤ 2 * (T.biUnion F).card := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert y T hy ih =>
      rw [card_insert_of_notMem hy] at hs ⊢
      rw [biUnion_insert, Nat.add_mul, one_mul]
      have prev := ih (Subset.trans (subset_insert _ _) ht) (by omega)
      have big : k ≤ (F y).card := (mem_filter.mp (ht (mem_insert_self _ _))).2
      have small : (F y ∩ T.biUnion F).card ≤ T.card := by
        rw [inter_biUnion]
        simpa using card_biUnion_le_card_mul T (fun z => F y ∩ F z) 1
          (fun z hz => overlap y z (by rintro rfl; contradiction))
      have := card_union_add_card_inter (F y) (T.biUnion F)
      omega
  have estimate (T : Finset ℝ²) (ht : T ⊆ S) (hs : T.card ≤ k / 2 + 1) :
      T.card * k ≤ 2 * P.card := by
    refine (bound T ht hs).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro a ha
    obtain ⟨y, _, hay⟩ := mem_biUnion.mp ha
    exact (mem_filter.mp hay).1
  apply estimate S (Subset.rfl)
  by_contra! h
  obtain ⟨T, ht, he⟩ := exists_subset_card_eq (le_of_lt h)
  have hh := estimate T ht he.le
  have hm := Nat.mul_le_mul_right k (show k ≤ 2 * T.card by omega)
  nlinarith

theorem OMA.solution : OMA.R_Erdos1087_erdos_1087_R2_H2_R2_H2_R1.H2 := by
  intro P k hk
  norm_cast
  conv_lhs =>
    lhs
    rw [← mul_one ((Finset.card _) : ℕ), ← smul_eq_mul, ← sum_const, sum_filter, sum_product]
  rw [sum_mul]
  calc
    _ ≤ ∑ _x ∈ P, 2 * P.card := by
      apply sum_le_sum
      intro x _
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      exact rich_row P k hk x
    _ = _ := by rw [sum_const, smul_eq_mul]; ring
