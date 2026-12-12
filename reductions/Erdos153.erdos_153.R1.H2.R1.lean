import OMAReductions.R_Erdos153_erdos_153_R1

namespace OMA.R_Erdos153_erdos_153_R1_H2_R1

open scoped Pointwise
open Finset

/-- Adding intervals of length k leaves exactly the excess over k in each gap
uncovered. For k = 0 this is the telescoping span identity. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (h : S.Nonempty) (k : ℕ),
    S.max' h - S.min' h + k - (S + range k).card =
      ∑ i : Fin (S.card - 1),
        (((S.orderIsoOfFin rfl ⟨i.val + 1, by omega⟩ : ℕ) -
          (S.orderIsoOfFin rfl ⟨i.val, by omega⟩ : ℕ)) - k)

/-- In the bounded-span regime, count missing points across positive
thickening lengths. This uses only sumset cardinalities and endpoints.
The cutoff may depend on A, so no uniform tail estimate is assumed. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ N : ℕ, ∀ A : Finset ℕ, N ≤ A.card → IsSidon (A : Set ℕ) →
    ∀ h : (A + A).Nonempty,
    (A + A).max' h - (A + A).min' h < M * (A.card * (A.card + 1) / 2) →
    ∃ T : ℕ, M * (A.card * (A.card + 1) / 2) ≤
      ∑ k ∈ range T, ((A + A).max' h - (A + A).min' h + (k + 1) -
        (A + A + range (k + 1)).card)

private lemma tail_bound (g T : ℕ) :
    (∑ k ∈ range T, (g - (k + 1))) ≤ g ^ 2 := by
  have aux : (∑ k ∈ range T, (g - (k + 1))) ≤ min T g * g := by
    induction T with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ]
      by_cases ht : t < g
      · rw [min_eq_left ht.le] at ih
        rw [min_eq_left ht, Nat.succ_mul]
        omega
      · rw [min_eq_right (by omega : g ≤ t)] at ih
        rw [min_eq_right (by omega : g ≤ t + 1)]
        omega
  exact aux.trans (by rw [sq]; exact Nat.mul_le_mul_right g (min_le_right _ _))

theorem main : H1 → H2 → OMA.R_Erdos153_erdos_153_R1.H2 := by
  intro cover dense M
  obtain ⟨N, hN⟩ := dense M
  refine ⟨N + 1, ?_⟩
  intro n hn A hnA hs
  subst n
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < A.card)
  have h : (A + A).Nonempty := ⟨a + a, add_mem_add ha ha⟩
  by_cases small : (A + A).max' h - (A + A).min' h < M * (A.card * (A.card + 1) / 2)
  · obtain ⟨T, hT⟩ := hN A (by omega) hs h small
    apply hT.trans
    simp_rw [cover (A + A) h]
    rw [sum_comm]
    exact sum_le_sum fun _ _ => tail_bound _ T
  · have span := cover (A + A) h 0
    simp only [range_zero, add_empty, card_empty, Nat.add_zero, Nat.sub_zero] at span
    apply (le_of_not_gt small).trans
    rw [span]
    apply sum_le_sum
    intro i _
    exact Nat.le_self_pow (by decide : 2 ≠ 0) _

end OMA.R_Erdos153_erdos_153_R1_H2_R1
