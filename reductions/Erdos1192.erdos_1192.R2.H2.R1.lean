import OMAReductions.R_Erdos1192_erdos_1192_R2

namespace OMA.R_Erdos1192_erdos_1192_R2_H2_R1

open Erdos1192 Filter Finset

/-- Diagonal selection for binary sequences, by successive infinite pigeonhole. -/
def H1 : Prop :=
  ∀ B : ℕ → Finset ℕ, ∃ A : Set ℕ, ∀ m : ℕ, ∃ k : ℕ, m ≤ k ∧
    ∀ i ≤ m, i ∈ A ↔ i ∈ B k

/-- Finite lifting problem. The witnesses at different depths need not be compatible.
Only the initial cutoff and the dyadic energy constant must be uniform. -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r →
    (∃ A : Set ℕ,
      (∀ᶠ n in atTop, f_r A r n > 0) ∧
      (fun (x : ℕ) ↦ ∑ n ∈ range (x + 1), (f_r A r n : ℝ) ^ 2) =O[atTop]
        (fun (x : ℕ) ↦ (x : ℝ))) →
    ∃ N C : ℕ, ∀ k : ℕ, ∃ B : Finset ℕ,
      (∀ n : ℕ, N ≤ n → n ≤ 2 ^ k → f_r ↑B (r + 1) n > 0) ∧
      ∀ j : ℕ, j ≤ k →
        ∑ n ∈ range (2 ^ j + 1), f_r ↑B (r + 1) n ^ 2 ≤ C * 2 ^ j

lemma local_count (A D : Set ℕ) (s n m : ℕ) (hn : n ≤ m)
    (h : ∀ i ≤ m, i ∈ A ↔ i ∈ D) : f_r A s n = f_r D s n := by
  unfold f_r
  apply congrArg Set.ncard
  ext v
  change ((∀ i, v i ∈ A) ∧ ∑ i, v i = n) ↔ ((∀ i, v i ∈ D) ∧ ∑ i, v i = n)
  by_cases hv : ∑ i, v i = n
  · have hi (i : Fin s) : v i ≤ m :=
      (single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
        (hv.le.trans hn)
    simp only [hv, and_true]
    exact forall_congr' fun i => h _ (hi i)
  · simp [hv]

theorem main : H1 → H2 → OMA.R_Erdos1192_erdos_1192_R2.H2 := by
  intro diag lift r hr base
  obtain ⟨N, C, h⟩ := lift r hr base
  choose B hc he using h
  obtain ⟨A, ha⟩ := diag B
  refine ⟨A, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨k, hk, hag⟩ := ha n
    rw [local_count A ↑(B k) (r + 1) n n le_rfl hag]
    exact hc k n hn (hk.trans (Nat.lt_two_pow_self (n := k)).le)
  · refine Asymptotics.isBigO_iff.mpr ⟨(C : ℝ) * 2, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with x hx
    let j := (Nat.log 2 x).succ
    have upper : x < 2 ^ j := Nat.lt_pow_succ_log_self (by decide) x
    have lower : 2 ^ j ≤ 2 * x := by
      unfold j
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
    obtain ⟨k, hk, hag⟩ := ha (2 ^ j)
    have hj : j ≤ k := (Nat.lt_two_pow_self (n := j)).le.trans hk
    have bound : ∑ n ∈ range (x + 1), f_r A (r + 1) n ^ 2 ≤ C * 2 * x := by
      calc
        _ = ∑ n ∈ range (x + 1), f_r ↑(B k) (r + 1) n ^ 2 := by
          apply sum_congr rfl
          intro n hn
          rw [local_count A ↑(B k) (r + 1) n (2 ^ j)
            (by have := mem_range.mp hn; omega) hag]
        _ ≤ ∑ n ∈ range (2 ^ j + 1), f_r ↑(B k) (r + 1) n ^ 2 :=
          sum_le_sum_of_subset (range_mono (by omega))
        _ ≤ C * 2 ^ j := he k j hj
        _ ≤ C * 2 * x := by rw [mul_assoc]; exact Nat.mul_le_mul_left C lower
    simp only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ x by positivity)]
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast bound

end OMA.R_Erdos1192_erdos_1192_R2_H2_R1
