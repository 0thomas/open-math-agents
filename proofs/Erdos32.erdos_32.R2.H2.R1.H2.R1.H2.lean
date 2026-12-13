import OMAReductions.R_Erdos32_erdos_32_R2_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos32_erdos_32_R2_H2_R1_H2_R1.H2 := by
  intro c hc M hM
  obtain ⟨N, hN⟩ := hc (4 * M) (by omega)
  let B := 2 * (M * ∑ i ∈ Finset.range N, c i)
  have bound (t : ℕ) :
      N ≤ t → 2 * (M * ∑ i ∈ Finset.range (t + 1), c i) ≤ B + (2 ^ t) ^ 2 := by
    intro ht
    induction t, ht using Nat.le_induction with
    | base =>
      have h := hN N le_rfl
      rw [mul_assoc] at h
      rw [Finset.sum_range_succ, Nat.mul_add]
      unfold B
      omega
    | succ t ht ih =>
      have h := hN (t + 1) (by omega)
      rw [mul_assoc, pow_succ (2 : ℕ) t, mul_pow] at h
      rw [Finset.sum_range_succ, Nat.mul_add, pow_succ (2 : ℕ) t, mul_pow]
      omega
  refine ⟨max N B, fun t ht => ?_⟩
  have hb : B ≤ (2 ^ t) ^ 2 :=
    ((le_max_right N B).trans ht).trans ((Nat.lt_two_pow_self).le.trans (Nat.le_self_pow (by decide) _))
  have := bound t ((le_max_left N B).trans ht)
  omega
