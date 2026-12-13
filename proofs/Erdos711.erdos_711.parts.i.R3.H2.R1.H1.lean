import OMAReductions.R_Erdos711_erdos_711_parts_i_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R1.H1 := by
  intro j hj K
  refine ⟨(K + 2) ^ (2 * j) + 1, ?_⟩
  intro n hn
  have hex : ∃ k : ℕ, n ≤ k ^ (2 * j) :=
    ⟨n, Nat.le_self_pow (by omega) n⟩
  let k := Nat.find hex
  have hk : n ≤ k ^ (2 * j) := Nat.find_spec hex
  have hlarge : K + 2 < k := by
    by_contra! h
    have := hk.trans (Nat.pow_le_pow_left h (2 * j))
    omega
  refine ⟨k, by omega, hk, ?_⟩
  have hprev : (k - 1) ^ (2 * j) < n :=
    lt_of_not_ge (Nat.find_min hex (show k - 1 < k by omega))
  have hs : k + 1 ≤ (k - 1) ^ 2 := by
    have h : 2 ≤ k - 1 := by omega
    rw [pow_two]
    exact le_trans (show k + 1 ≤ 2 * (k - 1) by omega) (Nat.mul_le_mul_right _ h)
  rw [pow_mul] at hprev
  exact (Nat.pow_le_pow_left hs j).trans hprev.le
