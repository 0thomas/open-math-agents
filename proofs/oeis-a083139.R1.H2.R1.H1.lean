import OMAReductions.R_oeis_a083139_R1_H2_R1
import Mathlib

private lemma digits_len_le_iff : ∀ (t n : ℕ), (Nat.digits 10 n).length ≤ t ↔ n < 10 ^ t
  | 0, n => by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · rw [Nat.digits_def' (by decide) hpos]
      simp
      omega
  | t + 1, n => by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · rw [Nat.digits_def' (by decide) hpos, List.length_cons, Nat.add_le_add_iff_right,
          digits_len_le_iff t (n / 10), pow_succ]
      have hdiv := Nat.div_add_mod n 10
      have hmod := Nat.mod_lt n (by decide : 0 < 10)
      omega

theorem OMA.solution : OMA.R_oeis_a083139_R1_H2_R1.H1 := by
  intro L p hodd
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, L = m + 1 := ⟨L - 1, by obtain ⟨k, rfl⟩ := hodd; omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 := digits_len_le_iff (m + 1) p
  have h0 := digits_len_le_iff m p
  constructor
  · rintro ⟨hge, hlt⟩
    have hle1 : (Nat.digits 10 p).length ≤ m + 1 := h1.mpr hlt
    have hnot0 : ¬ (Nat.digits 10 p).length ≤ m := fun h => absurd (h0.mp h) (by omega)
    omega
  · intro heq
    have hle1 : (Nat.digits 10 p).length ≤ m + 1 := by omega
    have hnot0 : ¬ (Nat.digits 10 p).length ≤ m := by omega
    refine ⟨?_, h1.mp hle1⟩
    by_contra hlt
    exact hnot0 (h0.mpr (by omega))
