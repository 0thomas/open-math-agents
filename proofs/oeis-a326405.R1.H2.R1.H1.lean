import OMAReductions.R_oeis_a326405_R1_H2_R1
import Mathlib

open OMA.S_oeis_a326405

private lemma diag_287 : diag 287 = 23 := by
  unfold diag
  rw [Nat.findGreatest_eq_iff]
  refine ⟨by decide, fun _ => by decide, ?_⟩
  intro k hk23 hk287
  have hge : 24 * 25 ≤ k * (k + 1) := Nat.mul_le_mul hk23 (by omega)
  omega

theorem OMA.solution : OMA.R_oeis_a326405_R1_H2_R1.H1 := by
  have h287 : (4 : ℤ) ≤ a 287 := by
    have hnp : ¬ Nat.Prime 287 := by norm_num
    have hr : row 287 = 10 := by unfold row; rw [diag_287]
    have hc : col 287 = 13 := by unfold col; rw [diag_287, hr]
    unfold a
    rw [if_neg hnp, hr, hc]
    decide +kernel
  intro N hN
  exact ⟨287, hN, h287⟩
