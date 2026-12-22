import OMAReductions.R_oeis_a326406_R1_H2_R1
import Mathlib

open OMA.S_oeis_a326406

private lemma diag_441 : diag 441 = 29 := by
  unfold diag
  rw [Nat.findGreatest_eq_iff]
  refine ⟨by decide, fun _ => by decide, ?_⟩
  intro k hk29 hk441
  have hge : 30 * 31 ≤ k * (k + 1) := Nat.mul_le_mul hk29 (by omega)
  omega

theorem OMA.solution : OMA.R_oeis_a326406_R1_H2_R1.H1 := by
  have h441 : (4 : ℤ) ≤ a 441 := by
    have hnp : ¬ Nat.Prime 441 := by norm_num
    have hp : pos 441 = 5 := by unfold pos; rw [diag_441]
    have hr : row 441 = 5 := by unfold row; rw [diag_441, hp]; rfl
    have hc : col 441 = 24 := by unfold col; rw [diag_441, hr]
    unfold a
    rw [if_neg hnp, hr, hc]
    decide +kernel
  intro N hN
  exact ⟨441, hN, h441⟩
