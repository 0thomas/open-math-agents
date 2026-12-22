import OMAReductions.R_oeis_a066065_R1_H2_R1
import Mathlib

open OMA.S_oeis_a066065

theorem OMA.solution : OMA.R_oeis_a066065_R1_H2_R1.H1 := by
  intro p hp h31 h50
  have hmem : p ∈ (Finset.Icc 32 50).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h50⟩, hp⟩
  have hdec : ∀ r ∈ (Finset.Icc 32 50).filter Nat.Prime,
      r = 37 ∨ r = 41 ∨ r = 43 ∨ r = 47 := by
    decide
  rcases hdec p hmem with rfl | rfl | rfl | rfl
  · refine ⟨3, by norm_num, by decide, ?_⟩
    have hc : concat 37 3 = 373 := by decide
    rw [hc]; norm_num
  · refine ⟨11, by norm_num, by decide, ?_⟩
    have hc : concat 41 11 = 4111 := by decide
    rw [hc]; norm_num
  · refine ⟨3, by norm_num, by decide, ?_⟩
    have hc : concat 43 3 = 433 := by decide
    rw [hc]; norm_num
  · refine ⟨23, by norm_num, by decide, ?_⟩
    have hc : concat 47 23 = 4723 := by decide
    rw [hc]; norm_num
