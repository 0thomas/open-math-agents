import OMAReductions.R_oeis_a071330_R1_H2_R1
import Mathlib

open OMA.S_oeis_a071330

theorem OMA.solution : OMA.R_oeis_a071330_R1_H2_R1.H1 := by
  intro n p q hp hq hpq hsum
  classical
  unfold count
  apply Finset.card_pos.mpr
  refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_, ?_⟩⟩
  · have := hp.two_le; omega
  · omega
  · exact Or.inr ⟨p, 1, hp, by decide, (pow_one p).symm⟩
  · rw [show 2 * n - p = q by omega]
    exact Or.inr ⟨q, 1, hq, by decide, (pow_one q).symm⟩
