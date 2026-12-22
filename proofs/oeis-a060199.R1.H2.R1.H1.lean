import OMAReductions.R_oeis_a060199_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a060199_R1_H2_R1.H1 := by
  rintro n ⟨p₁, p₂, p₃, p₄, h12, h23, h34, hp1, hp2, hp3, hp4, hlo, hhi⟩
  let F : Finset ℕ := {p₁, p₂, p₃, p₄}
  have hsub : F ⊆ (Finset.Ioo (n ^ 3) ((n + 1) ^ 3)).filter Nat.Prime := by
    intro q hq
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hq
    rw [Finset.mem_filter, Finset.mem_Ioo]
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨⟨hlo, by omega⟩, hp1⟩
    · exact ⟨⟨by omega, by omega⟩, hp2⟩
    · exact ⟨⟨by omega, by omega⟩, hp3⟩
    · exact ⟨⟨by omega, hhi⟩, hp4⟩
  have hcard : F.card = 4 := by
    simp only [F]
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_singleton]
  exact hcard ▸ Finset.card_le_card hsub
