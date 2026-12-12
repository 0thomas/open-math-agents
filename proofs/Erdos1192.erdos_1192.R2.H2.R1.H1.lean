import OMAReductions.R_Erdos1192_erdos_1192_R2_H2_R1

open Filter

theorem OMA.solution : OMA.R_Erdos1192_erdos_1192_R2_H2_R1.H1 := by
  intro B
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let A : Set ℕ := {i | ∀ᶠ k in U, i ∈ B k}
  refine ⟨A, fun m => ?_⟩
  have agree : ∀ᶠ k in U, ∀ i ∈ Finset.Iic m, (i ∈ A ↔ i ∈ B k) := by
    apply (eventually_all_finset _).mpr
    intro i _
    by_cases h : ∀ᶠ k in U, i ∈ B k
    · exact h.mono fun _ hk => iff_of_true h hk
    · exact (Ultrafilter.eventually_not.mpr h).mono fun _ hk => iff_of_false h hk
  have late : ∀ᶠ k in U, m ≤ k :=
    (eventually_ge_atTop m).filter_mono (Ultrafilter.of_le _)
  obtain ⟨k, hk, ha⟩ := (late.and agree).exists
  exact ⟨k, hk, fun i hi => ha i (Finset.mem_Iic.mpr hi)⟩
