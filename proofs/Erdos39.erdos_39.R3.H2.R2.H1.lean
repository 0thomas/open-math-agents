import OMAReductions.R_Erdos39_erdos_39_R3_H2_R2

open Filter

theorem OMA.solution : OMA.R_Erdos39_erdos_39_R3_H2_R2.H1 := by
  intro B hB
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let A : Set ℕ := {x | ∀ᶠ m in U, x ∈ B m}
  refine ⟨A, ?_, ?_⟩
  · intro a ha b hb c hc d hd he
    have mem (x : ℕ) (hx : x ∈ A) : ∀ᶠ m in U, x ∈ B m := hx
    obtain ⟨m, ha', hb', hc', hd'⟩ :=
      ((mem a ha).and ((mem b hb).and ((mem c hc).and (mem d hd)))).exists
    exact hB m a ha' b hb' c hc' d hd' he
  · intro r
    have agree : ∀ᶠ m in U, ∀ x ∈ Set.Icc 1 r, (x ∈ A ↔ x ∈ B m) := by
      apply (eventually_all_finite (Set.finite_Icc 1 r)).2
      intro x _
      by_cases hx : x ∈ A
      · exact (show ∀ᶠ m in U, x ∈ B m from hx).mono fun _ h => iff_of_true hx h
      · have hn : ∀ᶠ m in U, x ∉ B m := Ultrafilter.eventually_not.mpr hx
        exact hn.mono fun _ h => iff_of_false hx h
    have late : ∀ᶠ m in U, r ≤ m :=
      (eventually_ge_atTop r).filter_mono (Ultrafilter.of_le atTop)
    obtain ⟨m, hm, h⟩ := (late.and agree).exists
    refine ⟨m, hm, ?_⟩
    ext x
    exact and_congr_right (h x)
