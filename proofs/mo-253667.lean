import OMAStatements.S_mo_253667

theorem OMA.solution : type_of% @OMA.S_mo_253667.main := by
  intro I U f ho hc hd ha
  choose i hi using hc
  let g (z : ℂ) := f (i z) z
  have he (j : I) (z) (hz : z ∈ U j) : g z = f j z := ha _ _ _ (hi z) hz
  refine ⟨g, ⟨?_, he⟩, ?_⟩
  · intro z
    have h := (ho (i z)).mem_nhds (hi z)
    exact ((hd _ z (hi z)).differentiableAt h).congr_of_eventuallyEq
      (Filter.eventually_of_mem h (he (i z)))
  · intro b hb
    funext z
    exact hb.2 _ z (hi z)
