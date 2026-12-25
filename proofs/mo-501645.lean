import OMAStatements.S_mo_501645

theorem OMA.solution : type_of% @OMA.S_mo_501645.main := by
  intro C D _ _ f hf hco hdir X T u hu hcomp v hv
  choose i hi using hco
  let w (d : D) (x : X d) := v (i d) (u (hi d) x)
  have well (d : D) (j : C) (h : d ≤ f j) (x : X d) : w d x = v j (u h x) := by
    obtain ⟨k, h₁, h₂⟩ := hdir d (i d) j (hi d) h
    unfold w
    rw [← hv _ _ h₁, ← hv j _ h₂,hcomp,hcomp]
  refine ⟨w,⟨?_,?_⟩,?_⟩
  · intro a b h x
    rw [well b (i b) (hi b),hcomp, well a (i b) (h.trans (hi b))]
  · intro j
    funext x
    rw [well _ j (le_refl _),hu]
  · intro t ht
    funext d x
    rw [← ht.1 d _ (hi d),ht.2]

