import OMAStatements.S_arxiv_1911_04281
open CategoryTheory Limits Module Submodule
theorem OMA.solution : type_of% @OMA.S_arxiv_1911_04281.main := by
  intro C _ _ _ _ S h ⟨e⟩
  have := h.mono_f
  let a {Y Z} (f : Y ⟶ Z) := Linear.rightComp ℂ S.X₃ f
  have ⟨s,t⟩ := (a S.g).range_eq_top.1 (by_contra fun k => by
    have := LinearMap.finrank_le_finrank_of_surjective (f:=(a (e.hom≫biprod.fst)).prod (a (e.hom≫biprod.snd))) fun x => ⟨biprod.lift x.1 x.2≫e.inv, by ext <;> simp [a]⟩
    have : (a S.g).ker ≤ (a S.f).range := fun x i => ⟨_, h.exact.lift_f x i⟩
    grind [finrank_mono this, finrank_lt k, (a S.g).finrank_range_add_finrank_ker, (a S.f).finrank_range_le, finrank_prod]) (𝟙 _)
  exact ⟨.ofExactOfSection S h.exact s t this⟩
