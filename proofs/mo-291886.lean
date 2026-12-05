import OMAStatements.S_mo_291886
import Mathlib

open OMA.S_mo_291886 in
theorem OMA.part1_291886 (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin n) (hf : f ∈ coveringLabelings G) :
    ∃ C : SimpleGraph (Set.range f),
        (∀ x y, C.Adj x y ↔ quotientAdj G f x.val y.val) ∧
        IsCover G C (fun a => ⟨f a, ⟨a, rfl⟩⟩) ∧ ¬ Function.Injective f := by
  simp only [coveringLabelings, Finset.mem_filter, Finset.mem_univ, true_and] at hf
  obtain ⟨⟨a0, b0, hab, hfab⟩, h2, h3⟩ := hf
  refine ⟨⟨fun x y => quotientAdj G f x.val y.val, ⟨?_⟩, ⟨?_⟩⟩, fun x y => Iff.rfl,
    ⟨?_, ?_, ?_⟩, fun hinj => hab (hinj hfab)⟩
  · rintro x y ⟨a, b, hadj, ha, hb⟩
    exact ⟨b, a, hadj.symm, hb, ha⟩
  · rintro x ⟨a, b, hadj, ha, hb⟩
    exact h2 a b hadj (ha.trans hb.symm)
  · rintro ⟨y, a, rfl⟩
    exact ⟨a, rfl⟩
  · intro a b hadj
    exact ⟨a, b, hadj, rfl, rfl⟩
  · intro a y hy
    obtain ⟨w, hw1, hw2, hw3⟩ := h3 a y.val hy
    exact ⟨w, hw1, Subtype.ext hw2, fun t ht1 ht2 => hw3 t ht1 (congrArg Subtype.val ht2)⟩

theorem OMA.solution : type_of% @OMA.S_mo_291886.main := by
  intro n G _
  refine ⟨fun f hf => OMA.part1_291886 n G f hf, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    obtain ⟨C, -, hC, hinj⟩ := OMA.part1_291886 n G f hf
    exact ⟨_, C, _, hC, fun h => hinj (fun a b hab => h (Subtype.ext hab))⟩
  · rintro ⟨V, C, f, ⟨hs, hadj, hlift⟩, hninj⟩
    have key : ∀ a b, Function.surjInv hs (f a) = Function.surjInv hs (f b) → f a = f b := by
      intro a b h
      have h' := congrArg f h
      rwa [Function.surjInv_eq hs, Function.surjInv_eq hs] at h'
    refine ⟨fun a => Function.surjInv hs (f a), ?_⟩
    simp only [OMA.S_mo_291886.coveringLabelings, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_, ?_⟩
    · by_contra hcon
      apply hninj
      intro a b hab
      by_contra hne
      exact hcon ⟨a, b, hne, congrArg (Function.surjInv hs) hab⟩
    · intro a b hab h
      exact (hadj a b hab).ne (key a b h)
    · rintro a y ⟨a', b', hab', ha', rfl⟩
      have h1 : f a' = f a := key a' a ha'
      have hC : C.Adj (f a) (f b') := by
        rw [← h1]
        exact hadj a' b' hab'
      obtain ⟨w, hw1, hw2, hw3⟩ := hlift a (f b') hC
      refine ⟨w, hw1, congrArg (Function.surjInv hs) hw2, ?_⟩
      intro t ht1 ht2
      exact hw3 t ht1 (key t b' ht2)
