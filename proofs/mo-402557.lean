import OMAStatements.S_mo_402557
import Mathlib

open CategoryTheory FirstOrder FirstOrder.Language OMA.S_mo_402557

theorem OMA.solution : type_of% @OMA.S_mo_402557.main := by
  intro σ τ S T C D F
  constructor
  · rintro ⟨Γ, hΓ⟩ U M hM
    have hall : ∀ A, ((F.obj A).model : Type _) ⊨ Γ := by
      intro A
      have hA : F.obj A ∈ Set.range F.obj := ⟨A, rfl⟩
      rw [hΓ] at hA
      exact hA
    have hP : (Filter.Product (U : Filter (Models S C))
        (fun A => ((F.obj A).model : Type _))) ⊨ Γ := by
      rw [Theory.model_iff]
      intro φ hφ
      rw [Ultraproduct.sentence_realize]
      exact Filter.Eventually.of_forall (fun A => (Theory.model_iff Γ).mp (hall A) φ hφ)
    have hMΓ : (M.model : Type _) ⊨ Γ := hM.theory_model_iff.mp hP
    rw [hΓ]
    exact hMΓ
  · intro h
    refine ⟨{φ : τ.Sentence | ∀ A, ((F.obj A).model : Type _) ⊨ φ}, ?_⟩
    ext M
    constructor
    · rintro ⟨A, rfl⟩
      rw [Set.mem_ofPred_eq, Theory.model_iff]
      intro φ hφ
      exact hφ A
    · intro hM
      have hM' : ∀ φ : τ.Sentence, (∀ A, ((F.obj A).model : Type _) ⊨ φ) →
          (M.model : Type _) ⊨ φ :=
        fun φ hφ => (Theory.model_iff _).mp hM φ hφ
      have hne : ∀ φ : τ.Sentence, (M.model : Type _) ⊨ φ →
          ∃ A, ((F.obj A).model : Type _) ⊨ φ := by
        intro φ hφ
        by_contra hcon
        push Not at hcon
        exact ((Sentence.realize_not _).mp (hM' φ.not (fun A => (Sentence.realize_not _).mpr (hcon A)))) hφ
      let f : {φ : τ.Sentence // (M.model : Type _) ⊨ φ} → Filter (Models S C) :=
        fun φ => Filter.principal {A | ((F.obj A).model : Type _) ⊨ φ.1}
      have : Nonempty {φ : τ.Sentence // (M.model : Type _) ⊨ φ} :=
        ⟨⟨⊤, Sentence.realize_top _⟩⟩
      have hd : Directed (· ≥ ·) f := by
        intro φ ψ
        refine ⟨⟨φ.1 ⊓ ψ.1, Formula.realize_inf.mpr ⟨φ.2, ψ.2⟩⟩, ?_, ?_⟩
        · exact Filter.principal_mono.mpr (fun A hA => (Formula.realize_inf.mp hA).1)
        · exact Filter.principal_mono.mpr (fun A hA => (Formula.realize_inf.mp hA).2)
      have hnb : (iInf f).NeBot := Filter.iInf_neBot_of_directed' hd
        (fun φ => Filter.principal_neBot_iff.mpr (hne φ.1 φ.2))
      have hU : ∀ φ : τ.Sentence, (M.model : Type _) ⊨ φ →
          (Filter.Product ((Ultrafilter.of (iInf f) : Ultrafilter (Models S C)) :
            Filter (Models S C)) (fun A => ((F.obj A).model : Type _))) ⊨ φ := by
        intro φ hφ
        rw [Ultraproduct.sentence_realize]
        have hmem : {A | ((F.obj A).model : Type _) ⊨ φ} ∈
            ((Ultrafilter.of (iInf f) : Ultrafilter (Models S C)) : Filter (Models S C)) :=
          (Ultrafilter.of_le (iInf f)) ((iInf_le f ⟨φ, hφ⟩) (Filter.mem_principal_self _))
        exact hmem
      apply h (Ultrafilter.of (iInf f)) M
      rw [elementarilyEquivalent_iff]
      intro φ
      constructor
      · intro hP
        by_contra hcon
        exact ((Sentence.realize_not _).mp (hU φ.not ((Sentence.realize_not _).mpr hcon))) hP
      · exact hU φ
