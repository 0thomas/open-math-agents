import OMAStatements.S_mo_179068
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Int.Order.Basic
import Mathlib.Order.WithBot

theorem OMA.solution : type_of% @OMA.S_mo_179068.main := by
  intro U I S
  let R := OMA.S_mo_179068.Smaller I S
  have hnot_acc : ∀ {K : Type} [LinearOrder K] (h : K → U),
      OMA.S_mo_179068.Chain R h → ∀ k : K, (∀ k' : K, ∃ k'' : K, k'' < k') → ¬ Acc R (h k) := by
    intro K _ h hh k hpred hacc
    have aux : ∀ x : U, Acc R x → ∀ a : K, h a = x → False := by
      intro x hax
      induction hax with
      | intro y _ ih =>
        intro a ha
        rcases hpred a with ⟨a', ha'⟩
        have hlt : R (h a') y := by
          rw [← ha]
          exact (hh a' a).mpr ha'
        exact ih (h a') hlt a' rfl
    exact aux (h k) hacc k rfl
  constructor
  · intro huniv L T _ _
    let K := L ×ₗ (WithBot T ×ₗ ℤ)
    rcases huniv K with ⟨e, he⟩
    let f : L → U := fun x => e (toLex (x, toLex (⊥, (0 : ℤ))))
    let g : L → T → U := fun x t => e (toLex (x, toLex (some t, (0 : ℤ))))
    have hpred : ∀ p : K, ∃ q : K, q < p := by
      intro p
      refine ⟨toLex ((ofLex p).1, toLex ((ofLex (ofLex p).2).1, (ofLex (ofLex p).2).2 - 1)), ?_⟩
      exact Prod.Lex.right _ (Prod.Lex.right _ (by change (ofLex (ofLex p).2).2 - 1 < (ofLex (ofLex p).2).2; omega))
    refine ⟨f, g, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y
      rw [he]
      constructor
      · intro hlt
        rcases Prod.Lex.lt_iff.mp hlt with h1 | ⟨_, h2⟩
        · exact h1
        · rcases Prod.Lex.lt_iff.mp h2 with h21 | ⟨_, h22⟩
          · exact absurd h21 (lt_irrefl _)
          · exact absurd h22 (lt_irrefl _)
      · intro hlt
        exact Prod.Lex.left _ _ hlt
    · intro x
      exact hnot_acc e he (toLex (x, toLex (⊥, (0 : ℤ)))) hpred
    · intro x t₁ t₂
      rw [he]
      constructor
      · intro hlt
        rcases Prod.Lex.lt_iff.mp hlt with h1 | ⟨_, h2⟩
        · exact absurd h1 (lt_irrefl _)
        · rcases Prod.Lex.lt_iff.mp h2 with h21 | ⟨_, h22⟩
          · exact WithBot.coe_lt_coe.mp h21
          · exact absurd h22 (lt_irrefl _)
      · intro hlt
        exact Prod.Lex.right _ (Prod.Lex.left _ _ (WithBot.coe_lt_coe.mpr hlt))
    · intro x t
      exact hnot_acc e he (toLex (x, toLex (some t, (0 : ℤ)))) hpred
    · intro x y hxy t
      constructor
      · rw [he]
        exact Prod.Lex.right _ (Prod.Lex.left _ _ (WithBot.bot_lt_coe t))
      · rw [he]
        exact Prod.Lex.left _ _ hxy
  · intro hstrong L _
    rcases hstrong L PUnit with ⟨f, _, hf, _, _, _, _⟩
    exact ⟨f, hf⟩
