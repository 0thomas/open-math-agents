import OMAStatements.S_mo_209080
import Mathlib

open OMA.S_mo_209080 in
lemma OMA.feas_iff {m d : ℕ} (X : Samples m d) :
    feasible X ↔ ∃ σ τ, signPiece σ τ X := by
  classical
  constructor
  · intro h
    refine ⟨fun i => decide (firstDiff X i = firstDiff X 0),
      fun i => decide (secondDiff X i = secondDiff X 0), fun i => ?_⟩
    have h1 := (h i 0).1
    have h2 := (h i 0).2
    constructor
    · by_cases hc : firstDiff X i = firstDiff X 0
      · simp [sign, hc]
      · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h' | h'
        · exact absurd h' hc
        · simp [sign, hc, h']
    · by_cases hc : secondDiff X i = secondDiff X 0
      · simp [sign, hc]
      · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h' | h'
        · exact absurd h' hc
        · simp [sign, hc, h']
  · rintro ⟨σ, τ, h⟩ i j
    have hs : ∀ b, sign b ^ 2 = 1 := by intro b; cases b <;> simp [sign]
    constructor
    · rw [(h i).1, (h j).1, mul_pow, mul_pow, hs, hs]
    · rw [(h i).2, (h j).2, mul_pow, mul_pow, hs, hs]

theorem OMA.solution : type_of% @OMA.S_mo_209080.main := by
  intro m d Z X
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(OMA.feas_iff X).mp h1, fun σ τ Y hY => h2 Y ((OMA.feas_iff Y).mpr ⟨σ, τ, hY⟩)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(OMA.feas_iff X).mpr h1, fun Y hY => ?_⟩
    obtain ⟨σ, τ, h⟩ := (OMA.feas_iff Y).mp hY
    exact h2 σ τ Y h
