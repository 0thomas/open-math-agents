import OMAStatements.S_mo_460203
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_460203.main := by
  refine ⟨?_, ?_⟩
  · rintro η ⟨h1, h2, h3⟩
    have e : ∀ (b c : ℕ) (g g' : (Fin 1 → Fin 0) → Fin b ⊕ Fin c), g = g' :=
      fun b c g g' => funext fun h => (h 0).elim0
    have g0 : (Fin 1 → Fin 0) → Fin 0 ⊕ Fin 0 := fun h => (h 0).elim0
    have A := h1 0 1 0 1 Fin.elim0 (fun _ => Sum.inr 0)
    have B := h1 0 1 1 0 Fin.elim0 (fun _ => Sum.inl 0)
    have C := h3 1 0 0 1 Fin.elim0 g0
    have D := h2 1 0 1 0 Fin.elim0 g0
    rcases hA : η 0 0 1 (fun _ => Sum.inr 0) with k | k
    · exact (k id).elim0
    rcases hB : η 0 1 0 (fun _ => Sum.inl 0) with k' | k'
    swap
    · exact (k' id).elim0
    rw [hA] at A
    rw [hB] at B
    rcases hC : η 1 0 0 g0 with m | m
    · rw [hC] at C
      have X := A.symm.trans ((congrArg (η 1 0 1) (e 0 1 _ _)).trans C)
      simp at X
    · rw [hC] at D
      have X := B.symm.trans ((congrArg (η 1 1 0) (e 1 0 _ _)).trans D)
      simp at X
  · rintro η ⟨h1, h2, h3⟩
    have e : ∀ (c : ℕ) (g g' : (Fin 1 → Fin 0) → Fin 1 ⊕ Fin c), g = g' :=
      fun c g g' => funext fun h => (h 0).elim0
    have g0 : (Fin 1 → Fin 0) → Fin 1 ⊕ Fin 0 := fun h => (h 0).elim0
    have P := h1 0 1 0 1 Fin.elim0 (fun _ => Sum.inr 0)
    have Q := h3 1 0 0 1 Fin.elim0 g0
    have T := h2 1 0 1 0 Fin.elim0 (fun _ => Sum.inl 0)
    rcases hP : η 0 0 1 (fun _ => Sum.inr 0) with k | k
    · exact (k id).elim0
    rcases hT : η 1 1 0 (fun _ => Sum.inl 0) with k' | k'
    swap
    · exact (k' id).elim0
    rw [hP] at P
    rw [hT] at T
    rcases hQ : η 1 0 0 g0 with m | m
    · rw [hQ] at Q
      have X := P.symm.trans ((congrArg (η 1 0 1) (e 1 _ _)).trans Q)
      simp at X
    · have X := T.symm.trans ((congrArg (η 1 0 0) (e 0 _ _)).trans hQ)
      simp at X
