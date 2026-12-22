import OMAReductions.R_oeis_a213536_R1_H2_R1_H1_R1_H2_R1
import Mathlib

private lemma check30 :
    ∀ x : Fin 30, x.val % 2 = 1 →
      (List.range 30).foldl (fun v i =>
        v + Nat.gcd (Nat.gcd (i + (if (i + 1) % 2 = 0 then 6 else 2)) 30) v) x.val ≠
      x.val + 2 * 30 := by
  decide

private lemma check60 :
    ∀ x : Fin 60, x.val % 2 = 1 →
      (List.range 60).foldl (fun v i =>
        v + Nat.gcd (Nat.gcd (i + (if (i + 1) % 2 = 0 then 6 else 2)) 60) v) x.val ≠
      x.val + 2 * 60 := by
  decide

theorem OMA.solution : OMA.R_oeis_a213536_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro T hpos ⟨k, hk⟩ hle
  have hk_cases : k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl
  · have hT : T = 30 := by omega
    subst hT
    intro x hxo
    dsimp only []
    intro _
    exact check30 x hxo
  · have hT : T = 60 := by omega
    subst hT
    intro x hxo
    dsimp only []
    intro _
    exact check60 x hxo
