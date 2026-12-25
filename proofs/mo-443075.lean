import OMAStatements.S_mo_443075
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_443075.main := by
  intro K G V W E D _ _ _ _ _ _ _ _ _ _ e f ρ σ a b hcomp heq
  let τ : G →* Module.End K V :=
    { toFun := fun g => e.symm.toLinearMap.comp ((ρ g).comp e.toLinearMap)
      map_one' := by ext v; simp
      map_mul' := fun g h => by ext v; simp [Module.End.mul_apply] }
  refine ⟨τ, ⟨fun g v => by simp [τ], fun g v => ?_⟩, ?_⟩
  · have h1 := hcomp (τ g v)
    have h2 : b (e (τ g v)) = σ g (b (e v)) := by
      simp [τ, ← heq]
    have h3 : f (a (τ g v)) = σ g (f (a v)) := by
      rw [h1, h2, ← hcomp v]
    exact f.injective (by simpa using h3)
  · intro τ' ⟨hτ', _⟩
    ext g v
    exact e.injective (by rw [hτ']; simp [τ])
