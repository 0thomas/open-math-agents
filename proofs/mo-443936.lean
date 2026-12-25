import OMAStatements.S_mo_443936

theorem OMA.solution : type_of% @OMA.S_mo_443936.main := by
  intro I _ _ A B
  refine ⟨fun i j => Matrix.mul_apply, star_mul A B, ?_⟩
  have f (c : I → I → ℂ) (x y : I) :
      (∑ i, ∑ j, Matrix.single i j (c i j)) x y = c x y := by
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  refine ⟨fun i j => A i j, ?_, ?_⟩
  · ext i j
    rw [f]
  · intro c h
    funext i j
    exact (f c i j).symm.trans (congrArg (fun M : Matrix I I ℂ => M i j) h.symm)
