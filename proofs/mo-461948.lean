import OMAStatements.S_mo_461948
open Matrix OMA.S_mo_461948

-- With G F = 0 and P Q = 0 (g and k), apply P or G to an eigenvector in one direction and F or Q in the other.
theorem OMA.solution : type_of% @OMA.S_mo_461948.main := by
  intro a b c F G h A B C i _ _ P Q p q r z
  have g v : G *ᵥ F *ᵥ v = 0 := by simp [h]
  have k v : P *ᵥ Q *ᵥ v = 0 := mulVec_injective_of_isUnit i.isUnit (by
    simp [← Matrix.mul_assoc, p]
    simp [Matrix.mul_assoc, q]
    simp [← Matrix.mul_assoc, ← transpose_mul, h])
  simp only [Eig, ← mulVec_mulVec, add_mulVec, eq_comm (b := r • _)]
  exact ⟨fun ⟨v, n, e⟩ => if j : P *ᵥ v = 0
      then .inr ⟨G *ᵥ v, fun c => by simp_all, by rw [← mulVec_smul, e, mulVec_add, g, zero_add]⟩
      else .inl ⟨_, j, by rw [← mulVec_smul, e, mulVec_add, k, add_zero]⟩,
    fun | .inl ⟨v, n, e⟩ => ⟨F *ᵥ v, fun j => by simp_all, by simp [← mulVec_smul, e, g]⟩
        | .inr ⟨v, n, e⟩ => ⟨Q *ᵥ v, fun j => by simp_all, by simp [← mulVec_smul, e, k]⟩⟩
