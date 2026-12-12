import OMAStatements.S_mo_150906
import Mathlib

open OMA.S_mo_150906 Equiv

theorem OMA.solution : type_of% @OMA.S_mo_150906.main := by
  refine ⟨1, by norm_num, fun N G _ => ?_⟩
  have hcard : ∀ σ : Perm (Fin N), localMaximaCard G σ ≤ N := by
    intro σ
    unfold localMaximaCard localMaximaValues
    exact Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
  have hsum :
      ∑ σ : Perm (Fin N), (localMaximaCard G σ : ℝ) ≤
        (Fintype.card (Perm (Fin N)) : ℝ) * (N : ℝ) := by
    calc
      ∑ σ : Perm (Fin N), (localMaximaCard G σ : ℝ)
        ≤ ∑ _σ : Perm (Fin N), (N : ℝ) :=
          Finset.sum_le_sum (fun σ _ => Nat.cast_le.mpr (hcard σ))
      _ = (Fintype.card (Perm (Fin N)) : ℝ) * (N : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [expectedLocalMaxima,
    div_le_iff₀ (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨Equiv.refl _⟩))]
  calc
    ∑ σ : Perm (Fin N), (localMaximaCard G σ : ℝ)
      ≤ (Fintype.card (Perm (Fin N)) : ℝ) * (N : ℝ) := hsum
    _ = 1 * (N : ℝ) * (Fintype.card (Perm (Fin N)) : ℝ) := by ring
