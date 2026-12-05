import OMAStatements.S_mo_236606
import Mathlib

open Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_236606.main := by
  intro m r Q a d₁ d₂ t hQ1 hQ2 ha hd hl A D U W l
  have hll : diagonal l * diagonal (fun i => (l i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hl i)
  have hUU : U * Uᵀ =
      fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) 0 0 (1 : Matrix (Fin r) (Fin r) ℝ) := by
    simp only [U, Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols]
    simp
  have h1 : (1 : Matrix (OMA.S_mo_236606.Index m r) (OMA.S_mo_236606.Index m r) ℝ) =
      fromBlocks 1 0 0 1 := Matrix.fromBlocks_one.symm
  have hD : D = d₁ • (1 : Matrix (OMA.S_mo_236606.Index m r) (OMA.S_mo_236606.Index m r) ℝ) +
      (d₂ - d₁) • (U * Uᵀ) := by
    show fromBlocks (d₁ • (1 : Matrix (Fin m) (Fin m) ℝ)) 0 0
      (d₂ • (1 : Matrix (Fin r) (Fin r) ℝ)) = _
    rw [hUU, h1, Matrix.fromBlocks_smul, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
    simp only [smul_zero, add_zero, ← add_smul, add_sub_cancel]
  have hQl : Q * diagonal l * Qᵀ =
      (t - d₁) • (1 : Matrix (OMA.S_mo_236606.Index m r) (OMA.S_mo_236606.Index m r) ℝ) - A := by
    have hdl : diagonal l =
        (t - d₁) • (1 : Matrix (OMA.S_mo_236606.Index m r) (OMA.S_mo_236606.Index m r) ℝ) -
          diagonal a := by
      rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
    rw [hdl, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ2]
  have hW : Q * W = U := by
    show Q * (Qᵀ * U) = U
    rw [← Matrix.mul_assoc, hQ2, Matrix.one_mul]
  have hW' : Wᵀ * Qᵀ = Uᵀ := by
    rw [← Matrix.transpose_mul, hW]
  have h2 : Q * diagonal l * ((d₂ - d₁) • (diagonal (fun i => (l i)⁻¹) * W) * Wᵀ) * Qᵀ =
      (d₂ - d₁) • (U * Uᵀ) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc Q * diagonal l * (diagonal (fun i => (l i)⁻¹) * W * Wᵀ) * Qᵀ
        = Q * (diagonal l * diagonal (fun i => (l i)⁻¹)) * W * (Wᵀ * Qᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = U * Uᵀ := by rw [hll, Matrix.mul_one, hW, hW']
  have hs : Matrix.scalar (OMA.S_mo_236606.Index m r) t =
      t • (1 : Matrix (OMA.S_mo_236606.Index m r) (OMA.S_mo_236606.Index m r) ℝ) := by
    rw [Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]
  have key : Matrix.scalar (OMA.S_mo_236606.Index m r) t - (A + D) =
      Q * diagonal l * (1 - ((d₂ - d₁) • (diagonal (fun i => (l i)⁻¹) * W)) * Wᵀ) * Qᵀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQl, h2, hD, hs, sub_smul t d₁]
    abel
  have hdet : Q.det * Q.det = 1 := by
    have h3 := congrArg Matrix.det hQ2
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h3
  have hfin : Wᵀ * ((d₂ - d₁) • (diagonal (fun i => (l i)⁻¹) * W)) =
      (d₂ - d₁) • (Wᵀ * diagonal (fun i => (l i)⁻¹) * W) := by
    rw [Matrix.mul_smul, Matrix.mul_assoc]
  rw [Matrix.eval_charpoly, key, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal, Matrix.det_one_sub_mul_comm, Matrix.det_transpose, hfin]
  have hring : ∀ q p x : ℝ, q * q = 1 → q * p * x * q = p * x := by
    intro q p x hq
    linear_combination p * x * hq
  exact hring _ _ _ hdet
