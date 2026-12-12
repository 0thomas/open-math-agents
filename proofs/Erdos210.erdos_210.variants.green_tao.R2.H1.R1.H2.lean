import OMAReductions.R_Erdos210_erdos_210_variants_green_tao_R2_H1_R1

open Polynomial EuclideanGeometry
open scoped EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos210_erdos_210_variants_green_tao_R2_H1_R1.H2 := by
  intro c F p x hp hcol hzero
  obtain ⟨a, v, hline⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hcol
  obtain ⟨u, hu⟩ := hline x (Set.mem_insert _ _)
  choose t ht using fun i => hline (p i) (Set.mem_insert_of_mem _ (Set.mem_range_self i))
  have hinj : Function.Injective t := by
    intro i j hij
    apply hp
    rw [ht i, ht j, hij]
  let A : ℝ[X] := X * C (v 0) + C (a 0)
  let B : ℝ[X] := X * C (v 1) + C (a 1)
  let P := C (c 0) + C (c 1) * A + C (c 2) * B + C (c 3) * A ^ 2 +
    C (c 4) * A * B + C (c 5) * B ^ 2 + C (c 6) * A ^ 3 +
    C (c 7) * A ^ 2 * B + C (c 8) * A * B ^ 2 + C (c 9) * B ^ 3
  have heval (r : ℝ) : P.eval r = F (r • v +ᵥ a) := by
    simp only [P, A, B, F, eval_add, eval_mul, eval_C, eval_X, eval_pow, vadd_eq_add,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hdeg : P.natDegree ≤ 3 := by
    unfold P A B
    compute_degree!
  have hP : P = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hinj
    · intro i
      rw [heval, ← ht i, hzero]
    · simpa using Nat.lt_succ_of_le hdeg
  rw [hu, ← heval, hP, eval_zero]
