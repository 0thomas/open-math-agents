import OMAStatements.S_mo_348612
import Mathlib

open OMA.S_mo_348612

/-- An injective numeric code for the permutations of `Fin 3`. -/
def OMA.mo348612_code (g : Equiv.Perm (Fin 3)) : ℕ := (g 0).val * 3 + (g 1).val

open OMA in
theorem OMA.mo348612_code_inj :
    ∀ g x : Equiv.Perm (Fin 3), g = x ↔ mo348612_code g = mo348612_code x := by
  decide

theorem OMA.mo348612_cases : ∀ g : Equiv.Perm (Fin 3),
    g = 1 ∨ g = σ ∨ g = σ * σ ∨ g = Equiv.swap 0 1 ∨ g = Equiv.swap 1 2 ∨ g = Equiv.swap 2 0 := by
  decide

theorem OMA.mo348612_code_one : OMA.mo348612_code 1 = 1 := by decide

theorem OMA.mo348612_code_s : OMA.mo348612_code σ = 5 := by decide

theorem OMA.mo348612_code_ss : OMA.mo348612_code (σ * σ) = 6 := by decide

theorem OMA.mo348612_code_a : OMA.mo348612_code (Equiv.swap 0 1) = 3 := by decide

theorem OMA.mo348612_code_b : OMA.mo348612_code (Equiv.swap 1 2) = 2 := by decide

theorem OMA.mo348612_code_c : OMA.mo348612_code (Equiv.swap 2 0) = 7 := by decide

theorem OMA.mo348612_coeff_e (g x : Equiv.Perm (Fin 3)) :
    (e g).coeff x = if OMA.mo348612_code g = OMA.mo348612_code x then 1 else 0 := by
  classical
  by_cases h : g = x
  · subst h
    simp
  · have h' : OMA.mo348612_code g ≠ OMA.mo348612_code x :=
      fun hc => h ((OMA.mo348612_code_inj g x).2 hc)
    simp [Finsupp.single_apply, h, h']

/-- The six coefficients of a combination of the four generators. -/
theorem OMA.mo348612_comb (a b c d : ℂ) (F : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))
    (hF : F = a • e 1 + b • e σ + c • e (σ * σ) + d • t) :
    F.coeff 1 = a ∧ F.coeff σ = b ∧ F.coeff (σ * σ) = c ∧ F.coeff (Equiv.swap 0 1) = d ∧
      F.coeff (Equiv.swap 1 2) = d ∧ F.coeff (Equiv.swap 2 0) = d := by
  subst hF
  simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul, Finsupp.add_apply,
    Finsupp.smul_apply, OMA.mo348612_coeff_e, OMA.mo348612_code_one, OMA.mo348612_code_s,
    OMA.mo348612_code_ss, OMA.mo348612_code_a, OMA.mo348612_code_b, OMA.mo348612_code_c]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_348612.main := by
  refine ⟨fun f => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · -- commuting with `e σ` forces `f` to be constant on the three transpositions
    have hc : ∀ x, f.coeff (σ⁻¹ * x) = f.coeff (x * σ⁻¹) := by
      intro x
      have h0 := congrArg (fun g => g.coeff x) h
      simpa using h0
    have h1 : f.coeff (Equiv.swap 2 0) = f.coeff (Equiv.swap 0 1) := by
      have h0 := hc (Equiv.swap 0 1 * σ)
      rwa [show σ⁻¹ * (Equiv.swap 0 1 * σ) = Equiv.swap 2 0 by decide,
        mul_inv_cancel_right] at h0
    have h2 : f.coeff (Equiv.swap 1 2) = f.coeff (Equiv.swap 0 1) := by
      have h0 := hc (Equiv.swap 1 2 * σ)
      rw [show σ⁻¹ * (Equiv.swap 1 2 * σ) = Equiv.swap 0 1 by decide,
        mul_inv_cancel_right] at h0
      exact h0.symm
    have hf : f = f.coeff 1 • e 1 + f.coeff σ • e σ + f.coeff (σ * σ) • e (σ * σ) +
        f.coeff (Equiv.swap 0 1) • t := by
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := OMA.mo348612_comb (f.coeff 1) (f.coeff σ)
        (f.coeff (σ * σ)) (f.coeff (Equiv.swap 0 1)) _ rfl
      ext x
      rcases OMA.mo348612_cases x with rfl | rfl | rfl | rfl | rfl | rfl
      · exact c1.symm
      · exact c2.symm
      · exact c3.symm
      · exact c4.symm
      · exact h2.trans c5.symm
      · exact h1.trans c6.symm
    rw [hf]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
  · -- the four generators commute with `e σ`, and commuting is linear
    induction h using Submodule.span_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · simp only [MonoidAlgebra.single_mul_single, mul_one, one_mul]
      · rfl
      · simp only [MonoidAlgebra.single_mul_single, mul_assoc]
      · simp only [mul_add, add_mul, MonoidAlgebra.single_mul_single]
        rw [show σ * Equiv.swap 0 1 = Equiv.swap 1 2 * σ by decide,
          show σ * Equiv.swap 1 2 = Equiv.swap 2 0 * σ by decide,
          show σ * Equiv.swap 2 0 = Equiv.swap 0 1 * σ by decide]
        abel
    | zero => simp only [mul_zero, zero_mul]
    | add x y _ _ hx hy => rw [mul_add, add_mul, hx, hy]
    | smul a x _ hx => rw [mul_smul_comm, smul_mul_assoc, hx]
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hF : (0 : MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) =
        g 0 • e 1 + g 1 • e σ + g 2 • e (σ * σ) + g 3 • t := by
      rw [← hg, Fin.sum_univ_four]
      rfl
    obtain ⟨c1, c2, c3, c4, -, -⟩ := OMA.mo348612_comb (g 0) (g 1) (g 2) (g 3) _ hF
    fin_cases i
    · exact c1.symm
    · exact c2.symm
    · exact c3.symm
    · exact c4.symm
