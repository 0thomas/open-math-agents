import OMAStatements.S_mo_19025
import Mathlib

open Set

namespace OMA.P19025

/-- `f x = |x|` as a map `ℝ → [0, ∞)`. -/
noncomputable def f : C(ℝ, NNReal) :=
  ⟨fun x => ⟨|x|, abs_nonneg x⟩, continuous_abs.subtype_mk _⟩

/-- `g y = y cos (π y)` as a map `[0, ∞) → ℝ`. -/
noncomputable def g : C(NNReal, ℝ) :=
  ⟨fun y => (y : ℝ) * Real.cos ((y : ℝ) * Real.pi), by fun_prop⟩

lemma f_coe (x : ℝ) : ((f x : NNReal) : ℝ) = |x| := rfl

lemma g_apply (y : NNReal) : g y = (y : ℝ) * Real.cos ((y : ℝ) * Real.pi) := rfl

lemma f_surj : Function.Surjective f := by
  intro y
  refine ⟨(y : ℝ), ?_⟩
  apply Subtype.ext
  exact abs_of_nonneg y.2

lemma g_surj : Function.Surjective g := by
  intro t
  obtain ⟨n, hn⟩ := exists_nat_ge |t|
  have hcont : ContinuousOn (fun y : ℝ => y * Real.cos (y * Real.pi))
      (Icc (2 * n : ℝ) (2 * n + 1)) := by fun_prop
  have c1 : Real.cos ((2 * n : ℝ) * Real.pi) = 1 := by
    have h := Real.cos_nat_mul_pi (2 * n)
    push_cast at h
    rw [h]
    simp
  have c2 : Real.cos ((2 * n + 1 : ℝ) * Real.pi) = -1 := by
    have h := Real.cos_nat_mul_pi (2 * n + 1)
    push_cast at h
    rw [h]
    simp [pow_succ]
  have hb := abs_le.mp hn
  have hmem : t ∈ Icc ((fun y : ℝ => y * Real.cos (y * Real.pi)) (2 * n + 1))
      ((fun y : ℝ => y * Real.cos (y * Real.pi)) (2 * n)) := by
    simp only [c1, c2]
    constructor <;> linarith [hb.1, hb.2]
  obtain ⟨y, hy, hyt⟩ := intermediate_value_Icc' (by linarith) hcont hmem
  have h0 : (0 : ℝ) ≤ 2 * n := by positivity
  exact ⟨⟨y, by linarith [hy.1]⟩, hyt⟩

/-- Straight-line homotopy between two maps into `[0, ∞)`. -/
noncomputable def nnHomotopy {X : Type} [TopologicalSpace X] (F G : C(X, NNReal)) :
    ContinuousMap.Homotopy F G where
  toFun p := ⟨(1 - (p.1 : ℝ)) * (F p.2 : ℝ) + (p.1 : ℝ) * (G p.2 : ℝ),
    add_nonneg (mul_nonneg (unitInterval.one_minus_nonneg p.1) (F p.2).2)
      (mul_nonneg (unitInterval.nonneg p.1) (G p.2).2)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop
  map_zero_left x := by
    apply Subtype.ext
    simp
  map_one_left x := by
    apply Subtype.ext
    simp

lemma not_homeo (e : ℝ ≃ₜ NNReal) : False := by
  have hpc : IsPreconnected (e.symm '' (Ioi (0 : NNReal))) :=
    isPreconnected_Ioi.image _ e.symm.continuous.continuousOn
  have hm : ∀ x : ℝ, x ≠ e.symm 0 → x ∈ e.symm '' (Ioi (0 : NNReal)) := by
    intro x hx
    refine ⟨e x, ?_, by simp⟩
    rw [mem_Ioi, pos_iff_ne_zero]
    intro h
    apply hx
    rw [← h]
    simp
  have hmem := hpc.Icc_subset (hm (e.symm 0 - 1) (sub_one_lt _).ne)
    (hm (e.symm 0 + 1) (lt_add_one _).ne')
    (show e.symm 0 ∈ Icc (e.symm 0 - 1) (e.symm 0 + 1) by constructor <;> linarith)
  obtain ⟨y, hy, hya⟩ := hmem
  have hy0 := e.symm.injective hya
  rw [hy0] at hy
  exact lt_irrefl (0 : NNReal) hy

end OMA.P19025

open OMA.P19025 in
theorem OMA.solution : type_of% @OMA.S_mo_19025.main := by
  refine ⟨ℝ, NNReal, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, f, g, ?_, ?_, ?_, ?_⟩
  · exact ⟨ContinuousMap.Homotopy.affine _ _⟩
  · exact ⟨nnHomotopy _ _⟩
  · rintro ⟨N, N', h1, -⟩
    have hs : Function.Surjective (⇑g ∘ ⇑f) := g_surj.comp f_surj
    have h := h1 1 ((hs.iterate N).range_eq ▸ mem_univ _)
    rw [g_apply, f_coe, abs_one, one_mul, one_mul, Real.cos_pi] at h
    norm_num at h
  · rintro ⟨e⟩
    have hs : Function.Surjective (⇑g ∘ ⇑f) := g_surj.comp f_surj
    have hs' : Function.Surjective (⇑f ∘ ⇑g) := f_surj.comp g_surj
    have h1 : (⋂ n : ℕ, Set.range ((⇑g ∘ ⇑f)^[n + 1])) = univ :=
      iInter_eq_univ.mpr fun n => (hs.iterate (n + 1)).range_eq
    have h2 : (⋂ n : ℕ, Set.range ((⇑f ∘ ⇑g)^[n + 1])) = univ :=
      iInter_eq_univ.mpr fun n => (hs'.iterate (n + 1)).range_eq
    exact not_homeo ((Homeomorph.Set.univ ℝ).symm.trans ((Homeomorph.setCongr h1.symm).trans
      (e.trans ((Homeomorph.setCongr h2).trans (Homeomorph.Set.univ NNReal)))))
