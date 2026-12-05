import OMAStatements.S_mo_187032
import Mathlib

open OMA.S_mo_187032 MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187032.main) := by
  intro hmain
  classical
  let μ₀ : SignedMeasure unitInterval := VectorMeasure.dirac 0 (1 : ℝ)
  have hμ₀ : μ₀ ≠ 0 := by
    intro h
    have h' := congrArg (fun ν : SignedMeasure unitInterval => ν Set.univ) h
    simp [μ₀] at h'
  let ξ : SignedMeasure unitInterval → ℝ := fun μ => if μ = 0 then 0 else 1
  have hξ : @Continuous _ _ weakStar inferInstance ξ := by
    apply hmain ∅ (fun u hu => ((Set.mem_empty_iff_false u).mp hu).elim) ξ
    intro ε hε
    exact ⟨1, one_pos, fun u hu => ((Set.mem_empty_iff_false u).mp hu).elim⟩
  let h : ℝ → SignedMeasure unitInterval := fun c => c • μ₀
  have hh : @Continuous _ _ inferInstance weakStar h := by
    refine continuous_induced_rng.mpr ?_
    apply continuous_pi
    intro f
    simp only [Function.comp, h, VectorMeasure.integral_smul_vectorMeasure]
    exact continuous_id.smul continuous_const
  have hF : Continuous (ξ ∘ h) := @Continuous.comp _ _ _ _ weakStar _ _ _ hξ hh
  have hseq := (hF.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h0 : (ξ ∘ h) 0 = 0 := by simp [ξ, h]
  have h1 : ∀ n : ℕ, (ξ ∘ h) (1 / ((n : ℝ) + 1)) = 1 := by
    intro n
    have hne : (1 / ((n : ℝ) + 1)) • μ₀ ≠ 0 := smul_ne_zero (by positivity) hμ₀
    simp only [Function.comp, ξ, h, if_neg hne]
  rw [h0] at hseq
  have hconst : Filter.Tendsto ((ξ ∘ h) ∘ fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop
      (nhds 1) := by
    have he : ((ξ ∘ h) ∘ fun n : ℕ => 1 / ((n : ℝ) + 1)) = fun _ => 1 := funext h1
    rw [he]
    exact tendsto_const_nhds
  exact zero_ne_one (tendsto_nhds_unique hseq hconst)
