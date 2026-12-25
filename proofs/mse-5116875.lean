import OMAStatements.S_mse_5116875
import Mathlib

namespace OMA_H_O
open Manifold
open scoped Manifold ContDiff BigOperators
open OMA.S_mse_5116875

lemma rp_sub : Subsingleton ↥(RP 0) := by
  constructor
  rintro ⟨P, v, hv, rfl⟩ ⟨Q, w, hw, rfl⟩
  apply Subtype.ext
  funext i j
  fin_cases i
  fin_cases j
  simp at hv hw ⊢
  rcases hv with h | h <;> rcases hw with h' | h' <;> simp [h, h']

lemma rp_ne : Nonempty ↥(RP 0) := ⟨⟨_, fun _ => 1, by simp, rfl⟩⟩

lemma cp_sub : Subsingleton ↥(CP 0) := by
  have key : ∀ z : ℂ, ‖z‖ ^ 2 = 1 → z * star z = 1 := by
    intro z hz
    have := Complex.mul_conj' z
    rw [show star z = (starRingEnd ℂ) z from rfl, this]
    exact_mod_cast hz
  constructor
  rintro ⟨P, v, hv, rfl⟩ ⟨Q, w, hw, rfl⟩
  apply Subtype.ext
  funext i j
  rw [Fin.sum_univ_one] at hv hw
  have hi : i = 0 := Fin.ext (by omega)
  have hj : j = 0 := Fin.ext (by omega)
  subst hi
  subst hj
  exact (key _ hv).trans (key _ hw).symm

lemma cp_ne : Nonempty ↥(CP 0) := ⟨⟨_, fun _ => 1, by simp, rfl⟩⟩

lemma diffeo (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M]
    (hs : Subsingleton M) (hn : Nonempty M) :
    Nonempty (Diffeomorph (𝓡 0) (𝓡 0) M (EuclideanSpace ℝ (Fin 0)) ∞) := by
  obtain ⟨x⟩ := hn
  exact ⟨{ toFun := fun _ => 0
           invFun := fun _ => x
           left_inv := fun _ => Subsingleton.elim _ _
           right_inv := fun _ => Subsingleton.elim _ _
           contMDiff_toFun := contMDiff_const
           contMDiff_invFun := contMDiff_const }⟩

lemma dim (d : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    (hs : Subsingleton M) (hn : Nonempty M) : d = 0 := by
  by_contra hd
  obtain ⟨x⟩ := hn
  haveI : NeZero d := ⟨hd⟩
  haveI : Nonempty (Fin d) := ⟨0⟩
  haveI : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  let e := chartAt (EuclideanSpace ℝ (Fin d)) x
  have hx : e x ∈ e.target := e.map_source (mem_chart_source _ x)
  have ht : e.target = {e x} := by
    apply Set.eq_singleton_iff_unique_mem.2
    refine ⟨hx, fun y hy => ?_⟩
    rw [← e.right_inv hy]
    exact congrArg e (Subsingleton.elim _ _)
  have ho := e.open_target
  rw [ht] at ho
  haveI := Module.punctured_nhds_neBot ℝ (EuclideanSpace ℝ (Fin d)) (e x)
  exact not_isOpen_singleton (e x) ho

lemma hsub (M X : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M]
    [TopologicalSpace X] (hs : Subsingleton X) (hn : Nonempty X)
    (h : ContinuousMap.HomotopyEquiv M X) : Subsingleton M ∧ Nonempty M := by
  obtain ⟨x⟩ := hn
  haveI : Unique X := ⟨⟨x⟩, fun _ => Subsingleton.elim _ _⟩
  haveI : ContractibleSpace M := h.contractibleSpace
  haveI : DiscreteTopology M := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) M
  exact ⟨Set.subsingleton_univ_iff.1 isPreconnected_univ.subsingleton, ⟨h.invFun x⟩⟩

end OMA_H_O

open OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mse_5116875.main := by
  constructor
  · intro d M _ _ _ h
    have hM : Subsingleton M ∧ Nonempty M := by
      rcases h with ⟨⟨h⟩⟩ | ⟨⟨h⟩⟩
      · haveI := rp_sub
        exact ⟨h.toEquiv.subsingleton, rp_ne.map h.symm⟩
      · haveI := cp_sub
        exact ⟨h.toEquiv.subsingleton, cp_ne.map h.symm⟩
    have hd := dim d M hM.1 hM.2
    subst hd
    exact ⟨rfl, diffeo M hM.1 hM.2⟩
  · intro M _ _ _ h
    have hM : Subsingleton M ∧ Nonempty M := by
      rcases h with ⟨⟨h⟩⟩ | ⟨⟨h⟩⟩
      · exact hsub M _ rp_sub rp_ne h
      · exact hsub M _ cp_sub cp_ne h
    exact diffeo M hM.1 hM.2
