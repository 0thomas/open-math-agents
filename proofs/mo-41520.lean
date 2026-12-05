import OMAStatements.S_mo_41520
import Mathlib

namespace OMA.S_mo_41520

lemma energy_disjoint {V W : Type*} (E : Finset (V × V)) (F : Finset (W × W))
    (s : V ⊕ W → Bool) :
    energy (disjoint E F) s =
      energy E (fun v => s (Sum.inl v)) + energy F (fun w => s (Sum.inr w)) := by
  classical
  unfold energy disjoint
  rw [Finset.sum_union, Finset.sum_map, Finset.sum_map]
  · rfl
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_map] at hx hx'
    obtain ⟨a, _, rfl⟩ := hx
    obtain ⟨b, _, hb⟩ := hx'
    simp [Prod.ext_iff] at hb

lemma magnetization_sum {V W : Type*} [Fintype V] [Fintype W] (s : V ⊕ W → Bool) :
    magnetization s =
      magnetization (fun v => s (Sum.inl v)) + magnetization (fun w => s (Sum.inr w)) := by
  unfold magnetization
  rw [Fintype.sum_sum_type]

lemma partition_eq {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (V × V)) (J h : ℝ) :
    partition E J h =
      ∑ s : V → Bool, Real.exp (J * energy E s + h * magnetization s) := by
  unfold partition
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext x
  simp

lemma partition_disjoint {V W : Type*} [Fintype V] [Fintype W] (E : Finset (V × V))
    (F : Finset (W × W)) (J h : ℝ) :
    partition (disjoint E F) J h = partition E J h * partition F J h := by
  classical
  rw [partition_eq, partition_eq, partition_eq, Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow V W Bool)
  intro s
  rw [← Real.exp_add, energy_disjoint, magnetization_sum]
  congr 1
  simp only [Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk, Function.comp_def]
  ring

lemma partition_unit (J h : ℝ) :
    partition (∅ : Finset (Unit × Unit)) J h = Real.exp h + Real.exp (-h) := by
  rw [partition_eq,
    Fintype.sum_equiv (Equiv.funUnique Unit Bool) _ (fun b => Real.exp (h * spin b))]
  · simp [spin]
  · intro s
    simp [energy, magnetization]

lemma partition_edge (x : ℝ) :
    partition ({(false, true)} : Finset (Bool × Bool)) x 0 =
      2 * Real.exp x + 2 * Real.exp (-x) := by
  rw [partition_eq, Fintype.sum_equiv (Equiv.boolArrowEquivProd Bool) _
    (fun p => Real.exp (x * (spin p.1 * spin p.2)))]
  · rw [Fintype.sum_prod_type]
    simp [spin]
    ring
  · intro s
    simp [energy]

lemma differentiable_h {V : Type*} [Fintype V] (E : Finset (V × V)) (J : ℝ) :
    Differentiable ℝ (fun h => partition E J h) := by
  unfold partition
  fun_prop

lemma differentiable_J {V : Type*} [Fintype V] (E : Finset (V × V)) :
    Differentiable ℝ (fun x => partition E x 0) := by
  unfold partition
  fun_prop

end OMA.S_mo_41520

open OMA.S_mo_41520

theorem OMA.solution : type_of% @OMA.S_mo_41520.main := by
  intro V _ E
  refine ⟨?_, ?_, ?_⟩
  · intro J h hh
    have hne : Real.exp h - Real.exp (-h) ≠ 0 := by
      intro H
      have := Real.exp_injective (sub_eq_zero.mp H)
      exact hh (by linarith)
    have h1 : HasDerivAt (fun y => Real.exp y + Real.exp (-y))
        (Real.exp h - Real.exp (-h)) h := by
      have ha : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-h) * (-1)) h :=
        (hasDerivAt_neg h).exp
      exact ((Real.hasDerivAt_exp h).add ha).congr_deriv (by ring)
    have h2 := ((differentiable_h E J h).hasDerivAt).mul h1
    have h3 : partition (isolated E) J =
        fun y => partition E J y * (Real.exp y + Real.exp (-y)) := by
      funext y
      unfold isolated
      rw [partition_disjoint, partition_unit]
    have key : deriv (partition (isolated E) J) h =
        deriv (fun h => partition E J h) h * (Real.exp h + Real.exp (-h)) +
          partition E J h * (Real.exp h - Real.exp (-h)) := by
      rw [h3]
      exact h2.deriv
    rw [eq_div_iff hne, key]
    ring
  · intro J hJ
    have hne : 2 * Real.exp J - 2 * Real.exp (-J) ≠ 0 := by
      intro H
      have : Real.exp J = Real.exp (-J) := by linarith
      have := Real.exp_injective this
      exact hJ (by linarith)
    have h1 : HasDerivAt (fun y => 2 * Real.exp y + 2 * Real.exp (-y))
        (2 * Real.exp J - 2 * Real.exp (-J)) J := by
      have ha : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-J) * (-1)) J :=
        (hasDerivAt_neg J).exp
      exact (((Real.hasDerivAt_exp J).const_mul 2).add (ha.const_mul 2)).congr_deriv
        (by ring)
    have h2 := ((differentiable_J E J).hasDerivAt).mul h1
    have h3 : (fun x => partition (oneEdge E) x 0) =
        fun y => partition E y 0 * (2 * Real.exp y + 2 * Real.exp (-y)) := by
      funext y
      unfold oneEdge
      rw [partition_disjoint, partition_edge]
    have key : deriv (fun x => partition (oneEdge E) x 0) J =
        deriv (fun x => partition E x 0) J * (2 * Real.exp J + 2 * Real.exp (-J)) +
          partition E J 0 * (2 * Real.exp J - 2 * Real.exp (-J)) := by
      rw [h3]
      exact h2.deriv
    rw [eq_div_iff hne, key]
    ring
  · classical
    unfold partition
    simp
