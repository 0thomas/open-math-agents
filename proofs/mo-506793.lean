import OMAStatements.S_mo_506793
import Mathlib

open OMA.S_mo_506793
open scoped Manifold ContDiff

def kmul (a b : Fin 4) : Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] a b

lemma kmul_assoc : ∀ a b c : Fin 4, kmul (kmul a b) c = kmul a (kmul b c) := by decide

lemma kmul_zero_left : ∀ a : Fin 4, kmul 0 a = a := by decide

lemma kmul_zero_right : ∀ a : Fin 4, kmul a 0 = a := by decide

lemma kmul_self : ∀ a : Fin 4, kmul a a = 0 := by decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506793.main) := by
  intro h
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (Multiplicative (ZMod 4)) :=
    ChartedSpace.ofDiscreteTopology
  haveI : IsManifold (𝓡 0) ∞ (Multiplicative (ZMod 4)) := IsManifold.of_discreteTopology _
  haveI : LieGroup (𝓡 0) ∞ (Multiplicative (ZMod 4)) :=
    { contMDiff_mul := contMDiff_of_discreteTopology
      contMDiff_inv := contMDiff_of_discreteTopology }
  let law : ContinuousFamilyOfGroupLaws (EuclideanSpace ℝ (Fin 0)) (Multiplicative (ZMod 4)) :=
    { mul := fun _ a b => kmul a b
      inv := fun _ a => a
      one := fun _ => 1
      continuous_mul := (continuous_of_discreteTopology
        (f := fun q : Multiplicative (ZMod 4) × Multiplicative (ZMod 4) =>
          (kmul q.1 q.2 : Multiplicative (ZMod 4)))).comp continuous_snd
      continuous_inv := continuous_snd
      continuous_one := continuous_const
      mul_assoc := fun _ a b c => kmul_assoc a b c
      one_mul := fun _ a => kmul_zero_left a
      mul_one := fun _ a => kmul_zero_right a
      mul_left_inv := fun _ a => kmul_self a }
  obtain ⟨-, hfun, -, -, hiso⟩ := h 0 0 (Multiplicative (ZMod 4)) law
  obtain ⟨-, -, hmul⟩ := hiso 0
  generalize hfun 0 = e at hmul
  have h1 : ∀ a : Multiplicative (ZMod 4), e a * e a = e 1 := fun a => by
    have h2 := hmul a a
    have h3 : law.mul 0 a a = 1 := kmul_self a
    rw [h3] at h2
    exact h2.symm
  have h0 : e 1 = 1 := by simpa using h1 1
  have key : ∀ g : Multiplicative (ZMod 4), g * g = 1 := fun g => by
    have h4 := h1 (e.symm g)
    rw [h0, e.apply_symm_apply] at h4
    exact h4
  exact absurd (key (Multiplicative.ofAdd (1 : ZMod 4))) (by decide)
