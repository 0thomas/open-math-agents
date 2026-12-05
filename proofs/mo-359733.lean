import OMAStatements.S_mo_359733
import Mathlib

open OMA.S_mo_359733

namespace OMA

lemma T_xx : (T.x * T.x : T) = T.x := rfl
lemma T_xy : (T.x * T.y : T) = T.x := rfl
lemma T_yx : (T.y * T.x : T) = T.y := rfl
lemma T_yy : (T.y * T.y : T) = T.y := rfl
lemma T_one_l (a : T) : T.one * a = a := one_mul a
lemma T_one_r (a : T) : a * T.one = a := mul_one a

lemma key (K : Type) [Field K] (a : MonoidAlgebra K T) :
    (MonoidAlgebra.of K T T.x - MonoidAlgebra.of K T T.y) * a *
      (MonoidAlgebra.of K T T.x - MonoidAlgebra.of K T T.y) = 0 := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add, add_mul, hx, hy, add_zero]
  | single m r =>
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.of_apply]
    cases m <;>
    simp only [sub_mul, mul_sub, MonoidAlgebra.single_mul_single, T_xx, T_xy, T_yx, T_yy,
      T_one_l, T_one_r, one_mul, mul_one, sub_self]

lemma ne0 (K : Type) [Field K] :
    MonoidAlgebra.of K T T.x - MonoidAlgebra.of K T T.y ≠ 0 := by
  intro h
  rw [sub_eq_zero, MonoidAlgebra.of_apply, MonoidAlgebra.of_apply,
    MonoidAlgebra.single_left_inj one_ne_zero] at h
  exact absurd h (by decide)

lemma center_bot (K : Type) [Field K] :
    Subalgebra.center K (MonoidAlgebra K T) = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro a ha
  rw [Subalgebra.mem_center_iff] at ha
  have hx := ha (MonoidAlgebra.single T.x 1)
  have hy := ha (MonoidAlgebra.single T.y 1)
  obtain ⟨α, β, γ, rfl⟩ : ∃ α β γ : K, a = MonoidAlgebra.single T.one α +
      MonoidAlgebra.single T.x β + MonoidAlgebra.single T.y γ := by
    refine ⟨a.coeff T.one, a.coeff T.x, a.coeff T.y, ?_⟩
    apply MonoidAlgebra.coeff_injective
    ext t
    cases t <;> simp [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp only [mul_add, add_mul, MonoidAlgebra.single_mul_single, T_xx, T_xy, T_yx, T_yy,
      T_one_l, T_one_r, one_mul, mul_one] at hx hy
  have h1 := congrArg (fun f => f.coeff T.y) hx
  have h2 := congrArg (fun f => f.coeff T.x) hy
  simp [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, Finsupp.single_apply] at h1 h2
  subst h1 h2
  rw [Algebra.mem_bot]
  refine ⟨α, ?_⟩
  simp [MonoidAlgebra.coe_algebraMap]
  rfl

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_359733.main := by
  intro K _
  refine ⟨OMA.center_bot K, OMA.key K, OMA.ne0 K, ?_⟩
  intro h
  obtain ⟨b, hb⟩ := h (MonoidAlgebra.of K T T.x - MonoidAlgebra.of K T T.y)
  rw [OMA.key K b] at hb
  exact OMA.ne0 K hb
