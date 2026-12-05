import OMAStatements.S_mo_417348
import Mathlib

open OMA.S_mo_417348 MeasureTheory

lemma OMA.intpos (g : (Fin 3 → ℝ) → ℝ) (hg : Integrable g) (hpos : ∀ y, 0 < g y) :
    0 < ∫ y, g y := by
  rw [integral_pos_iff_support_of_nonneg (fun y => (hpos y).le) hg]
  have hsupp : Function.support g = Set.univ := by
    ext y
    simp [(hpos y).ne']
  rw [hsupp]
  exact isOpen_univ.measure_pos _ Set.univ_nonempty

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417348.main) := by
  intro h
  obtain ⟨F, hF⟩ := h (fun x t => (1 + ‖x - t‖) ^ (-(4 : ℝ)))
    (fun y i => if i = 0 then 1 + y 0 ^ 2 else 0) (fun x t => by positivity)
  have hK : Integrable (fun y : Fin 3 → ℝ => (1 + ‖y‖) ^ (-(4 : ℝ))) :=
    integrable_one_add_norm (by rw [Module.finrank_fin_fun]; norm_num)
  have hKpos : ∀ y : Fin 3 → ℝ, 0 < (1 + ‖y‖) ^ (-(4 : ℝ)) := fun y => by positivity
  have hI : 0 < ∫ y : Fin 3 → ℝ, (1 + ‖y‖) ^ (-(4 : ℝ)) := OMA.intpos _ hK hKpos
  have hf2pos : ∀ y : Fin 3 → ℝ, 0 < 2 + Real.arctan (y 0) := by
    intro y
    have h1 := Real.neg_pi_div_two_lt_arctan (y 0)
    have h2 := Real.pi_le_four
    linarith
  have hf2bd : ∀ y : Fin 3 → ℝ, ‖2 + Real.arctan (y 0)‖ ≤ 4 := by
    intro y
    have h1 := Real.arctan_lt_pi_div_two (y 0)
    have h2 := Real.pi_le_four
    rw [Real.norm_eq_abs, abs_of_pos (hf2pos y)]
    linarith
  have hcont : Continuous (fun y : Fin 3 → ℝ => 2 + Real.arctan (y 0)) :=
    continuous_const.add (Real.continuous_arctan.comp (continuous_apply 0))
  have hKf2 : Integrable
      (fun y : Fin 3 → ℝ => (1 + ‖y‖) ^ (-(4 : ℝ)) * (2 + Real.arctan (y 0))) :=
    hK.mul_bdd (c := 4) hcont.aestronglyMeasurable (ae_of_all _ hf2bd)
  have hJ : 0 < ∫ y : Fin 3 → ℝ, (1 + ‖y‖) ^ (-(4 : ℝ)) * (2 + Real.arctan (y 0)) :=
    OMA.intpos _ hKf2 (fun y => mul_pos (hKpos y) (hf2pos y))
  have hd1 : ∀ c : ℝ, direction (fun y i => if i = 0 then 1 + y 0 ^ 2 else 0)
      (fun _ => c) = fun _ => 0 := by
    intro c
    funext y
    simp [direction]
  have hd2 : direction (fun y i => if i = 0 then 1 + y 0 ^ 2 else 0)
      (fun y => 2 + Real.arctan (y 0)) = fun _ => 1 := by
    funext y
    show deriv (fun s : ℝ => 2 + Real.arctan
      ((y + s • (fun i : Fin 3 => if i = 0 then 1 + y 0 ^ 2 else 0) : Fin 3 → ℝ) 0)) 0 = 1
    have hfun : (fun s : ℝ => 2 + Real.arctan
        ((y + s • (fun i : Fin 3 => if i = 0 then 1 + y 0 ^ 2 else 0) : Fin 3 → ℝ) 0)) =
        fun s => 2 + Real.arctan (y 0 + s * (1 + y 0 ^ 2)) := by
      funext s
      simp
    rw [hfun]
    have hd : HasDerivAt (fun s : ℝ => 2 + Real.arctan (y 0 + s * (1 + y 0 ^ 2)))
        (1 / (1 + (y 0 + 0 * (1 + y 0 ^ 2)) ^ 2) * (1 * (1 + y 0 ^ 2))) 0 :=
      ((((hasDerivAt_id' (0 : ℝ)).mul_const (1 + y 0 ^ 2)).const_add (y 0)).arctan).const_add 2
    rw [hd.deriv]
    have hne : (1 + y 0 ^ 2) ≠ 0 := by positivity
    simp only [zero_mul, add_zero, one_mul]
    field_simp
  have htr : ∀ f : (Fin 3 → ℝ) → ℝ, transform (fun x t => (1 + ‖x - t‖) ^ (-(4 : ℝ))) f =
      fun _ => ∫ y : Fin 3 → ℝ, (1 + ‖y‖) ^ (-(4 : ℝ)) * f y := by
    intro f
    funext x
    exact integral_sub_left_eq_self (fun y => (1 + ‖y‖) ^ (-(4 : ℝ)) * f y) volume x
  have hint : ∀ f : (Fin 3 → ℝ) → ℝ, Integrable (fun y => (1 + ‖y‖) ^ (-(4 : ℝ)) * f y) →
      ∀ x : Fin 3 → ℝ, Integrable (fun t => (1 + ‖x - t‖) ^ (-(4 : ℝ)) * f (x - t)) := by
    intro f hf x
    exact hf.comp_sub_left x
  have hc₁pos : 0 < (∫ y : Fin 3 → ℝ, (1 + ‖y‖) ^ (-(4 : ℝ)) * (2 + Real.arctan (y 0))) /
      (∫ y : Fin 3 → ℝ, (1 + ‖y‖) ^ (-(4 : ℝ))) := div_pos hJ hI
  have e1 := hF (fun _ => (∫ y : Fin 3 → ℝ, (1 + ‖y‖) ^ (-(4 : ℝ)) * (2 + Real.arctan (y 0))) /
      (∫ y : Fin 3 → ℝ, (1 + ‖y‖) ^ (-(4 : ℝ)))) contDiff_const (fun _ => hc₁pos)
    (hint _ (hK.mul_const _)) (by
      rw [hd1]
      exact hint (fun _ => 0) (by simp))
  have e2 := hF (fun y => 2 + Real.arctan (y 0))
    (contDiff_const.add (Real.contDiff_arctan.comp (contDiff_apply ℝ ℝ 0))) hf2pos
    (hint _ hKf2) (by
      rw [hd2]
      exact hint (fun _ => 1) (by simpa using hK))
  rw [htr, hd1, htr] at e1
  rw [htr, hd2, htr] at e2
  have heq : (fun _ : Fin 3 → ℝ => ∫ y : Fin 3 → ℝ, (1 + ‖y‖) ^ (-(4 : ℝ)) *
      ((∫ y : Fin 3 → ℝ, (1 + ‖y‖) ^ (-(4 : ℝ)) * (2 + Real.arctan (y 0))) /
      (∫ y : Fin 3 → ℝ, (1 + ‖y‖) ^ (-(4 : ℝ))))) =
      fun _ => ∫ y : Fin 3 → ℝ, (1 + ‖y‖) ^ (-(4 : ℝ)) * (2 + Real.arctan (y 0)) := by
    funext _
    rw [integral_mul_const]
    field_simp
  rw [heq, e2] at e1
  have hfin := congrFun e1 0
  simp only [mul_one, mul_zero, integral_zero] at hfin
  linarith
