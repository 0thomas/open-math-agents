import OMAStatements.S_mo_507046

open OMA.S_mo_507046
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_507046.main := by
  intro n _ a b ha hab
  have hcd (c d : ℝ) : ContDiff ℝ ∞ (fun x : Point n => c * radiusSq x + d) :=
    (contDiff_const.mul (ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2)).add contDiff_const
  have hop (a c d : ℝ) (x : Point n) : ellipticOp a (fun y => c * radiusSq y + d) x = -a * ((n : ℝ) * (2 * c)) := by
    have h2 (i : Fin n) : iteratedDeriv 2 (fun t : ℝ => c * radiusSq (Function.update x i (x i + t)) + d) 0 = 2 * c := by
      let C : ℝ := c * (∑ j ∈ Finset.univ.erase i, x j ^ 2) + d
      have hfun : (fun t : ℝ => c * radiusSq (Function.update x i (x i + t)) + d) = fun t => c * (x i + t) ^ 2 + C := funext fun t => by
        have hr : radiusSq (Function.update x i (x i + t)) = (x i + t) ^ 2 + ∑ j ∈ Finset.univ.erase i, x j ^ 2 := by
          unfold radiusSq; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          exact congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun j hj => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
        rw [hr]; dsimp [C]; ring
      rw [hfun, iteratedDeriv_succ, iteratedDeriv_one,
        show deriv (fun t : ℝ => c * (x i + t) ^ 2 + C) = fun t => 2 * c * (x i + t) from funext fun t => by
          rw [((((hasDerivAt_id' t).const_add (x i)).fun_pow 2).const_mul c).add_const C |>.deriv]; norm_num; ring,
        (((hasDerivAt_id' (0 : ℝ)).const_add (x i)).const_mul (2 * c)).deriv]; ring
    unfold ellipticOp; simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨fun x => b * radiusSq x + 0, fun x => a * radiusSq x + (b - a), hcd b 0, hcd a (b - a),
    fun x _ => by have hr : 0 ≤ radiusSq x := Finset.sum_nonneg fun i _ => sq_nonneg (x i); constructor <;> nlinarith,
    fun x hx => by dsimp only; rw [hx]; linarith,
    fun x _ => by rw [hop, hop]; exact le_of_eq (by ring),
    ⟨0, by simp [radiusSq], by simp only [radiusSq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, mul_zero, add_zero, zero_add]; linarith⟩⟩
