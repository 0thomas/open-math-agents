import OMAStatements.S_mo_115039

/-!
For substitutions with zero constant terms, the first coefficient at which
two inputs can differ changes by multiplication by W₁. Removing this diagonal
part of the substitution makes the coefficient of degree n depend only on
strictly lower degrees. Thus n+1 operator applications suffice, including
when free data replace the missing equations at resonances.

Related work on the desk includes @alecdibble's note 1652528 on the fractional
obstruction and a tree formula in the nonresonant case.
-/

open PowerSeries OMA.S_mo_115039

noncomputable section

namespace Skew115039

lemma obstruction : ¬ ∃ u : Series, expand 2 (by decide) u = X^2 * (1+u) := by
  rintro ⟨u,h⟩
  have a := congrArg (coeff 0) h
  have b := congrArg (coeff 2) h
  have c := congrArg (coeff 3) h
  norm_num [coeff_expand, coeff_X_pow_mul', coeff_one] at a b c
  linarith only [a,b,c]

def Lower (n : ℕ) (u v : Series) := ∀ k < n, coeff k u = coeff k v

structure Triangular (T : Series → Series) : Prop where
  zero : ∀ u, constantCoeff u = 0 → constantCoeff (T u) = 0
  agree : ∀ n u v, constantCoeff u = 0 → constantCoeff v = 0 → Lower n u v →
    coeff n (T u) = coeff n (T v)

variable {T : Series → Series} {n : ℕ} {u v : Series}

lemma zero_iter (h : Triangular T) (n : ℕ) : constantCoeff (T^[n] 0) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact h.zero _ ih

lemma zero_diag (h : Triangular T) : constantCoeff (diagonal T) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, diagonal, coeff_mk, coeff_zero_eq_constantCoeff_apply]
  exact zero_iter h _

lemma stable (h : Triangular T) (n : ℕ) :
    ∀ k : ℕ, n < k → coeff n (T^[k] 0) = coeff n (diagonal T) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro (_|k) hk
    · omega
    rw [diagonal, coeff_mk, Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact h.agree _ _ _ (zero_iter h _) (zero_iter h _) fun i hi =>
      (ih i hi k (by omega)).trans (ih i hi n hi).symm

lemma fixed (h : Triangular T) : diagonal T = T (diagonal T) := by
  refine PowerSeries.ext fun n => ?_
  conv_lhs => rw [diagonal, coeff_mk, Function.iterate_succ_apply']
  exact h.agree _ _ _ (zero_iter h _) (zero_diag h) fun k hk => stable h k n hk

lemma unique (h : Triangular T) (hu : constantCoeff u = 0) (e : u = T u) :
    u = diagonal T := by
  refine PowerSeries.ext fun n => ?_
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [e, fixed h]
    exact h.agree n _ _ hu (zero_diag h) ih

lemma lower_dvd : Lower n u v ↔ X^n ∣ u-v := by
  simp only [Lower, X_pow_dvd_iff, map_sub, sub_eq_zero]

lemma pow_dvd (k : ℕ) (h : Lower n u v) : X^n ∣ u^k - v^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show u^(k+1)-v^(k+1) = (u^k-v^k)*u + v^k*(u-v) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_right (lower_dvd.mp h) _)

lemma higher (hu : constantCoeff u = 0) (hv : constantCoeff v = 0) (h : Lower n u v)
    (k : ℕ) (hk : k ≠ 1) : coeff n (u^k) = coeff n (v^k) := by
  cases k with
  | zero => simp
  | succ k =>
    have e : X^(n+1) ∣ u^(k+1) - v^(k+1) := by
      rw [show u^(k+1)-v^(k+1) = (u^k-v^k)*u + (u-v)*v^k by ring, pow_succ]
      have hv' : X ∣ v^k := (X_dvd_iff.mpr hv).trans (dvd_pow_self _ (by omega))
      exact dvd_add (mul_dvd_mul (pow_dvd k h) (X_dvd_iff.mpr hu))
        (mul_dvd_mul (lower_dvd.mp h) hv')
    exact (lower_dvd.mpr e) n (by omega)

lemma subst_difference (W : Series) (hu : constantCoeff u = 0) (hv : constantCoeff v = 0)
    (h : Lower n u v) :
    coeff n (W.subst u) - coeff n (W.subst v) = coeff 1 W * (coeff n u - coeff n v) := by
  have a := HasSubst.of_constantCoeff_zero' hu
  have b := HasSubst.of_constantCoeff_zero' hv
  rw [coeff_subst' a, coeff_subst' b,
    ← finsum_sub_distrib (coeff_subst_finite' a W n) (coeff_subst_finite' b W n),
    finsum_eq_single _ 1]
  · simp [mul_sub]
  · intro k hk
    rw [higher hu hv h k hk, sub_self]

lemma lower_subst (W : Series) (hu : constantCoeff u = 0) (hv : constantCoeff v = 0)
    (h : Lower n u v) : Lower n (W.subst u) (W.subst v) := by
  intro k hk
  apply sub_eq_zero.mp
  rw [subst_difference W hu hv (fun i hi => h i (hi.trans hk)), h k hk, sub_self, mul_zero]

lemma mul_difference (W : Series) (h : Lower n u v) :
    coeff n (W*u) - coeff n (W*v) = constantCoeff W * (coeff n u - coeff n v) := by
  rw [← map_sub, ← mul_sub, ← map_sub]
  obtain ⟨y,e⟩ := lower_dvd.mp h
  rw [e, mul_left_comm, coeff_X_pow_mul', coeff_X_pow_mul']
  simp [coeff_zero_eq_constantCoeff_apply]

lemma ordinary (p : ℕ) (hp : p ≠ 0) (w u : Series) :
    u = literal p hp w u ↔ u = diagonal (literal p hp w) := by
  have ht : Triangular (literal p hp w) := by
    constructor
    · simp [literal]
    intro n a b ha hb h
    have e : Lower n (expand p hp a) (expand p hp b) := by
      intro k hk
      rw [coeff_expand, coeff_expand, h _ (lt_of_le_of_lt (Nat.div_le_self _ _) hk)]
    have l := lower_subst w ((constantCoeff_expand p hp a).trans ha)
      ((constantCoeff_expand p hp b).trans hb) e
    unfold literal
    apply sub_eq_zero.mp
    rw [mul_difference X l, constantCoeff_X, zero_mul]
  constructor
  · intro h
    exact unique ht (by rw [h]; simp [literal]) h
  · rintro rfl
    exact fixed ht

variable {W : Series} {q : ℝ} {b : ℕ → ℝ}

lemma scaled (q : ℝ) (hu : constantCoeff u = 0) : constantCoeff (rescale q u) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply, hu, mul_zero]

lemma raw_zero (hW : constantCoeff W = 1) (hu : constantCoeff u = 0) :
    constantCoeff (raw q W u) = 0 := by
  have e : constantCoeff (W.subst (rescale q u)) = 1 := by
    have h := constantCoeff_subst_of_constantCoeff_zero (a := rescale q u) (scaled q hu) W
    rw [hW, map_one] at h
    exact h
  rw [raw, map_sub, map_mul, constantCoeff_exp, e, map_one, one_mul, sub_self]

lemma same_remainder (q : ℝ) (W : Series) (hu : constantCoeff u = 0) (hv : constantCoeff v = 0)
    (h : Lower n u v) : remainder q W u n = remainder q W v n := by
  have e : Lower n (rescale q u) (rescale q v) := by
    intro k hk
    rw [coeff_rescale,coeff_rescale,h k hk]
  have z := scaled q hu
  have z' := scaled q hv
  have t := mul_difference (PowerSeries.exp ℝ) (lower_subst W z z' e)
  rw [constantCoeff_exp, one_mul, subst_difference W z z' e, coeff_rescale, coeff_rescale] at t
  unfold remainder raw factor
  rw [map_sub,map_sub]
  linear_combination t

lemma triangular (q : ℝ) (W : Series) (b : ℕ → ℝ) : Triangular (shift q W b) := by
  constructor
  · simp [shift]
  intro n u v hu hv h
  rw [shift,shift,coeff_mk,coeff_mk,same_remainder q W hu hv h]

lemma coordinates (q : ℝ) (W : Series) (b : ℕ → ℝ) (n : ℕ) (hn : 0 < n) :
    coeff n (answer q W b) =
      if factor q W n = 1 then b n
      else remainder q W (answer q W b) n / (1 - factor q W n) := by
  have e : answer q W b = shift q W b (answer q W b) := fixed (triangular q W b)
  conv_lhs => rw [e, shift, coeff_mk, ite_eq_right hn.ne']

lemma solves (hW : constantCoeff W = 1) (c : Compatible q W b) :
    constantCoeff (answer q W b) = 0 ∧ answer q W b = raw q W (answer q W b) := by
  have hz : constantCoeff (answer q W b) = 0 := zero_diag (triangular q W b)
  refine ⟨hz,PowerSeries.ext fun n => ?_⟩
  by_cases hn : n = 0
  · rw [hn,coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,hz,raw_zero hW hz]
  have hp := Nat.pos_of_ne_zero hn
  by_cases he : factor q W n = 1
  · have h := c n hp he
    rw [remainder,he,one_mul,sub_eq_zero] at h
    exact h.symm
  · have h := coordinates q W b n hp
    rw [ite_eq_right he, eq_div_iff (sub_ne_zero.mpr (Ne.symm he)), remainder] at h
    linear_combination h

lemma formula (hz : constantCoeff u = 0) (h : u = raw q W u)
    (hb : ∀ n : ℕ, 0 < n → factor q W n = 1 → coeff n u = b n) :
    u = answer q W b := by
  refine unique (triangular q W b) hz (PowerSeries.ext fun n => ?_)
  rw [shift,coeff_mk]
  by_cases hn : n = 0
  · rw [hn,ite_eq_left rfl,coeff_zero_eq_constantCoeff_apply,hz]
  rw [ite_eq_right hn]
  split
  · exact hb n (Nat.pos_of_ne_zero hn) (by assumption)
  · rename_i he
    rw [eq_div_iff (sub_ne_zero.mpr (Ne.symm he)),remainder,← h]
    ring

lemma all_answers (q : ℝ) (W : Series) (hW : constantCoeff W = 1) (u : Series) :
    constantCoeff u = 0 ∧ u = raw q W u ↔ ∃ b, Compatible q W b ∧ u = answer q W b := by
  constructor
  · rintro ⟨hz,h⟩
    let b := fun n => coeff n u
    have e : u = answer q W b := formula hz h (fun _ _ _ => rfl)
    refine ⟨b,?_,e⟩
    intro n _ he
    rw [← e,remainder,he,one_mul,← h,sub_self]
  · rintro ⟨b,c,rfl⟩
    exact solves hW c

end Skew115039

end

open Skew115039 in
theorem OMA.solution : type_of% @OMA.S_mo_115039.main := by
  refine ⟨obstruction,ordinary,?_⟩
  intro q W hW
  refine ⟨all_answers q W hW,?_,?_⟩
  · intro b n hn he
    rw [coordinates q W b n hn,ite_eq_left he]
  · intro nr Y
    constructor
    · rintro ⟨h,e⟩
      exact formula h e (fun n hn he => (nr n hn he).elim)
    · rintro rfl
      exact solves hW (fun n hn he => (nr n hn he).elim)
