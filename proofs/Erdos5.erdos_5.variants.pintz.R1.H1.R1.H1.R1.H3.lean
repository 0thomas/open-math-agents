import OMAReductions.R_Erdos5_erdos_5_variants_pintz_R1_H1_R1_H1_R1

open Filter Finset

private theorem rounding (X m v : ℕ) (hm : 0 < m) :
    |(((Icc X (2*X)).filter (fun n => n % m = v % m)).card : ℝ) - X / (m : ℝ)| ≤ 2 := by
  let S := (Ico X (2*X+1)).filter (fun n => n ≡ v [MOD m])
  have eq : (Icc X (2*X)).filter (fun n => n % m = v % m) = S := by
    ext n
    unfold S
    rw [mem_filter, mem_filter, mem_Icc, mem_Ico, Nat.lt_succ_iff]
    rfl
  rw [eq]
  suffices h : |(S.card : ℚ) - X / (m : ℚ)| ≤ 2 by
    have hr := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at hr
    exact hr
  let a := ((X : ℚ) - v) / m
  let b := (((2*X+1 : ℕ) : ℚ) - v) / m
  have hm' : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hab : a ≤ b := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    gcongr
    omega
  have hc : (S.card : ℤ) = ⌈b⌉ - ⌈a⌉ :=
    (Nat.Ico_filter_modEq_card X (2*X+1) hm v).trans
      (max_eq_left (sub_nonneg.mpr (Int.ceil_mono hab)))
  have hc' : (S.card : ℚ) = (⌈b⌉ : ℚ) - ⌈a⌉ := by exact_mod_cast hc
  have d : b - a = (X : ℚ)/m + 1/(m : ℚ) := by
    unfold a b
    push_cast
    ring
  rw [hc', abs_le]
  constructor <;> linarith [Int.le_ceil a, Int.le_ceil b, Int.ceil_lt_add_one a,
    Int.ceil_lt_add_one b, one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 1) hm',
    show 0 ≤ 1/(m : ℚ) by positivity]

private theorem factorBound (A q : ℕ) (hq : Squarefree q) :
    (A : ℝ)^q.primeFactors.card ≤ ((A : ℝ)+1)^A * q := by
  suffices h : A^q.primeFactors.card ≤ (A+1)^A * q by exact_mod_cast h
  let T := q.primeFactors.filter (· < A)
  have ht : T.card ≤ A := by
    simpa using card_le_card (show T ⊆ range A from
      fun p hp => mem_range.mpr (mem_filter.mp hp).2)
  calc
    _ = ∏ _p ∈ q.primeFactors, A := by simp
    _ ≤ ∏ p ∈ q.primeFactors, (if p < A then A+1 else 1) * p := by
      refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
      intro p hp
      have hp' := (Nat.prime_of_mem_primeFactors hp).pos
      split <;> nlinarith
    _ = (A+1)^T.card * q := by
      rw [prod_mul_distrib, Nat.prod_primeFactors_of_squarefree hq, ← prod_filter, prod_const]
    _ ≤ _ := by gcongr <;> omega

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_pintz_R1_H1_R1_H1_R1.H3 := by
  intro A
  let C := ((A : ℝ)+1)^A
  have growth := ((isLittleO_log_rpow_rpow_atTop (A : ℝ) (by norm_num : (0 : ℝ) < 1/2)).const_mul_left
    (2*C*2^A)).eventuallyLE
  filter_upwards [tendsto_natCast_atTop_atTop.eventually growth,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1] with X hg hl hx
  change 1 ≤ Real.log X at hl
  simp only [Function.comp_apply, Real.norm_eq_abs, Real.rpow_natCast_mul, Real.rpow_natCast] at hg
  have bound : 2*C*(1+Real.log X)^A ≤ (X : ℝ)^(1/2 : ℝ) := by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at hg
    apply le_trans _ hg
    rw [mul_assoc (2*C), ← mul_pow]
    gcongr
    linarith
  intro p₀ W b hw small s c spec norm
  dsimp only
  rw [sum_comm]
  let Y := (X : ℝ)^(1/5 : ℝ)
  let Q := s.image Prod.fst
  have qs : ∀ q ∈ Q, 1 ≤ q ∧ (q : ℝ) ≤ Y ∧ Squarefree q := by
    intro q hq
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
    exact ⟨(spec j hj).1, (spec j hj).2.1, (spec j hj).2.2.2.1⟩
  have cardQ : (Q.card : ℝ) ≤ Y := by
    have sub : Q ⊆ Icc 1 ⌊Y⌋₊ := fun q hq =>
      mem_Icc.mpr ⟨(qs q hq).1, Nat.le_floor (qs q hq).2.1⟩
    have h : Q.card ≤ ⌊Y⌋₊ := by simpa [Nat.card_Icc] using card_le_card sub
    exact le_trans (by exact_mod_cast h : (Q.card : ℝ) ≤ ⌊Y⌋₊) (Nat.floor_le (by unfold Y; positivity))
  have total : (∑ j ∈ s, 2 * |c j|) ≤ (X : ℝ)/W := by
    rw [← sum_fiberwise_of_maps_to (fun j hj => show j.1 ∈ Q from mem_image_of_mem Prod.fst hj)]
    calc
      _ ≤ ∑ _q ∈ Q, (X : ℝ)^(1/2 : ℝ) * Y := by
        apply sum_le_sum
        intro q hq
        rw [← mul_sum]
        calc
          _ ≤ 2 * ((1+Real.log X)^A * (C * q)) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact (norm q).trans (mul_le_mul_of_nonneg_left (factorBound A q (qs q hq).2.2) (by positivity))
          _ = 2*C*(1+Real.log X)^A * q := by ring
          _ ≤ _ := mul_le_mul bound (qs q hq).2.1 (by positivity) (by positivity)
      _ = (Q.card : ℝ) * ((X : ℝ)^(1/2 : ℝ) * Y) := by simp
      _ ≤ _ := by
        apply (le_div_iff₀ (by positivity : (0 : ℝ) < W)).mpr
        calc
          _ ≤ Y * ((X : ℝ)^(1/2 : ℝ) * Y) * (X : ℝ)^(1/100 : ℝ) := by
            have : 0 ≤ Y := by unfold Y; positivity
            gcongr
          _ ≤ _ := by
            unfold Y
            rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity),
              ← Real.rpow_add (by positivity)]
            exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx : (1 : ℝ) ≤ X)
              (by norm_num : (1/5 : ℝ) + (1/2 + 1/5) + 1/100 ≤ 1)).trans_eq (Real.rpow_one _)
  refine le_trans ?_ (add_le_add_right total _)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  obtain ⟨hj1, _, _, _, _, hjb⟩ := spec j hj
  rw [← sum_filter, filter_filter]
  have eq : (fun n : ℕ => n % W = b % W ∧ n % (W*j.1) = j.2 % (W*j.1)) =
      (fun n => n % (W*j.1) = j.2 % (W*j.1)) := by
    funext n
    apply propext
    exact ⟨And.right, fun h => ⟨Eq.trans (Nat.ModEq.of_dvd (dvd_mul_right W j.1) h) hjb, h⟩⟩
  simp only [eq, sum_const, nsmul_eq_mul]
  rw [← sub_le_iff_le_add', mul_comm (c j), ← sub_mul]
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (rounding X (W*j.1) j.2 (by positivity)) (abs_nonneg _)
