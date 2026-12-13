import OMAReductions.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R2_H1_R1_H1_R1

/-! A dyadic prime lower bound by factorial ratios and Chebyshev estimates. -/
open Finset Filter Real Chebyshev
open ArithmeticFunction hiding log id

namespace DyadicSupply

noncomputable def F (m : ℕ) := log (m.factorial : ℝ)

lemma step (m : ℕ) : F (m+1) = log (m+1 : ℝ) + F m := by
  simp only [F, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  exact log_mul (by positivity) (by positivity)

lemma expand (N m : ℕ) (hm : m ≤ N) :
    F m = ∑ d ∈ Ioc 0 N, ((m / d : ℕ) : ℝ) * Λ d := by
  have h : F m = ∑ i ∈ range m, log ((i : ℝ)+1) := by
    clear hm
    induction m with
    | zero => simp [F]
    | succ m ih => rw [step, ih, sum_range_succ, add_comm]
  rw [h]
  calc
    _ = ∑ i ∈ range m, ∑ d ∈ Ioc 0 N, if d ∣ i+1 then Λ d else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rw [← sum_filter, ← Nat.cast_one (R := ℝ), ← Nat.cast_add, ← vonMangoldt_sum]
      congr 1
      ext d
      simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
      have hi' := mem_range.mp hi
      exact ⟨fun hd => ⟨⟨Nat.pos_of_dvd_of_pos hd.1 (by omega),
        (Nat.le_of_dvd (by omega) hd.1).trans (by omega)⟩, hd.1⟩,
        fun hd => ⟨hd.2, by omega⟩⟩
    _ = _ := by
      rw [sum_comm]
      simp_rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.card_multiples]

lemma splitF (N m a b : ℕ) (hl : a+b ≤ m) (hu : m ≤ a+b+1) (hm : m ≤ N) :
    F m ≤ F a + F b + m * log 2 + log N := by
  have hc := Nat.choose_pos (show a ≤ a+b by omega)
  have hh := log_le_log (by exact_mod_cast hc : 0 < ((a+b).choose a : ℝ))
    (show ((a+b).choose a : ℝ) ≤ (2:ℝ)^(a+b) by exact_mod_cast Nat.choose_le_two_pow _ _)
  rw [log_pow] at hh
  have he : F (a+b) = log ((a+b).choose a : ℝ) + F a + F b := by
    unfold F
    rw [← Nat.choose_mul_factorial_mul_factorial (show a ≤ a+b by omega), Nat.add_sub_cancel_left,
      Nat.cast_mul, Nat.cast_mul, log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
  rcases eq_or_lt_of_le hl with h|h
  · rw [← h, he]
    linarith [Real.log_natCast_nonneg N]
  · rw [show m = a+b+1 by omega, step, he, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    push_cast at hh
    have ht := log_le_log (by positivity : 0 < (a:ℝ)+b+1)
      (show (a:ℝ)+b+1 ≤ N by exact_mod_cast (show a+b+1 ≤ N by omega))
    push_cast
    linarith [log_two_gt_d9]


lemma psiSum (N m : ℕ) (hm : m ≤ N) :
    ψ m = ∑ d ∈ Ioc 0 N, if d ≤ m then Λ d else 0 := by
  rw [psi, Nat.floor_natCast, ← sum_filter]
  congr 1
  ext d
  simp only [mem_filter, mem_Ioc]
  omega

set_option maxHeartbeats 800000 in
lemma cover (N : ℕ) :
    F N - 2 * F (N/2) ≤ ψ N - ψ (↑(N/2 : ℕ)) + ψ (↑(N/18 : ℕ)) +
      (F (N/3) - F (N/6) - F (N/9) - F (N/18)) := by
  rw [expand N N le_rfl, expand N (N/2) (by omega), expand N (N/3) (by omega),
    expand N (N/6) (by omega), expand N (N/9) (by omega), expand N (N/18) (by omega),
    psiSum N N le_rfl, psiSum N (N/2) (by omega), psiSum N (N/18) (by omega)]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hd, hN⟩ := mem_Ioc.mp hd
  have div (k : ℕ) : N / k / d = N / d / k := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm k]
  have iff' (k : ℕ) (hk : 0 < k) : d ≤ N / k ↔ k ≤ N / d := by
    rw [Nat.le_div_iff_mul_le hk, Nat.le_div_iff_mul_le hd, Nat.mul_comm]
  simp only [if_pos hN, iff' 2 (by decide), iff' 18 (by decide), div 2, div 3, div 6, div 9, div 18]
  have hk : 1 ≤ N / d := (iff' 1 (by decide)).mp (by simpa)
  generalize N / d = k at *
  have aux : k + (if 2 ≤ k then 1 else 0) + k/6 + k/9 + k/18 ≤
      2*(k/2) + 1 + (if 18 ≤ k then 1 else 0) + k/3 := by
    split_ifs <;> omega
  have hr : (k:ℝ) + (if 2 ≤ k then 1 else 0) + ↑(k/6 : ℕ) + ↑(k/9 : ℕ) + ↑(k/18 : ℕ) ≤
      2*↑(k/2 : ℕ) + 1 + (if 18 ≤ k then 1 else 0) + ↑(k/3 : ℕ) := by
    split_ifs at * <;> exact_mod_cast aux
  have h := mul_le_mul_of_nonneg_right hr (vonMangoldt_nonneg (n := d))
  split_ifs at * <;> linarith only [h]

lemma central (n : ℕ) (hn : 4 ≤ n) :
    2 * (n:ℝ) * log 2 - log n ≤ F (2*n) - 2 * F n := by
  have hp := Nat.centralBinom_pos n
  have h := log_le_log (by positivity : 0 < (4:ℝ)^n)
    (show (4:ℝ)^n ≤ (n:ℝ) * n.centralBinom by
      exact_mod_cast (Nat.four_pow_lt_mul_centralBinom n hn).le)
  rw [log_pow, log_mul (by positivity) (by positivity)] at h
  have he : F (2*n) = log (n.centralBinom : ℝ) + F n + F n := by
    unfold F
    rw [← Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega),
      show 2*n-n = n by omega, ← Nat.centralBinom_eq_two_mul_choose, Nat.cast_mul,
      Nat.cast_mul, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
  rw [show (4:ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num)] at h
  linarith

lemma errors : ∀ᶠ n : ℕ in atTop, ψ n - θ n ≤ (n:ℝ)/1000 ∧ log n ≤ (n:ℝ)/1000 := by
  have hsqrt : sqrt =o[atTop] (id : ℝ → ℝ) := by
    refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
    filter_upwards [eventually_ge_atTop ((1 / ε) ^ 2)] with x hx
    have hx0 : 0 ≤ x := (sq_nonneg _).trans hx
    have hh : 1 / ε ≤ sqrt x := le_sqrt_of_sq_le hx
    have he : 1 ≤ ε * sqrt x := by
      rw [div_le_iff₀ hε] at hh
      simpa [mul_comm] using hh
    simp only [id_eq, norm_eq_abs, abs_of_nonneg hx0,
      abs_of_nonneg (sqrt_nonneg x)]
    calc
      sqrt x = 1 * sqrt x := (one_mul _).symm
      _ ≤ (ε * sqrt x) * sqrt x :=
        mul_le_mul_of_nonneg_right he (sqrt_nonneg x)
      _ = ε * x := by rw [mul_assoc, mul_self_sqrt hx0]
  have herr := (isBigO_psi_sub_theta_sqrt.trans_isLittleO hsqrt).bound
    (show (0 : ℝ) < 1 / 1000 by norm_num)
  have hlog := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 1000 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (herr.and hlog)] with n hn
  simp only [Pi.sub_apply, id_eq, norm_eq_abs, Nat.abs_cast, div_eq_mul_inv, one_mul,
    mul_comm (1000:ℝ)⁻¹] at hn ⊢
  exact ⟨(le_abs_self _).trans hn.1, (le_abs_self _).trans hn.2⟩

set_option maxHeartbeats 800000 in
lemma dyadic : ∀ᶠ n : ℕ in atTop, 52/100 * (n:ℝ) ≤ θ (↑(2*n : ℕ)) - θ n := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp errors
  filter_upwards [eventually_ge_atTop (9*M+4)] with n hn
  have h := cover (2*n)
  rw [show 2*n/2 = n by omega] at h
  have h₁ := splitF (2*n) (2*n/3) (2*n/6) (2*n/6) (by omega) (by omega) (by omega)
  have h₂ := splitF (2*n) (2*n/6) (2*n/9) (2*n/18) (by omega) (by omega) (by omega)
  have h₃ := central n (by omega)
  have ⟨he, hl⟩ := hM (2*n) (by omega)
  have ha := (hM n (by omega)).2
  have hb := (hM (2*n/18) (by omega)).1
  have ht := theta_le_log4_mul_x (show 0 ≤ ((2*n/18 : ℕ):ℝ) by positivity)
  rw [show (4:ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num)] at ht
  have frac (k : ℕ) : (((2*n/k : ℕ):ℝ) * k) ≤ 2*n := by
    exact_mod_cast Nat.div_mul_le_self (2*n) k
  have lim (k : ℕ) : (((2*n/k : ℕ):ℝ) * k) * log 2 ≤ 2*n * log 2 :=
    mul_le_mul_of_nonneg_right (frac k) (by positivity)
  have l3 := lim 3
  have l6 := lim 6
  have l18 := lim 18
  have f18 := frac 18
  push_cast at *
  linarith only [h, h₁, h₂, h₃, he, hl, ha, hb, ht, l3, l6, l18, f18, theta_le_psi n,
    mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) n)]


lemma upper (n : ℕ) :
    θ (↑(2*n : ℕ)) - θ n ≤ log (↑(2*n : ℕ)) *
      (((Ioc n (2*n)).filter Nat.Prime).card : ℝ) := by
  simp only [theta, Nat.floor_natCast]
  rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le n) (show n ≤ 2*n by omega),
    filter_union, sum_union (Disjoint.mono (filter_subset _ _) (filter_subset _ _)
      (Ioc_disjoint_Ioc_of_le le_rfl)), add_sub_cancel_left]
  calc
    _ ≤ ∑ _p ∈ (Ioc n (2*n)).filter Nat.Prime, log (↑(2*n : ℕ)) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hl, hu⟩ := mem_Ioc.mp (mem_filter.mp hp).1
      exact log_le_log (by exact_mod_cast (show 0 < p by omega)) (by exact_mod_cast hu)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

end DyadicSupply

theorem OMA.solution :
    OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R2_H1_R1_H1_R1.H1 := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp DyadicSupply.dyadic
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop (2^25 : ℕ)] with R hR hr
  intro q hq hqr
  have hpos : 0 < R := by omega
  have h := (hM (R*q) (hR.trans (Nat.le_mul_of_pos_right R hq))).trans
    (DyadicSupply.upper (R*q))
  have hl := log_le_log (by positivity : 0 < (2:ℝ)^25)
    (show (2:ℝ)^25 ≤ R by exact_mod_cast hr)
  rw [log_pow] at hl
  norm_num at hl
  have hb : log (↑(2*(R*q) : ℕ)) ≤ 52/100 * (4 * log R) := by
    rw [Nat.cast_mul, Nat.cast_two, Nat.cast_mul, log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
    linarith [log_le_log (by positivity : 0 < (q:ℝ)) (by exact_mod_cast hqr : (q:ℝ) ≤ R),
      log_two_gt_d9]
  rw [mul_assoc 2 R q]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 52/100 by norm_num)
  rw [← Nat.cast_mul, ← mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right hb (by positivity))
