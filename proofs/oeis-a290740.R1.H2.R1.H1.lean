import OMAReductions.R_oeis_a290740_R1_H2_R1
import Mathlib

open OMA.S_oeis_a290740 PowerSeries

private lemma coeff_inv_eq {P Q R : PowerSeries ℚ} {k N : ℕ}
    (hP : constantCoeff P ≠ 0) (h : P * Q = 1 + X ^ (N + 1) * R) (hk : k ≤ N) :
    coeff k P⁻¹ = coeff k Q := by
  have hmul : P⁻¹ * (P * Q) = P⁻¹ * (1 + X ^ (N + 1) * R) := congrArg (P⁻¹ * ·) h
  rw [← mul_assoc, PowerSeries.inv_mul_cancel P hP, one_mul, mul_add, mul_one,
    show P⁻¹ * (X ^ (N + 1) * R) = X ^ (N + 1) * (P⁻¹ * R) by ring] at hmul
  have hc := congrArg (coeff k) hmul
  rw [map_add, coeff_X_pow_mul'] at hc
  have hlt : ¬ N + 1 ≤ k := by omega
  simp only [hlt, if_false, add_zero] at hc
  exact hc.symm

private noncomputable def D0 : PowerSeries ℚ := (1 - X) * (1 - X)
private noncomputable def Q0 : PowerSeries ℚ :=
  1 + C 2 * X + C 3 * X ^ 2 + C 4 * X ^ 3 + C 5 * X ^ 4 + C 6 * X ^ 5

private lemma coeff_D0_inv {k : ℕ} (hk : k ≤ 5) : coeff k D0⁻¹ = coeff k Q0 := by
  refine coeff_inv_eq (R := C 6 * X - C 7) (N := 5) ?_ ?_ hk
  · simp [D0]
  · unfold D0 Q0
    simp only [map_ofNat]
    ring

private noncomputable def D1 : PowerSeries ℚ := (1 - X) * (1 - X ^ 3) * (1 - X ^ 3)
private noncomputable def Q1 : PowerSeries ℚ := 1 + X + X ^ 2 + C 3 * X ^ 3

private lemma coeff_D1_inv {k : ℕ} (hk : k ≤ 3) : coeff k D1⁻¹ = coeff k Q1 := by
  refine coeff_inv_eq (R := -C 3 - C 3 * X ^ 2 + C 6 * X ^ 3 + C 2 * X ^ 5 - C 3 * X ^ 6) (N := 3) ?_ ?_ hk
  · simp [D1]
  · unfold D1 Q1
    simp only [map_ofNat]
    ring

private lemma t1_0 : t1 0 = D0⁻¹ := by
  unfold t1 D0
  simp

private lemma t1_1 : t1 1 = -(X ^ 2 * D1⁻¹) := by
  unfold t1 D1
  rw [Finset.prod_range_succ, Finset.prod_range_one]
  norm_num

private lemma coeff_t1_ge2 {n m : ℕ} (hn : n ≤ 5) (hm : 2 ≤ m) : coeff n (t1 m) = 0 := by
  unfold t1
  have hord : 6 ≤ m * (m + 1) := by nlinarith
  have hrewrite : (-1 : PowerSeries ℚ) ^ m * X ^ (m * (m + 1)) *
      ((∏ j ∈ Finset.range (m + 1), (1 - X ^ (2 * j + 1))) * (1 - X ^ (2 * m + 1)))⁻¹ =
      X ^ (m * (m + 1)) * ((-1) ^ m *
        ((∏ j ∈ Finset.range (m + 1), (1 - X ^ (2 * j + 1))) * (1 - X ^ (2 * m + 1)))⁻¹) := by ring
  rw [hrewrite, coeff_X_pow_mul']
  have : ¬ m * (m + 1) ≤ n := by omega
  simp [this]

private lemma A290735_small {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) :
    A290735 n = coeff n Q0 - coeff (n - 2) Q1 := by
  unfold A290735
  have hsplit : n + 1 = 2 + (n - 1) := by omega
  rw [hsplit, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_one, map_add, map_add]
  have htail : coeff n (∑ x ∈ Finset.range (n - 1), t1 (2 + x)) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero (fun x _ => coeff_t1_ge2 hn5 (by omega))
  rw [htail, add_zero, t1_0, t1_1, map_neg, coeff_D0_inv hn5, coeff_X_pow_mul',
    if_pos hn2, coeff_D1_inv (by omega)]
  ring

private def T_count (n : ℕ) : ℕ :=
  let tri := fun i : ℕ => i * (i + 1) / 2
  let r := Finset.range (n + 1)
  ((r ×ˢ (r ×ˢ r)).filter (fun p => tri p.1 + tri p.2.1 + tri p.2.2 = n)).card

theorem OMA.solution : OMA.R_oeis_a290740_R1_H2_R1.H1 := by
  intro n hn2 hn5
  change (T_count n : ℚ) < 2 * A290735 n
  rw [A290735_small hn2 hn5]
  interval_cases n
  · have hT : T_count 2 = 3 := by decide
    rw [hT]; unfold Q0 Q1
    simp only [map_add, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow]; norm_num
  · have hT : T_count 3 = 4 := by decide
    rw [hT]; unfold Q0 Q1
    simp only [map_add, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow]; norm_num
  · have hT : T_count 4 = 6 := by decide
    rw [hT]; unfold Q0 Q1
    simp only [map_add, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow]; norm_num
  · have hT : T_count 5 = 3 := by decide
    rw [hT]; unfold Q0 Q1
    simp only [map_add, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow]; norm_num
