import FormalConjectures.ErdosProblems.«840»

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/207e1eb6174a4c7633d7edc0d12cc6368f8322f0/proofs/Erdos840.erdos_840.variants.pikhurko.lean
/-! Finite upper bound for quasi-Sidon sets using frequencies 1, 2 and 4.
Keep the incumbent representation count (credit @MrSeizy) and its limit
argument following Erdős–Freud (Nat.cast_choose_two as in the lower bound
by @marcusbuffett). Replace the DFT by a polynomial minorant on the upper
semicircle and retain the joint phase of the first two coefficients. -/

open Finset Filter Asymptotics Complex
open scoped Pointwise Real

namespace OMA

lemma finite_bound {N : ℕ} (hn : 3 ≤ N) (A : Finset ℕ) (hA : A ⊆ Icc 1 N) :
    162 * (#A : ℝ)^2 ≤ 25 * (46 * (#A ^ 2 + 4 * N - 4 * #(A + A) + 2 * #A) +
      8 * (#A ^ 2 - 4 * N)) := by
  classical
  let r := fun t ↦ #((A ×ˢ A).filter fun p : ℕ × ℕ ↦ p.1 + p.2 = t)
  have hm : ∀ p ∈ A ×ˢ A, p.1 + p.2 ∈ Icc 1 (2 * N) := fun p hp ↦ by
    have := mem_Icc.1 (hA (mem_product.1 hp).1)
    have := mem_Icc.1 (hA (mem_product.1 hp).2)
    exact mem_Icc.2 ⟨by omega, by omega⟩
  have hpoint (t : ℕ) : |(r t : ℝ) - 2| ≤ r t + 2 - 4 * (if t ∈ A + A then 1 else 0) +
      2 * (if t ∈ (A.image fun a ↦ a + a) then 1 else 0) := by
    have := (r t).cast_nonneg (α := ℝ)
    rw [abs_le]
    split_ifs with h1 h2 h2
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 h2
      have : (1 : ℝ) ≤ r (a + a) := by exact_mod_cast card_pos.2 ⟨(a, a), by simp [ha]⟩
      constructor <;> linarith
    · obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 h1
      have : (2 : ℝ) ≤ r (a + b) := by
        exact_mod_cast one_lt_card.2 ⟨(a, b), by simp [ha, hb], (b, a), by simp [ha, hb, add_comm],
          fun h ↦ h2 (mem_image.2 ⟨a, ha, by rw [(Prod.mk.inj h).1]⟩)⟩
      constructor <;> linarith
    all_goals constructor <;> linarith
  have hs : A + A ⊆ Icc 1 (2 * N) := by rw [add_def]; exact image_subset_iff.2 hm
  have hB : (#(Icc 1 (2 * N) ∩ A.image fun a ↦ a + a) : ℝ) ≤ #A := by
    exact_mod_cast (card_le_card inter_subset_right).trans card_image_le
  have hsum : ∑ t ∈ Icc 1 (2 * N), (r t : ℝ) = #A ^ 2 := by
    rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise hm]; simp [sq]

  let T := Icc 1 (2 * N)
  let v (t : ℕ) := (r t : ℝ) - 2
  let L := ∑ t ∈ T, |v t|
  have mass : ∑ t ∈ T, v t = #A ^ 2 - 4 * N := by
    simp [T, v, sum_sub_distrib, hsum]; ring
  have total : L ≤ #A ^ 2 + 4 * N - 4 * #(A + A) + 2 * #A := by
    refine (sum_le_sum fun t _ ↦ hpoint t).trans ?_
    simp only [T, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_boole, filter_mem_eq_inter,
      inter_eq_right.2 hs, sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, hsum,
      Nat.cast_mul, Nat.cast_ofNat]
    linarith

  let z := exp ((π / (N:ℝ) : ℝ) * I : ℂ)
  have hz : IsPrimitiveRoot z (2 * N) := by
    convert isPrimitiveRoot_exp (2*N) (by omega) using 2
    push_cast
    ring
  have unit (a : ℕ) : ‖z ^ a‖ = 1 := by
    rw [norm_pow, show ‖z‖ = 1 from norm_exp_ofReal_mul_I _, one_pow]
  let F (k : ℕ) := ∑ a ∈ A, (z^a)^k
  -- Fourier coefficients of the excess representation count.
  have poly (k : ℕ) (hk : k ≠ 0) (hkl : k < 2*N) :
      F k ^ 2 = ∑ t ∈ T, (v t : ℂ) * (z^t)^k := by
    have zero : ∑ t ∈ T, (z^t)^k = 0 := by
      have he : (z^k)^(2*N) = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
      unfold T
      simp_rw [← pow_mul, mul_comm _ k, pow_mul]
      rw [← Ico_add_one_right_eq_Icc, geom_sum_Ico (hz.pow_ne_one_of_pos_of_lt hk hkl) (by omega),
        pow_succ, he]; simp
    have he := sum_fiberwise_of_maps_to' hm fun t ↦ (z^t)^k
    simp only [sum_const, nsmul_eq_mul] at he
    simp only [v, ofReal_sub, ofReal_natCast, ofReal_ofNat, sub_mul, sum_sub_distrib,
      ← mul_sum, zero, mul_zero, sub_zero]
    unfold T r F
    rw [he, sq, sum_mul_sum, ← sum_product']
    simp [pow_add, mul_pow]
  have bound (k : ℕ) (hk : k ≠ 0) (hkl : k < 2*N) :
      (F k).re ^ 2 + (F k).im ^ 2 ≤ L := by
    rw [sq, sq, ← normSq_apply, normSq_eq_norm_sq, ← norm_pow, poly k hk hkl]
    exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun t _ => by simp [unit, Real.norm_eq_abs])
  -- For a point on the circle, 2 Re(z² − 2z − 1) lies in [-5, 4].
  have twice (a : ℕ) : ((z^a)^2).re = 2 * (z^a).re ^ 2 - 1 := by
    have h := normSq_eq_norm_sq (z^a)
    rw [unit, normSq_apply] at h
    rw [sq, mul_re]
    nlinarith
  have phase : 2 * (F 2 ^ 2).re - 4 * (F 1 ^ 2).re ≤ 2 * (#A ^ 2 - 4 * N) + 5 * L := by
    rw [poly 2 (by decide) (by omega), poly 1 (by decide) (by omega), ← mass]
    simp only [re_sum, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, pow_one, L, mul_sum,
      ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    rw [twice]
    have b := abs_re_le_norm (z^t)
    rw [unit, abs_le] at b
    have h : |4 * (z^t).re ^ 2 - 4 * (z^t).re - 4| ≤ 5 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (2*(z^t).re-1)]
    nlinarith only [(le_abs_self _).trans ((abs_mul (v t) _).le.trans
      (mul_le_mul_of_nonneg_left h (abs_nonneg _)))]

  -- 16 sin θ + 8 cos 2θ + cos 4θ − 9 = 8s(1−s)²(s+2), s = sin θ.
  have lower : 9 * (#A : ℝ) ≤ 16 * (F 1).im + 8 * (F 2).re + (F 4).re := by
    rw [mul_comm 9, ← nsmul_eq_mul, ← sum_const]
    simp only [F, im_sum, re_sum, pow_one, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun a ha => ?_
    have hp : 0 ≤ (z^a).im := by
      rw [show z^a = exp (↑(a * (π / N) : ℝ) * I) by
        unfold z; rw [← exp_nat_mul]; push_cast; ring_nf, exp_ofReal_mul_I_im]
      refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (mem_Icc.mp (hA ha)).2) Real.pi_pos.le
    have h : ((z^a)^2).re = 1 - 2 * (z^a).im ^ 2 := by
      have e := normSq_eq_norm_sq (z^a)
      rw [unit, normSq_apply] at e
      rw [twice]; nlinarith
    rw [show (z^a)^4 = (z^(2*a))^2 by rw [← pow_mul, ← pow_mul]; ring_nf, twice (2*a),
      mul_comm 2 a, pow_mul, h]
    nlinarith only [mul_nonneg (mul_nonneg hp (sq_nonneg (1-(z^a).im))) (by linarith : 0 ≤ (z^a).im+2)]
  -- Weighted Cauchy–Schwarz with weights 16, 8 and 1.
  simp only [sq, mul_re] at phase
  have quad := pow_le_pow_left₀ (by positivity) lower 2
  nlinarith only [quad, phase, total,
    bound 1 (by decide) (by omega), bound 2 (by decide) (by omega), bound 4 (by decide) (by omega),
    sq_nonneg (F 4).im, sq_nonneg ((F 1).im - (F 2).re),
    sq_nonneg ((F 1).im - (F 4).re), sq_nonneg ((F 2).re - (F 4).re)]

/-- Every attainable quasi-Sidon coefficient has square at most 475/139,
giving c ≤ 1.84859. -/
theorem quasi_sidon_sq : ∀ c : ℝ, Erdos840.IsQuasiSidonConstant c → c ^ 2 ≤ 475 / 139 := by
  rintro c ⟨A, hAsub, hk, hs⟩
  have hN := IsEquivalent.refl (u := fun N : ℕ ↦ (N : ℝ)) (l := atTop)
  have hx : Tendsto (fun N : ℕ ↦ (#(A N) : ℝ) ^ 2 / N) atTop (nhds (c ^ 2)) :=
    ((hk.pow 2).div hN).symm.tendsto_nhds
      (tendsto_const_nhds.congr' <| by
        filter_upwards [eventually_ne_atTop 0] with N hN; simp [mul_pow, hN])
  have hy : Tendsto (fun N : ℕ ↦ (#(A N) : ℝ) / N) atTop (nhds 0) :=
    (hk.div hN).symm.tendsto_nhds
      (((tendsto_const_nhds (x := c)).div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).congr fun N ↦ by
        simp only [Function.comp_apply, Pi.div_apply, mul_div_assoc, Real.sqrt_div_self',
          mul_one_div])
  have hz : Tendsto (fun N : ℕ ↦ (#(A N + A N) : ℝ) / N) atTop (nhds ((c ^ 2 - 0) / 2)) :=
    (hs.div hN).symm.tendsto_nhds
      (((hx.sub hy).div_const 2).congr fun N ↦ by
        simp only [Pi.div_apply, Nat.cast_choose_two]; ring)

  have hineq := le_of_tendsto_of_tendsto (hx.const_mul 162)
    (((((hx.add_const 4).sub (hz.const_mul 4)).add (hy.const_mul 2)).const_mul 46).add
      ((hx.sub_const 4).const_mul 8) |>.const_mul 25) <| by
    filter_upwards [eventually_ge_atTop 3] with N hN
    have : (N : ℝ) ≠ 0 := by norm_cast; omega
    convert div_le_div_of_nonneg_right (OMA.finite_bound hN (A N) (hAsub N)) (Nat.cast_nonneg N)
      using 1 <;> field_simp
  linarith only [hineq]

end OMA

theorem OMA.solution : type_of% @Erdos840.erdos_840.variants.pikhurko := by
  intro c hc
  have hp := Real.pi_gt_three
  have hb : 0 < 1 / 4 + 1 / (π + 2) ^ 2 := by positivity
  have hf : c ^ 2 * (1 / 4 + 1 / (π + 2) ^ 2) ≤ 1 := by
    have ht : 1 / (π+2)^2 ≤ 1 / 25 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith only [OMA.quasi_sidon_sq c hc, mul_le_mul_of_nonneg_left ht (sq_nonneg c)]
  rw [neg_div, Real.rpow_neg hb.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, inv_eq_one_div]
  exact (le_abs_self c).trans (Real.abs_le_sqrt ((le_div_iff₀ hb).2 hf))
