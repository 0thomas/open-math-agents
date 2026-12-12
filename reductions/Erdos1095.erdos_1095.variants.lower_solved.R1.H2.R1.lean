import OMAReductions.R_Erdos1095_erdos_1095_variants_lower_solved_R1

/-!
A single length suffices for the short-interval estimate. We remove the
higher prime powers, then fit consecutive intervals of length y^(7/10)
from the right into each interval (k/w, (k+k^(3/4))/w]. The sums over
multipliers recover a logarithm, and the products have unique large
prime factors.
-/

namespace OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1_H2_R1

open Filter Finset Chebyshev

/-- A lower bound for the von Mangoldt sum at a single power scale. -/
def H1 : Prop :=
  ∀ᶠ y : ℝ in atTop, y ^ (7 / 10 : ℝ) / 2 ≤
    Chebyshev.psi y - Chebyshev.psi (y - y ^ (7 / 10 : ℝ))

/-- The total weight from all higher prime powers up to the endpoint. -/
def H2 : Prop :=
  ∀ᶠ y : ℝ in atTop, Chebyshev.psi y - Chebyshev.theta y ≤ y ^ (7 / 10 : ℝ) / 4

theorem prime_power_bound : H2 := by
  obtain ⟨C, hC⟩ := psi_sub_theta_le_mul_sqrt
  have ht := tendsto_rpow_atTop (show (0 : ℝ) < 1 / 5 by norm_num)
  filter_upwards [ht.eventually (eventually_ge_atTop (4 * C)),
    eventually_gt_atTop (0 : ℝ)] with y hy hy0
  change 4 * C ≤ y ^ (1 / 5 : ℝ) at hy
  refine (hC y).trans ?_
  rw [Real.sqrt_eq_rpow, show (7 / 10 : ℝ) = 1 / 5 + 1 / 2 by norm_num,
    Real.rpow_add hy0]
  linarith only [mul_le_mul_of_nonneg_right hy (Real.rpow_nonneg hy0.le (1 / 2 : ℝ))]

/-- Cover from right to left. The uncovered part costs at most one block. -/
private theorem cover {a : ℝ} (ha : 1 ≤ a)
    (h : ∀ z ≥ a, z ^ (7 / 10 : ℝ) / 4 ≤ theta z - theta (z - z ^ (7 / 10 : ℝ)))
    {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) :
    (y - x - y ^ (7 / 10 : ℝ)) / 4 ≤ theta y - theta x := by
  obtain ⟨n, hn⟩ := exists_nat_gt (y - x)
  induction n generalizing y with
  | zero => simp at hn; linarith
  | succ n ih =>
    have hy := hx.trans hxy
    have hy1 := ha.trans hy
    by_cases hs : y - x ≤ y ^ (7 / 10 : ℝ)
    · linarith only [hs, theta_mono hxy]
    let z := y - y ^ (7 / 10 : ℝ)
    have hxz : x ≤ z := by dsimp [z]; linarith
    have hb : 1 ≤ y ^ (7 / 10 : ℝ) := Real.one_le_rpow hy1 (by norm_num)
    have hzn : z - x < (n : ℝ) := by
      rw [Nat.cast_succ] at hn
      dsimp [z]
      linarith
    have hm : z ^ (7 / 10 : ℝ) ≤ y ^ (7 / 10 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by dsimp [z]; linarith) (by norm_num)
    have step : y ^ (7 / 10 : ℝ) / 4 ≤ theta y - theta z := h y hy
    have prev := ih hxz hzn
    dsimp [z] at step prev hm
    linarith only [step, prev, hm]

private theorem theta_intervals (h₁ : H1) (h₂ : H2) :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ x y : ℝ, a ≤ x → x ≤ y →
      2 * y ^ (7 / 10 : ℝ) ≤ y - x → (y - x) / 8 ≤ theta y - theta x := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 ((h₁.and h₂).and (eventually_ge_atTop (1 : ℝ)))
  have hstep (z : ℝ) (hz : a ≤ z) :
      z ^ (7 / 10 : ℝ) / 4 ≤ theta z - theta (z - z ^ (7 / 10 : ℝ)) := by
    obtain ⟨⟨hpsi, herr⟩, _⟩ := ha z hz
    linarith only [hpsi, herr, theta_le_psi (z - z ^ (7 / 10 : ℝ))]
  have ha1 := (ha a le_rfl).2
  refine ⟨a, ha1, ?_⟩
  intro x y hx hxy hsize
  linarith only [cover ha1 hstep hx hxy, hsize]

private theorem sum_reciprocals {k : ℝ} (hk : 1 ≤ k) (hl : 80 ≤ Real.log k) :
    Real.log k / 80 ≤ ∑ w ∈ Ioc 1 ⌊k ^ (1 / 40 : ℝ)⌋₊, (w : ℝ)⁻¹ := by
  have hk0 : 0 < k := by linarith
  have h := log_le_harmonic_floor (k ^ (1 / 40 : ℝ)) (by positivity)
  rw [Real.log_rpow hk0, harmonic_eq_sum_Icc] at h
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  have hm : 1 ∈ Icc 1 ⌊k ^ (1 / 40 : ℝ)⌋₊ :=
    left_mem_Icc.mpr (Nat.floor_pos.mpr (Real.one_le_rpow hk (by norm_num)))
  rw [← sum_erase_add _ _ hm, Icc_erase_left, Nat.cast_one, inv_one] at h
  linarith only [h, hl]

private theorem prime_mem {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {p : ℕ}
    (hp : p ∈ Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊) :
    p.Prime ∧ x < p ∧ (p : ℝ) ≤ y := by
  obtain ⟨hp₁, hp₂⟩ := mem_sdiff.mp hp
  obtain ⟨hpy, hprime⟩ := Nat.mem_primesLE.mp hp₁
  refine ⟨hprime, (Nat.floor_lt hx).mp ?_, (Nat.le_floor_iff hy).mp hpy⟩
  exact lt_of_not_ge fun hle => hp₂ (Nat.mem_primesLE.mpr ⟨hle, hprime⟩)

private theorem theta_count {x y k : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ k) :
    theta y - theta x ≤
      ((Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊).card : ℝ) * Real.log k := by
  have hs : Nat.primesLE ⌊x⌋₊ ⊆ Nat.primesLE ⌊y⌋₊ :=
    Nat.primesLE_mono (Nat.floor_mono hxy)
  rw [theta_eq_sum_primesLE, theta_eq_sum_primesLE, ← sum_sdiff_eq_sub hs]
  calc
    _ ≤ ∑ _p ∈ Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊, Real.log k := by
      apply sum_le_sum
      intro p hp
      obtain ⟨_, hpx, hpy⟩ := prime_mem hx (hx.trans hxy) hp
      exact Real.log_le_log (hx.trans_lt hpx) (hpy.trans hy)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- The scaled interval lies below k, has room for at least two blocks,
and starts above the length of the original interval. -/
private theorem scales {k w : ℝ} (hk : 1 ≤ k) (hw : 2 ≤ w) (hw' : w ≤ k ^ (1 / 40 : ℝ)) :
    k ^ (3 / 4 : ℝ) ≤ k / w ∧ (k + k ^ (3 / 4 : ℝ)) / w ≤ k ∧
    2 * ((k + k ^ (3 / 4 : ℝ)) / w) ^ (7 / 10 : ℝ) ≤ k ^ (3 / 4 : ℝ) / w := by
  have hk0 : 0 < k := by linarith
  have hw0 : 0 < w := by linarith
  have hH : k ^ (3 / 4 : ℝ) ≤ k := by
    simpa using Real.rpow_le_rpow_of_exponent_le hk (show (3 / 4 : ℝ) ≤ 1 by norm_num)
  have hy : (k + k ^ (3 / 4 : ℝ)) / w ≤ k := by
    apply (div_le_iff₀ hw0).mpr
    nlinarith
  refine ⟨(le_div_iff₀ hw0).mpr ?_, hy, (le_div_iff₀ hw0).mpr ?_⟩
  · calc
      _ ≤ k ^ (3 / 4 : ℝ) * k ^ (1 / 40 : ℝ) := by gcongr
      _ = k ^ ((3 / 4 : ℝ) + 1 / 40) := (Real.rpow_add hk0 _ _).symm
      _ ≤ k := by
        simpa using Real.rpow_le_rpow_of_exponent_le hk
          (show (3 / 4 : ℝ) + 1 / 40 ≤ 1 by norm_num)
  · calc
      _ ≤ k ^ (1 / 40 : ℝ) * k ^ (7 / 10 : ℝ) * k ^ (1 / 40 : ℝ) := by
        have htwo := hw.trans hw'
        gcongr
      _ = k ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add hk0, ← Real.rpow_add hk0]
        norm_num

private theorem quotient {k w p : ℕ} (hw : 2 ≤ w) (hk : k < w * p)
    (hu : (w : ℝ) * p ≤ k + (k : ℝ) ^ (3 / 4 : ℝ))
    (hp : (k : ℝ) ^ (3 / 4 : ℝ) < p) : k / p + 1 = w := by
  have hle : w * p ≤ k + p := by
    exact_mod_cast (show (w : ℝ) * p ≤ k + (p : ℝ) by linarith)
  have he : w - 1 + 1 = w := by omega
  have hmul := congrArg (fun t : ℕ => t * p) he
  change (w - 1 + 1) * p = w * p at hmul
  rw [Nat.add_mul, one_mul] at hmul
  have hd : k / p = w - 1 :=
    Nat.div_eq_of_lt_le (by omega) (by rw [he]; exact hk)
  omega

private theorem products_card (S : Finset (Σ _ : ℕ, ℕ)) (B : ℝ)
    (hS : ∀ t ∈ S, 0 < t.1 ∧ (t.1 : ℝ) ≤ B ∧ t.2.Prime ∧ B < t.2) :
    (S.image (fun t => t.1 * t.2)).card = S.card := by
  apply card_image_iff.mpr
  rintro ⟨w, p⟩ ht ⟨v, q⟩ hs he
  obtain ⟨_, _, hp, hpB⟩ := hS _ ht
  obtain ⟨hv, hvB, hq, _⟩ := hS _ hs
  change w * p = v * q at he
  have hvp : v < p := by exact_mod_cast hvB.trans_lt hpB
  have hd : p ∣ v * q := he ▸ dvd_mul_left p w
  have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp
    ((hp.dvd_mul.mp hd).resolve_left (Nat.not_dvd_of_pos_of_lt hv hvp))
  subst q
  have hwv := Nat.eq_of_mul_eq_mul_right hp.pos he
  subst v
  rfl

theorem main : H1 → H2 → OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1.H2 := by
  intro h₁ h₂
  obtain ⟨a, ha, hθ⟩ := theta_intervals h₁ h₂
  refine ⟨1 / 640, by norm_num, ?_⟩
  have ht : Tendsto (fun k : ℕ => (k : ℝ) ^ (3 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop a),
    hlog.eventually (eventually_ge_atTop 80), eventually_ge_atTop (1 : ℕ)] with k hka hl hk
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  let H := (k : ℝ) ^ (3 / 4 : ℝ)
  let B := (k : ℝ) ^ (1 / 40 : ℝ)
  have hBH : B ≤ H := Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
  have hH : 0 < H := by change a ≤ H at hka; linarith
  let W := Ioc 1 ⌊B⌋₊
  let P (w : ℕ) := Nat.primesLE ⌊((k : ℝ) + H) / w⌋₊ \ Nat.primesLE ⌊(k : ℝ) / w⌋₊
  let S : Finset (Σ _ : ℕ, ℕ) := W.sigma P
  have hw_bounds (w : ℕ) (hw : w ∈ W) : 2 ≤ w ∧ (w : ℝ) ≤ B := by
    obtain ⟨hw1, hw2⟩ := mem_Ioc.mp hw
    exact ⟨hw1, (Nat.le_floor_iff (by dsimp [B]; positivity)).mp hw2⟩
  have hpair (w p : ℕ) (hw : w ∈ W) (hp : p ∈ P w) :
      p.Prime ∧ p ≤ k ∧ H < p ∧ k < w * p ∧ (w : ℝ) * p ≤ k + H := by
    obtain ⟨hw2, hwB⟩ := hw_bounds w hw
    have hw0 : 0 < (w : ℝ) := by positivity
    obtain ⟨hx, hy, _⟩ := scales hk1 (by exact_mod_cast hw2) hwB
    obtain ⟨hpr, hpx, hpy⟩ := prime_mem (by positivity) (by positivity) hp
    refine ⟨hpr, by exact_mod_cast hpy.trans hy, hx.trans_lt hpx, ?_, ?_⟩
    · have hlt := (div_lt_iff₀ hw0).mp hpx
      rw [mul_comm] at hlt
      exact_mod_cast hlt
    · rw [mul_comm]
      exact (le_div_iff₀ hw0).mp hpy
  refine ⟨S.image (fun t => t.1 * t.2), ?_, ?_⟩
  · have hinj : ∀ t ∈ S, 0 < t.1 ∧ (t.1 : ℝ) ≤ B ∧ t.2.Prime ∧ B < t.2 := by
      intro t htS
      obtain ⟨hw, hp⟩ := mem_sigma.mp htS
      obtain ⟨hw2, hwB⟩ := hw_bounds _ hw
      obtain ⟨hpr, _, hlarge, _⟩ := hpair _ _ hw hp
      exact ⟨by omega, hwB, hpr, hBH.trans_lt hlarge⟩
    rw [products_card S B hinj, show S = W.sigma P from rfl, card_sigma, Nat.cast_sum]
    have hcount (w : ℕ) (hw : w ∈ W) :
        H / 8 * (w : ℝ)⁻¹ ≤ ((P w).card : ℝ) * Real.log k := by
      obtain ⟨hw2, hwB⟩ := hw_bounds w hw
      obtain ⟨hx, hy, hs⟩ := scales hk1 (by exact_mod_cast hw2) hwB
      have hdiff : ((k : ℝ) + H) / w - (k : ℝ) / w = H / w := by
        rw [add_div]; ring
      have hxy : (k : ℝ) / w ≤ ((k : ℝ) + H) / w := by gcongr; linarith
      have htheta := hθ _ _ (le_trans hka hx) hxy (by rw [hdiff]; exact hs)
      rw [hdiff] at htheta
      calc
        _ = H / w / 8 := by rw [div_eq_mul_inv H (w : ℝ)]; ring
        _ ≤ _ := htheta.trans (theta_count (by positivity) hxy hy)
    apply le_of_mul_le_mul_right _ (show 0 < Real.log k by linarith)
    calc
      _ = H / 8 * (Real.log k / 80) := by dsimp [H]; ring
      _ ≤ H / 8 * ∑ w ∈ W, (w : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (sum_reciprocals hk1 hl) (by positivity)
      _ ≤ _ := by rw [mul_sum, sum_mul]; exact sum_le_sum hcount
  · intro u hu
    obtain ⟨⟨w, p⟩, htS, rfl⟩ := mem_image.mp hu
    obtain ⟨hw, hp⟩ := mem_sigma.mp htS
    obtain ⟨hw2, hwB⟩ := hw_bounds w hw
    obtain ⟨hpr, hpk, hlarge, hlt, hub⟩ := hpair w p hw hp
    exact ⟨hlt, by simpa only [Nat.cast_mul] using hub, p, w, hpr, hpk, hw2, hwB, rfl,
      quotient hw2 hlt hub hlarge⟩

end OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1_H2_R1
