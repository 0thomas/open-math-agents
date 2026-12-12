import OMAReductions.R_Erdos1201_erdos_1201_R3_H2_R1

/-! Counting products of small cofactors and large primes. -/

open Finset Filter Real Chebyshev
open scoped Classical

namespace LargePrimeMoment

private lemma theta_lower : ∀ᶠ y : ℝ in atTop, y / 4 ≤ θ y := by
  filter_upwards [eventually_ge_atTop (100 : ℝ),
    (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound
      (show (0 : ℝ) < 1 / 20 by norm_num)] with y hy h
  have h1 : 1 ≤ y := by linarith
  simp only [Real.norm_eq_abs, ← sqrt_eq_rpow, abs_of_nonneg (sqrt_nonneg y),
    abs_of_nonneg (log_nonneg h1)] at h
  have hl : log (y + 2) ≤ 2 * log y := by
    rw [two_mul]
    exact le_trans (log_le_log (by linarith) (show y + 2 ≤ y * y by nlinarith))
      (by rw [log_mul (by linarith) (by linarith)])
  apply le_trans _ (theta_ge' h1)
  have hs := Real.sq_sqrt (show 0 ≤ y by linarith)
  have ht : √y ≤ y := by nlinarith
  nlinarith only [hy, hs, ht, hl, h, mul_le_mul_of_nonneg_left h (sqrt_nonneg y),
    mul_le_mul_of_nonneg_left log_two_gt_d9.le (show 0 ≤ y - 1 by linarith)]

private noncomputable def primes (y : ℝ) : Finset ℕ :=
  (Icc 0 ⌊y⌋₊).filter Nat.Prime

private lemma mem_primes {p : ℕ} {y : ℝ} (hy : 0 ≤ y) :
    p ∈ primes y ↔ p.Prime ∧ (p : ℝ) ≤ y := by
  simp [primes, Nat.le_floor_iff hy, and_comm]

private lemma count_primes {z y x : ℝ} (hz : 1 ≤ z) (hzy : 100 * z ≤ y)
    (hy : y / 4 ≤ θ y) (hx : y ≤ x) :
    y / 8 ≤ ((primes y \ primes z).card : ℝ) * log x := by
  have hz0 : 0 ≤ z := by linarith
  have h : z ≤ y := by linarith
  have hy0 := hz0.trans h
  have sub : primes z ⊆ primes y := by
    intro p hp
    obtain ⟨ha, hb⟩ := (mem_primes hz0).mp hp
    exact (mem_primes hy0).mpr ⟨ha, hb.trans h⟩
  have hu : θ z ≤ 3 * z :=
    (theta_le_log4_mul_x hz0).trans (mul_le_mul_of_nonneg_right
      (by linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]) hz0)
  calc
    _ ≤ θ y - θ z := by linarith
    _ = ∑ p ∈ primes y \ primes z, log (p : ℝ) := by
      rw [sum_sdiff_eq_sub sub, theta_eq_sum_Icc, theta_eq_sum_Icc z]
      rfl
    _ ≤ ∑ _p ∈ primes y \ primes z, log x := by
      apply sum_le_sum
      intro p hp
      obtain ⟨ha, hb⟩ := (mem_primes hy0).mp (mem_sdiff.mp hp).1
      exact log_le_log (by exact_mod_cast ha.pos) (hb.trans hx)
    _ = _ := by simp

private noncomputable def pairs (x t z : ℝ) : Finset (Σ _ : ℕ, ℕ) :=
  (Icc 1 ⌊t⌋₊).sigma fun a => primes (x / a) \ primes z

private lemma many {x t z : ℝ} (hx : 1 < x) (ht : 0 ≤ t) (hz : 1 ≤ z)
    (hprod : 100 * z * t ≤ x) (hl : ∀ y ≥ z, y / 4 ≤ θ y) :
    x / 8 * log t ≤ ((pairs x t z).card : ℝ) * log x := by
  have hx0 : 0 ≤ x := by linarith
  have hh := log_le_harmonic_floor t ht
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  apply (mul_le_mul_of_nonneg_left hh (show 0 ≤ x / 8 by positivity)).trans
  rw [mul_sum, pairs, card_sigma, Nat.cast_sum, sum_mul]
  apply sum_le_sum
  intro a ha
  obtain ⟨ha1, ha2⟩ := mem_Icc.mp ha
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have hat := (Nat.le_floor_iff ht).mp ha2
  have hb : 100 * z ≤ x / a := by
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < a)]
    exact (mul_le_mul_of_nonneg_left hat (by linarith : 0 ≤ 100 * z)).trans hprod
  rw [show x / 8 * (a : ℝ)⁻¹ = x / a / 8 by ring]
  exact count_primes hz hb (hl _ (by linarith)) (div_le_self hx0 ha')

private lemma info {x : ℕ} {t z : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z)
    {u : Σ _ : ℕ, ℕ} (hu : u ∈ pairs x t z) :
    1 ≤ u.1 ∧ (u.1 : ℝ) ≤ t ∧ u.2.Prime ∧ z < u.2 ∧ u.1 * u.2 ≤ x := by
  obtain ⟨ha, hp⟩ := mem_sigma.mp hu
  obtain ⟨ha1, ha2⟩ := mem_Icc.mp ha
  obtain ⟨hp1, hp2⟩ := mem_sdiff.mp hp
  obtain ⟨hp3, hp4⟩ := (mem_primes (by positivity)).mp hp1
  have ha0 : (0 : ℝ) < u.1 := by exact_mod_cast ha1
  refine ⟨ha1, (Nat.le_floor_iff ht).mp ha2, hp3, ?_, ?_⟩
  · exact lt_of_not_ge fun h => hp2 ((mem_primes hz).mpr ⟨hp3, h⟩)
  · rw [mul_comm]
    exact_mod_cast (le_div_iff₀ ha0).mp hp4

private def hit (ε : ℝ) (n i : ℕ) : Prop :=
  0 < n ∧ ∃ p : ℕ, p.Prime ∧ p ∣ n + i ∧ (n : ℝ) ^ (1 - ε) < p

private lemma shift {x i : ℕ} {t z ε b : ℝ} (ht : 0 ≤ t) (htz : t ≤ z)
    (hi : (i : ℝ) + 1 ≤ z) (hb : 0 ≤ b) (he : 1 - ε ≤ b) (hz : z = (x : ℝ) ^ b) :
    (pairs x t z).card ≤ ((range x).filter fun n => hit ε n (i + 1)).card := by
  have hz0 := ht.trans htz
  have big : ∀ u ∈ pairs x t z, i + 1 < u.1 * u.2 := by
    intro u hu
    obtain ⟨ha, _, _, hp, _⟩ := info ht hz0 hu
    exact lt_of_lt_of_le (show i + 1 < u.2 by exact_mod_cast hi.trans_lt hp)
      (Nat.le_mul_of_pos_left _ ha)
  apply card_le_card_of_injOn (fun u : Σ _ : ℕ, ℕ => u.1 * u.2 - (i + 1))
  · intro u hu
    obtain ⟨_, _, hp, hpz, hx⟩ := info ht hz0 hu
    have h := big u hu
    let n := u.1 * u.2 - (i + 1)
    have hn : 0 < n := by unfold n; omega
    have hnx : n < x := by unfold n; omega
    refine mem_filter.mpr ⟨mem_range.mpr hnx, hn, u.2, hp, ?_, ?_⟩
    · rw [Nat.sub_add_cancel h.le]
      exact dvd_mul_left _ _
    · apply lt_of_le_of_lt _ hpz
      rw [hz]
      exact (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1 : ℝ) ≤ n) he).trans
        (rpow_le_rpow (by positivity) (by exact_mod_cast hnx.le) hb)
  · rintro ⟨a,p⟩ hu ⟨c,q⟩ hv h
    obtain ⟨_, _, hp, hpz, _⟩ := info ht hz0 hu
    obtain ⟨hc, hct, hq, _, _⟩ := info ht hz0 hv
    have h₁ := big _ hu
    have h₂ := big _ hv
    change a * p - (i + 1) = c * q - (i + 1) at h
    change i + 1 < a * p at h₁
    change i + 1 < c * q at h₂
    have eq : a * p = c * q := by omega
    have hd : p ∣ c * q := eq ▸ dvd_mul_left p a
    have hpc : c < p := by exact_mod_cast (hct.trans htz).trans_lt hpz
    have ep : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp
      ((hp.dvd_mul.mp hd).resolve_left fun d => hpc.not_ge (Nat.le_of_dvd hc d))
    subst q
    have ea := Nat.eq_of_mul_eq_mul_right hp.pos eq
    subst c
    rfl

private lemma total {x k A : ℕ} {ε : ℝ}
    (h : ∀ i < k, A ≤ ((range x).filter fun n => hit ε n (i + 1)).card) :
    k * A ≤ ∑ n ∈ range x, ((range (k + 1)).filter (hit ε n)).card := by
  calc
    _ = ∑ _i ∈ range k, A := by simp
    _ ≤ ∑ i ∈ range k, ∑ n ∈ range x, if hit ε n (i + 1) then 1 else 0 := by
      apply sum_le_sum
      intro i hi
      rw [sum_boole, Nat.cast_id]
      exact h i (mem_range.mp hi)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro n _
      have hh := sum_boole (R := ℕ) (hit ε n) (range (k + 1))
      rw [Nat.cast_id, sum_range_succ'] at hh
      rw [← hh]
      exact Nat.le_add_right _ _

end LargePrimeMoment
open LargePrimeMoment

theorem OMA.solution : OMA.R_Erdos1201_erdos_1201_R3_H2_R1.H1 := by
  intro ε he M
  let d := min (ε / 2) (1 / 4)
  let b := 1 - 2 * d
  have hd : 0 < d := by unfold d; positivity
  have hdb : d ≤ b := by unfold b; linarith [show d ≤ 1 / 4 from min_le_right _ _]
  have hb := hd.trans_le hdb
  have heb : 1 - ε ≤ b := by unfold b; linarith [show d ≤ ε / 2 from min_le_left _ _]
  obtain ⟨K, hK⟩ := exists_nat_ge (8 * M / d)
  refine ⟨K, fun k hk => ?_⟩
  have hkm : 8 * (M : ℝ) ≤ k * d :=
    (div_le_iff₀ hd).mp (hK.trans (by exact_mod_cast hk))
  obtain ⟨L, hL⟩ := eventually_atTop.1 theta_lower
  have htend := (tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.1
  filter_upwards [eventually_gt_atTop (1 : ℕ), htend.eventually (eventually_ge_atTop 100),
    htend.eventually (eventually_ge_atTop L),
    htend.eventually (eventually_ge_atTop (k : ℝ))] with x hx ht hLx hkx
  let t := (x : ℝ) ^ d
  let z := (x : ℝ) ^ b
  change 100 ≤ t at ht
  change L ≤ t at hLx
  change (k : ℝ) ≤ t at hkx
  have hx1 : (1 : ℝ) < x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have htz : t ≤ z := rpow_le_rpow_of_exponent_le hx1.le hdb
  have ht0 : 0 ≤ t := by linarith
  have hz : 1 ≤ z := by linarith
  have hprod : 100 * z * t ≤ x := by
    calc
      _ ≤ t * z * t := by gcongr
      _ = (x : ℝ) := by
        unfold t z
        rw [← rpow_add hx0, ← rpow_add hx0, show d + b + d = 1 by unfold b; ring, rpow_one]
  have hm := many hx1 ht0 hz hprod (fun y hy => hL y (hLx.trans (htz.trans hy)))
  unfold t at hm
  rw [log_rpow hx0] at hm
  let A := (pairs x t z).card
  have ha : M * x ≤ k * A := by
    have hl := log_pos hx1
    suffices (M : ℝ) * x ≤ k * (A : ℝ) by exact_mod_cast this
    apply le_of_mul_le_mul_right _ hl
    calc
      _ = 8 * (M : ℝ) * (x / 8 * log x) := by ring
      _ ≤ k * d * (x / 8 * log x) := mul_le_mul_of_nonneg_right hkm (by positivity)
      _ = k * ((x : ℝ) / 8 * (d * log x)) := by ring
      _ ≤ _ := by rw [mul_assoc (k : ℝ) (A : ℝ)]; exact mul_le_mul_of_nonneg_left hm (by positivity)
  apply ha.trans
  refine (total (ε := ε) (x := x) (k := k) (A := A) ?_).trans ?_
  · intro i hi
    exact shift ht0 htz (le_trans (by exact_mod_cast hi : (i : ℝ) + 1 ≤ k)
      (hkx.trans htz)) hb.le heb rfl
  · apply sum_le_sum
    intro n _
    apply card_le_card
    intro i hi
    exact mem_filter.mpr (mem_filter.mp hi)
