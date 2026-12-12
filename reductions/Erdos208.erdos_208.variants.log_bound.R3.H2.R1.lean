import OMAReductions.R_Erdos208_erdos_208_variants_log_bound_R3

/-!
Each hit has a distinct witness prime once L² exceeds the window length.
Charge primes up to the window length to the prime counting function.
Larger squares survive the factorial denominator in the binomial coefficient.
The remaining conjecture counts repeated prime factors, including multiple
ones at the same position, with no restriction on the size of the prime.
-/

open Filter Finset

namespace OMA.R_Erdos208_erdos_208_variants_log_bound_R3_H2_R1

def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, 16 * (Nat.primesLE n).card ≤ n

def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ n : ℕ, C * Real.log x ≤ n →
    8 * ((((x + n).choose n).primeFactors.filter (fun p => p * p ∣ ((x + n).choose n)))).card ≤ n

theorem small_primes : H1 := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (Chebyshev.eventually_primeCounting_le
    (show (0 : ℝ) < 1 by norm_num)),
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop (16 * (Real.log 4 + 1))]
    with n hn hl
  change 16 * (Real.log 4 + 1) ≤ Real.log (n : ℝ) at hl
  simp only [Nat.floor_natCast] at hn
  have hp : 0 < Real.log (n : ℝ) := by linarith [Real.log_pos (show (1:ℝ) < 4 by norm_num)]
  rw [Nat.primesLE_card_eq_primeCounting]
  suffices (16 : ℝ) * (Nat.primeCounting n : ℝ) ≤ n by exact_mod_cast this
  apply (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 16)).trans
  rw [← mul_div_assoc, div_le_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) n)]

lemma factor (m n y : ℕ) (h : m < y + n) (hy : y ≤ m) :
    y ∣ m.descFactorial n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Nat.descFactorial_succ]
    by_cases he : m - n = y
    · rw [he]
      exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih (by omega)) _

lemma charge (x n y p : ℕ) (hy : y ∈ Ioc x (x + n)) (hp : p.Prime)
    (hd : p * p ∣ y) :
    p ∈ Nat.primesLE n ∪ (((x + n).choose n).primeFactors.filter (fun p => p * p ∣ ((x + n).choose n))) := by
  by_cases h : p ≤ n
  · exact mem_union_left _ (Nat.mem_primesLE.mpr ⟨h, hp⟩)
  have hc : Nat.Coprime p n.factorial :=
    hp.coprime_iff_not_dvd.mpr (mt hp.dvd_factorial.mp h)
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hy
  have hd' := hd.trans (factor (x+n) n y (by omega) hb)
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hd'
  have hs : p * p ∣ (x+n).choose n := (hc.mul_left hc).dvd_of_dvd_mul_left hd'
  exact mem_union_right _ (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨hp, (dvd_mul_right p p).trans hs, (Nat.choose_pos (by omega)).ne'⟩, hs⟩)

lemma unique_hit (x L y z p : ℕ) (hL : 8 ≤ L) (hp : L < p)
    (hy : y ∈ Ioc x (x + 8 * L)) (hz : z ∈ Ioc x (x + 8 * L))
    (dy : p * p ∣ y) (dz : p * p ∣ z) : y = z := by
  simp only [mem_Ioc] at hy hz
  have hb : 8 * L < p * p := by nlinarith
  rcases lt_trichotomy y z with h | h | h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub dz dy)
    omega
  · exact h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub dy dz)
    omega

theorem main : H1 → H2 → OMA.R_Erdos208_erdos_208_variants_log_bound_R3.H2 := by
  intro h1 ⟨C,hC,h2⟩
  refine ⟨C,hC,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 h1
  have ht : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h2, ht.eventually_ge_atTop (((N : ℝ) + 8) / C)] with x hx hl
  let L := ⌈C * Real.log x⌉₊
  have hc : C * Real.log x ≤ (L : ℝ) := Nat.le_ceil _
  have hL : N + 8 ≤ L := by
    have hr : (N : ℝ) + 8 ≤ L := by linarith [(div_le_iff₀ hC).mp hl]
    exact_mod_cast hr
  have hs := hN (8*L) (by omega)
  have hr := hx (8*L) (by push_cast; linarith)
  let B := (Ioc x (x + 8 * L)).filter (fun y =>
    ∃ p ∈ Ioc L (Nat.sqrt (x + 8 * L)), p.Prime ∧ p * p ∣ y)
  change (B.card : ℚ) < 1691 * (L : ℚ) / 1000
  have hw : ∀ y ∈ B, ∃ p : ℕ, L < p ∧ p.Prime ∧ p * p ∣ y := by
    intro y hy
    obtain ⟨_,p,hp,hd⟩ := mem_filter.mp hy
    exact ⟨p,(mem_Ioc.mp hp).1,hd⟩
  choose! f hf using hw
  have hb : B.card ≤ (Nat.primesLE (8*L) ∪ (((x+8*L).choose (8*L)).primeFactors.filter (fun p => p * p ∣ ((x+8*L).choose (8*L))))).card := by
    apply card_le_card_of_injOn f
    · intro y hy
      exact charge x _ y _ (mem_filter.mp hy).1 (hf y hy).2.1 (hf y hy).2.2
    · intro y hy z hz he
      apply unique_hit x L y z (f y) (by omega) (hf y hy).1
        (mem_filter.mp hy).1 (mem_filter.mp hz).1 (hf y hy).2.2
      rw [he]
      exact (hf z hz).2.2
  have hu := hb.trans (card_union_le _ _)
  have hn : 1000 * B.card < 1691 * L := by omega
  have hq : (1000:ℚ) * B.card < 1691 * (L:ℚ) := by exact_mod_cast hn
  linarith

end OMA.R_Erdos208_erdos_208_variants_log_bound_R3_H2_R1
