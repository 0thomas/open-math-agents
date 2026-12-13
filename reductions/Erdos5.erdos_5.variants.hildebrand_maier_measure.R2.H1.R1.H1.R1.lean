import OMAReductions.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R2_H1_R1
import Mathlib

namespace OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R2_H1_R1_H1_R1
open Finset Filter Real
open scoped Classical

/-- Ordinary dyadic prime supply. The factor four allows log (R*q) ≤ 2 log R. -/
def H1 : Prop := ∀ᶠ R : ℕ in atTop, ∀ q : ℕ, 0 < q → q ≤ R →
  (R : ℝ) * q ≤ 4 * log R *
    (((Ioc (R*q) ((2*R)*q)).filter Nat.Prime).card : ℝ)

/-- Mean cancellation over nonprincipal characters at a fixed power of
arbitrarily large primorials. No residue class occurs in this estimate. -/
def H2 : Prop := ∃ d : ℕ, 1 ≤ d ∧ ∀ N : ℕ, ∃ z : ℕ, N ≤ z ∧
  let q := primorial z
  letI : NeZero q := ⟨(primorial_pos z).ne'⟩
  let R := q ^ d
  let P := (Ioc (R*q) ((2*R)*q)).filter Nat.Prime
  ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
    ‖∑ p ∈ P, χ (p : ZMod q)‖ ≤ (P.card : ℝ) / 2

lemma count_bound (q a : ℕ) [NeZero q] (ha : a.Coprime q) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Coprime q)
    (h : ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
      ‖∑ p ∈ P, χ (p : ZMod q)‖ ≤ (P.card : ℝ) / 2) :
    (P.card : ℝ) ≤ 2 * q.totient * ((P.filter fun p => a ≡ p [MOD q]).card : ℝ) := by
  let f := fun χ : DirichletCharacter ℂ q =>
    χ (a : ZMod q)⁻¹ * ∑ p ∈ P, χ (p : ZMod q)
  have hu := (ZMod.isUnit_iff_coprime a q).2 ha
  have ht : ∑ χ, f χ =
      ((P.filter fun p => a ≡ p [MOD q]).card : ℂ) * q.totient := by
    simp only [f, mul_sum]
    rw [sum_comm]
    simp_rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,
      ZMod.natCast_eq_natCast_iff, ← sum_filter, sum_const, nsmul_eq_mul]
  have hone : f 1 = (P.card : ℂ) := by
    dsimp [f]
    have hi : IsUnit (a : ZMod q)⁻¹ :=
      ⟨⟨_, a, ZMod.inv_mul_of_unit _ hu, by rw [mul_comm, ZMod.inv_mul_of_unit _ hu]⟩, rfl⟩
    rw [MulChar.one_apply hi, one_mul]
    calc
      _ = ∑ _p ∈ P, (1 : ℂ) := sum_congr rfl fun p hpm =>
        MulChar.one_apply ((ZMod.isUnit_iff_coprime p q).2 (hp p hpm))
      _ = _ := by simp
  have he : ‖∑ χ ∈ univ.erase 1, f χ‖ ≤ (P.card : ℝ) / 2 := by
    refine (norm_sum_le _ _).trans (le_trans (sum_le_sum ?_) h)
    intro χ _
    simp only [f, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)
  rw [sum_erase_eq_sub (mem_univ _), ht, hone] at he
  have hh := (Complex.abs_re_le_norm _).trans he
  simp at hh
  linarith [(neg_le_abs _).trans hh]

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R2_H1_R1.H1 := by
  intro h₁ h₂
  obtain ⟨d, hd, hgood⟩ := h₂
  let C : ℝ := 16 + (d + 1 : ℝ) * log 4
  have hc : 16 ≤ C := le_add_of_nonneg_right (by positivity)
  have hc0 : 0 < C := by linarith
  refine ⟨C, hc0, fun Z => ?_⟩
  have hsmall := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 32 by norm_num)
  obtain ⟨N, hn⟩ := eventually_atTop.1
    (h₁.and (tendsto_natCast_atTop_atTop.eventually hsmall))
  obtain ⟨M, hm⟩ := eventually_atTop.1
    (tendsto_natCast_atTop_atTop.eventually OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R2_H1_R1.eventually_theta_ge_half)
  obtain ⟨z, hz, hg⟩ := hgood (Z + 2 + N + M)
  let q := primorial z
  letI : NeZero q := ⟨(primorial_pos z).ne'⟩
  let R := q ^ d
  have hq : 0 < q := primorial_pos _
  have hqr : q ≤ R := Nat.le_self_pow (by omega) _
  have hzr : z ≤ R := le_primorial_self.trans hqr
  have hr : 1 < R := by omega
  have hl : 0 < log R := log_pos (by exact_mod_cast hr)
  have ht := hm z (by omega)
  have hu := Chebyshev.theta_le_log4_mul_x (show 0 ≤ (z : ℝ) by positivity)
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at ht hu
  refine ⟨z, R, by omega, by omega, hzr, ?_, ?_, ?_⟩
  · apply le_trans _ (log_le_log (by positivity : 0 < (q : ℝ)) (by exact_mod_cast hqr))
    exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) (show 2 ≤ C by linarith)).trans ht
  · change log ((↑(R * q : ℕ)) : ℝ) ≤ C * z
    rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]
    unfold R
    rw [Nat.cast_pow, log_pow]
    change log (q : ℝ) ≤ _ at hu
    unfold C
    linarith only [Nat.cast_nonneg (α := ℝ) z, hu, mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) d)]
  · intro a ha
    obtain ⟨hs, he⟩ := hn R (by omega)
    specialize hs q hq hqr
    let P := (Ioc (R*q) ((2*R)*q)).filter Nat.Prime
    have hp : ∀ p ∈ P, p.Coprime q := by
      intro p hpm
      obtain ⟨hi, hpr⟩ := mem_filter.mp hpm
      have hlt := (show q ≤ R*q by simpa using Nat.mul_le_mul_right q hr.le).trans_lt
        (mem_Ioc.mp hi).1
      exact hpr.coprime_iff_not_dvd.mpr fun dvd => (Nat.le_of_dvd hq dvd).not_gt hlt
    have hb := count_bound q a ha P hp hg
    let n : ℝ := (P.filter fun p => a ≡ p [MOD q]).card
    let W : ℝ := (q.totient : ℝ) / q * log R
    have hw : 0 ≤ W := by unfold W; positivity
    have hb' : (R : ℝ) ≤ 8 * W * n := by
      apply le_of_mul_le_mul_right _ (show 0 < (q : ℝ) by positivity)
      refine hs.trans ((mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 4 * log R)).trans ?_)
      change 4 * log R * (2 * q.totient * n) ≤ _
      unfold W
      have hq' : (q : ℝ) ≠ 0 := by positivity
      apply le_of_eq
      field_simp
      <;> ring
    have hw' : W ≤ log R := mul_le_of_le_one_left hl.le
      ((div_le_one (by positivity : 0 < (q : ℝ))).2 (by exact_mod_cast Nat.totient_le q))
    simp only [id_eq, norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) R), abs_of_pos hl] at he
    have hlarge : 32 * W ≤ (R : ℝ) := by linarith only [hw', he]
    have hn' : 0 ≤ W * (n - 2) := by linarith only [hb', hlarge, hw]
    change (R : ℝ) ≤ C * W * ((((Ioc (R*q) ((2*R)*q)).filter
      (fun p => p.Prime ∧ a ≡ p [MOD q])).card : ℝ) - 2)
    rw [← filter_filter]
    change (R : ℝ) ≤ C * W * (n - 2)
    linarith only [hb', hlarge, mul_le_mul_of_nonneg_right hc hn']

end OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R2_H1_R1_H1_R1
