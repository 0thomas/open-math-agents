import OMAReductions.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

namespace OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R1_H1_R1_H1_R1

open Finset Filter
/-- Finite sieve problem with no primality tests on the shifts. Expand a
Selberg square on inputs coprime to the sieving moduli, grouping equal
least common multiples. A common logarithmic rescaling allows unit error
X/W per coordinate. -/
def H1 : Prop :=
  ∃ k A : ℕ, 2 ≤ k ∧ ∀ᶠ X : ℕ in atTop, ∀ (p W b : ℕ) (h : Fin k → ℕ),
    1 ≤ W → Squarefree W → W ^ 100 ≤ X → (p.Prime → ¬ p ∣ W) →
    StrictMono h → (∀ i, (h i : ℝ) ≤ Real.log X ^ 2) →
    (∀ r : ℕ, r.Prime → ∃ a : ℕ, ∀ i, h i % r ≠ a % r) →
    (∀ i, Nat.Coprime (b + h i) W) →
    let Q := ((Ico 1 X).filter fun q => W ∣ q ∧ Squarefree q ∧ q ^ 10 ≤ X ∧ (p.Prime → ¬ p ∣ q))
    ∃ (w : ℕ → ℝ) (c : Fin k → ℕ → ℕ → ℝ),
      (∀ n ∈ ((Icc X (2 * X)).filter fun n => n % W = b % W), 0 ≤ w n) ∧
      (∀ i, (∀ q ∈ Q, (∑ a ∈ range q, |c i q a|) ≤ (Real.log X * ((q / W).divisors.card : ℝ)) ^ A ∧
        ∀ a ∈ range q, ¬ Nat.Coprime a q → c i q a = 0)) ∧
      (∀ i n, X ≤ n → n ≤ 2 * X →
        (∀ q ∈ Q, Nat.Coprime (n + h i) q) →
        (∑ q ∈ Q, ∑ a ∈ range q, c i q a * (if (n + h i) % q = a then 1 else 0)) ≤ if n % W = b % W then w n else 0) ∧
      (∑ n ∈ ((Icc X (2 * X)).filter fun n => n % W = b % W), w n) < ∑ i, ((∑ q ∈ Q, ∑ a ∈ range q, (c i) q a * ((∑ j ∈ Icc X (2 * X), (Real.log j)⁻¹) / (Nat.totient q : ℝ))) - ((X : ℝ) / W))

/-- Weighted Bombieri–Vinogradov estimate for single shifted intervals.
The same exceptional prime works for every smooth base modulus. -/
def H2 : Prop :=
  ∀ A : ℕ, ∃ e : ℝ, 0 < e ∧ e ≤ 1 / 100 ∧
    ∀ᶠ X : ℕ in atTop, ∃ p : ℕ, ∀ W : ℕ, 1 ≤ W → Squarefree W →
      (W : ℝ) ≤ (X : ℝ) ^ e →
      (∀ r : ℕ, r.Prime → r ∣ W → (r : ℝ) ≤ Real.log X ^ 2) →
      (p.Prime → ¬ p ∣ W) → ∀ t : ℕ, (t : ℝ) ≤ Real.log X ^ 2 →
      let Q := ((Ico 1 X).filter fun q => W ∣ q ∧ Squarefree q ∧ q ^ 10 ≤ X ∧ (p.Prime → ¬ p ∣ q))
      ∃ E : ℕ → ℝ, (∀ q ∈ Q, 0 ≤ E q) ∧
        (∑ q ∈ Q, (Real.log X * ((q / W).divisors.card : ℝ)) ^ A * E q) ≤ ((X : ℝ) / W) ∧
        ∀ q ∈ Q, ∀ a ∈ range q, Nat.Coprime a q →
          |(∑ j ∈ Icc X (2 * X), (Real.log j)⁻¹) / (Nat.totient q : ℝ) -
            ∑ n ∈ (Icc X (2 * X)).filter (fun n => (n + t).Prime),
              (if (n + t) % q = a then (1 : ℝ) else 0)| ≤ E q

lemma transfer {X W A t : ℕ} {Q : Finset ℕ} {c : ℕ → ℕ → ℝ}
    (hc : ∀ q ∈ Q, (∑ a ∈ range q, |c q a|) ≤ (Real.log X * ((q / W).divisors.card : ℝ)) ^ A ∧
      ∀ a ∈ range q, ¬ Nat.Coprime a q → c q a = 0) (E : ℕ → ℝ) (he : ∀ q ∈ Q, 0 ≤ E q)
    (hb : (∑ q ∈ Q, (Real.log X * ((q / W).divisors.card : ℝ)) ^ A * E q) ≤ ((X : ℝ) / W))
    (hd : ∀ q ∈ Q, ∀ a ∈ range q, Nat.Coprime a q →
          |(∑ j ∈ Icc X (2 * X), (Real.log j)⁻¹) / (Nat.totient q : ℝ) -
            ∑ n ∈ (Icc X (2 * X)).filter (fun n => (n + t).Prime),
              (if (n + t) % q = a then (1 : ℝ) else 0)| ≤ E q) :
    (∑ q ∈ Q, ∑ a ∈ range q, c q a * ((∑ j ∈ Icc X (2 * X), (Real.log j)⁻¹) / (Nat.totient q : ℝ))) - ((X : ℝ) / W) ≤
      ∑ n ∈ (Icc X (2 * X)).filter (fun n => (n + t).Prime), ∑ q ∈ Q, ∑ a ∈ range q, c q a * (if (n+t) % q = a then 1 else 0) := by
  apply sub_le_comm.mp
  rw [sum_comm (s := (Icc X (2 * X)).filter (fun n => (n + t).Prime)), ← sum_sub_distrib]
  refine le_trans (sum_le_sum fun q hq => ?_) hb
  rw [sum_comm (s := (Icc X (2 * X)).filter (fun n => (n + t).Prime)), ← sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hc q hq).1 (he q hq))
  rw [sum_mul]
  refine sum_le_sum fun a ha => ?_
  rw [← mul_sum, ← mul_sub]
  by_cases h : Nat.Coprime a q
  · apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hd q hq a ha h) (abs_nonneg _)
  · simp [(hc q hq).2 a ha h]

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R1_H1_R1.H1 := by
  rintro ⟨k, A, hk, hs⟩ hd
  obtain ⟨e, he, he', hd'⟩ := hd A
  refine ⟨e, he, he', k, hk, ?_⟩
  filter_upwards [hs, hd', eventually_ge_atTop 1] with X hS hD hX
  obtain ⟨p, hp⟩ := hD
  refine ⟨p, ?_⟩
  intro W b h hW hsf hw hsm hav hm hh had hcop
  have hw' : W ^ 100 ≤ X := by
    have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
    have hw'' := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ W)
      (hw.trans (Real.rpow_le_rpow_of_exponent_le hx he')) 100
    rw [← Real.rpow_mul_natCast, show (1 / 100 : ℝ) * (↑(100 : ℕ)) = 1 by norm_num,
      Real.rpow_one] at hw''
    · exact_mod_cast hw''
    · positivity
  obtain ⟨w, c, hw0, hc, ht, hgain⟩ := hS p W b h hW hsf hw' hav hm hh had hcop
  have lower (i : Fin k) : (∑ q ∈ (((Ico 1 X).filter fun q => W ∣ q ∧ Squarefree q ∧ q ^ 10 ≤ X ∧ (p.Prime → ¬ p ∣ q))), ∑ a ∈ range q, (c i) q a * ((∑ j ∈ Icc X (2 * X), (Real.log j)⁻¹) / (Nat.totient q : ℝ))) - ((X : ℝ) / W) ≤
      ∑ n ∈ ((Icc X (2 * X)).filter fun n => n % W = b % W), if (n + h i).Prime then w n else 0 := by
    obtain ⟨E, he0, hb, hd0⟩ := hp W hW hsf hw hsm hav (h i) (hh i)
    refine (transfer (hc i) E he0 hb hd0).trans ?_
    rw [sum_filter, sum_filter]
    refine sum_le_sum fun n hn => ?_
    obtain ⟨hn1, hn2⟩ := mem_Icc.mp hn
    by_cases hpr : (n + h i).Prime
    · simp only [if_pos hpr]
      apply ht i n hn1 hn2
      intro q hq
      have hq' := mem_Ico.mp (mem_filter.mp hq).1
      exact hpr.coprime_iff_not_dvd.mpr fun dvd => by
        have := Nat.le_of_dvd hq'.1 dvd
        omega
    · simp [hpr]
  by_contra hno
  apply (not_le_of_gt hgain)
  refine (sum_le_sum fun i _ => lower i).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hn', hmod⟩ := mem_filter.mp hn
  obtain ⟨hn1, hn2⟩ := mem_Icc.mp hn'
  have hcard : (univ.filter fun i : Fin k => (n + h i).Prime).card ≤ 1 := by
    by_contra! hbad
    exact hno ⟨n, hn1, hn2, hmod, hbad⟩
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_of_le_one_left (hw0 n hn) (by exact_mod_cast hcard)

end OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R1_H1_R1_H1_R1
