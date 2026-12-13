import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1
import Mathlib.Data.Nat.Totient

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1_H1_R1

open Finset Filter

/- Each pair in s is a modulus and a residue. Grouping the terms of an expanded
Selberg square gives signed coefficients c, while the resulting weight is
nonnegative. The bound per modulus allows C choices per extra prime factor.
H1 asks for enough surplus to pay the error in H2 once per shift. -/

/-- Local sieve optimization. Only coprimality densities enter the objective. -/
def H1 : Prop :=
  ∃ k C A : ℕ, 2 ≤ k ∧ ∀ᶠ X : ℕ in atTop, ∀ p₀ W b : ℕ, ∀ h : Fin k → ℕ,
    1 ≤ W → Squarefree W → (W : ℝ) ≤ (X : ℝ) ^ (1 / 100 : ℝ) →
    (p₀.Prime → ¬ p₀ ∣ W) →
    StrictMono h → (∀ i, (h i : ℝ) ≤ (X : ℝ) ^ (1 / 100 : ℝ)) →
    (∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ i : Fin k, h i % p ≠ r % p) →
    (∀ i : Fin k, Nat.Coprime (b + h i) W) →
    ∃ (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ), (
        (∀ a ∈ s, a.2 < a.1 ∧ W ∣ a.1 ∧ Squarefree a.1 ∧
          (a.1 : ℝ) ≤ (X : ℝ) ^ (1 / 10 : ℝ) ∧ (p₀.Prime → ¬ p₀ ∣ a.1)) ∧
        ∀ q : ℕ, (∑ a ∈ s.filter (fun a => a.1 = q), |c a|) ≤
          (C : ℝ) ^ (q / W).primeFactors.card) ∧
      (∀ n ∈ Icc X (2 * X), 0 ≤ (∑ a ∈ s, if n % a.1 = a.2 then c a else 0)) ∧
      (∀ n ∈ Icc X (2 * X), (∑ a ∈ s, if n % a.1 = a.2 then c a else 0) ≠ 0 → n % W = b % W) ∧
      (∑ n ∈ Icc X (2 * X), (∑ a ∈ s, if n % a.1 = a.2 then c a else 0)) +
        k * ((X : ℝ) / W / (Real.log X) ^ A) <
        ∑ i, (
        (∑ n ∈ Icc X (2 * X), (Real.log ((n : ℝ) + h i))⁻¹) *
          ∑ a ∈ s, if Nat.Coprime (a.2 + h i) a.1 then c a / Nat.totient a.1 else 0)

/-- A divisor-weighted Bombieri–Vinogradov estimate for multiples of W,
in dual form. Each test involves only one translated prime indicator. -/
def H2 : Prop :=
  ∀ C A : ℕ, ∀ᶠ X : ℕ in atTop, ∃ p₀ : ℕ, ∀ W t : ℕ,
    1 ≤ W → Squarefree W → (W : ℝ) ≤ (X : ℝ) ^ (1 / 100 : ℝ) →
    (p₀.Prime → ¬ p₀ ∣ W) → (t : ℝ) ≤ (X : ℝ) ^ (1 / 100 : ℝ) →
    ∀ (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ), (
        (∀ a ∈ s, a.2 < a.1 ∧ W ∣ a.1 ∧ Squarefree a.1 ∧
          (a.1 : ℝ) ≤ (X : ℝ) ^ (1 / 10 : ℝ) ∧ (p₀.Prime → ¬ p₀ ∣ a.1)) ∧
        ∀ q : ℕ, (∑ a ∈ s.filter (fun a => a.1 = q), |c a|) ≤
          (C : ℝ) ^ (q / W).primeFactors.card) →
      (
        (∑ n ∈ Icc X (2 * X), (Real.log ((n : ℝ) + t))⁻¹) *
          ∑ a ∈ s, if Nat.Coprime (a.2 + t) a.1 then c a / Nat.totient a.1 else 0) ≤
        (∑ n ∈ Icc X (2 * X), if (n + t).Prime then
          (∑ a ∈ s, if n % a.1 = a.2 then c a else 0) else 0) +
        ((X : ℝ) / W / (Real.log X) ^ A)

/-- Finite weighted incidence principle. -/
def H3 : Prop :=
  ∀ (k : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) (P : ℕ → Fin k → Prop)
    [DecidableRelP : ∀ n i, Decidable (P n i)],
    (∀ n ∈ S, 0 ≤ w n) →
    (∑ n ∈ S, w n) < (∑ i, ∑ n ∈ S, if P n i then w n else 0) →
    ∃ n ∈ S, w n ≠ 0 ∧ 2 ≤ (univ.filter (P n)).card

theorem incidence : H3 := by
  intro k S w P inst hw h
  rw [sum_comm] at h
  by_contra bad
  apply (not_le_of_gt h)
  refine sum_le_sum fun n hn => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  by_cases hz : w n = 0
  · simp [hz]
  have hc : (univ.filter (P n)).card ≤ 1 := by
    by_contra! hlt
    exact bad ⟨n, hn, hz, hlt⟩
  exact mul_le_of_le_one_left (hw n hn) (by exact_mod_cast hc)

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1.H1 := by
  rintro ⟨k, C, A, hk, opt⟩ dist count
  refine ⟨k, hk, ?_⟩
  filter_upwards [opt, dist C A] with X ho hd
  obtain ⟨p₀, hp⟩ := hd
  refine ⟨p₀, ?_⟩
  intro W b h hW hsq hsize hex hm hs ha hcop
  obtain ⟨s, c, test, pos, supp, gain⟩ :=
    ho p₀ W b h hW hsq hsize hex hm hs ha hcop
  have bound := sum_le_sum (s := (univ : Finset (Fin k))) fun i _ =>
    hp W (h i) hW hsq hsize hex (hs i) s c test
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at bound
  obtain ⟨n, hn, nz, hits⟩ := count k (Icc X (2 * X)) (fun n => ∑ a ∈ s, if n % a.1 = a.2 then c a else 0)
    (fun n i => (n + h i).Prime) pos (lt_of_add_lt_add_right (gain.trans_le bound))
  exact ⟨n, (mem_Icc.mp hn).1, (mem_Icc.mp hn).2, supp n hn nz, hits⟩

end OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1_H1_R1
