import OMAReductions.R_oeis_a154727_R1
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Reduction oeis-a154727.R1.H2.R2 of step oeis-a154727.R1.H2
-- Credit: @0thomas

/-!
For N = 2n put L = log N and s = L/2 - sqrt(L)/4. On squarefree
complements q = N-p write A(q,t) = sum_{d|q} mu(d) (t-log d)_+.

The finite range H1 admits a segmented bit sieve. Above it the three
independent estimates are for the ordinary sum of A(q,s), the positive
part of the displacement A(q,s)-A(q,log q-s), and a signed sum over
progressions. They are open hypotheses. Only the third involves the
twist mu(N-p). Its modulus d satisfies d < sqrt(N) exp(-sqrt(L)/4).

Complementation of the divisors gives
  A(q,log q-s) - mu(q) A(q,s) = Lambda(q).
Thus a positive sum after subtracting the twist and the one-sided loss
forces a prime complement. In particular there is no need to estimate
the absolute displacement or a twist beyond the square root.

The complementary-divisor calculation is adapted from teamwong111,
https://github.com/lefttosolve2/open-math-agents/pull/261990.
-/

namespace OMA.R_oeis_a154727_R1_H2_R2

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- Finite base case, with a uniform bound on the smaller prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → n ≤ 100000000 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2*n ∧ p ≤ 1321

/-- Lower estimate for the ordinary truncated divisor sum. -/
def H2 : Prop :=
  ∀ n : ℕ, 100000000 < n →
    let L := Real.log (↑(2*n) : ℝ)
    let s := L/2 - Real.sqrt L/4
    let B := (n : ℝ) / L *
      ∏ r ∈ n.primeFactors.filter (fun r => 2 < r), ((r : ℝ)-1) / ((r : ℝ)-2)
    let P := ((range n).filter Nat.Prime).filter (fun p => Squarefree (2*n-p))
    B < ∑ p ∈ P, ∑ d ∈ (2*n-p).divisors, (μ d : ℝ) * max (s - Real.log d) 0

/-- Only the positive displacement can reduce the lower bound. -/
def H3 : Prop :=
  ∀ n : ℕ, 100000000 < n →
    let L := Real.log (↑(2*n) : ℝ)
    let s := L/2 - Real.sqrt L/4
    let B := (n : ℝ) / L *
      ∏ r ∈ n.primeFactors.filter (fun r => 2 < r), ((r : ℝ)-1) / ((r : ℝ)-2)
    let P := ((range n).filter Nat.Prime).filter (fun p => Squarefree (2*n-p))
    let A := fun (q : ℕ) (t : ℝ) =>
      ∑ d ∈ q.divisors, (μ d : ℝ) * max (t - Real.log d) 0
    (∑ p ∈ P, max (A (2*n-p) s - A (2*n-p) (Real.log (↑(2*n-p) : ℝ) - s)) 0) ≤ B/2

/-- The remaining signed progression estimate, at short moduli only. -/
def H4 : Prop :=
  ∀ n : ℕ, 100000000 < n →
    let L := Real.log (↑(2*n) : ℝ)
    let s := L/2 - Real.sqrt L/4
    let B := (n : ℝ) / L *
      ∏ r ∈ n.primeFactors.filter (fun r => 2 < r), ((r : ℝ)-1) / ((r : ℝ)-2)
    let D := (range (2*n+1)).filter (fun d : ℕ => 0 < d ∧ Real.log d < s)
    (∑ d ∈ D, (μ d : ℝ) * (s - Real.log d) *
      ∑ p ∈ ((range n).filter Nat.Prime).filter (fun p => d ∣ 2*n-p),
        (μ (2*n-p) : ℝ)) ≤ B/2

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/261990 (teamwong111)
lemma complementary_sign {q d : ℕ} (hs : Squarefree q) (hd : d ∣ q) :
    (μ q : ℝ) * (μ (q / d) : ℝ) = (μ d : ℝ) := by
  have he := Nat.mul_div_cancel' hd
  have hc : d.Coprime (q / d) := Nat.coprime_of_squarefree_mul (by rwa [he])
  have hm : μ q = μ d * μ (q / d) :=
    (congrArg moebius he.symm).trans (isMultiplicative_moebius.map_mul_of_coprime hc)
  have hsq := moebius_sq_eq_one_of_squarefree (hs.squarefree_of_dvd (Nat.div_dvd_of_dvd hd))
  rw [hm, Int.cast_mul, mul_assoc, ← sq, ← Int.cast_pow, hsq, Int.cast_one, mul_one]

lemma reflect_ramp {q : ℕ} (hq : 1 < q) (hs : Squarefree q) (s : ℝ) :
    (μ q : ℝ) * (∑ d ∈ q.divisors, (μ d : ℝ) * max (s - Real.log d) 0) =
    ∑ d ∈ q.divisors, (μ d : ℝ) * max (-(Real.log q - s - Real.log d)) 0 := by
  rw [← Nat.sum_div_divisors q (fun d => (μ d : ℝ) * max (s - Real.log d) 0),
    Finset.mul_sum]
  apply sum_congr rfl
  intro d hd
  have hdq := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← mul_assoc, complementary_sign hs hdq, Nat.cast_div hdq hd0, Real.log_div hq0 hd0]
  have he : s - (Real.log q - Real.log d) = -(Real.log q - s - Real.log d) := by ring
  rw [he]

lemma pair_ramp {q : ℕ} (hq : 1 < q) (hs : Squarefree q) (s : ℝ) :
    (∑ d ∈ q.divisors, (μ d : ℝ) * max (Real.log q - s - Real.log d) 0) -
    (μ q : ℝ) * (∑ d ∈ q.divisors, (μ d : ℝ) * max (s - Real.log d) 0) =
      vonMangoldt q := by
  have hz : (∑ d ∈ q.divisors, (μ d : ℝ)) = 0 := by
    rw [← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply_ne hq.ne', Int.cast_zero]
  have hl : (∑ d ∈ q.divisors, (μ d : ℝ) * Real.log d) = -vonMangoldt q :=
    sum_moebius_mul_log_eq
  have hr (x : ℝ) : max x 0 - max (-x) 0 = x := by
    rcases le_total x 0 with h|h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  rw [reflect_ramp hq hs, ← sum_sub_distrib]
  simp_rw [← mul_sub, hr]
  simp_rw [mul_sub _ (Real.log q - s)]
  rw [sum_sub_distrib, ← Finset.sum_mul, hz, hl, zero_mul, zero_sub, neg_neg]

lemma truncate_divisors {q n : ℕ} (hq : 0 < q) (hb : q ≤ 2*n) (s : ℝ) :
    (∑ d ∈ q.divisors, (μ d : ℝ) * max (s - Real.log d) 0) =
    ∑ d ∈ (range (2*n+1)).filter (fun d : ℕ => 0 < d ∧ Real.log d < s),
        if d ∣ q then (μ d : ℝ) * (s - Real.log d) else 0 := by
  rw [← Finset.sum_filter]
  symm
  trans ∑ d ∈ ((range (2*n+1)).filter (fun d : ℕ => 0 < d ∧ Real.log d < s)).filter
      (fun d => d ∣ q), (μ d : ℝ) * max (s - Real.log d) 0
  · apply sum_congr rfl
    intro d hd
    have hl := (mem_filter.mp (mem_filter.mp hd).1).2.2
    rw [max_eq_left (sub_nonneg.mpr hl.le)]
  · apply sum_subset
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hq.ne'⟩
    · intro d hd hn
      have hdiv := Nat.dvd_of_mem_divisors hd
      have hle := Nat.le_of_dvd hq hdiv
      have hl : s ≤ Real.log d := by
        by_contra! h
        exact hn (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),
          Nat.pos_of_mem_divisors hd,h⟩,hdiv⟩)
      rw [max_eq_right (sub_nonpos.mpr hl),mul_zero]

/-- The order of summation can be switched without a squarefree
restriction in the progression sum because the twist vanishes there. -/
lemma swap_sums (n : ℕ) (s : ℝ) :
    let P := ((range n).filter Nat.Prime).filter (fun p => Squarefree (2*n-p))
    let D := (range (2*n+1)).filter (fun d : ℕ => 0 < d ∧ Real.log d < s)
    (∑ p ∈ P, (μ (2*n-p) : ℝ) *
      ∑ d ∈ (2*n-p).divisors, (μ d : ℝ) * max (s - Real.log d) 0) =
    ∑ d ∈ D, (μ d : ℝ) * (s - Real.log d) *
      ∑ p ∈ ((range n).filter Nat.Prime).filter (fun p => d ∣ 2*n-p),
        (μ (2*n-p) : ℝ) := by
  intro P D
  let primes := (range n).filter Nat.Prime
  let A (q : ℕ) := ∑ d ∈ q.divisors, (μ d : ℝ) * max (s - Real.log d) 0
  have hall : (∑ p ∈ P, (μ (2*n-p) : ℝ) * A (2*n-p)) =
      ∑ p ∈ primes, (μ (2*n-p) : ℝ) * A (2*n-p) := by
    apply Finset.sum_filter_of_ne
    intro p _ h
    by_contra hs
    exact h (by rw [moebius_eq_zero_of_not_squarefree hs, Int.cast_zero, zero_mul])
  calc
    _ = ∑ p ∈ primes, (μ (2*n-p) : ℝ) * A (2*n-p) := hall
    _ = ∑ p ∈ primes, ∑ d ∈ D,
        (μ d : ℝ) * (s - Real.log d) *
          (if d ∣ 2*n-p then (μ (2*n-p) : ℝ) else 0) := by
        apply sum_congr rfl
        intro p hp
        have hlt := mem_range.mp (mem_filter.mp hp).1
        unfold A
        rw [truncate_divisors (n := n) (by omega) (by omega), Finset.mul_sum]
        apply sum_congr rfl
        intro d _
        split
        · exact mul_comm _ _
        · simp
    _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro d _
        rw [← Finset.mul_sum, ← Finset.sum_filter]

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a154727_R1.H2 := by
  intro small ordinary displacement signedSum n hn
  by_cases hu : n ≤ 100000000
  · obtain ⟨p,q,hp,hq,hpn,hnq,he,_⟩ := small n hn hu
    exact ⟨p,q,hp,hq,hpn,hnq,he⟩
  have hn' := lt_of_not_ge hu
  let L := Real.log (↑(2*n) : ℝ)
  let s := L/2 - Real.sqrt L/4
  let B := (n : ℝ) / L *
    ∏ r ∈ n.primeFactors.filter (fun r => 2 < r), ((r : ℝ)-1) / ((r : ℝ)-2)
  let P := ((range n).filter Nat.Prime).filter (fun p => Squarefree (2*n-p))
  let A := fun (q : ℕ) (t : ℝ) =>
    ∑ d ∈ q.divisors, (μ d : ℝ) * max (t - Real.log d) 0
  let loss := fun p : ℕ => max (A (2*n-p) s - A (2*n-p) (Real.log (↑(2*n-p) : ℝ) - s)) 0
  let twist := fun p : ℕ => (μ (2*n-p) : ℝ) * A (2*n-p) s
  have hS : B < ∑ p ∈ P, A (2*n-p) s := ordinary n hn'
  have hE : (∑ p ∈ P, loss p) ≤ B/2 := displacement n hn'
  have hD : (∑ p ∈ P, twist p) ≤ B/2 :=
    le_trans (swap_sums n s).le (signedSum n hn')
  by_contra miss
  have hbound : (∑ p ∈ P, A (2*n-p) s) ≤ (∑ p ∈ P, loss p) + ∑ p ∈ P, twist p := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    obtain ⟨hp',hs⟩ := mem_filter.mp hp
    obtain ⟨hr,hprime⟩ := mem_filter.mp hp'
    have hlt := mem_range.mp hr
    let q := 2*n-p
    have hq : 1 < q := by unfold q; omega
    have hz : vonMangoldt q ≤ 0 := by
      by_contra! h
      have prime := Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs,vonMangoldt_pos_iff.mp h⟩
      exact miss ⟨p,2*n-p,hprime,prime,hlt,by omega,by omega⟩
    have ht : A q (Real.log q - s) - (μ q : ℝ) * A q s ≤ 0 :=
      (pair_ramp hq hs s).trans_le hz
    have he : A q s - A q (Real.log q - s) ≤ loss p := le_max_left _ _
    change A q s ≤ loss p + (μ q : ℝ) * A q s
    linarith only [ht,he]
  exact (not_le_of_gt hS) (hbound.trans ((add_le_add hE hD).trans_eq (add_halves B)))

end OMA.R_oeis_a154727_R1_H2_R2
