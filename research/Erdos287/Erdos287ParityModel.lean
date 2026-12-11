import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-! Finite identities for two parity-sensitive comparison sequences. The local
normalization gives the divisor densities used in the Erdős 287 companion sieve.
The analytic distribution range is proved separately in the accompanying note. -/
namespace Erdos287ParityModel
open Finset
open ArithmeticFunction (liouville liouville_apply liouville_apply_mul cardFactors_apply_prime)

/-- The factor at 2 is omitted, as the companion sieve works on odd integers. -/
def increment (p : ℕ) : ℚ := if p = 2 then 0 else ((p : ℚ) - 2)⁻¹

def weight (n : ℕ) : ℚ := ∏ p ∈ n.primeFactors, (1 + increment p)

def missing (d p : ℕ) : ℚ := if p ∈ d.primeFactors then 0 else increment p

def coefficient (d e : ℕ) : ℚ := ∏ p ∈ e.primeFactors, missing d p

def eulerFactor (p : ℕ) : ℚ := 1 + increment p / (p : ℚ)

def twist (sign : ℚ) (m : ℕ) : ℚ := weight m * (1 + sign * (liouville m : ℚ))

lemma twist_prime {p : ℕ} (hp : p.Prime) (sign : ℚ) : twist sign p = weight p * (1 - sign) := by
  simp [twist, liouville_apply hp.ne_zero, cardFactors_apply_prime hp, sub_eq_add_neg]

lemma twist_semiprime {u v : ℕ} (hu : u.Prime) (hv : v.Prime) (sign : ℚ) :
    twist sign (u*v) = weight (u*v) * (1 + sign) := by
  simp [twist, liouville_apply_mul, liouville_apply hu.ne_zero, liouville_apply hv.ne_zero,
    cardFactors_apply_prime hu, cardFactors_apply_prime hv]

/-- Expansion over squarefree divisors. Factors forbidden by `d` contribute zero. -/
lemma squarefree_expansion (d k : ℕ) (hk : k ≠ 0) :
    (∏ p ∈ k.primeFactors, (1 + missing d p)) =
      ∑ e ∈ k.divisors with Squarefree e, coefficient d e := by
  classical
  rw [Finset.prod_one_add, Nat.sum_divisors_filter_squarefree hk, Nat.factors_eq]
  change (∑ t ∈ k.primeFactors.powerset, ∏ p ∈ t, missing d p) =
    ∑ t ∈ k.primeFactors.powerset, coefficient d t.val.prod
  refine sum_congr rfl fun t ht => ?_
  have he : t.val.prod = ∏ p ∈ t, p := by simp
  have hp : ∀ p ∈ t, Nat.Prime p := fun p h => Nat.prime_of_mem_primeFactors ((mem_powerset.mp ht) h)
  rw [he, coefficient, Nat.primeFactors_prod hp]

lemma weight_divisors {d k : ℕ} (hd : d ≠ 0) (hk : k ≠ 0) :
    weight (d*k) = weight d * ∑ e ∈ k.divisors with Squarefree e, coefficient d e := by
  classical
  rw [← squarefree_expansion d k hk]
  have hs : (∏ p ∈ k.primeFactors, (1 + missing d p)) =
      ∏ p ∈ k.primeFactors \ d.primeFactors, (1 + increment p) := by
    calc
      _ = ∏ p ∈ k.primeFactors \ d.primeFactors, (1 + missing d p) := by
        symm
        apply prod_subset sdiff_subset
        intro p hpk hpo
        have hpd : p ∈ d.primeFactors := by
          by_contra hp
          exact hpo (mem_sdiff.mpr ⟨hpk, hp⟩)
        simp [missing, hpd]
      _ = _ := prod_congr rfl fun p hp => by simp [missing, (mem_sdiff.mp hp).2]
  rw [hs, weight, Nat.primeFactors_mul hd hk, ← union_sdiff_self_eq_union, prod_union disjoint_sdiff]
  rfl

/-- The signed progression is an explicit convolution with the unrestricted Liouville function. -/
theorem signed_divisors {d k : ℕ} (hd : d ≠ 0) (hk : k ≠ 0) :
    weight (d*k) * (liouville (d*k) : ℚ) = (weight d * (liouville d : ℚ)) *
      ∑ e ∈ k.divisors with Squarefree e,
        coefficient d e * (liouville e : ℚ) * (liouville (k/e) : ℚ) := by
  classical
  have hs : (∑ e ∈ k.divisors with Squarefree e,
      coefficient d e * (liouville e : ℚ) * (liouville (k/e) : ℚ)) =
      (∑ e ∈ k.divisors with Squarefree e, coefficient d e) * (liouville k : ℚ) := by
    rw [sum_mul]
    refine sum_congr rfl fun e he => ?_
    have heq : e * (k/e) = k := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_filter.mp he).1)
    have hh := congrArg (fun z : ℤ => (z : ℚ)) (liouville_apply_mul e (k/e))
    rw [heq] at hh
    push_cast at hh
    rw [mul_assoc, ← hh]
  rw [hs, weight_divisors hd hk, liouville_apply_mul, Int.cast_mul]
  ring

lemma local_factor {p : ℕ} (hp : 2 < p) :
    (1 + increment p) * (1 - (p : ℚ)⁻¹) = eulerFactor p := by
  have hp' : (2 : ℚ) < p := by exact_mod_cast hp
  simp only [eulerFactor, increment, if_neg hp.ne']
  field_simp [show (p : ℚ) - 2 ≠ 0 by linarith, show (p : ℚ) ≠ 0 by linarith]
  ring

/-- After removing the local Euler factors at primes dividing an odd `d`, the
conditional mean of the weight is multiplied by `d / φ(d)`. -/
theorem density_normalization {d : ℕ} (hd : Odd d) :
    weight d * (d.totient : ℚ) = (d : ℚ) * ∏ p ∈ d.primeFactors, eulerFactor p := by
  rw [Nat.totient_eq_mul_prod_factors, weight]
  calc
    _ = (d : ℚ) * ((∏ p ∈ d.primeFactors, (1 + increment p)) *
        ∏ p ∈ d.primeFactors, (1 - (p : ℚ)⁻¹)) := by ring
    _ = _ := by
      rw [← prod_mul_distrib]
      congr 1
      refine prod_congr rfl fun p hp => local_factor ?_
      have h := Nat.mem_primeFactors.mp hp
      exact lt_of_le_of_ne h.1.two_le (hd.ne_two_of_dvd_nat h.2.1).symm

end Erdos287ParityModel
