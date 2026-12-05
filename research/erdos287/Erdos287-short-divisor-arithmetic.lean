import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Factorization.Root
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The arithmetic of the Erdős 287 short-divisor sum

This file identifies the divisor coefficient, its Dirichlet convolution, its
absolutely convergent correcting series, and its limiting Euler product.
The final statement transfers the ordinary Möbius partial-sum limits and the
squarefree distribution estimate to the registered short-divisor sum.

The singular-series absolute bound and finite hyperbola reindexing reuse the
merged R1.H1 companion at lefttosolve2/open-math-agents commit
81f748601260a6b9b71ad1f7aabe89ae5bc82b8d. The last finite reindexing is
from lisenko's PR 184725. All other dependency declarations are contained here.
-/

noncomputable section
namespace Erdos287SquareDivisors
open Filter Finset
open scoped BigOperators Topology

theorem odd_le_totient_sq (r : ℕ) (hr : Odd r) : r ≤ r.totient ^ 2 := by
  revert hr
  induction r using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
    intro hodd
    have hoa := (Nat.odd_mul.mp hodd).2
    have hop := (Nat.odd_mul.mp hodd).1
    have hp2 := hp.two_le
    have hp3 : 3 ≤ p := by obtain ⟨k,hk⟩ := hop; omega
    by_cases h : p ∣ a
    · rw [Nat.totient_mul_of_prime_of_dvd hp h, mul_pow]
      exact Nat.mul_le_mul (by nlinarith : p ≤ p^2) (ih hoa)
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp h, mul_pow]
      have hdiff : p = (p-1)+1 := by omega
      have hsmall : 2 ≤ p-1 := by omega
      exact Nat.mul_le_mul (by nlinarith [Nat.mul_le_mul hsmall hsmall] : p ≤ (p-1)^2) (ih hoa)

theorem totient_square (r : ℕ) (hr : 0 < r) : (r^2).totient = r*r.totient := by
  have hh := Nat.totient_gcd_mul_totient_mul r r
  rw [Nat.gcd_self, ← pow_two] at hh
  apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hr)
  calc
    _ = _ := hh
    _ = _ := by ring

noncomputable def densityTerm (d r : ℕ) : ℝ :=
  if Odd r then (ArithmeticFunction.moebius r : ℝ) / ((d.lcm (r^2)).totient : ℝ) else 0

/-- A summable majorant independent of the prescribed divisor. -/
theorem densityTerm_le {d : ℕ} (hd : 0 < d) (r : ℕ) :
    |densityTerm d r| ≤ 1 / (r:ℝ) ^ (3/2 : ℝ) := by
  unfold densityTerm
  by_cases ho : Odd r
  · rw [if_pos ho, abs_div, abs_of_nonneg (show (0:ℝ) ≤ ((d.lcm (r^2)).totient : ℝ) from Nat.cast_nonneg _)]
    have hr : 0 < r := by obtain ⟨k,hk⟩ := ho; omega
    have hr' : (0:ℝ) < r := by exact_mod_cast hr
    have hphi := Nat.totient_pos.mpr (Nat.lcm_pos hd (pow_pos hr 2))
    have hphi' : (0:ℝ) < (d.lcm (r^2)).totient := by exact_mod_cast hphi
    have hμ : |(ArithmeticFunction.moebius r : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := r))
    have hφ : r * r.totient ≤ (d.lcm (r^2)).totient := by
      rw [← totient_square r hr]
      exact Nat.le_of_dvd hphi (Nat.totient_dvd_of_dvd (Nat.dvd_lcm_right d (r^2)))
    have hh : Real.sqrt (r:ℝ) ≤ r.totient := by
      apply (Real.sqrt_le_iff).mpr
      exact ⟨Nat.cast_nonneg _,by exact_mod_cast odd_le_totient_sq r ho⟩
    have hp : (r:ℝ) ^ (3/2 : ℝ) ≤ (d.lcm (r^2)).totient := calc
      _ = (r:ℝ)*Real.sqrt r := by
        rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add hr',Real.rpow_one,← Real.sqrt_eq_rpow]
      _ ≤ (r:ℝ) * r.totient := mul_le_mul_of_nonneg_left hh hr'.le
      _ ≤ _ := by exact_mod_cast hφ
    exact (div_le_div_of_nonneg_right hμ hphi'.le).trans (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hr' _) hp)
  · rw [if_neg ho,abs_zero]
    positivity

theorem densityTerm_absolutely_summable {d : ℕ} (hd : 0 < d) :
    Summable (fun r => |densityTerm d r|) :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (densityTerm_le hd)
    (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2))

private def primeDivisorCost (d p : ℕ) : ℕ := if p ∣ d then p else p*(p-1)

private lemma totient_lcm_adjoin_prime {d p r : ℕ} (hd : Squarefree d)
    (hp : p.Prime) (hpr : p.Coprime r) :
    (d.lcm ((p*r)^2)).totient = primeDivisorCost d p * (d.lcm (r^2)).totient := by
  by_cases h : p ∣ d
  · obtain ⟨e,he⟩ := h
    have hpdiv : p ∣ d := ⟨e,he⟩
    have hpe : ¬ p ∣ e := by
      intro hx
      exact (Nat.squarefree_iff_prime_squarefree.mp hd p hp)
        (he ▸ Nat.mul_dvd_mul_left p hx)
    have hce := hp.coprime_iff_not_dvd.mpr hpe
    have hbase : d.lcm (r^2) = p * e.lcm (r^2) := by
      rw [he, Nat.lcm_mul_right_left_eq_mul_of_lcm_eq_mul (hpr.pow_right 2).lcm_eq_mul]
    have hshift : d.lcm ((p*r)^2) = p * d.lcm (r^2) := by
      rw [hbase,he,mul_pow, pow_two p, Nat.mul_assoc p p, Nat.lcm_mul_left,
        Nat.lcm_mul_right_right_eq_mul_of_lcm_eq_mul hce.symm.lcm_eq_mul]
      ac_rfl
    rw [hshift,Nat.totient_mul_of_prime_of_dvd hp (dvd_trans hpdiv (Nat.dvd_lcm_left _ _)),
      primeDivisorCost,if_pos hpdiv]
  · have hc := hp.coprime_iff_not_dvd.mpr h
    have hlc : p.Coprime (d.lcm (r^2)) :=
      (hc.mul_right (hpr.pow_right 2)).coprime_dvd_right (Nat.lcm_dvd_mul _ _)
    rw [mul_pow,Nat.lcm_mul_right_right_eq_mul_of_lcm_eq_mul (hc.symm.pow_right 2).lcm_eq_mul,
      Nat.totient_mul (hlc.symm.pow_right 2),Nat.totient_prime_pow_succ hp 1,
      primeDivisorCost,if_neg h,pow_one,mul_comm]

/-- Factor the complete lcm-totient denominator on the support of Möbius. -/
theorem squarefree_density_denominator {d r : ℕ} (hd : Squarefree d) (hr : Squarefree r) :
    (d.lcm (r^2)).totient = d.totient * ∏ p ∈ r.primeFactors, primeDivisorCost d p := by
  revert hr
  induction r using induction_on_primes with
  | zero => intro hr; exact (hr.ne_zero rfl).elim
  | one => simp
  | prime_mul p a hp ih =>
    intro hpa
    have hc := Nat.coprime_of_squarefree_mul hpa
    rw [totient_lcm_adjoin_prime hd hp hc, ih hpa.of_mul_right,
      Nat.primeFactors_mul hp.ne_zero hpa.of_mul_right.ne_zero,
      Finset.prod_union hc.disjoint_primeFactors, hp.primeFactors,Finset.prod_singleton]
    ac_rfl

private noncomputable def normalizedWeight (d n : ℕ) : ℝ :=
  if Odd n then (ArithmeticFunction.moebius n : ℝ) /
    (∏ p ∈ n.primeFactors, primeDivisorCost d p : ℕ) else 0

private lemma normalized_eq {d : ℕ} (hd : Squarefree d) (r : ℕ) :
    normalizedWeight d r = (d.totient : ℝ) * densityTerm d r := by
  by_cases ho : Odd r
  · rw [normalizedWeight, densityTerm, if_pos ho, if_pos ho]
    by_cases hr : Squarefree r
    · have hpos : (d.totient:ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd.ne_zero)).ne'
      rw [squarefree_density_denominator hd hr, Nat.cast_mul]
      simp [div_eq_mul_inv, mul_inv_rev, mul_left_comm, mul_comm, hpos]
    · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hr]
  · simp [normalizedWeight,densityTerm,ho]

private lemma normalized_mul (d : ℕ) {m n : ℕ} (hc : m.Coprime n) :
    normalizedWeight d (m*n) = normalizedWeight d m * normalizedWeight d n := by
  by_cases hm : Odd m <;> by_cases hn : Odd n
  · have hm0 : m ≠ 0 := by obtain ⟨k,hk⟩ := hm; omega
    have hn0 : n ≠ 0 := by obtain ⟨k,hk⟩ := hn; omega
    simp only [normalizedWeight, Nat.odd_mul,hm,hn,true_and,if_true,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,
      Nat.primeFactors_mul hm0 hn0, Finset.prod_union hc.disjoint_primeFactors,
      Int.cast_mul,Nat.cast_mul,mul_div_mul_comm]
  all_goals simp [normalizedWeight,Nat.odd_mul,hm,hn]

private def eulerFactor (d p : ℕ) : ℝ :=
  if p=2 then 1 else 1 - 1 / (primeDivisorCost d p : ℝ)

private lemma normalized_prime (d : ℕ) {p : ℕ} (hp : p.Prime) :
    (∑' e : ℕ, normalizedWeight d (p^e)) = eulerFactor d p := by
  rw [tsum_eq_sum (s := ({0,1} : Finset ℕ))]
  · have hOne : normalizedWeight d 1 = 1 := by norm_num [normalizedWeight]
    simp only [Finset.sum_insert, Finset.mem_singleton, zero_ne_one, not_false_eq_true,
      Finset.sum_singleton, pow_zero, pow_one, hOne]
    by_cases h : p=2
    · subst p
      norm_num [normalizedWeight,eulerFactor]
    · simp [normalizedWeight,eulerFactor,h,hp.odd_of_ne_two h,hp.primeFactors,
        ArithmeticFunction.moebius_apply_prime hp,sub_eq_add_neg,div_eq_mul_inv]
  · intro e he
    have h0 : e ≠ 0 := by intro h; simp [h] at he
    have h1 : e ≠ 1 := by intro h; simp [h] at he
    simp [normalizedWeight,ArithmeticFunction.moebius_apply_prime_pow hp h0,h1]

/-- The absolutely convergent Euler product for the squarefree density at every
squarefree prescribed divisor. Its factor at two is one. -/
theorem density_euler_product {d : ℕ} (hd : Squarefree d) :
    HasProd (fun p : Nat.Primes => if p.val = 2 then (1:ℝ) else
      1 - 1/(if p.val ∣ d then (p.val:ℝ) else (p.val*(p.val-1):ℕ)))
      ((d.totient:ℝ) * ∑' r : ℕ, densityTerm d r) := by
  have ha := (densityTerm_absolutely_summable (Nat.pos_of_ne_zero hd.ne_zero)).mul_left (d.totient:ℝ)
  have hnorm : Summable (fun r : ℕ => ‖normalizedWeight d r‖) := by
    simpa only [Real.norm_eq_abs,normalized_eq hd,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ d.totient from Nat.cast_nonneg _)] using ha
  have hprod := EulerProduct.eulerProduct_hasProd (f := normalizedWeight d)
    (show normalizedWeight d 1 = 1 by norm_num [normalizedWeight])
    (fun hc => normalized_mul d hc) hnorm (show normalizedWeight d 0 = 0 by simp [normalizedWeight])
  have he := hprod.congr_fun (fun p => (normalized_prime d p.2).symm)
  simp_rw [normalized_eq hd] at he
  rw [tsum_mul_left] at he
  apply he.congr_fun
  intro p
  by_cases hh : p.val ∣ d <;> simp [eulerFactor,primeDivisorCost,hh]

private lemma factor_product {d : ℕ} (hd : Squarefree d) :
    HasProd (fun p : Nat.Primes => eulerFactor d p.val)
      ((d.totient:ℝ) * ∑' r : ℕ, densityTerm d r) := by
  apply (density_euler_product hd).congr_fun
  intro p
  by_cases hh : p.val ∣ d <;> simp [eulerFactor,primeDivisorCost,hh]

private lemma base_factor_pos (p : Nat.Primes) : 0 < eulerFactor 1 p := by
  by_cases he : p.val = 2
  · simp [eulerFactor,he]
  have hdiv : ¬ p.val ∣ 1 := fun hh => p.2.ne_one (Nat.dvd_one.mp hh)
  have hp := p.2.two_le
  have hh : 1 < p.val*(p.val-1) := by
    exact (by norm_num : 1 < 2*1).trans_le (Nat.mul_le_mul hp (by omega))
  have hr : (1:ℝ) < (p.val*(p.val-1):ℕ) := by exact_mod_cast hh
  rw [eulerFactor,if_neg he,primeDivisorCost,if_neg hdiv]
  exact sub_pos.mpr ((div_lt_one (zero_lt_one.trans hr)).mpr hr)

/-- Relative to the density for d=1, only the finitely many prime divisors
of d change an Euler factor. The formula includes the normalization φ(d). -/
theorem density_relative {d : ℕ} (hd : Squarefree d) :
    (d.totient:ℝ) * (∑' r : ℕ, densityTerm d r) =
    (∑' r : ℕ, densityTerm 1 r) *
    ∏ p ∈ d.primeFactors.subtype Nat.Prime, (if p.val=2 then (1:ℝ) else
      (1-1/(p.val:ℝ))/(1-1/(p.val*(p.val-1):ℕ))) := by
  classical
  let s := d.primeFactors.subtype Nat.Prime
  let c : Nat.Primes → ℝ := fun p => if p.val ∣ d then
    eulerFactor d p / eulerFactor 1 p else 1
  have hf : HasProd c (∏ p ∈ s, c p) := by
    apply hasProd_prod_of_ne_finset_one
    intro p hp
    have hh : ¬ p.val ∣ d := fun hx => hp (Finset.mem_subtype.mpr
      (Nat.mem_primeFactors.mpr ⟨p.2,hx,hd.ne_zero⟩))
    simp [c,hh]
  have hb : HasProd (fun p : Nat.Primes => eulerFactor 1 p.val)
      (∑' r : ℕ, densityTerm 1 r) := by
    simpa using factor_product (show Squarefree (1:ℕ) by simp)
  have he : HasProd (fun p : Nat.Primes => eulerFactor d p.val)
      ((∑' r : ℕ, densityTerm 1 r) * ∏ p ∈ s,c p) := by
    apply (hb.mul hf).congr_fun
    intro p
    have hone : ¬ p.val ∣ 1 := fun h => p.2.ne_one (Nat.dvd_one.mp h)
    by_cases h : p.val ∣ d
    · simp only [c,if_pos h]
      field_simp [(base_factor_pos p).ne']
    · simp [c,h,eulerFactor,primeDivisorCost,hone]
  rw [(factor_product hd).unique he]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hpd := (Nat.mem_primeFactors.mp (Finset.mem_subtype.mp hp)).2.1
  by_cases htwo : p.val=2 <;> simp [c,hpd,eulerFactor,primeDivisorCost,p.2.ne_one,htwo,mul_inv_rev]

/-- A tail bound uniform in d. An arbitrary power of log N is available by
choosing the square-divisor cutoff to be a sufficiently large power of log N. -/
theorem density_tail {d R : ℕ} (hd : 0 < d) (hR : 0 < R) :
    (∑' r : ℕ, if R < r then |densityTerm d r| else 0) ≤
      (∑' r : ℕ, 1/(r:ℝ)^(5/4:ℝ)) * (1/(R:ℝ)^(1/4:ℝ)) := by
  have hM := (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ)<5/4)).mul_right
    (1/(R:ℝ)^(1/4:ℝ))
  have hb (r : ℕ) : (if R < r then |densityTerm d r| else 0) ≤
      (1/(r:ℝ)^(5/4:ℝ))*(1/(R:ℝ)^(1/4:ℝ)) := by
    by_cases h : R < r
    · rw [if_pos h]
      have hr : (0:ℝ) < r := by exact_mod_cast (hR.trans h)
      have hr' : (0:ℝ) < R := by exact_mod_cast hR
      calc
        _ ≤ _ := densityTerm_le hd r
        _ = (1/(r:ℝ)^(5/4:ℝ))*(1/(r:ℝ)^(1/4:ℝ)) := by
          rw [show (3/2:ℝ)=5/4+1/4 by norm_num,Real.rpow_add hr,one_div_mul_one_div]
        _ ≤ _ := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le
          (Real.rpow_pos_of_pos hr' _) (Real.rpow_le_rpow hr'.le (by exact_mod_cast h.le) (by norm_num))) (by positivity)
    · rw [if_neg h]
      positivity
  have hs : Summable (fun r : ℕ => if R < r then |densityTerm d r| else 0) :=
    Summable.of_nonneg_of_le (fun r => by split <;> positivity) hb hM
  simpa only [tsum_mul_right] using hs.tsum_le_tsum hb hM

theorem squarefree_iff_floorRoot_one (m : ℕ) :
    Squarefree m ↔ Nat.floorRoot 2 m = 1 := by
  constructor
  · intro hm
    by_contra hn
    obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd hn
    have hh : p^2 ∣ m := Nat.pow_dvd_iff_dvd_floorRoot.mpr hdiv
    exact (Nat.squarefree_iff_prime_squarefree.mp hm p hp) (by simpa [pow_two] using hh)
  · intro hm
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hdiv
    have hh : p ∣ Nat.floorRoot 2 m := Nat.pow_dvd_iff_dvd_floorRoot.mp (by simpa [pow_two] using hdiv)
    rw [hm] at hh
    exact hp.not_dvd_one hh

/-- Finite Möbius expansion of the squarefree indicator, valid at every
positive shift m=2q-1 occurring in the registered sum. -/
theorem squarefree_inversion {m : ℕ} (hm : 0 < m) :
    ∑ r ∈ m.divisors.filter (fun r : ℕ => r^2 ∣ m), ArithmeticFunction.moebius r =
      (if Squarefree m then (1:ℤ) else 0) := by
  have hn := Nat.floorRoot_ne_zero.mpr ⟨(by decide : (2:ℕ) ≠ 0),hm.ne'⟩
  have hset : m.divisors.filter (fun r : ℕ => r^2 ∣ m) = (Nat.floorRoot 2 m).divisors := by
    ext r
    constructor
    · intro h
      exact Nat.mem_divisors.mpr ⟨Nat.pow_dvd_iff_dvd_floorRoot.mp (Finset.mem_filter.mp h).2,hn⟩
    · intro h
      have hh : r^2 ∣ m := Nat.pow_dvd_iff_dvd_floorRoot.mpr (Nat.mem_divisors.mp h).1
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨dvd_trans (dvd_pow_self r (by decide : (2:ℕ)≠0)) hh,hm.ne'⟩,hh⟩
  rw [hset, ← ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.coe_zeta_mul_moebius,
    ArithmeticFunction.one_apply]
  by_cases hs : Squarefree m
  · simp [hs,(squarefree_iff_floorRoot_one m).mp hs]
  · have hroot : Nat.floorRoot 2 m ≠ 1 := fun h => hs ((squarefree_iff_floorRoot_one m).mpr h)
    simp [hs,hroot]

def hitSet (N r : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun q => r^2 ∣ 2*q-1)

private lemma hits_le (N r : ℕ) : (hitSet N r).card ≤ 2*N/r^2+1 := by
  let f (q : ℕ) := (2*q-1)/r^2
  have hh : (hitSet N r).card ≤ (Finset.range (2*N/r^2+1)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro q hq
      obtain ⟨hl,hd⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq0,hqN⟩ := Finset.mem_Icc.mp hl
      apply Finset.mem_range.mpr
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : 2*q-1 ≤ 2*N))
    · intro a ha b hb he
      obtain ⟨hla,hda⟩ := Finset.mem_filter.mp ha
      obtain ⟨hlb,hdb⟩ := Finset.mem_filter.mp hb
      have ha' := (Finset.mem_Icc.mp hla).1
      have hb' := (Finset.mem_Icc.mp hlb).1
      have heq : 2*a-1 = 2*b-1 := by
        rw [← Nat.div_mul_cancel hda,← Nat.div_mul_cancel hdb]
        exact congrArg (fun x : ℕ => x*r^2) he
      omega
  simpa using hh

private lemma reciprocal_tail (R U : ℕ) (hR : 0 < R) :
    ∑ r ∈ Finset.Ico (R+1) (U+1), 1/(r:ℝ)^2 ≤ 1/(R:ℝ) := by
  by_cases hu : R ≤ U
  · suffices hh : ∑ r ∈ Finset.Ico (R+1) (U+1), 1/(r:ℝ)^2 ≤ 1/(R:ℝ)-1/(U:ℝ) by
      exact hh.trans (sub_le_self _ (by positivity))
    induction U, hu using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top (show R+1 ≤ m+1 by omega)]
      have hm0 : (0:ℝ) < m := by exact_mod_cast (hR.trans_le hm)
      have hm1 : (0:ℝ) < (m:ℝ)+1 := by linarith
      have hstep : 1/((m:ℝ)+1)^2 ≤ 1/(m:ℝ)-1/((m:ℝ)+1) := calc
        _ ≤ 1/((m:ℝ)*((m:ℝ)+1)) :=
          one_div_le_one_div_of_le (mul_pos hm0 hm1) (by nlinarith)
        _ = _ := by field_simp [hm0.ne',hm1.ne']; ring
      push_cast
      linarith only [ih,hstep]
  · rw [Finset.Ico_eq_empty_of_le (by omega),Finset.sum_empty]
    positivity

/-- Uniform count controlling the discarded square divisors in the inversion.
Taking U=⌊√(2N)⌋ bounds the entire discarded part by 2N/R+√(2N). -/
theorem square_divisor_hits (N R U : ℕ) (hR : 0 < R) :
    ∑ r ∈ Finset.Ico (R+1) (U+1), ((hitSet N r).card : ℝ) ≤ 2*(N:ℝ)/R+U := by
  let I := Finset.Ico (R+1) (U+1)
  have hc : (I.card:ℝ) ≤ U := by
    have hh : I.card ≤ U := by simp [I,Nat.card_Ico]
    exact_mod_cast hh
  have hS := reciprocal_tail R U hR
  calc
    _ ≤ ∑ r ∈ I, ((2*(N:ℝ))*(1/(r:ℝ)^2)+1) := by
      apply Finset.sum_le_sum
      intro r hr
      have hk : ((hitSet N r).card:ℝ) ≤ (((2*N/r^2+1:ℕ):ℝ)) := by exact_mod_cast hits_le N r
      have hq := (Nat.cast_div_le (m := 2*N) (n := r^2) (α := ℝ))
      push_cast at hk hq
      rw [mul_one_div]
      exact hk.trans (add_le_add hq le_rfl)
    _ = (2*(N:ℝ))*(∑ r ∈ I, 1/(r:ℝ)^2) + I.card := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      simp
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 2*(N:ℝ))
      change 2*(N:ℝ)*(∑ r ∈ I, 1/(r:ℝ)^2) ≤ 2*(N:ℝ)*(1/(R:ℝ)) at hh
      simpa only [mul_one_div] using add_le_add hh hc

def inverseTwo (b : ℕ) : ℕ := ((b+1)/2) % b

/-- For an odd modulus the shifted divisor test singles out one reduced class,
including the sole residue at modulus one. -/
theorem inverseTwo_class {b q : ℕ} (hb : Odd b) (hq : 0 < q) :
    (b ∣ 2*q-1 ↔ q % b = inverseTwo b) ∧ (inverseTwo b).Coprime b ∧ inverseTwo b < b := by
  obtain ⟨k,hk⟩ := hb
  let t := (b+1)/2
  have ht : 2*t = b+1 := by dsimp [t]; omega
  have hb0 : 0 < b := by omega
  have h2c : b.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  have htmod : Nat.ModEq b (2*t) 1 := by
    change (2*t)%b = 1%b
    rw [ht]
    simp
  have htq : Nat.ModEq b 1 (2*q) ↔ b ∣ 2*q-1 := Nat.modEq_iff_dvd' (by omega)
  have hc : b.Coprime t := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    apply Nat.dvd_one.mp
    have H := Nat.dvd_sub (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right b t) 2) (Nat.gcd_dvd_left b t)
    simpa [ht] using H
  refine ⟨⟨?_,?_⟩,?_,Nat.mod_lt _ hb0⟩
  · intro h
    exact Nat.ModEq.cancel_left_of_coprime h2c.gcd_eq_one ((htq.mpr h).symm.trans htmod.symm)
  · intro h
    exact htq.mp (htmod.symm.trans ((show Nat.ModEq b q t from h).symm.mul_left 2))
  · change (t%b).gcd b = 1
    rw [← Nat.gcd_rec]
    exact hc.gcd_eq_one

private lemma inversion_on_interval {N q : ℕ} (hl : 0 < q) (hu : q ≤ N) :
    (if Squarefree (2*q-1) then (1:ℝ) else 0) =
      ∑ r ∈ Finset.Icc 1 (Nat.sqrt (2*N)),
        if r^2 ∣ 2*q-1 then (ArithmeticFunction.moebius r : ℝ) else 0 := by
  have hm : 0 < 2*q-1 := by omega
  have H := squarefree_inversion hm
  have hset : (2*q-1).divisors.filter (fun r : ℕ => r^2 ∣ 2*q-1) =
      (Finset.Icc 1 (Nat.sqrt (2*N))).filter (fun r : ℕ => r^2 ∣ 2*q-1) := by
    ext r
    constructor
    · intro hr
      have hh := (Finset.mem_filter.mp hr).2
      have hr0 := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hr).1
      have hsq := Nat.le_of_dvd hm hh
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨hr0,Nat.le_sqrt.mpr (by simpa only [← pow_two] using hsq.trans (by omega : 2*q-1 ≤ 2*N))⟩,hh⟩
    · intro hr
      have hh := (Finset.mem_filter.mp hr).2
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨dvd_trans (dvd_pow_self r (by decide : (2:ℕ)≠0)) hh,hm.ne'⟩,hh⟩
  rw [hset,Finset.sum_filter] at H
  exact_mod_cast H.symm

def dyadicPrimes (N : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 N).filter Nat.Prime).filter (fun q => N ≤ 2*q-1)

noncomputable def squarefreeMass (N d : ℕ) : ℝ := ∑ q ∈ dyadicPrimes N,
  if d ∣ 2*q-1 ∧ Squarefree (2*q-1) then Real.log q else 0

noncomputable def progressionMass (N b : ℕ) : ℝ := ∑ q ∈ dyadicPrimes N,
  if b ∣ 2*q-1 then Real.log q else 0

theorem finite_density_expansion (N d : ℕ) :
    squarefreeMass N d = ∑ r ∈ Finset.Icc 1 (Nat.sqrt (2*N)),
      (ArithmeticFunction.moebius r : ℝ) * progressionMass N (d.lcm (r^2)) := by
  unfold squarefreeMass progressionMass
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  by_cases hd : d ∣ 2*q-1
  · simp only [Nat.lcm_dvd_iff,hd,true_and]
    have H := inversion_on_interval hI.1 hI.2
    have ha := congrArg (fun x : ℝ => x*Real.log q) H
    rw [Finset.sum_mul] at ha
    convert ha using 1
    · by_cases hs : Squarefree (2*q-1) <;> simp [hs]
    · apply Finset.sum_congr rfl
      intro r hr
      by_cases hh : r^2 ∣ 2*q-1 <;> simp [hh]
  · simp [Nat.lcm_dvd_iff,hd]

private lemma density_cutoff {d R : ℕ} (hd : 0 < d) (hR : 0 < R) :
    |(∑ r ∈ Finset.Icc 1 R, densityTerm d r) - ∑' r : ℕ, densityTerm d r| ≤
      (∑' r : ℕ, 1/(r:ℝ)^(5/4:ℝ)) * (1/(R:ℝ)^(1/4:ℝ)) := by
  let s := Finset.Icc 1 R
  have ha := densityTerm_absolutely_summable hd
  have hf : Summable (densityTerm d) := ha.of_norm
  have H := hf.sum_add_tsum_compl (s := s)
  rw [_root_.tsum_subtype] at H
  have hi (r : ℕ) : ((s : Set ℕ)ᶜ).indicator (densityTerm d) r =
      if R < r then densityTerm d r else 0 := by
    by_cases hz : r=0
    · subst r
      simp [s,densityTerm]
    by_cases hr : R < r
    · have hnot : r ∉ s := fun h => hr.not_ge (Finset.mem_Icc.mp h).2
      simp [Set.indicator,hnot,hr]
    · have hmem : r ∈ s := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      simp [Set.indicator,hmem,hr]
  simp_rw [hi] at H
  have htail : Summable (fun r : ℕ => if R < r then |densityTerm d r| else 0) :=
    Summable.of_nonneg_of_le (fun _ => by split <;> positivity)
      (fun r => show (if R < r then |densityTerm d r| else 0) ≤ |densityTerm d r| by split <;> first | exact le_rfl | exact abs_nonneg _) ha
  have hnorm := tsum_of_norm_bounded (f := fun r : ℕ => if R < r then densityTerm d r else 0)
    htail.hasSum (fun r => by by_cases h : R < r <;> simp [h,Real.norm_eq_abs])
  rw [Real.norm_eq_abs] at hnorm
  change |(∑ r ∈ s,densityTerm d r)-∑' r : ℕ,densityTerm d r| ≤ _
  have heq : (∑ r ∈ s,densityTerm d r) - ∑' r : ℕ,densityTerm d r =
      -(∑' r : ℕ, if R < r then densityTerm d r else 0) := by linarith only [H]
  rw [heq,abs_neg]
  exact hnorm.trans (density_tail hd hR)

private lemma progression_absolute (N d r : ℕ) (hN : 0 < N) :
    |(ArithmeticFunction.moebius r : ℝ) * progressionMass N (d.lcm (r^2))| ≤
      Real.log N * (hitSet N r).card := by
  let F := (dyadicPrimes N).filter (fun q => d.lcm (r^2) ∣ 2*q-1)
  have he : progressionMass N (d.lcm (r^2)) = ∑ q ∈ F,Real.log q := by
    simp only [progressionMass,F,Finset.sum_filter]
  have hpos : (0:ℝ) ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hq (q : ℕ) (hq : q ∈ F) : 1 ≤ q ∧ q ≤ N :=
    Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
  have hnon : 0 ≤ ∑ q ∈ F, Real.log q := Finset.sum_nonneg fun q h =>
    Real.log_nonneg (by exact_mod_cast (hq q h).1)
  have hsize : F ⊆ hitSet N r := by
    intro q h
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (hq q h), (Nat.lcm_dvd_iff.mp (Finset.mem_filter.mp h).2).2⟩
  have hμ : |(ArithmeticFunction.moebius r : ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := r))
  rw [abs_mul,he,abs_of_nonneg hnon]
  calc
    _ ≤ 1*(∑ q ∈ F, Real.log q) := mul_le_mul_of_nonneg_right hμ hnon
    _ = _ := one_mul _
    _ ≤ ∑ _q ∈ F, Real.log N := Finset.sum_le_sum (fun q h =>
      Real.log_le_log (by exact_mod_cast (hq q h).1) (by exact_mod_cast (hq q h).2))
    _ = (F.card:ℝ)*Real.log N := by simp
    _ ≤ _ := by
      rw [mul_comm (Real.log N)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsize) hpos

/-- Finite error propagation from the small-modulus prime progressions to the
registered squarefree density. It is uniform in the prescribed divisor. -/
theorem squarefree_mass_discrepancy {N d R : ℕ} (hN : 0 < N) (hd : 0 < d) (hR : 0 < R)
    (hu : R ≤ Nat.sqrt (2*N)) (ε : ℝ)
    (hap : ∀ r ∈ Finset.Icc 1 R,
        |(ArithmeticFunction.moebius r:ℝ)*progressionMass N (d.lcm (r^2)) -
          ((N:ℝ)/2)*densityTerm d r| ≤ ε) :
    |squarefreeMass N d - ((N:ℝ)/2)*∑' r : ℕ,densityTerm d r| ≤
      R*ε + Real.log N * (2*(N:ℝ)/R + Nat.sqrt (2*N)) +
      ((N:ℝ)/2) * ((∑' r : ℕ, 1/(r:ℝ)^(5/4:ℝ))*(1/(R:ℝ)^(1/4:ℝ))) := by
  let U := Nat.sqrt (2*N)
  let A (r : ℕ) := (ArithmeticFunction.moebius r:ℝ)*progressionMass N (d.lcm (r^2))
  let s := Finset.Icc 1 R
  let t := Finset.Ico (R+1) (U+1)
  have hsplit : Finset.Icc 1 U = s ∪ t := by
    ext r
    simp only [s,t,Finset.mem_union,Finset.mem_Icc,Finset.mem_Ico]
    omega
  have hdis : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro r hr ht
    have hs := (Finset.mem_Icc.mp hr).2
    have hl := (Finset.mem_Ico.mp ht).1
    omega
  have hmain := finite_density_expansion N d
  change squarefreeMass N d = ∑ r ∈ Finset.Icc 1 U,A r at hmain
  rw [hsplit,Finset.sum_union hdis] at hmain
  have hsmall : |∑ r ∈ s, (A r-((N:ℝ)/2)*densityTerm d r)| ≤ R*ε := calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ s, ε := Finset.sum_le_sum hap
    _ = _ := by simp [s,Nat.card_Icc]
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hlarge : |∑ r ∈ t, A r| ≤ Real.log N*(2*(N:ℝ)/R+U) := calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ t, Real.log N*(hitSet N r).card :=
      Finset.sum_le_sum (fun r _ => progression_absolute N d r hN)
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (square_divisor_hits N R U hR) hlog
  let w := (N:ℝ)/2
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have heq : squarefreeMass N d - w*(∑' r : ℕ,densityTerm d r) =
      (∑ r ∈ s,(A r-w*densityTerm d r)) + (∑ r ∈ t,A r) +
        w*((∑ r ∈ s,densityTerm d r)-(∑' r : ℕ,densityTerm d r)) := by
    rw [hmain,Finset.sum_sub_distrib,← Finset.mul_sum]
    ring
  change |squarefreeMass N d - w*(∑' r : ℕ,densityTerm d r)| ≤ _
  rw [heq]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg hw]
  exact add_le_add ((abs_add_le ..).trans (add_le_add hsmall hlarge))
    (mul_le_mul_of_nonneg_left (density_cutoff hd hR) hw)

end Erdos287SquareDivisors

end

noncomputable section
namespace ErdosSeriesLimit
open scoped BigOperators Topology
open Filter
noncomputable def summand (b : ℕ) : ℝ :=
  let c := b / Nat.gcd b 2
  ((ArithmeticFunction.moebius b : ℝ) ^ 2 * (ArithmeticFunction.moebius c : ℝ)) /
    ((Nat.totient b : ℝ) * (Nat.totient c : ℝ))

private noncomputable def weight (p : ℕ) : ℝ := 1 / ((p - 1 : ℕ) : ℝ) ^ 2

private lemma weight_nonneg (p : ℕ) : 0 ≤ weight p := by
  unfold weight
  positivity

-- For squarefree b, removing the factor 2 leaves the totient unchanged.
private lemma totient_div_gcd_two {b : ℕ} (hb : Squarefree b) :
    Nat.totient (b / Nat.gcd b 2) = Nat.totient b := by
  rcases (Nat.dvd_prime Nat.prime_two).mp (Nat.gcd_dvd_right b 2) with h | h
  · simp [h]
  rw [h]
  have hdvd : 2 ∣ b := h ▸ Nat.gcd_dvd_left b 2
  have hmul : 2 * (b / 2) = b := by
    simpa [mul_comm] using Nat.div_mul_cancel hdvd
  have hcop : Nat.Coprime 2 (b / 2) :=
    Nat.coprime_of_squarefree_mul (hmul.symm ▸ hb)
  calc
    Nat.totient (b / 2) = Nat.totient (2 * (b / 2)) := by
      rw [Nat.totient_mul hcop, Nat.totient_prime Nat.prime_two]
      simp
    _ = Nat.totient b := by rw [hmul]

private lemma abs_summand_le {b : ℕ} (hb : Squarefree b) :
    |summand b| ≤ ∏ p ∈ b.primeFactors, weight p := by
  have hmu : (ArithmeticFunction.moebius b : ℝ) ^ 2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hb
  have hmu' : |(ArithmeticFunction.moebius (b / Nat.gcd b 2) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := b / Nat.gcd b 2)
  have htot : Nat.totient b = ∏ p ∈ b.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hb,
      Nat.div_self (Nat.pos_of_ne_zero hb.ne_zero), one_mul]
  calc
    |summand b| ≤ 1 / (Nat.totient b : ℝ) ^ 2 := by
      simp only [summand, hmu, one_mul, totient_div_gcd_two hb, ← pow_two, abs_div,
        abs_of_nonneg (sq_nonneg (Nat.totient b : ℝ))]
      exact div_le_div_of_nonneg_right hmu' (sq_nonneg _)
    _ = ∏ p ∈ b.primeFactors, weight p := by
      simp only [htot, Nat.cast_prod, weight, one_div, Finset.prod_inv_distrib,
        Finset.prod_pow]

private def smallPrimes : Finset ℕ := {2, 3, 5, 7}

private def largePrimes (M : ℕ) : Finset ℕ := (Finset.Icc 11 M).filter Nat.Prime

private lemma mem_smallPrimes_of_prime {p : ℕ} (hp : p.Prime) (hlt : p < 11) :
    p ∈ smallPrimes := by
  have h : ∀ p : Fin 11, p.val.Prime → p.val ∈ smallPrimes := by decide
  exact h ⟨p, hlt⟩ hp

-- Each squarefree index contributes at most the product of its prime weights.
private lemma summand_mass_le (M : ℕ) :
    ∑ b ∈ Finset.Icc 1 M, |summand b| ≤
      ∏ p ∈ smallPrimes ∪ largePrimes M, (1 + weight p) := by
  classical
  let T := (Finset.Icc 1 M).filter Squarefree
  have hinj : Set.InjOn Nat.primeFactors ↑T := by
    intro b hb c hc heq
    have hb' := (Finset.mem_filter.mp hb).2
    have hc' := (Finset.mem_filter.mp hc).2
    rw [← Nat.prod_primeFactors_of_squarefree hb', ← Nat.prod_primeFactors_of_squarefree hc', heq]
  have hsubset : T.image Nat.primeFactors ⊆ (smallPrimes ∪ largePrimes M).powerset := by
    intro f hf
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hf
    apply Finset.mem_powerset.mpr
    intro p hp
    obtain ⟨hprime, hdvd, hb0⟩ := Nat.mem_primeFactors.mp hp
    have hbM := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
    have hpM := (Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) hdvd).trans hbM
    by_cases h : p < 11
    · exact Finset.mem_union_left _ (mem_smallPrimes_of_prime hprime h)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hpM⟩, hprime⟩)
  calc
    ∑ b ∈ Finset.Icc 1 M, |summand b| = ∑ b ∈ T, |summand b| := by
      symm
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : Squarefree b
      · simp [hb]
      · simp [hb, summand, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hb]
    _ ≤ ∑ b ∈ T, ∏ p ∈ b.primeFactors, weight p := by
      exact Finset.sum_le_sum fun b hb => abs_summand_le (Finset.mem_filter.mp hb).2
    _ = ∑ f ∈ T.image Nat.primeFactors, ∏ p ∈ f, weight p := (Finset.sum_image (f := fun f => ∏ p ∈ f, weight p) hinj).symm
    _ ≤ ∑ f ∈ (smallPrimes ∪ largePrimes M).powerset, ∏ p ∈ f, weight p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset fun f _ _ =>
        Finset.prod_nonneg fun p _ => weight_nonneg p
    _ = _ := (Finset.prod_one_add (f := weight) _).symm

private lemma largePrimes_weight_sum_le (M : ℕ) :
    ∑ p ∈ largePrimes M, weight p ≤ 1 / 16 := by
  let g (k : ℕ) : ℝ := 1 / (4 * ((k : ℝ) + 4))
  calc
    ∑ p ∈ largePrimes M, weight p ≤ ∑ p ∈ (Finset.range M).image (2 * · + 11), weight p := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => weight_nonneg p
      simp only [largePrimes, Finset.mem_filter, Finset.mem_Icc] at hp
      obtain ⟨k, hk⟩ := hp.2.odd_of_ne_two (by omega)
      exact Finset.mem_image.mpr ⟨k - 5, Finset.mem_range.mpr (by omega), by omega⟩
    _ = ∑ k ∈ Finset.range M, weight (2 * k + 11) := Finset.sum_image fun a _ b _ h => by omega
    _ ≤ ∑ k ∈ Finset.range M, (g k - g (k + 1)) := Finset.sum_le_sum fun k _ => by
      rw [weight, show 2 * k + 11 - 1 = 2 * k + 10 by omega]
      push_cast [g]
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    _ ≤ _ := by
      rw [Finset.sum_range_sub']
      norm_num [g]
      positivity

private lemma prime_product_le (M : ℕ) :
    ∏ p ∈ smallPrimes ∪ largePrimes M, (1 + weight p) ≤ 629 / 216 := by
  have hdisjoint : Disjoint smallPrimes (largePrimes M) := by
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    have hp11 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp').1).1
    simp [smallPrimes] at hp
    omega
  have hsmall : ∏ p ∈ smallPrimes, (1 + weight p) = (3145 : ℝ) / 1152 := by
    norm_num [smallPrimes, Finset.prod_insert, weight]
  have := (Real.prod_one_add_le_exp_sum (largePrimes M) weight_nonneg).trans
    (Real.exp_le_exp.mpr (largePrimes_weight_sum_le M))
  have := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 16) (by norm_num) (by norm_num)
  rw [Finset.prod_union hdisjoint, hsmall]
  norm_num at this
  linarith

private lemma absoluteBound (M : ℕ) :
    ∑ b ∈ Finset.Icc 1 M, |summand b| ≤ 629/216 :=
  (summand_mass_le M).trans (prime_product_le M)

private def paritySign (n : ℕ) : ℝ := if 2 ∣ n then -1 else 1

private lemma sign_mul {m n : ℕ} (hmn : m.Coprime n) :
    paritySign (m*n) = paritySign m * paritySign n := by
  by_cases hm : 2 ∣ m <;> by_cases hn : 2 ∣ n
  · have hd : 2 ∣ Nat.gcd m n := Nat.dvd_gcd hm hn
    rw [hmn] at hd
    norm_num at hd
  all_goals simp [paritySign, Nat.prime_two.dvd_mul, hm, hn]

private lemma summand_repr (b : ℕ) :
    summand b = paritySign b * (ArithmeticFunction.moebius b : ℝ) / (Nat.totient b : ℝ)^2 := by
  by_cases hb : Squarefree b
  · have hmu : (ArithmeticFunction.moebius b : ℝ)^2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hb
    simp only [summand, hmu, one_mul, totient_div_gcd_two hb, ← pow_two]
    by_cases htwo : 2 ∣ b
    · have hgc : Nat.gcd b 2 = 2 := Nat.gcd_eq_right htwo
      have hh : 2*(b/2)=b := by simpa [mul_comm] using Nat.div_mul_cancel htwo
      have hc : Nat.Coprime 2 (b/2) := Nat.coprime_of_squarefree_mul (hh.symm ▸ hb)
      have hv : ArithmeticFunction.moebius b = - ArithmeticFunction.moebius (b/2) := by
        calc
          _ = ArithmeticFunction.moebius (2*(b/2)) := congrArg _ hh.symm
          _ = _ := by simp [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,
            ArithmeticFunction.moebius_apply_prime Nat.prime_two]
      simp [paritySign, htwo, hgc, hv]
    · have hgc : Nat.gcd b 2 = 1 := (Nat.prime_two.coprime_iff_not_dvd.mpr htwo).symm
      simp [paritySign, htwo, hgc]
  · have hz := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hb
    simp [summand, hz]

theorem summand_mul {m n : ℕ} (hc : Nat.Coprime m n) :
    summand (m*n) = summand m * summand n := by
  simp only [summand_repr, sign_mul hc, Nat.totient_mul hc,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc, Nat.cast_mul,
    Int.cast_mul, mul_pow, div_eq_mul_inv, mul_inv_rev]
  ring

theorem summable_norm (ha : ∀ M : ℕ, ∑ b ∈ Finset.Icc 1 M, |summand b| ≤ 629/216) :
    Summable (fun n : ℕ => ‖summand n‖) := by
  apply summable_of_sum_range_le (c := (629 : ℝ)/216) (fun n => norm_nonneg _)
  intro N
  cases N with
  | zero => norm_num
  | succ M =>
    have hset : Finset.range (M+1) = insert 0 (Finset.Icc 1 M) := by
      ext n
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert (by simp)]
    have hz : summand 0 = 0 := by simp [summand]
    simpa [hz, Real.norm_eq_abs] using ha M

def localFactor (p : ℕ) : ℝ := if p = 2 then 2 else 1-1/((p : ℝ)-1)^2

private lemma local_prime {p : ℕ} (hp : p.Prime) :
    (∑' e : ℕ, summand (p ^ e)) = localFactor p := by
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · have hOne : summand 1 = 1 := by norm_num [summand_repr, paritySign]
    simp only [Finset.sum_insert, Finset.mem_singleton, zero_ne_one, not_false_eq_true,
      Finset.sum_singleton, pow_zero, pow_one, hOne]
    by_cases h : p = 2
    · subst p
      norm_num [localFactor, summand_repr, paritySign, ArithmeticFunction.moebius_apply_prime Nat.prime_two]
    · have htwo : ¬2 ∣ p := by
        intro hd
        rcases (Nat.dvd_prime hp).1 hd with h1 | h2 <;> omega
      rw [summand_repr, localFactor, if_neg h, paritySign, if_neg htwo,
        ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime hp,
        Nat.cast_sub hp.one_lt.le]
      push_cast
      ring
  · intro e he
    have he0 : e ≠ 0 := by intro h; simp [h] at he
    have he1 : e ≠ 1 := by intro h; simp [h] at he
    simp [summand_repr, ArithmeticFunction.moebius_apply_prime_pow hp he0, he1]

theorem local_product :
    HasProd (fun p : Nat.Primes => localFactor p) (∑' n : ℕ, summand n) := by
  have hh := EulerProduct.eulerProduct_hasProd (f := summand)
    (show summand 1 = 1 by norm_num [summand_repr, paritySign])
    (fun h => summand_mul h) (summable_norm absoluteBound) (show summand 0 = 0 by simp [summand])
  exact hh.congr_fun (fun p => (local_prime p.2).symm)

private def firstPrimes : Finset ℕ := {2,3,5,7,11,13,17,19,23}

private lemma factor_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ localFactor p := by
  by_cases h : p=2
  · simp [localFactor,h]
  rw [localFactor, if_neg h]
  have hx : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hh : (1 : ℝ) ≤ ((p:ℝ)-1)^2 := by nlinarith [sq_nonneg ((p:ℝ)-2)]
  exact sub_nonneg.mpr ((div_le_iff₀ (zero_lt_one.trans_le hh)).2 (by linarith))

theorem signed_sum_cap :
    (∑' n : ℕ, summand n) ≤ 2 * (402243205 : ℝ)/603979776 := by
  have ht := EulerProduct.eulerProduct (f := summand)
    (show summand 1 = 1 by norm_num [summand_repr, paritySign])
    (fun h => summand_mul h) (summable_norm absoluteBound) (show summand 0 = 0 by simp [summand])
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop (24 : ℕ)] with N hN
  have hset : firstPrimes ⊆ N.primesBelow := by
    intro p hp
    have hsmall : ∀ k ∈ firstPrimes, k < 24 ∧ k.Prime := by decide
    obtain ⟨hl, hprime⟩ := hsmall p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hl.trans_le hN), hprime⟩
  have heq : (∏ p ∈ N.primesBelow, ∑' e : ℕ, summand (p^e)) =
      ∏ p ∈ N.primesBelow, localFactor p := by
    apply Finset.prod_congr rfl
    exact fun p hp => local_prime (Finset.mem_filter.mp hp).2
  rw [heq]
  calc
    _ ≤ ∏ p ∈ firstPrimes, localFactor p :=
      Finset.prod_le_prod_of_subset_of_le_one hset
        (fun p hp => factor_nonneg (Finset.mem_filter.mp hp).2) (by
          intro p hp hnot
          have h : p ≠ 2 := by intro eq; simp [eq, firstPrimes] at hnot
          simp only [localFactor, if_neg h, sub_le_self_iff]
          positivity)
    _ = _ := by norm_num [firstPrimes, localFactor, Finset.prod_insert]

/-- Euler's product over odd primes, with the factor at two set equal to one. -/
noncomputable def twinPrimeConstant : ℝ :=
  ∏' p : Nat.Primes, if (p : ℕ) = 2 then 1 else 1-1/((p : ℝ)-1)^2

theorem signed_sum_eq : (∑' n : ℕ, summand n) = 2*twinPrimeConstant := by
  let two : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hc := hasProd_ite_eq two (1/2 : ℝ)
  have he := local_product.mul hc
  have hc' : HasProd (fun p : Nat.Primes =>
      if (p : ℕ) = 2 then (1:ℝ) else 1-1/((p:ℝ)-1)^2)
      ((∑' n : ℕ, summand n) * (1/2)) := by
    apply he.congr_fun
    intro p
    by_cases h : p = two
    · subst p
      norm_num [two, localFactor]
      rfl
    · have hval : (p : ℕ) ≠ 2 := fun hh => h (Subtype.ext hh)
      simp [localFactor, hval, h]
  have h := hc'.tprod_eq
  change twinPrimeConstant = _ at h
  linarith

theorem twinPrimeConstant_cap : twinPrimeConstant < 2/3 - 1/2000 := by
  linarith only [signed_sum_eq, signed_sum_cap]

theorem partial_sums_tendsto :
    Tendsto (fun M : ℕ => ∑ b ∈ Finset.Icc 1 M, summand b)
      atTop (𝓝 (2*twinPrimeConstant)) := by
  have hh := (summable_norm absoluteBound).of_norm.hasSum.tendsto_sum_nat
  rw [signed_sum_eq] at hh
  refine (hh.comp (tendsto_add_atTop_nat 1)).congr (fun M => ?_)
  change (∑ b ∈ Finset.range (M+1), summand b) = _
  have hset : Finset.range (M+1) = insert 0 (Finset.Icc 1 M) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hset, Finset.sum_insert (by simp)]
  simp [summand]

/-- Product over all integer indices at or above 11, including composite indices. -/
private lemma tail_factors (N : ℕ) (hN : 11 ≤ N) :
    (∏ p ∈ Finset.Ico 11 N, localFactor p) =
      9*((N:ℝ)-1)/(10*((N:ℝ)-2)) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    rw [Finset.prod_Ico_succ_top hN, ih]
    have hn : (11:ℝ) ≤ N := by exact_mod_cast hN
    have hne : N ≠ 2 := by omega
    rw [localFactor, if_neg hne]
    push_cast
    have h1 : (N:ℝ)-1 ≠ 0 := by linarith
    have h2 : (N:ℝ)-2 ≠ 0 := by linarith
    have hs : (N:ℝ)+1-2 = (N:ℝ)-1 := by ring
    rw [hs]
    field_simp [h1,h2]
    ring

/-- Rational lower margin for the short-divisor lower bound in R1.H2.R1.H2. -/
theorem twinPrimeConstant_floor : (315/512 : ℝ) ≤ twinPrimeConstant := by
  have ht := EulerProduct.eulerProduct (f := summand)
    (show summand 1 = 1 by norm_num [summand_repr, paritySign])
    (fun h => summand_mul h) (summable_norm absoluteBound) (show summand 0 = 0 by simp [summand])
  suffices hh : 2*(315/512 : ℝ) ≤ ∑' n : ℕ, summand n by
    rw [signed_sum_eq] at hh
    linarith
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop (11 : ℕ)] with N hN
  have hchoose : N.primesBelow ⊆ smallPrimes ∪ Finset.Ico 11 N := by
    intro p hp
    obtain ⟨hl, hprime⟩ := Finset.mem_filter.mp hp
    have hlt : p < N := Finset.mem_range.mp hl
    by_cases h : 11 ≤ p
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_Ico.mpr ⟨h,hlt⟩))
    · have hsmall : ∀ i ∈ Finset.range 11, i.Prime → i ∈ smallPrimes := by decide
      exact Finset.mem_union.mpr (Or.inl (hsmall p (Finset.mem_range.mpr (by omega)) hprime))
  have hd : Disjoint smallPrimes (Finset.Ico 11 N) := by
    apply Finset.disjoint_left.mpr
    intro p hs hp
    have hsmall : ∀ i ∈ smallPrimes, i < 11 := by decide
    exact (hsmall p hs).not_ge (Finset.mem_Ico.mp hp).1
  have hnonneg : ∀ p ∈ smallPrimes ∪ Finset.Ico 11 N, 0 ≤ localFactor p := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · have hp' : ∀ i ∈ smallPrimes, i.Prime := by decide
      exact factor_nonneg (hp' p h)
    · have hb := (Finset.mem_Ico.mp h).1
      have hb' : (11:ℝ) ≤ p := by exact_mod_cast hb
      rw [localFactor, if_neg (by omega : p ≠ 2)]
      apply sub_nonneg.mpr
      exact (div_le_one (sq_pos_of_pos (by linarith : 0 < (p:ℝ)-1))).mpr (by nlinarith [sq_nonneg ((p:ℝ)-2)])
  have hs : ∏ p ∈ smallPrimes, localFactor p = 2*(175/256 : ℝ) := by
    norm_num [smallPrimes, localFactor, Finset.prod_insert]
  have hu : ∏ p ∈ smallPrimes ∪ Finset.Ico 11 N, localFactor p ≤
      ∏ p ∈ N.primesBelow, localFactor p :=
    Finset.prod_le_prod_of_subset_of_le_one hchoose hnonneg (by
      intro p hp hnot
      have hp2 : p ≠ 2 := by
        intro he
        subst p
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Nat.prime_two⟩)
      simp only [localFactor, if_neg hp2, sub_le_self_iff]
      positivity)
  have heq : (∏ p ∈ N.primesBelow, ∑' e : ℕ, summand (p^e)) =
      ∏ p ∈ N.primesBelow, localFactor p := by
    apply Finset.prod_congr rfl
    exact fun p hp => local_prime (Finset.mem_filter.mp hp).2
  rw [heq]
  apply le_trans _ hu
  rw [Finset.prod_union hd, hs,tail_factors N hN]
  have hN' : (11:ℝ) ≤ N := by exact_mod_cast hN
  have htail : (9/10:ℝ) ≤ 9*((N:ℝ)-1)/(10*((N:ℝ)-2)) := by
    apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<10) (by linarith : 0 < (N:ℝ)-2))).mpr
    linarith
  nlinarith only [htail]

end ErdosSeriesLimit

namespace Erdos287ShortDivisors
open Filter Finset
open scoped BigOperators Topology

/-- Transfer the two Möbius partial-sum limits through the absolutely summable
correction in the logarithmically weighted Dirichlet convolution. -/
theorem logarithmic_convolution_limit (g v₀ v₁ : ℕ → ℝ) (C : ℝ)
    (h₀ : Tendsto v₀ atTop (𝓝 0)) (h₁ : Tendsto v₁ atTop (𝓝 1))
    (hC₀ : ∀ n, |v₀ n| ≤ C) (hC₁ : ∀ n, |v₁ n| ≤ C)
    (hg : Summable (fun b : ℕ => |g (b+1)| * (1 + |Real.log (b+1 : ℕ)|))) :
    Tendsto (fun n : ℕ => ∑' b : ℕ, g (b+1) *
      (v₁ (n/(b+1)) - Real.log (b+1 : ℕ) * v₀ (n/(b+1))))
      atTop (𝓝 (∑' b : ℕ, g (b+1))) := by
  apply tendsto_tsum_of_dominated_convergence (hg.mul_right C)
  · intro b
    have hd : Tendsto (fun n : ℕ => n/(b+1)) atTop atTop := by
      apply tendsto_atTop.2
      intro k
      filter_upwards [eventually_ge_atTop (k*(b+1))] with n hn
      exact (Nat.le_div_iff_mul_le (by omega)).2 hn
    have h := (h₁.comp hd).sub ((h₀.comp hd).const_mul (Real.log (b+1 : ℕ)))
    simpa [Function.comp_def] using h.const_mul (g (b+1))
  · apply Eventually.of_forall
    intro n b
    rw [Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ |g (b+1)| * (|v₁ (n/(b+1))| + |Real.log (b+1 : ℕ) * v₀ (n/(b+1))|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
      _ ≤ |g (b+1)| * (C + |Real.log (b+1 : ℕ)| * C) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (add_le_add (hC₁ _)
          (mul_le_mul_of_nonneg_left (hC₀ _) (abs_nonneg _))) (abs_nonneg _)
      _ = _ := by ring

noncomputable def shortSum (N : ℕ) : ℝ :=
  ∑ q ∈ ((Icc 1 N).filter Nat.Prime).filter
    (fun q => N ≤ 2*q-1 ∧ Squarefree (2*q-1)),
    Real.log q * ∑ d ∈ (2*q-1).divisors.filter (fun d : ℕ => (d:ℝ) ≤ Real.log N ^ 2),
      (-(ArithmeticFunction.moebius d : ℝ)) * Real.log d

private lemma half_interval (N : ℕ) :
    ((Icc 1 N).filter Nat.Prime).filter (fun q => N ≤ 2*q-1 ∧ Squarefree (2*q-1)) =
    (Icc ((N+2)/2) N).filter (fun q => q.Prime ∧ Squarefree (2*q-1)) := by
  ext q
  simp only [mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨⟨hq,hN⟩,hp⟩,hw,hs⟩
    exact ⟨⟨by omega,hN⟩,hp,hs⟩
  · rintro ⟨⟨hq,hN⟩,hp,hs⟩
    exact ⟨⟨⟨hp.one_lt.le,hN⟩,hp⟩,by omega,hs⟩

/-- The arithmetic limit implies both registered bounds, including the cleared
denominators and integer endpoints of the lower-bound child. -/
theorem registered_bounds (h : Tendsto (fun N : ℕ => shortSum N / N)
    atTop (𝓝 ErdosSeriesLimit.twinPrimeConstant)) :
    (∀ᶠ N : ℕ in atTop, 3 * (N:ℝ) / 5 ≤ shortSum N) ∧
    (∀ᶠ N : ℕ in atTop, shortSum N ≤ 2 * (N:ℝ) / 3) ∧
    (∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → 3 * (N:ℝ) ≤ 5 *
      ∑ q ∈ (Icc ((N+2)/2) N).filter (fun q => q.Prime ∧ Squarefree (2*q-1)),
        Real.log q * ∑ d ∈ (2*q-1).divisors.filter (fun d : ℕ => (d:ℝ) ≤ Real.log N ^ 2),
          (-(ArithmeticFunction.moebius d : ℝ)) * Real.log d) := by
  have hlo : (3/5:ℝ) < ErdosSeriesLimit.twinPrimeConstant :=
    lt_of_lt_of_le (by norm_num) ErdosSeriesLimit.twinPrimeConstant_floor
  have hhi : ErdosSeriesLimit.twinPrimeConstant < (2/3:ℝ) :=
    ErdosSeriesLimit.twinPrimeConstant_cap.trans (by norm_num)
  have both : ∀ᶠ N : ℕ in atTop,
      3 * (N:ℝ) / 5 ≤ shortSum N ∧ shortSum N ≤ 2 * (N:ℝ) / 3 := by
    filter_upwards [h.eventually (Ioo_mem_nhds hlo hhi),eventually_ge_atTop (1:ℕ)] with N hm hn
    have hp : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
    obtain ⟨hl,hu⟩ := hm
    have hl' := (lt_div_iff₀ hp).mp hl
    have hu' := (div_lt_iff₀ hp).mp hu
    constructor <;> linarith
  obtain ⟨m, hm⟩ := eventually_atTop.mp (both.mono fun _ hN => hN.1)
  refine ⟨both.mono (fun _ hN => hN.1),both.mono (fun _ hN => hN.2),max m 1,le_max_right _ _,?_⟩
  intro N hN
  have hh := hm N ((le_max_left m 1).trans hN)
  unfold shortSum at hh
  rw [half_interval] at hh
  linarith only [hh]

theorem minor_large_difference {minor major large weighted : ℕ → ℝ}
    (hshort : Tendsto (fun N : ℕ => shortSum N/N) atTop (𝓝 ErdosSeriesLimit.twinPrimeConstant))
    (hmajor : Tendsto (fun N : ℕ => major N/N) atTop (𝓝 ErdosSeriesLimit.twinPrimeConstant))
    (harcs : ∀ N, minor N + major N = weighted N)
    (hdivisors : ∀ N, large N + shortSum N = weighted N) :
    Tendsto (fun N : ℕ => (minor N-large N) / N) atTop (𝓝 0) := by
  simpa only [sub_self] using (hshort.sub hmajor).congr (fun N => by
    rw [← sub_div]
    congr 1
    linarith only [harcs N,hdivisors N])

end Erdos287ShortDivisors

end

noncomputable section
namespace Erdos287ShortArithmetic
open Finset Nat ArithmeticFunction Erdos287SquareDivisors
open scoped BigOperators ArithmeticFunction.zeta

noncomputable def localWeight (p : ℕ) : ℝ :=
  if p=2 then 0 else (1-1/((p*(p-1):ℕ):ℝ))⁻¹

noncomputable def weightedMu (w : ℕ → ℝ) : ArithmeticFunction ℝ :=
  (ArithmeticFunction.moebius : ArithmeticFunction ℝ).pmul (prodPrimeFactors w)
noncomputable def correction (w : ℕ → ℝ) : ArithmeticFunction ℝ :=
  prodPrimeFactors (fun p => 1-w p)

private lemma weighted_mult (w : ℕ → ℝ) : (weightedMu w).IsMultiplicative :=
  isMultiplicative_moebius.intCast.pmul (IsMultiplicative.prodPrimeFactors w)

private lemma weighted_prime (w : ℕ → ℝ) {p : ℕ} (hp : p.Prime) :
    weightedMu w p = -w p := by
  simp [weightedMu,pmul_apply,intCoe_apply,moebius_apply_prime hp,
    prodPrimeFactors_apply hp.ne_zero,hp.primeFactors]

/-- Multiplying the squarefree-supported coefficients by the zeta function
gives the multiplicative correction, at every integer including prime powers. -/
theorem correction_eq_zeta (w : ℕ → ℝ) :
    correction w = weightedMu w * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ (IsMultiplicative.prodPrimeFactors _) _
    ((weighted_mult w).mul isMultiplicative_zeta.natCast)).2
  intro p j hp
  cases j with
  | zero => simp [weightedMu,pmul_apply]
  | succ k =>
    rw [coe_mul_zeta_apply,Nat.sum_divisors_prime_pow hp]
    have hcor : correction w (p^(k+1)) = 1-w p := by
      simp [correction,prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero),
        Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hp]
    have hz (i : ℕ) : weightedMu w (p^(i+2)) = 0 := by
      simp [weightedMu,pmul_apply,intCoe_apply,moebius_apply_prime_pow hp (by omega : i+2≠0),
        show i+2 ≠ 1 by omega]
    have hw1 := (weighted_mult w).map_one
    change correction w (p^(k+1)) = _
    rw [hcor,Finset.sum_range_succ',Finset.sum_range_succ']
    have hh (i : ℕ) : weightedMu w (p^((i+1)+1)) = 0 := hz i
    simp [hh,hw1,weighted_prime w hp,sub_eq_add_neg]
    ring

/-- Dirichlet convolution by the unweighted Möbius function recovers
the original squarefree-supported coefficients. -/
theorem mobius_correction (w : ℕ → ℝ) :
    (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * correction w = weightedMu w := by
  rw [correction_eq_zeta,mul_comm (weightedMu w),← mul_assoc,coe_moebius_mul_coe_zeta,one_mul]

/-- The factor 1/n distributes across Dirichlet convolution. -/
theorem harmonic_convolution (w : ℕ → ℝ) (n : ℕ) :
    weightedMu w n / n =
    ∑ t ∈ n.divisorsAntidiagonal,
      ((ArithmeticFunction.moebius t.1 : ℝ)/t.1) * (correction w t.2/t.2) := by
  rw [← mobius_correction w,mul_apply,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  have he := (Nat.mem_divisorsAntidiagonal.mp ht).1
  have hh : (t.1:ℝ)*(t.2:ℝ) = n := by exact_mod_cast he
  rw [← hh]
  simp only [intCoe_apply,div_eq_mul_inv,mul_inv_rev]
  ring

/-- For odd squarefree d, the universal density at d=1 times the local
factors gives the main coefficient divided by d. -/
theorem density_prime_factors {d : ℕ} (hodd : Odd d) (hs : Squarefree d) :
    (d:ℝ)*(∑' r:ℕ,densityTerm d r) =
      (∑' r:ℕ,densityTerm 1 r)*∏ p ∈ d.primeFactors,localWeight p := by
  let P := ∏ p ∈ d.primeFactors,(1-(p:ℝ)⁻¹)
  have he : (d.totient:ℝ) = (d:ℝ)*P := by
    have H := congrArg (fun q : ℚ => (q:ℝ)) (Nat.totient_eq_mul_prod_factors d)
    push_cast at H
    exact H
  have hφ : 0<(d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hs.ne_zero)
  have hP : P≠0 := by intro hz; rw [he,hz,mul_zero] at hφ; exact lt_irrefl _ hφ
  have ht := density_relative hs
  let ratio (p:ℕ) : ℝ := if p=2 then 1 else (1-1/(p:ℝ))/(1-1/((p*(p-1):ℕ):ℝ))
  change (d.totient:ℝ)*(∑' r:ℕ,densityTerm d r) =
    (∑' r:ℕ,densityTerm 1 r)*∏ p ∈ d.primeFactors.subtype Nat.Prime,ratio p.val at ht
  rw [Finset.prod_subtype_of_mem ratio (fun p hp => Nat.prime_of_mem_primeFactors hp)] at ht
  have hh (p:ℕ) (hp:p∈d.primeFactors) : ratio p = (1-(p:ℝ)⁻¹)*localWeight p := by
    have hne : p≠2 := by
      intro hx
      subst p
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (Nat.mem_primeFactors.mp hp).2.1)
    simp [ratio,localWeight,hne,div_eq_mul_inv]
  rw [Finset.prod_congr rfl hh,Finset.prod_mul_distrib,he] at ht
  change ((d:ℝ)*P)*(∑' r:ℕ,densityTerm d r) =
    (∑' r:ℕ,densityTerm 1 r)*(P*∏ p ∈ d.primeFactors,localWeight p) at ht
  apply mul_left_cancel₀ hP
  linear_combination ht

/-- All coefficients of the divisor main term, also for even d and for d
with a squared prime divisor. -/
theorem squarefree_coefficient (d : ℕ) :
    (ArithmeticFunction.moebius d:ℝ)*(if Odd d then ∑' r:ℕ,densityTerm d r else 0) =
      (∑' r:ℕ,densityTerm 1 r)*(weightedMu localWeight d/d) := by
  by_cases hd : d=0
  · subst d; simp
  have hdR : (d:ℝ)≠0 := by exact_mod_cast hd
  rw [weightedMu,pmul_apply,intCoe_apply,prodPrimeFactors_apply hd]
  by_cases ho : Odd d
  · rw [if_pos ho]
    by_cases hs : Squarefree d
    · have h := density_prime_factors ho hs
      have hx : (∑' r:ℕ,densityTerm d r) =
          (∑' r:ℕ,densityTerm 1 r)*(∏ p ∈ d.primeFactors,localWeight p)/d := by
        apply (eq_div_iff hdR).2
        simpa only [mul_comm (∑' r:ℕ,densityTerm d r)] using h
      rw [hx]
      ring
    · simp [moebius_eq_zero_of_not_squarefree hs]
  · have h2 : 2∈d.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two,(Nat.not_odd_iff_even.mp ho).two_dvd,hd⟩
    have hz : ∏ p ∈ d.primeFactors,localWeight p = 0 :=
      Finset.prod_eq_zero h2 (by simp [localWeight])
    simp [ho,hz]


end Erdos287ShortArithmetic
namespace Erdos287ShortArithmetic
open Finset Nat
open scoped BigOperators Topology

noncomputable def g (n : ℕ) : ℝ := correction localWeight n / n

private lemma local_bound {p : ℕ} (hp : p.Prime) :
    |1-localWeight p| ≤ (if p=2 then (2:ℝ) else 1)/p := by
  by_cases h : p=2
  · subst p; norm_num [localWeight]
  have h3 : 3≤p := by have := hp.two_le; omega
  have hp3 : (3:ℝ)≤p := by exact_mod_cast h3
  have hx : (0:ℝ)<p := by linarith
  let D := ((p*(p-1):ℕ):ℝ)
  have he : D = (p:ℝ)*(p-1) := by
    dsimp [D]; rw [Nat.cast_mul,Nat.cast_sub hp.one_lt.le]; norm_num
  have hD : (p:ℝ)≤D-1 := by rw [he]; nlinarith [sq_nonneg ((p:ℝ)-3)]
  have hDp : 0<D-1 := hx.trans_le hD
  have hD0 : D≠0 := by linarith
  have hDi : 1-1/D ≠ 0 := by
    apply ne_of_gt
    exact sub_pos.mpr ((div_lt_one (by linarith : 0<D)).2 (by linarith))
  rw [localWeight,if_neg h,if_neg h]
  change |1-(1-1/D)⁻¹| ≤ 1/(p:ℝ)
  have heq : 1-(1-1/D)⁻¹ = -(1/(D-1)) := by field_simp [hD0,hDi,hDp.ne']; ring
  rw [heq,abs_neg,abs_of_nonneg (by positivity)]
  gcongr

private lemma local_le_one {p : ℕ} (hp : p.Prime) : |1-localWeight p| ≤ 1 := by
  refine (local_bound hp).trans ?_
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  apply (div_le_iff₀ (by linarith : (0:ℝ)<p)).2
  split <;> linarith

/-- Keeping the primes of any squarefree divisor controls the correction
even when the argument itself has large prime-power factors. -/
theorem correction_bound {n a : ℕ} (hn : n≠0) (ha : Squarefree a) (hdiv : a ∣ n) :
    |correction localWeight n| ≤ 2/(a:ℝ) := by
  classical
  rw [correction,ArithmeticFunction.prodPrimeFactors_apply hn,Finset.abs_prod]
  have hsub := Nat.primeFactors_mono hdiv hn
  calc
    _ ≤ ∏ p ∈ a.primeFactors, |1-localWeight p| :=
      Finset.prod_le_prod_of_subset_of_le_one hsub (fun _ _ => abs_nonneg _)
        (fun p hp _ => local_le_one (Nat.prime_of_mem_primeFactors hp))
    _ ≤ ∏ p ∈ a.primeFactors, (if p=2 then (2:ℝ) else 1)/p :=
      Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun p hp => local_bound (Nat.prime_of_mem_primeFactors hp))
    _ = (if 2∈a.primeFactors then (2:ℝ) else 1)/a := by
      rw [Finset.prod_div_distrib,Finset.prod_ite_eq']
      rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree ha]
    _ ≤ _ := by
      split
      · exact le_rfl
      · gcongr
        norm_num

/-- A square times a squarefree integer gives an elementary summable
majorant for the correction. A positive power is available in this estimate. -/
theorem correction_quarter_summable : Summable (fun n:ℕ => |g n| *(n:ℝ)^(1/4:ℝ)) := by
  classical
  choose a b fact hsq using Nat.sq_mul_squarefree
  let i (n : ℕ) := (b n,a n)
  have hi : Function.Injective i := by
    intro m n he
    have hb := congrArg Prod.fst he
    have ha := congrArg Prod.snd he
    change b m=b n at hb
    change a m=a n at ha
    rw [← fact m,hb,ha,fact n]
  let f (z:ℕ×ℕ) : ℝ := (1/(z.1:ℝ)^(3/2:ℝ))*(1/(z.2:ℝ)^(7/4:ℝ))
  have h₁ := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ)<3/2)
  have h₂ := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ)<7/4)
  have hf : Summable f := h₁.mul_of_nonneg h₂ (fun _ => by positivity) (fun _ => by positivity)
  have hfi := (hf.comp_injective hi).mul_left 2
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ hfi
  intro n
  by_cases hn : n=0
  · subst n
    simp only [g,Nat.cast_zero,div_zero,abs_zero,zero_mul,Function.comp_apply]
    dsimp [f,i]
    positivity
  have ha0 : a n≠0 := (hsq n).ne_zero
  have hb0 : b n≠0 := by intro hb; have h := fact n; rw [hb] at h; simp at h; exact hn h.symm
  have hnp : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hap : (0:ℝ)<a n := by exact_mod_cast Nat.pos_of_ne_zero ha0
  have hbp : (0:ℝ)<b n := by exact_mod_cast Nat.pos_of_ne_zero hb0
  have hdiv : a n ∣ n := ⟨b n^2,by rw [mul_comm (a n)]; exact (fact n).symm⟩
  have hbnd := correction_bound hn (hsq n) hdiv
  have hnPow : (n:ℝ)^(1/4:ℝ)*(n:ℝ)^(3/4:ℝ) = n := by
    rw [← Real.rpow_add hnp]; norm_num
  have hPow : (n:ℝ)^(3/4:ℝ) = (b n:ℝ)^(3/2:ℝ)*(a n:ℝ)^(3/4:ℝ) := by
    have F : (n:ℝ) = (b n:ℝ)^2*(a n:ℝ) := by exact_mod_cast (fact n).symm
    rw [F,Real.mul_rpow (by positivity) hap.le,← Real.rpow_natCast_mul hbp.le]
    norm_num
  have haPow : (a n:ℝ)^(7/4:ℝ) = (a n:ℝ)*(a n:ℝ)^(3/4:ℝ) := by
    rw [show (7/4:ℝ) = 1+3/4 by norm_num,Real.rpow_add hap,Real.rpow_one]
  rw [g,abs_div,abs_of_nonneg hnp.le]
  change _ ≤ 2*((1/(b n:ℝ)^(3/2:ℝ))*(1/(a n:ℝ)^(7/4:ℝ)))
  calc
    _ = |correction localWeight n| / (n:ℝ)^(3/4:ℝ) := by
      apply (eq_div_iff (Real.rpow_pos_of_pos hnp _).ne').2
      rw [mul_assoc,hnPow,div_mul_cancel₀ _ hnp.ne']
    _ ≤ (2/(a n:ℝ))/(n:ℝ)^(3/4:ℝ) := by gcongr
    _ = _ := by
      rw [hPow,haPow]
      ring


end Erdos287ShortArithmetic
namespace Erdos287ShortArithmetic
open Finset Nat ArithmeticFunction Erdos287SquareDivisors
open scoped BigOperators Topology

theorem g_abs_summable : Summable (fun n:ℕ => |g n|) := by
  apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ correction_quarter_summable
  intro n
  by_cases hn : n=0
  · subst n; simp [g]
  have h1 : (1:ℝ)≤n := by exact_mod_cast Nat.pos_of_ne_zero hn
  exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow h1 (by norm_num))

private lemma g_mult {m n : ℕ} (hmn : m.Coprime n) : g (m*n) = g m*g n := by
  simp only [g,correction,(IsMultiplicative.prodPrimeFactors _).map_mul_of_coprime hmn,
    Nat.cast_mul,mul_div_mul_comm]

private lemma g_one : g 1 = 1 := by norm_num [g,correction,prodPrimeFactors_apply]

private lemma g_power {p : ℕ} (hp : p.Prime) (e : ℕ) :
    g (p^(e+1)) = ((1-localWeight p)*(p:ℝ)⁻¹)*((p:ℝ)⁻¹)^e := by
  unfold g correction
  rw [prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero),
    Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hp,Finset.prod_singleton,Nat.cast_pow]
  rw [pow_succ,div_eq_mul_inv,mul_inv_rev,inv_pow]
  ring

private lemma g_local {p : ℕ} (hp : p.Prime) :
    (∑' e:ℕ,g (p^e)) = 1+(1-localWeight p)/((p:ℝ)-1) := by
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ)<p := by linarith
  have hinv : (p:ℝ)⁻¹<1 := (inv_lt_one₀ hp0).2 hp1
  have geom := summable_geometric_of_lt_one (inv_nonneg.mpr hp0.le) hinv
  have htail : Summable (fun e:ℕ => g (p^(e+1))) := by simpa only [g_power hp] using geom.mul_left ((1-localWeight p)*(p:ℝ)⁻¹)
  have hall : Summable (fun e:ℕ => g (p^e)) := (summable_nat_add_iff 1).1 htail
  rw [hall.tsum_eq_zero_add,pow_zero,g_one]
  simp_rw [g_power hp]
  rw [tsum_mul_left,tsum_geometric_of_lt_one (inv_nonneg.mpr hp0.le) hinv]
  have h1 : 1-(p:ℝ)⁻¹ ≠ 0 := by linarith
  field_simp [hp0.ne',h1,show (p:ℝ)-1≠0 by linarith]

/-- The absolutely convergent correction series supplies the precise limiting
coefficient, including its factor of two. -/
theorem density_times_correction :
    (∑' r:ℕ,densityTerm 1 r)*(∑' n:ℕ,g n) = 2*ErdosSeriesLimit.twinPrimeConstant := by
  have normg : Summable (fun n:ℕ => ‖g n‖) := by simpa only [Real.norm_eq_abs] using g_abs_summable
  have eg := EulerProduct.eulerProduct_hasProd (f:=g) g_one (fun hc => g_mult hc) normg
    (by simp [g] : g 0=0)
  have eg' := eg.congr_fun (fun p => (g_local p.2).symm)
  have ed := density_euler_product (show Squarefree (1:ℕ) from squarefree_one)
  simp only [Nat.totient_one,Nat.cast_one,one_mul] at ed
  have combo := ed.mul eg'
  have et : HasProd (fun p:Nat.Primes => ErdosSeriesLimit.localFactor p)
      ((∑' r:ℕ,densityTerm 1 r)*(∑' n:ℕ,g n)) := by
    apply combo.congr_fun
    intro p
    have hnd : ¬p.val ∣ 1 := fun hd => p.2.ne_one (Nat.dvd_one.mp hd)
    by_cases h : p.val=2
    · simp [ErdosSeriesLimit.localFactor,h,localWeight]
      norm_num
    · simp only [ErdosSeriesLimit.localFactor,h,if_false,hnd,localWeight]
      have hp : (3:ℝ)≤p.val := by
        have hpp := p.2.two_le
        exact_mod_cast (show 3≤p.val by omega)
      have hd : ((p.val*(p.val-1):ℕ):ℝ) = (p.val:ℝ)*(p.val-1) := by
        rw [Nat.cast_mul,Nat.cast_sub p.2.one_lt.le]; norm_num
      rw [hd]
      let x : ℝ := p.val
      let B := 1-1/(x*(x-1))
      have hx : 0<x := by change 0<(p.val:ℝ); linarith
      have hx1 : 0<x-1 := by change 0<(p.val:ℝ)-1; linarith
      have hB : 0<B := by
        apply sub_pos.mpr
        exact (div_lt_one (mul_pos hx hx1)).2 (by change 1<(p.val:ℝ)*(p.val-1); nlinarith [sq_nonneg ((p.val:ℝ)-3)])
      change 1-1/(x-1)^2 = B*(1+(1-B⁻¹)/(x-1))
      rw [mul_add,mul_one,← mul_div_assoc,mul_sub,mul_one,mul_inv_cancel₀ hB.ne']
      dsimp only [B]
      field_simp [hx.ne',hx1.ne']
      ring
  exact et.unique ErdosSeriesLimit.local_product |>.trans ErdosSeriesLimit.signed_sum_eq

end Erdos287ShortArithmetic
namespace Erdos287ShortArithmetic
open Filter Finset Nat ArithmeticFunction Erdos287SquareDivisors
open scoped BigOperators Topology

/- The finite hyperbola reindexing is the proof in the merged companion R1.H1, over the reals. -/
private theorem sum_hyperbola (X : ℕ) (F : ℕ→ℕ→ℝ) :
    (∑ n∈Finset.Icc 1 X,∑ p∈n.divisorsAntidiagonal,F p.1 p.2)=
      ∑ d∈Finset.Icc 1 X,∑ m∈Finset.Icc 1 (X/d),F d m := by
  rw [Finset.sum_sigma',Finset.sum_sigma']
  apply Finset.sum_bij (fun x _ => (⟨x.2.1,x.2.2⟩ : (d:ℕ)×ℕ))
  · rintro ⟨n,d,m⟩ hx
    obtain ⟨hn,hdm⟩:=Finset.mem_sigma.mp hx
    obtain ⟨hn1,hnX⟩:=Finset.mem_Icc.mp hn
    obtain ⟨hdm,hn0⟩:=Nat.mem_divisorsAntidiagonal.mp hdm
    dsimp only at hn1 hnX hdm hn0
    have hd : 0 < d := by
      by_contra hh
      have he : d=0 := by omega
      simp only [he,zero_mul] at hdm
      omega
    have hm : 0 < m := by
      by_contra hh
      have he : m=0 := by omega
      simp only [he,mul_zero] at hdm
      omega
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd,by nlinarith⟩,
      Finset.mem_Icc.mpr ⟨hm,(Nat.le_div_iff_mul_le hd).mpr (by nlinarith)⟩⟩
  · rintro ⟨n,d,m⟩ hx ⟨n',d',m'⟩ hy he
    have hv:(d,m)=(d',m'):=by simpa using congrArg (fun x:(d:ℕ)×ℕ=>(x.1,x.2)) he
    have hd:d=d':=congrArg Prod.fst hv
    have hm:m=m':=congrArg Prod.snd hv
    have hn: d*m = n := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hx).2).1
    have hn': d'*m' = n' := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hy).2).1
    subst d'; subst m'
    have hnn:n=n':=hn.symm.trans hn'
    cases hnn; rfl
  · rintro ⟨d,m⟩ hy
    obtain ⟨hd,hm⟩:=Finset.mem_sigma.mp hy
    obtain ⟨hd1,hdX⟩:=Finset.mem_Icc.mp hd
    obtain ⟨hm1,hmX⟩:=Finset.mem_Icc.mp hm
    refine ⟨⟨d*m,(d,m)⟩,?_,rfl⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith,
      by have h: m*d ≤ X:=(Nat.le_div_iff_mul_le hd1).mp hmX; nlinarith⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,by positivity⟩⟩
  · intro x _; rfl
noncomputable def v (n:ℕ) : ℝ := (ArithmeticFunction.moebius n:ℝ)/n
noncomputable def v₀ (X:ℕ) : ℝ := ∑ a ∈ Icc 1 X, v a
noncomputable def v₁ (X:ℕ) : ℝ := ∑ a ∈ Icc 1 X, -v a * Real.log a

noncomputable def arithmeticMain (D:ℕ) : ℝ :=
  ∑ d ∈ Icc 1 D, (-(ArithmeticFunction.moebius d:ℝ)*Real.log d)*
    (if Odd d then ∑' r:ℕ,densityTerm d r else 0)

private lemma reverse_harmonic (n : ℕ) :
    weightedMu localWeight n / n =
    ∑ t ∈ n.divisorsAntidiagonal, g t.1 * v t.2 := by
  rw [← mobius_correction localWeight,mul_comm (ArithmeticFunction.moebius : ArithmeticFunction ℝ),
    mul_apply,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  have he := (Nat.mem_divisorsAntidiagonal.mp ht).1
  have hh : (t.1:ℝ)*(t.2:ℝ) = n := by exact_mod_cast he
  rw [← hh]
  simp only [g,v,intCoe_apply,div_eq_mul_inv,mul_inv_rev]
  ring

private lemma main_at_d (d:ℕ) :
    (-(ArithmeticFunction.moebius d:ℝ)*Real.log d)*
    (if Odd d then ∑' r:ℕ,densityTerm d r else 0) =
      (∑' r:ℕ,densityTerm 1 r)*
      ∑ t∈d.divisorsAntidiagonal, g t.1*((-v t.2*Real.log t.2)-Real.log t.1*v t.2) := by
  have hc := squarefree_coefficient d
  rw [reverse_harmonic] at hc
  calc
    _ = -(Real.log d)*((ArithmeticFunction.moebius d:ℝ)*
        (if Odd d then ∑' r:ℕ,densityTerm d r else 0)) := by ring
    _ = (∑' r:ℕ,densityTerm 1 r)*(-(Real.log d)*(∑ t∈d.divisorsAntidiagonal,g t.1*v t.2)) := by
      rw [hc]; ring
    _ = _ := by
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro t ht
      obtain ⟨he,h0⟩ := Nat.mem_divisorsAntidiagonal.mp ht
      have hm : t.1*t.2≠0 := he.trans_ne h0
      have ha : (t.1:ℝ)≠0 := by exact_mod_cast (mul_ne_zero_iff.mp hm).1
      have hb : (t.2:ℝ)≠0 := by exact_mod_cast (mul_ne_zero_iff.mp hm).2
      have hd : (d:ℝ) = (t.1:ℝ)*(t.2:ℝ) := by exact_mod_cast he.symm
      rw [hd,Real.log_mul ha hb]
      ring

/-- Finite partial sums, including all endpoint terms when b divides D. -/
theorem finite_main (D:ℕ) :
    arithmeticMain D = (∑' r:ℕ,densityTerm 1 r)*
      ∑ b ∈ Icc 1 D, g b*(v₁ (D/b)-Real.log b*v₀ (D/b)) := by
  unfold arithmeticMain
  simp_rw [main_at_d]
  rw [← Finset.mul_sum,sum_hyperbola D (fun b a => g b*((-v a*Real.log a)-Real.log b*v a))]
  congr 1
  apply Finset.sum_congr rfl
  intro b hb
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum]
  rfl

private lemma main_tsum (D:ℕ) :
    (∑ b ∈ Icc 1 D, g b*(v₁ (D/b)-Real.log b*v₀ (D/b))) =
    ∑' i : ℕ, g (i+1)*(v₁ (D/(i+1))-Real.log (i+1:ℕ)*v₀ (D/(i+1))) := by
  rw [tsum_eq_sum (s:=Finset.range D)]
  · apply Finset.sum_bij (fun b _ => b-1)
    · intro b hb; have := Finset.mem_Icc.mp hb; exact Finset.mem_range.mpr (by omega)
    · intro b hb c hc he
      have := Finset.mem_Icc.mp hb; have := Finset.mem_Icc.mp hc; omega
    · intro i hi
      have h := Finset.mem_range.mp hi
      exact ⟨i+1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro b hb
      have hh := (Finset.mem_Icc.mp hb).1
      rw [show b-1+1=b by omega]
  · intro i hi
    have h := Nat.le_of_not_gt (fun hm => hi (Finset.mem_range.mpr hm))
    rw [Nat.div_eq_of_lt (by omega : D < i+1)]
    simp [v₀,v₁]

private lemma g_log_summable : Summable (fun b:ℕ => |g (b+1)| * (1+|Real.log (b+1:ℕ)|)) := by
  have hc := ((summable_nat_add_iff 1).2 correction_quarter_summable).mul_left 5
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ hc
  intro b
  let x := ((b+1:ℕ):ℝ)
  have hx : 1≤x := by dsimp [x]; exact_mod_cast (show 1≤b+1 by omega)
  have hxp : 0<x := by linarith
  have hy : 1≤x^(1/4:ℝ) := Real.one_le_rpow hx (by norm_num)
  have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxp (1/4:ℝ))
  rw [Real.log_rpow hxp] at hl
  change |g (b+1)| * (1+|Real.log x|) ≤ 5*(|g (b+1)| * x^(1/4:ℝ))
  rw [abs_of_nonneg (Real.log_nonneg hx)]
  calc
    _ ≤ |g (b+1)| * (5*x^(1/4:ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = _ := by ring

private lemma bound_partial (u:ℕ→ℝ) (c:ℝ) (H:Tendsto u atTop (𝓝 c)) :
    ∃ C : ℝ, ∀ n, |u n|≤C := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (H.abs.eventually (eventually_lt_nhds (show |c| < |c|+1 by linarith)))
  let B := ∑ i ∈ Finset.range N,|u i|
  have hB : 0≤B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨B+|c|+1,fun n => ?_⟩
  by_cases hn : N≤n
  · have := hN n hn; linarith
  · have hs : |u n|≤B := Finset.single_le_sum (fun i _ => abs_nonneg (u i)) (Finset.mem_range.mpr (by omega))
    linarith [abs_nonneg c]

/-- Only the two classical unweighted Möbius partial-sum limits enter the
asymptotic for the entire arithmetic main term. -/
theorem arithmetic_main_limit
    (h₀:Tendsto v₀ atTop (𝓝 0)) (h₁:Tendsto v₁ atTop (𝓝 1)) :
    Tendsto arithmeticMain atTop (𝓝 (2*ErdosSeriesLimit.twinPrimeConstant)) := by
  obtain ⟨A,hA⟩ := bound_partial v₀ 0 h₀
  obtain ⟨B,hB⟩ := bound_partial v₁ 1 h₁
  have ht := Erdos287ShortDivisors.logarithmic_convolution_limit g v₀ v₁ (max A B) h₀ h₁
    (fun n => (hA n).trans (le_max_left ..)) (fun n => (hB n).trans (le_max_right ..)) g_log_summable
  have hs : Summable g := g_abs_summable.of_norm
  have hz : (∑' i:ℕ,g (i+1)) = ∑' i:ℕ,g i := by
    conv_rhs => rw [hs.tsum_eq_zero_add]
    simp [g]
  rw [hz] at ht
  have H := ht.const_mul (∑' r:ℕ,densityTerm 1 r)
  rw [density_times_correction] at H
  exact H.congr (fun D => (by rw [finite_main,main_tsum]))

end Erdos287ShortArithmetic
namespace Erdos287ShortArithmetic
open Filter Finset Erdos287SquareDivisors Erdos287ShortDivisors
open scoped BigOperators Topology

/- The two exact finite reindexings below are from lisenko, upstream PR 184725. -/
lemma sum_divisors_reindexed (m D : ℕ) (hm : m ≠ 0) (f : ℕ → ℝ) :
    (∑ d ∈ m.divisors.filter (fun d => d ≤ D), f d) =
      ∑ d ∈ Finset.Icc 1 D, if d ∣ m then f d else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hd, _⟩, hD⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hm), hD⟩, hd⟩
  · rintro ⟨⟨_, hD⟩, hd⟩
    exact ⟨⟨hd, hm⟩, hD⟩

private lemma swap_short_sum (N : ℕ) :
    (∑ q ∈ ((Finset.Icc 1 N).filter Nat.Prime).filter
      (fun q => N ≤ 2 * q - 1 ∧ Squarefree (2 * q - 1)),
      Real.log q * ∑ d ∈ (2 * q - 1).divisors.filter
        (fun d : ℕ => (d : ℝ) ≤ Real.log N ^ 2),
        (-(ArithmeticFunction.moebius d : ℝ)) * Real.log d) =
    ∑ d ∈ Finset.Icc 1 (⌊Real.log (N : ℝ) ^ 2⌋₊),
      (-(ArithmeticFunction.moebius d : ℝ) * Real.log d) *
        ∑ q ∈ ((Finset.Icc 1 N).filter Nat.Prime).filter
          (fun q => N ≤ 2 * q - 1 ∧ Squarefree (2 * q - 1)),
          if d ∣ 2 * q - 1 then Real.log q else 0 := by
  set D := ⌊Real.log (N : ℝ) ^ 2⌋₊
  set S := ((Finset.Icc 1 N).filter Nat.Prime).filter
    (fun q => N ≤ 2 * q - 1 ∧ Squarefree (2 * q - 1))
  set w : ℕ → ℝ := fun d => -(ArithmeticFunction.moebius d : ℝ) * Real.log d
  calc
    _ = ∑ q ∈ S, ∑ d ∈ Finset.Icc 1 D,
          w d * (if d ∣ 2 * q - 1 then Real.log q else 0) := by
      apply Finset.sum_congr rfl
      intro q hq
      have hprime := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      have hq2 := hprime.two_le
      have hm : 2 * q - 1 ≠ 0 := by omega
      have hd0 {d : ℕ} (hd : d ∈ (2 * q - 1).divisors) : d ≠ 0 :=
        Nat.ne_of_gt (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.pos_of_ne_zero hm))
      have hcut : (2 * q - 1).divisors.filter (fun d : ℕ => (d : ℝ) ≤ Real.log N ^ 2) =
          (2 * q - 1).divisors.filter (fun d => d ≤ D) := by
        ext d
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hd, hlog⟩
          exact ⟨hd, (Nat.le_floor_iff' (hd0 hd)).2 hlog⟩
        · rintro ⟨hd, hlog⟩
          exact ⟨hd, (Nat.le_floor_iff' (hd0 hd)).1 hlog⟩
      rw [hcut, sum_divisors_reindexed _ _ hm w, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      split <;> simp_all [mul_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
      rfl

private def D (N:ℕ) : ℕ := ⌊Real.log (N:ℝ)^2⌋₊

private noncomputable def distMass (N d:ℕ) : ℝ :=
  ∑ q ∈ ((Icc 1 N).filter Nat.Prime).filter (fun q => N≤2*q-1 ∧ Squarefree (2*q-1)),
    if d ∣ 2*q-1 then Real.log q else 0

private noncomputable def density (d:ℕ) : ℝ :=
  if Odd d then ∑' r:ℕ,densityTerm d r else 0

def Distribution : Prop :=
  ∀ᶠ N:ℕ in atTop, ∀ d ∈ Icc 1 (D N),
    |distMass N d - (N:ℝ)/2*density d| ≤ (N:ℝ)/(10000*((D N:ℝ)+1)^2)

private lemma cutoff_tends : Tendsto D atTop atTop := by
  apply tendsto_nat_floor_atTop.comp
  exact (tendsto_pow_atTop (by decide : 2≠0)).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))

private lemma finite_error {N:ℕ} (hN:0<N) (hD:1≤D N)
    (H:∀ d ∈ Icc 1 (D N),
    |distMass N d - (N:ℝ)/2*density d| ≤ (N:ℝ)/(10000*((D N:ℝ)+1)^2)) :
    |shortSum N / N - arithmeticMain (D N) / 2| ≤ Real.log (D N) / D N := by
  let w (d:ℕ) := -(ArithmeticFunction.moebius d:ℝ)*Real.log d
  let E := (N:ℝ)/(10000*((D N:ℝ)+1)^2)
  have he : 0≤E := by dsimp [E]; positivity
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hdpos : (0:ℝ)<D N := by exact_mod_cast hD
  have hlog : 0≤Real.log (D N) := Real.log_nonneg (by exact_mod_cast hD)
  have hw (d:ℕ) (hd:d∈Icc 1 (D N)) : |w d| ≤ Real.log (D N) := by
    have HD := Finset.mem_Icc.mp hd
    have hdpos' : (0:ℝ)<d := by exact_mod_cast HD.1
    have hmu : |(ArithmeticFunction.moebius d:ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))
    dsimp [w]
    rw [abs_mul,abs_neg,abs_of_nonneg (Real.log_nonneg (by exact_mod_cast HD.1))]
    calc
      _ ≤ 1*Real.log (D N) := mul_le_mul hmu (Real.log_le_log hdpos' (by exact_mod_cast HD.2))
        (Real.log_nonneg (by exact_mod_cast HD.1)) zero_le_one
      _ = _ := one_mul _
  have hx : shortSum N - (N:ℝ)/2*arithmeticMain (D N) =
      ∑ d ∈ Icc 1 (D N), w d*(distMass N d-(N:ℝ)/2*density d) := by
    rw [shortSum,swap_short_sum,arithmeticMain,Finset.mul_sum]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    apply congrArg₂ (·-·) rfl
    apply Finset.sum_congr rfl
    intro d hd
    dsimp [w,density]
    ring
  have hb : |shortSum N - (N:ℝ)/2*arithmeticMain (D N)| ≤ (D N:ℝ)*Real.log (D N)*E := by
    rw [hx]
    calc
      _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Icc 1 (D N), Real.log (D N)*E := by
        apply Finset.sum_le_sum
        intro d hd
        rw [abs_mul]
        exact mul_le_mul (hw d hd) (H d hd) (abs_nonneg _) hlog
      _ = _ := by simp [Nat.card_Icc,mul_assoc]
  have hid : shortSum N / N - arithmeticMain (D N)/2 =
      (shortSum N-(N:ℝ)/2*arithmeticMain (D N))/N := by field_simp [hn.ne']
  rw [hid,abs_div,abs_of_nonneg hn.le]
  apply (le_div_iff₀ hdpos).2
  calc
    _ ≤ (((D N:ℝ)*Real.log (D N)*E)/(N:ℝ))*(D N:ℝ) := by gcongr
    _ = Real.log (D N) * ((D N:ℝ)^2/(10000*((D N:ℝ)+1)^2)) := by
      dsimp [E]
      field_simp [hn.ne']
    _ ≤ Real.log (D N)*1 := by
      apply mul_le_mul_of_nonneg_left _ hlog
      apply (div_le_one (by positivity)).2
      nlinarith [sq_nonneg ((D N:ℝ)+1)]
    _ = _ := mul_one _

/-- The arithmetic and distribution steps together reduce the registered
short-divisor limit to the two classical unweighted Möbius sums. -/
theorem short_limit (hDist : Distribution)
    (h₀:Tendsto v₀ atTop (𝓝 0)) (h₁:Tendsto v₁ atTop (𝓝 1)) :
    Tendsto (fun N:ℕ => shortSum N/N) atTop (𝓝 ErdosSeriesLimit.twinPrimeConstant) := by
  have hdR := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp cutoff_tends
  have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hdR
  have he : ∀ᶠ N:ℕ in atTop,
      |shortSum N/N-arithmeticMain (D N)/2| ≤ Real.log (D N)/D N := by
    filter_upwards [hDist,cutoff_tends.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)]
      with N h hD hN
    exact finite_error hN hD h
  have hzero : Tendsto (fun N:ℕ => shortSum N/N-arithmeticMain (D N)/2) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _)) he hl
  have hmain := ((arithmetic_main_limit h₀ h₁).comp cutoff_tends).div_const 2
  have hh := hzero.add hmain
  convert hh using 1
  · ext n; simp
  · ring_nf

end Erdos287ShortArithmetic

#print axioms Erdos287ShortArithmetic.harmonic_convolution
#print axioms Erdos287ShortArithmetic.squarefree_coefficient
#print axioms Erdos287ShortArithmetic.correction_quarter_summable
#print axioms Erdos287ShortArithmetic.density_times_correction
#print axioms Erdos287ShortArithmetic.arithmetic_main_limit
#print axioms Erdos287ShortArithmetic.short_limit
