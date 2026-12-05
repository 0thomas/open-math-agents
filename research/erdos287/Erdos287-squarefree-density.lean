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

/-!
# Square-divisor inversion and relative densities for Erdős problem 287

For the uniform small-divisor prime sum, this file proves the exact Möbius
inversion, the bound for discarded shifts, and the absolutely convergent
Euler product of the main coefficient. The relative density is an explicit
finite product over the prime divisors of the prescribed modulus.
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

#print axioms squarefree_mass_discrepancy
#print axioms finite_density_expansion
#print axioms inverseTwo_class
#print axioms square_divisor_hits
#print axioms squarefree_inversion
#print axioms density_relative
#print axioms density_tail
#print axioms density_euler_product
#print axioms squarefree_density_denominator
#print axioms odd_le_totient_sq
#print axioms densityTerm_absolutely_summable
end Erdos287SquareDivisors
