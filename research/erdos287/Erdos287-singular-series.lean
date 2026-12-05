import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The singular series for the major arcs in Erdős 287

The absolute-mass estimate and its supporting lemmas are taken from the merged
R1.H1 companion proof at lefttosolve2/open-math-agents commit
81f748601260a6b9b71ad1f7aabe89ae5bc82b8d. The coefficient includes the
factor at two. Its ordinary partial sums tend to twice the twin-prime constant.
-/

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

#print axioms twinPrimeConstant_floor
#print axioms partial_sums_tendsto
#print axioms twinPrimeConstant_cap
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

#print axioms logarithmic_convolution_limit
#print axioms registered_bounds
#print axioms minor_large_difference
end Erdos287ShortDivisors
