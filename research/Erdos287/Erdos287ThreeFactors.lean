import Erdos287RoughCount

/-!
For every sufficiently large N there are at least N/(10 log² N) primes in (N,2N]
whose companion (p+1)/2 is squarefree and has at most three prime factors, all
above N^(1/5). Two marked divisors detect the squarefree four-factor cases.
The last theorems identify the remaining signed sum and certify a finite example.

Credit: @0thomas. The lower bound, odd-divisor transfer and dyadic
Bombieri–Vinogradov input come from the imported fifth-root counting proof.
The upper sieve uses the Rosser recursion credited there to xor2k. The
square-divisor tail adapts the calculation by i-kacba in R2.H2.R1.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/182563
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/02c2158f359e51aad29459b974a5fdfc75be1cec/reductions/Erdos287.erdos_287.variants.prime_conjecture.R2.H2.R1.lean

namespace Erdos287Three
open Finset Filter Real FifthRootSieve
open ArithmeticFunction (cardFactors cardFactors_pos_iff_one_lt cardFactors_eq_one_iff_prime
  moebius moebius_apply_of_squarefree)
open scoped Classical Topology BigOperators
open OAI.Erdos970.NumberTheoryLean.LinearSieveFunctions (F F_initial)
open OAI.Erdos970.NumberTheoryLean.BuchstabBridge (sieveA)
open OAI.Erdos970.NumberTheoryLean.NormalizedDeficits (upperDeficit)
open OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R3_H1_R1 (sum_errors band_error)
noncomputable section

abbrev s : ℝ := 23/20
abbrev b : ℝ := 4/15
def lo (N : ℕ) := ⌊siftingLimit N⌋₊
def hi (N : ℕ) := ⌊(N:ℝ)^b⌋₊
def marks (N : ℕ) := primes (hi N) \ primes (lo N)
def P (N : ℕ) := (Ioc N (2*N)).filter Nat.Prime
def m (p : ℕ) := (p+1)/2
def S (N : ℕ) := (P N).filter (fun p => N < (m p).minFac^5)
def Y (N : ℕ) : ℝ := N/(log N)^2
def moduli (N : ℕ) := Icc 1 ⌊(N:ℝ)^(999/2000:ℝ)⌋₊
def budgetU (N : ℕ) := s / volume (lo N)

lemma mem_marks {N r : ℕ} : r ∈ marks N ↔ Eligible r ∧ lo N < r ∧ r ≤ hi N := by
  constructor
  · intro h
    obtain ⟨hu, hl⟩ := Finset.mem_sdiff.mp h
    obtain ⟨hhi,hp⟩ := FifthRootSieve.mem_primes.mp hu
    exact ⟨hp,lt_of_not_ge (fun h => hl (FifthRootSieve.mem_primes.mpr ⟨h,hp⟩)),hhi⟩
  · rintro ⟨hp,hl,hu⟩
    exact Finset.mem_sdiff.mpr ⟨FifthRootSieve.mem_primes.mpr ⟨hu,hp⟩,
      fun h => hl.not_ge (FifthRootSieve.mem_primes.mp h).1⟩

lemma scale_limit (t : ℝ) (ht : 0 < t) :
    Tendsto (fun N : ℕ => log N * volume ⌊(N:ℝ)^t⌋₊) atTop (𝓝 (K/t)) := by
  have hp := (tendsto_rpow_atTop ht).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := (volume_limit.comp hp).div_const t
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  change log ((N:ℝ)^t) * _ / t = _
  rw [log_rpow (by exact_mod_cast hN)]
  field_simp [ht.ne']
  rfl

lemma lo_limit : Tendsto (fun N : ℕ => log N * volume (lo N)) atTop (𝓝 (5*K)) := by
  simpa only [lo,siftingLimit,show K / (1/5:ℝ) = 5*K by ring] using scale_limit (1/5) (by norm_num)

lemma log_top : Tendsto (fun N : ℕ => log N) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))

lemma budgetU_limit (C : ℝ) : ∀ᶠ N : ℕ in atTop,
    C + costMultiplier * budgetU N ≤ (999/2000-b)*log N := by
  have h0 := tendsto_const_nhds (x := C) |>.div_atTop log_top
  have h1 := (tendsto_const_nhds (x := s)).div lo_limit (mul_ne_zero (by norm_num) K_pos.ne')
  have h := h0.add (h1.const_mul costMultiplier)
  have hc : 0 + costMultiplier * (s / (5*K)) < 999/2000-b := by
    unfold costMultiplier
    field_simp [K_pos.ne']
    linarith only [K_pos]
  filter_upwards [h.eventually (gt_mem_nhds hc), eventually_gt_atTop (1:ℕ)] with N hm hN
  have hL : 0 < log (N:ℝ) := log_pos (by exact_mod_cast hN)
  apply (div_le_iff₀ hL).mp
  change C / log N + costMultiplier * (s / (log N * volume (lo N))) < _ at hm
  convert hm.le using 1
  unfold budgetU
  field_simp [hL.ne',(volume_pos _).ne']

lemma marks_sum : ∀ᶠ N : ℕ in atTop, ∑ r ∈ marks N, g r ≤ (29:ℝ)/100 := by
  have hh := scale_limit b (by norm_num)
  have hr := lo_limit.div hh (div_ne_zero K_pos.ne' (by norm_num))
  have hr' : Tendsto (fun N : ℕ => volume (lo N) / volume (hi N)) atTop (𝓝 (4/3:ℝ)) := by
    have hlimit : 5*K/(K/b) = (4/3:ℝ) := by
      unfold b
      field_simp [K_pos.ne']
      ring
    rw [hlimit] at hr
    apply hr.congr'
    filter_upwards [eventually_gt_atTop (1:ℕ)] with N hN
    change log (N:ℝ) * volume (lo N) / (log N * volume (hi N)) = _
    rw [mul_div_mul_left _ _ (log_pos (by exact_mod_cast hN : 1 < (N:ℝ))).ne']
  have hl : log (4/3:ℝ) < 29/100 := by
    apply (log_lt_iff_lt_exp (by norm_num)).mpr
    have hh := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 29/100) 4
    norm_num [Finset.sum_range_succ,Nat.factorial] at hh
    linarith only [hh]
  filter_upwards [(hr'.log (by norm_num)).eventually (gt_mem_nhds hl), eventually_gt_atTop (1:ℕ)] with N hN hn
  have hsub : primes (lo N) ⊆ primes (hi N) := primes_mono (Nat.floor_mono
    (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn.le : (1:ℝ) ≤ N) (by norm_num : (1/5:ℝ) ≤ b)))
  have hp : (∏ r ∈ marks N, (1-g r)) * volume (lo N) = volume (hi N) := by
    unfold volume marks
    exact prod_sdiff hsub
  have hpos : ∀ r ∈ marks N, 0 < 1-g r := fun r hr => sub_pos.mpr (g_bounds (mem_marks.mp hr).1).2
  have hx : (∑ r ∈ marks N, -log (1-g r)) = log (volume (lo N) / volume (hi N)) := by
    rw [sum_neg_distrib, ← Real.log_prod (fun p hp => (hpos p hp).ne'), ← hp,
      log_div (volume_pos _).ne' (mul_ne_zero (prod_pos hpos).ne' (volume_pos _).ne'),
      log_mul (prod_pos hpos).ne' (volume_pos _).ne']
    ring
  exact (sum_le_sum fun r hr => (show g r ≤ -log (1-g r) by
    linarith only [log_le_sub_one_of_pos (hpos r hr)])).trans (hx.trans_le hN.le)

lemma twin_upper : twinConstant ≤ (45:ℝ)/64 := by
  have lower : BddBelow (Set.range twinProduct) :=
    ⟨49/75, fun _ ⟨n, hn⟩ => hn ▸ twinProduct_lower n⟩
  apply le_trans (ciInf_le lower 5)
  have hp : primes 5 = {3,5} := by decide
  norm_num [twinProduct,hp,Finset.prod_insert]

lemma upper_model (a i : ℕ) {t : ℝ} (ht : 1 ≤ t * volume (a+i)) :
    weightSum a true t i g ≤ volume (a+i) * F sieveA (t*volume (a+i)) := by
  have h := (model_bounds a i).2 t ht
  unfold upperDeficit at h
  linarith only [h]

-- The endpoint normalization follows the signed fifth-root proof.
lemma halfP_limit :
    Tendsto (fun N : ℕ => ((P N).card : ℝ) / 2 * log N / N)
      atTop (𝓝 (1/2)) := by
  have hd : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    omega
  have hb := band_limit.comp hd
  have hzero : Tendsto (fun N : ℕ => log 2 / log N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_top
  have hr := ((tendsto_const_nhds (x := (1:ℝ))).add hzero).inv₀ (by norm_num)
  simp only [add_zero, inv_one] at hr
  have h := hb.mul hr
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with N hN
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < log (N:ℝ) := log_pos (by exact_mod_cast hN)
  have hl2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  have hband : band (2*N) = (Ioc N (2*N)).filter Nat.Prime := by
    ext p
    have hh : (2*N+2)/2 = N+1 := by
      rw [show 2*N+2 = 2*(N+1) by omega, Nat.mul_div_cancel_left _ (by decide)]
    simp only [band, mem_filter, mem_Icc, mem_Ioc, hh, Nat.succ_le_iff]
  change ((band (2*N)).card * log ((2*N : ℕ):ℝ) / ((2*N : ℕ):ℝ)) *
    (1 + log 2 / log N)⁻¹ = _
  rw [hband]
  unfold P
  push_cast
  rw [log_mul (by norm_num) hN0.ne']
  field_simp [hN0.ne', hlog.ne', (add_pos hlog hl2).ne']
  ring

lemma mass_bound : ∀ᶠ N : ℕ in atTop,
    (P N).card / (2:ℝ) * (volume (lo N) * F sieveA s) * (∑ r ∈ marks N, g r) ≤
      (89/50:ℝ) * Y N := by
  have h := ((halfP_limit.mul lo_limit).mul_const (F sieveA s)).mul_const (29/100:ℝ)
  have hF : F sieveA s = sieveA/s := F_initial sieveA (by norm_num) (by norm_num)
  have hnum : (1/2:ℝ) * (5*K) * F sieveA s * (29/100) < 89/50 := by
    rw [hF]
    have hAB := OAI.Erdos970.NumberTheoryLean.BuchstabBridge.sieveA_normalization
    unfold K
    have he : (1/2:ℝ)*(5*(2*twinConstant*exp (-eulerMascheroniConstant)))*(sieveA/s)*(29/100)
        = (29/10:ℝ)/s*twinConstant := by
      linear_combination (29/20:ℝ)/s*twinConstant * hAB
    rw [he]
    linarith only [twin_upper]
  filter_upwards [h.eventually (gt_mem_nhds hnum), marks_sum, eventually_gt_atTop (1:ℕ)] with N hm hsum hN
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hL : 0 < log (N:ℝ) := log_pos (by exact_mod_cast hN)
  have hf : 0 ≤ F sieveA s := by rw [hF]; positivity [OAI.Erdos970.NumberTheoryLean.BuchstabBridge.sieveA_pos]
  have hnm := mul_le_mul_of_nonneg_left hsum (show 0 ≤ (P N).card / (2:ℝ) * (volume (lo N) * F sieveA s) by positivity [volume_pos (lo N)])
  refine hnm.trans ?_
  unfold Y
  rw [← mul_div_assoc (89/50:ℝ)]
  apply (le_div_iff₀ (sq_pos_of_pos hL)).mpr
  change _ * _ * _ * _ < _ at hm
  have hm' := (mul_lt_mul_of_pos_right hm hN0).le
  field_simp [hN0.ne'] at hm'
  nlinarith only [hm']

private lemma volume_zero : Tendsto volume atTop (𝓝 0) := by
  have h := volume_limit_nat.div_atTop log_top
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  field_simp [ne_of_gt (Real.log_pos (by linarith : 1 < (n:ℝ)))]

private lemma calibrated_cost : ∃ A : ℕ, ∀ p : ℕ, A < p →
    log p ≤ costMultiplier * cost A p := by
  have h := volume_limit_nat.add (volume_zero.const_mul (log 2))
  simp only [mul_zero, add_zero] at h
  have hlt : K < costMultiplier := by
    unfold costMultiplier
    linarith only [K_pos]
  have he := h.eventually (gt_mem_nhds hlt)
  obtain ⟨A, hA⟩ := eventually_atTop.mp (he.and (eventually_ge_atTop (1:ℕ)))
  refine ⟨A, fun p hp => ?_⟩
  have hb : A ≤ p-1 := by omega
  obtain ⟨hl, hm⟩ := hA (p-1) hb
  have hm' : (1:ℝ) ≤ ((p-1:ℕ):ℝ) := by exact_mod_cast hm
  have hp0 : 0 < p-1 := by omega
  have hlp : log (p:ℝ) ≤ log ((p-1:ℕ):ℝ) + log 2 := by
    have hp' : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have hp0' : (0:ℝ) < ((p-1:ℕ):ℝ) := by exact_mod_cast hp0
    rw [add_comm, ← log_mul (by norm_num : (2:ℝ) ≠ 0) hp0'.ne']
    apply log_le_log hp'
    exact_mod_cast (show p ≤ 2*(p-1) by omega)
  rw [cost, if_neg (not_le_of_gt hp), ← div_eq_mul_inv]
  apply (le_div_iff₀ (volume_pos _)).mpr
  have hx := mul_le_mul_of_nonneg_right hlp (volume_pos (p-1)).le
  change log ((p-1:ℕ):ℝ) * volume (p-1) + log 2 * volume (p-1) < costMultiplier at hl
  linarith only [hx, hl]


/-- A common upper weight works for every marked prime. All the combined moduli stay inside
the dyadic Bombieri–Vinogradov level. -/
theorem selection : ∀ᶠ N : ℕ in atTop, ∃ T : Finset ℕ, ∃ w : ℕ → ℝ,
    (∀ d ∈ T, Odd d ∧ |w d| ≤ 1 ∧ ∀ r ∈ marks N, r.Coprime d ∧ 4*(r*d) ∈ moduli N) ∧
    (∀ n : ℕ, 1 < n → n%2=1 → (if N < n.minFac^5 then (1:ℝ) else 0) ≤
      ∑ d ∈ T, if d ∣ n then w d else 0) ∧
    (∑ d ∈ T, w d * g d) ≤ volume (lo N) * F sieveA s := by
  obtain ⟨A,hcost⟩ := calibrated_cost
  let C := ∑ p ∈ primes A, log p
  have he := (budgetU_limit (log 4 + C)).and
    ((tendsto_nat_floor_atTop.comp siftingLimit_top).eventually (eventually_ge_atTop A))
  filter_upwards [he,eventually_gt_atTop (3:ℕ)] with N h hN3
  obtain ⟨hbudget,hzA⟩ := h
  have hN0 : 0 < N := by omega
  let z : ℕ := ⌊siftingLimit N⌋₊
  let i := z - A
  let R := family A true (budgetU N) i
  let T := R.image primeProduct
  change A ≤ z at hzA
  have hz : A + i = z := by dsimp [i]; omega
  have hs (S : Finset ℕ) (hS : S ∈ R) : S ⊆ primes z := by
    rw [← hz]
    exact family_subset hS
  have hs' (S : Finset ℕ) (hS : S ∈ R) (p : ℕ) (hp : p ∈ S) : Eligible p :=
    (mem_primes.mp (hs S hS hp)).2
  have hbs : budgetU N * volume (A+i) = s := by
    rw [hz]
    exact div_mul_cancel₀ _ (volume_pos _).ne'
  have hb' : (1:ℝ) ≤ budgetU N * volume (A+i) := hbs.ge.trans' (by norm_num)
  have hprime (S : Finset ℕ) (hS : S ∈ R) (p : ℕ) (hp : p ∈ S) : p.Prime := (hs' S hS p hp).1
  have hodd (d : ℕ) (hd : d ∈ T) : Odd d := by
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hd
    exact product_odd (hs' S hS)
  have hD (d : ℕ) (hd : d ∈ T) : log 4 + log d ≤ (999/2000-b)*log N := by
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hd
    have hl := family_cost (u := true) (t := budgetU N) (by simpa using hb') hS
    let L := S.filter (· ≤ A)
    let T := S.filter (A < ·)
    have hsplit : L ∪ T = S := by
      ext p
      simp only [L, T, mem_union, mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro h
        exact (le_or_gt p A).elim (fun hle => Or.inl ⟨h, hle⟩) (fun hgt => Or.inr ⟨h, hgt⟩)
    have hdis : Disjoint L T := by
      apply disjoint_left.mpr
      intro p hp hq
      have := (mem_filter.mp hp).2
      have := (mem_filter.mp hq).2
      omega
    have hL : L ⊆ primes A := fun p hp =>
      mem_primes.mpr ⟨(mem_filter.mp hp).2, hs' S hS p (mem_filter.mp hp).1⟩
    have hT : T ⊆ S := filter_subset _ _
    have hcost0 (p : ℕ) : 0 ≤ cost A p := by unfold cost; split_ifs <;> positivity [volume_pos (p-1)]
    apply le_trans _ hbudget
    rw [show Real.log 4 + C + costMultiplier * budgetU N = Real.log 4 + (C + costMultiplier * budgetU N) by ring]
    apply add_le_add_right
    rw [product_log (hprime S hS), ← hsplit, sum_union hdis]
    calc
      _ ≤ C + costMultiplier * (∑ p ∈ T, cost A p) := by
        apply add_le_add
        · exact sum_le_sum_of_subset_of_nonneg hL (fun p hp _ =>
            Real.log_nonneg (by exact_mod_cast (mem_primes.mp hp).2.1.pos))
        · rw [mul_sum]
          exact sum_le_sum fun p hp => hcost p (mem_filter.mp hp).2
      _ ≤ C + costMultiplier * budgetU N := by
        apply add_le_add_right
        exact mul_le_mul_of_nonneg_left
          ((sum_le_sum_of_subset_of_nonneg hT (fun p _ _ => hcost0 p)).trans hl) (mul_pos (by norm_num : (0:ℝ)<1001/1000) K_pos).le


  refine ⟨T,weights R,?_,?_,?_⟩
  · intro d hd
    refine ⟨hodd d hd,weights_abs R d,?_⟩
    intro r hr
    obtain ⟨⟨hrp,hr2⟩,hrlo,hrhi⟩ := mem_marks.mp hr
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hd
    have nd : 0 < primeProduct U := product_pos (hprime U hU)
    constructor
    · apply hrp.coprime_iff_not_dvd.mpr
      intro hx
      have hm := Nat.mem_primeFactors.mpr ⟨hrp,hx,nd.ne'⟩
      rw [product_factors (hprime U hU)] at hm
      exact hrlo.not_ge (mem_primes.mp (hs U hU hm)).1
    · apply product_in_range hN0 (Nat.mul_pos hrp.pos nd)
      have hr' : (r:ℝ) ≤ (N:ℝ)^b :=
        (Nat.cast_le.mpr hrhi).trans (Nat.floor_le (rpow_nonneg (by positivity) _))
      have hl := log_le_log (by exact_mod_cast hrp.pos) hr'
      rw [log_rpow (by exact_mod_cast hN0)] at hl
      rw [Nat.cast_mul,log_mul (by exact_mod_cast hrp.ne_zero) (by exact_mod_cast nd.ne')]
      calc
        _ = (log 4 + log (primeProduct U : ℝ)) + log r := by ring
        _ ≤ ((999/2000:ℝ)-b)*log N + b*log N := add_le_add (hD _ hd) hl
        _ = _ := by ring
  · intro n hn hoddn
    rw [sum_weights_dvd R T n (by omega) (by rfl) hprime]
    let a : ℕ → ℝ := fun p => if p ∣ n then 1 else 0
    have h := (pointwise A i a (by intro p; dsimp [a]; split_ifs <;> simp)).2 (budgetU N)
    change _ ≤ weightSum A true (budgetU N) i a
    rw [hz,pointwise_product N n hoddn,if_congr (Erdos287Fifth.rough_iff hn) rfl rfl] at h
    exact h
  · have hf := sum_weights_model R T 1 (by rfl) hprime
    simp only [one_div,one_mul] at hf
    change (∑ d ∈ T, weights R d * ((d.totient:ℝ))⁻¹) ≤ _
    rw [hf]
    have hm := upper_model A i hb'
    rw [hbs,hz] at hm
    exact hm

-- The telescoping tail estimate and logarithmic cutoff adapt i-kacba's R2.H2.R1 proof.
private theorem reciprocal_tail (K L : ℕ) (hK : 0 < K) :
    (∑ j ∈ range L, 1 / (((K+j+1 : ℕ) : ℝ)^2)) ≤
      1/(K:ℝ) - 1/((K+L : ℕ) : ℝ) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ]
    let x : ℝ := ((K+L : ℕ) : ℝ)
    have hx : 0 < x := by dsimp [x]; positivity
    have step : 1/(x+1)^2 ≤ 1/x - 1/(x+1) := by
      field_simp [hx.ne', (by positivity : x+1 ≠ 0)]
      nlinarith
    have hl := add_le_add ih step
    push_cast at hl ⊢
    dsimp [x] at hl
    push_cast at hl
    simp only [add_assoc] at hl ⊢
    linarith


private theorem square_block (N r : ℕ) (hr : 0 < r) :
    (((Ioc 0 N).filter (fun n => r^2 ∣ n)).card : ℝ) ≤ (N:ℝ)/(r:ℝ)^2 := by
  rw [Nat.Ioc_filter_dvd_card_eq_div]
  apply (le_div_iff₀ (by positivity : 0 < (r:ℝ)^2)).mpr
  exact_mod_cast Nat.div_mul_le_self N (r^2)

open scoped Classical in
theorem square_layer (N K : ℕ) (hK : 0 < K) :
    (((Ioc 0 N).filter (fun q => ∃ r : ℕ, K < r ∧ r ≤ N ∧ r^2 ∣ q)).card : ℝ)
      ≤ ((N:ℝ))/(K:ℝ) := by
  classical
  let B (j : ℕ) := (Ioc 0 N).filter (fun q => (K+j+1)^2 ∣ q)
  have sub : (Ioc 0 N).filter (fun q => ∃ r : ℕ, K < r ∧ r ≤ N ∧ r^2 ∣ q) ⊆
      (range (N)).biUnion B := by
    intro q hq
    obtain ⟨hq, r, hrK, hrN, hqd⟩ := mem_filter.mp hq
    refine mem_biUnion.mpr ⟨r-K-1, mem_range.mpr (by omega), mem_filter.mpr ⟨hq,?_⟩⟩
    simpa only [show K+(r-K-1)+1 = r by omega] using hqd
  have hcard := (card_le_card sub).trans card_biUnion_le
  calc _ ≤ ∑ j ∈ range (N), ((B j).card:ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ j ∈ range (N), ((N:ℝ))/(((K+j+1 : ℕ):ℝ)^2) :=
      sum_le_sum (fun j _ => square_block N (K+j+1) (by omega))
    _ = ((N:ℝ)) * ∑ j ∈ range (N), 1/(((K+j+1 : ℕ):ℝ)^2) := by
      rw [mul_sum]
      simp_rw [mul_one_div]
    _ ≤ _ := by
      rw [div_eq_mul_one_div]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h := reciprocal_tail K (N) hK
      have hz : 0 ≤ 1/((K+N : ℕ):ℝ) := by positivity
      linarith

private theorem cutoff :
    ∀ᶠ N : ℕ in atTop, ∃ K : ℕ, 0 < K ∧ K^5 ≤ N ∧
      ((N:ℝ))/(K:ℝ) ≤ (1:ℝ)/200 * (N:ℝ) / Real.log (N:ℝ)^2 := by
  have asym := (Real.isLittleO_pow_log_id_atTop (n := 15)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hpow := asym.bound (show (0:ℝ) < 1 by norm_num)
  have hlog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 202
  filter_upwards [hpow, hlog] with N hN hL
  let x := Real.log (N:ℝ)
  let K := ⌊x^3⌋₊
  have hx : 202 ≤ x := hL
  have hp : 0 < x := by linarith
  have hsmall : x^15 ≤ (N:ℝ) := by
    simpa [Function.comp_def, x, Real.norm_of_nonneg (show 0 ≤ x^15 by positivity)] using hN
  have hKlo := Nat.lt_floor_add_one (x^3)
  have hKhi : (K:ℝ) ≤ x^3 := Nat.floor_le (by positivity)
  have hcount : 200*x^2 ≤ (K:ℝ) := by
    change x^3 < (K:ℝ)+1 at hKlo
    have h1 : 1 ≤ x^2 := by nlinarith
    have h2 : 202*x^2 ≤ x^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg x)]
    linarith
  have hKpos : 0 < K := by exact_mod_cast ((by positivity : 0 < 200*x^2).trans_le hcount)
  refine ⟨K,hKpos,?_,?_⟩
  · have h : (K:ℝ)^5 ≤ (x^3)^5 := pow_le_pow_left₀ (by positivity) hKhi _
    rw [← pow_mul] at h
    have : (K:ℝ)^5 ≤ (N:ℝ) := h.trans hsmall
    exact_mod_cast this
  · calc
      ((N:ℝ))/(K:ℝ) ≤ ((N:ℝ))/(200*x^2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hcount
      _ = (1:ℝ)/200 * (N:ℝ) / Real.log (N:ℝ)^2 := by
        change _ = (1:ℝ)/200*(N:ℝ)/x^2
        ring

lemma p_spec {N p : ℕ} (hN : 4 ≤ N) (hp : p ∈ P N) :
    1 < m p ∧ m p ≤ N ∧ p+1 = 2*m p := by
  obtain ⟨hb,hpr⟩ := mem_filter.mp hp
  obtain ⟨hl,hh⟩ := mem_Ioc.mp hb
  have he := hpr.eq_two_or_odd
  unfold m
  omega

lemma squareful_bound : ∀ᶠ N : ℕ in atTop,
    (((S N).filter (fun p => ¬ Squarefree (m p))).card : ℝ) ≤ (1/200:ℝ)*Y N := by
  filter_upwards [cutoff,eventually_ge_atTop (4:ℕ)] with N h hN
  obtain ⟨K,hK,hpow,hsmall⟩ := h
  let B := (Ioc 0 N).filter (fun n => ∃ r : ℕ, K < r ∧ r ≤ N ∧ r^2 ∣ n)
  have hc : ((S N).filter (fun p => ¬ Squarefree (m p))).card ≤ B.card := by
    apply card_le_card_of_injOn m
    · intro p hp
      obtain ⟨hs,hn⟩ := mem_filter.mp hp
      obtain ⟨hP,hr⟩ := mem_filter.mp hs
      obtain ⟨hm,hmax,_⟩ := p_spec hN hP
      rw [Nat.squarefree_iff_prime_squarefree] at hn
      push Not at hn
      obtain ⟨r,hpr,hd⟩ := hn
      have hd' : r ∣ m p := dvd_trans (dvd_mul_right r r) hd
      have hmin := Nat.minFac_le_of_dvd hpr.two_le hd'
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hmax⟩,r,?_,(Nat.le_of_dvd (by omega) hd').trans hmax,?_⟩
      · by_contra! hle
        exact hr.not_ge ((Nat.pow_le_pow_left (hmin.trans hle) 5).trans hpow)
      · simpa only [pow_two] using hd
    · intro p hp t ht he
      have a := (p_spec hN (mem_filter.mp (mem_filter.mp hp).1).1).2.2
      have b := (p_spec hN (mem_filter.mp (mem_filter.mp ht).1).1).2.2
      omega
  calc _ ≤ (B.card:ℝ) := by exact_mod_cast hc
       _ ≤ _ := (square_layer N K hK).trans (by simpa only [Y,mul_div_assoc] using hsmall)

lemma four_marks {N n : ℕ} (hN : 32 ≤ N) (hn : 1 < n) (hnN : n ≤ N)
    (hr : N < n.minFac^5) (hs : Squarefree n) (hf : cardFactors n = 4) :
    2 ≤ ((marks N).filter (· ∣ n)).card := by
  obtain ⟨u,v,w,t,hf'⟩ := List.length_eq_four.mp (show n.primeFactorsList.length = 4 from hf)
  have so := (Nat.primeFactorsList_sorted n).pairwise
  have nd := hs.nodup_primeFactorsList
  have hu : u ∈ n.primeFactorsList := by simp [hf']
  have hv : v ∈ n.primeFactorsList := by simp [hf']
  have huP := Nat.prime_of_mem_primeFactorsList hu
  have hvP := Nat.prime_of_mem_primeFactorsList hv
  have huD := Nat.dvd_of_mem_primeFactorsList hu
  have hvD := Nat.dvd_of_mem_primeFactorsList hv
  have hu5 := hr.trans_le (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd huP.two_le huD) 5)
  have hl : lo N < u := lt_of_not_ge (fun h => hu5.not_ge ((siftingLimit_ge N u).mp h))
  rw [hf'] at so nd
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp] at so
  have huv : u ≤ v := by aesop
  have hvw : v ≤ w := by aesop
  have hvt : v ≤ t := by aesop
  have hne : u ≠ v := fun h => (List.nodup_cons.mp nd).1 (by simp [h])
  have prod := Nat.prod_primeFactorsList (show n ≠ 0 by omega)
  rw [hf'] at prod
  simp only [List.prod_cons,List.prod_nil,mul_one] at prod
  have small : u*v^3 ≤ N := calc
    _ = u*(v*(v*v)) := by ring
    _ ≤ u*(v*(w*t)) := by gcongr
    _ = n := prod
    _ ≤ N := hnN
  have hh : N*v^15 ≤ N*N^4 := calc
    _ ≤ u^5*v^15 := Nat.mul_le_mul_right _ hu5.le
    _ = (u*v^3)^5 := by ring
    _ ≤ N^5 := Nat.pow_le_pow_left small 5
    _ = _ := by ring
  have vpow : v^15 ≤ N^4 := Nat.le_of_mul_le_mul_left hh (by omega)
  have vn : v ≤ hi N := by
    apply Nat.le_floor
    calc
      (v:ℝ) = ((v:ℝ)^(15:ℝ))^(1/15:ℝ) := by
        rw [← rpow_mul (by positivity)]; norm_num
      _ ≤ ((N:ℝ)^(4:ℝ))^(1/15:ℝ) := by
        apply rpow_le_rpow (by positivity) _ (by norm_num)
        norm_cast
      _ = (N:ℝ)^b := by rw [← rpow_mul (by positivity)]; norm_num
  have ht2 : 2 ≤ lo N := (siftingLimit_ge N 2).mpr (by norm_num; omega)
  apply Finset.one_lt_card.mpr
  refine ⟨u,mem_filter.mpr ⟨mem_marks.mpr ⟨⟨huP,by omega⟩,hl,huv.trans vn⟩,huD⟩,
    v,mem_filter.mpr ⟨mem_marks.mpr ⟨⟨hvP,by omega⟩,hl.trans_le huv,vn⟩,hvD⟩,hne⟩

def incidences (N : ℕ) : ℝ := ∑ r ∈ marks N, (((S N).filter (fun p => r ∣ m p)).card : ℝ)
def good (N : ℕ) := (S N).filter (fun p => Squarefree (m p) ∧ cardFactors (m p) ≤ 3)

theorem finite_count {N : ℕ} (hN : 32 ≤ N) :
    ((S N).card : ℝ) ≤ (good N).card + (((S N).filter (fun p => ¬ Squarefree (m p))).card : ℝ) +
      incidences N / 2 := by
  let I := S N
  let Q := I.filter (fun p => Squarefree (m p) ∧ cardFactors (m p) = 4)
  have hinc : incidences N = ∑ p ∈ I, (((marks N).filter (· ∣ m p)).card : ℝ) := by
    unfold incidences
    simp only [← Finset.sum_boole]
    rw [sum_comm]
  have h4 : 2*(Q.card:ℝ) ≤ incidences N := by
    rw [hinc]
    calc
      _ = ∑ p ∈ Q, (2:ℝ) := by simp [mul_comm]
      _ ≤ ∑ p ∈ Q, (((marks N).filter (· ∣ m p)).card : ℝ) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hI,hs,hf⟩ := mem_filter.mp hp
        obtain ⟨hP,hr⟩ := mem_filter.mp hI
        obtain ⟨hm,hmax,_⟩ := p_spec (by omega) hP
        exact_mod_cast four_marks hN hm hmax hr hs hf
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  have hab : I ⊆ (good N ∪ I.filter (fun p => ¬ Squarefree (m p))) ∪ Q := by
    intro p hp
    obtain ⟨hP,hr⟩ := mem_filter.mp hp
    obtain ⟨hm,hmax,_⟩ := p_spec (by omega) hP
    have hc := OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R3.cardFactors_le_four hm hmax hr
    simp only [good,Q,mem_union,mem_filter]
    by_cases hs : Squarefree (m p)
    · by_cases hf : cardFactors (m p) ≤ 3
      · exact Or.inl (Or.inl ⟨hp,hs,hf⟩)
      · exact Or.inr ⟨hp,hs,by omega⟩
    · exact Or.inl (Or.inr ⟨hp,hs⟩)
  have hc := (card_le_card hab).trans <| (card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _)
  have hc' : (I.card:ℝ) ≤ ((good N).card:ℝ) + ((I.filter (fun p => ¬ Squarefree (m p))).card:ℝ) +
      (Q.card:ℝ) := by exact_mod_cast hc
  change (I.card:ℝ) ≤ _
  linarith only [hc',h4]

def modulus (j : ℕ × ℕ) := 4*(j.1*j.2)
def residue (k : ℕ) := if 4 ∣ k then 2*(k/4)-1 else 1
def progression (N k : ℕ) : ℝ := ((P N).filter (fun p => Nat.ModEq k p (residue k))).card
def density (N k : ℕ) : ℝ := (P N).card / (k.totient:ℝ)

lemma residue_mul (l : ℕ) : residue (4*l) = 2*l-1 := by simp [residue]
lemma residue_unit (k : ℕ) (hk : 0 < k) : (residue k).Coprime k := by
  by_cases h : 4 ∣ k
  · obtain ⟨l,rfl⟩ := h
    rw [residue_mul]
    exact Erdos287Fifth.residue_coprime (by omega)
  · simp [residue,h]

lemma modulus_injective {N : ℕ} {T : Finset ℕ}
    (hc : ∀ d ∈ T, ∀ r ∈ marks N, r.Coprime d) :
    Set.InjOn modulus (↑((marks N) ×ˢ T)) := by
  rintro ⟨r,d⟩ hj ⟨q,e⟩ hk eq
  obtain ⟨hr,hd⟩ := mem_product.mp hj
  obtain ⟨hq,he⟩ := mem_product.mp hk
  have hrp := (mem_marks.mp hr).1.1
  have hqp := (mem_marks.mp hq).1.1
  change 4*(r*d) = 4*(q*e) at eq
  have eq' : r*d = q*e := by omega
  have hdvd : r ∣ q*e := eq' ▸ dvd_mul_right r d
  have heq : r = q := (Nat.prime_dvd_prime_iff_eq hrp hqp).mp
    ((hrp.dvd_mul.mp hdvd).resolve_right (hrp.coprime_iff_not_dvd.mp (hc e he r hr)))
  subst q
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hrp.pos eq')

private lemma pointwise_mark {N r p : ℕ} {T : Finset ℕ} {w : ℕ → ℝ}
    (hN : 32 ≤ N) (hp : p ∈ P N) (hr : r ∈ marks N)
    (ht : ∀ d ∈ T, Odd d ∧ r.Coprime d)
    (hupper : ∀ n : ℕ, 1 < n → n%2=1 →
      (if N < n.minFac^5 then (1:ℝ) else 0) ≤ ∑ d ∈ T, if d ∣ n then w d else 0) :
    (if N < (m p).minFac^5 ∧ r ∣ m p then (1:ℝ) else 0) ≤
      ∑ d ∈ T, if Nat.ModEq (modulus (r,d)) p (residue (modulus (r,d))) then w d else 0 := by
  obtain ⟨hpos,_,hp2⟩ := p_spec (by omega) hp
  have hro := (mem_marks.mp hr).1
  have hor := hro.1.odd_of_ne_two hro.2
  have hi (d : ℕ) (hd : d ∈ T) :
      Nat.ModEq (modulus (r,d)) p (residue (modulus (r,d))) ↔
        (p%4=1 ∧ r ∣ m p) ∧ d ∣ m p := by
    rw [modulus,residue_mul,Erdos287Fifth.residue_iff (hor.mul (ht d hd).1)]
    change p%4=1 ∧ r*d ∣ m p ↔ _
    constructor
    · rintro ⟨h4,hdiv⟩
      exact ⟨⟨h4,(dvd_mul_right r d).trans hdiv⟩,(dvd_mul_left d r).trans hdiv⟩
    · rintro ⟨⟨h4,hrd⟩,hdd⟩
      exact ⟨h4,(ht d hd).2.mul_dvd_of_dvd_of_dvd hrd hdd⟩
  have hfour : N < (m p).minFac^5 → p%4=1 := by
    intro hs
    have h := (Erdos287Fifth.rough_iff hpos).mpr hs 2 Nat.prime_two (by omega)
    omega
  by_cases hy : p%4=1 ∧ r ∣ m p
  · have eq : (∑ d ∈ T, if Nat.ModEq (modulus (r,d)) p (residue (modulus (r,d))) then w d else 0) =
        ∑ d ∈ T, if d ∣ m p then w d else 0 := by
      exact sum_congr rfl fun d hd => by simp only [hi d hd,hy,true_and]
    rw [eq]
    simpa only [hy.2,and_true] using hupper (m p) hpos (by omega)
  · have hz : (∑ d ∈ T, if Nat.ModEq (modulus (r,d)) p (residue (modulus (r,d))) then w d else 0) = 0 :=
      sum_eq_zero fun d hd => if_neg (fun h => hy ((hi d hd).mp h).1)
    rw [hz,if_neg (fun h => hy ⟨hfour h.1,h.2⟩)]

lemma prime_sum_bound {N : ℕ} {T : Finset ℕ} {w : ℕ → ℝ}
    (hN : 32 ≤ N) (ht : ∀ d ∈ T, Odd d ∧ ∀ r ∈ marks N, r.Coprime d)
    (hupper : ∀ n : ℕ, 1 < n → n%2=1 →
      (if N < n.minFac^5 then (1:ℝ) else 0) ≤ ∑ d ∈ T, if d ∣ n then w d else 0) :
    (∑ r ∈ marks N, (((S N).filter (fun p => r ∣ m p)).card : ℝ)) ≤
      ∑ j ∈ (marks N) ×ˢ T, w j.2 * progression N (modulus j) := by
  rw [sum_product]
  apply sum_le_sum
  intro r hr
  have hl : (((S N).filter (fun p => r ∣ m p)).card : ℝ) =
      ∑ p ∈ P N, if N < (m p).minFac^5 ∧ r ∣ m p then (1:ℝ) else 0 := by
    simp [S,Finset.filter_filter]
  rw [hl]
  calc
    _ ≤ ∑ p ∈ P N, ∑ d ∈ T, if Nat.ModEq (modulus (r,d)) p (residue (modulus (r,d))) then w d else 0 :=
      sum_le_sum fun p hp => pointwise_mark hN hp hr (fun d hd => ⟨(ht d hd).1,(ht d hd).2 r hr⟩) hupper
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [← sum_filter]
      simp [progression,mul_comm]

lemma model_eq {N : ℕ} {T : Finset ℕ} (w : ℕ → ℝ)
    (ht : ∀ d ∈ T, Odd d ∧ ∀ r ∈ marks N, r.Coprime d) :
    (∑ j ∈ (marks N) ×ˢ T, w j.2 * density N (modulus j)) =
      (P N).card / (2:ℝ) * (∑ d ∈ T, w d*g d) * (∑ r ∈ marks N, g r) := by
  rw [sum_product,mul_sum]
  apply sum_congr rfl
  intro r hr
  have hrp := (mem_marks.mp hr).1
  have hrOdd := hrp.1.odd_of_ne_two hrp.2
  rw [mul_sum, sum_mul]
  apply sum_congr rfl
  intro d hd
  have ham : Nat.Coprime 4 (r*d) := (Nat.coprime_two_left.mpr (hrOdd.mul (ht d hd).1)).pow_left 2
  simp only [density,modulus,g,Nat.totient_mul ham,Nat.totient_mul ((ht d hd).2 r hr),
    show Nat.totient 4 = 2 by decide,Nat.cast_mul,Nat.cast_ofNat,div_eq_mul_inv,mul_inv_rev]
  ring

lemma discrepancy {N : ℕ} {T : Finset ℕ} {w : ℕ → ℝ}
    (ht : ∀ d ∈ T, |w d| ≤ 1 ∧ ∀ r ∈ marks N, r.Coprime d ∧ modulus (r,d) ∈ moduli N) :
    (∑ j ∈ (marks N) ×ˢ T, w j.2 * progression N (modulus j)) ≤
      (∑ j ∈ (marks N) ×ˢ T, w j.2 * density N (modulus j)) +
      ∑ k ∈ moduli N, |progression N k - density N k| := by
  let J := (marks N) ×ˢ T
  have hs : J.image modulus ⊆ moduli N := by
    intro k hk
    obtain ⟨⟨r,d⟩,hj,rfl⟩ := mem_image.mp hk
    obtain ⟨hr,hd⟩ := mem_product.mp hj
    exact ((ht d hd).2 r hr).2
  have hb : (∑ j ∈ J, w j.2 * (progression N (modulus j)-density N (modulus j))) ≤
      ∑ k ∈ moduli N, |progression N k - density N k| := by
    calc
      _ ≤ ∑ j ∈ J, |progression N (modulus j) - density N (modulus j)| := by
        apply sum_le_sum
        intro j hj
        have h := mul_le_mul_of_nonneg_right (ht j.2 (mem_product.mp hj).2).1
          (abs_nonneg (progression N (modulus j)-density N (modulus j)))
        rw [← abs_mul,one_mul] at h
        exact (le_abs_self _).trans h
      _ = ∑ k ∈ J.image modulus, |progression N k-density N k| := by
        symm
        apply sum_image
        exact modulus_injective (fun d hd r hr => ((ht d hd).2 r hr).1)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)
  simp_rw [mul_sub] at hb
  rw [sum_sub_distrib] at hb
  linarith only [hb]

lemma marked_bound : ∀ᶠ N : ℕ in atTop, incidences N ≤ (179/100:ℝ)*Y N := by
  filter_upwards [selection,mass_bound,sum_errors Erdos287CountingBv.verified,
    eventually_ge_atTop (32:ℕ)] with N hsel hmass herrors hN
  obtain ⟨T,w,ht,hu,hm⟩ := hsel
  have hc := fun d (hd : d ∈ T) => And.intro (ht d hd).1
    (fun r hr => ((ht d hd).2.2 r hr).1)
  have he : ∑ k ∈ moduli N, |progression N k-density N k| ≤ (1/100:ℝ)*Y N := by
    exact (sum_le_sum fun k _ => band_error N k (residue k)).trans
      ((herrors residue (fun k hk => residue_unit k (mem_Icc.mp hk).1)).trans_eq (by unfold Y; ring))
  have hg : 0 ≤ ∑ r ∈ marks N, g r :=
    sum_nonneg fun r hr => (g_bounds (mem_marks.mp hr).1).1.le
  calc
    incidences N ≤ _ := prime_sum_bound hN hc hu
    _ ≤ _ := discrepancy (fun d hd => ⟨(ht d hd).2.1,(ht d hd).2.2⟩)
    _ ≤ (89/50:ℝ)*Y N + (1/100:ℝ)*Y N := by
      apply add_le_add _ he
      rw [model_eq w hc]
      refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) hg) hmass
    _ = _ := by ring

lemma good_as_filter (N : ℕ) : good N =
    (((Ioc N (2*N)).filter Nat.Prime).filter (fun p =>
      N < ((p+1)/2).minFac^5 ∧ Squarefree ((p+1)/2) ∧ cardFactors ((p+1)/2) ≤ 3)) := by
  ext p
  constructor
  · intro hp
    obtain ⟨hS,hs,hc⟩ := Finset.mem_filter.mp hp
    obtain ⟨hP,hr⟩ := Finset.mem_filter.mp hS
    exact Finset.mem_filter.mpr ⟨hP,hr,hs,hc⟩
  · intro hp
    obtain ⟨hP,hr,hs,hc⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hP,hr⟩,hs,hc⟩

/-- At least one tenth of the natural N/log²N scale consists of primes with squarefree
fifth-root-rough companions having at most three prime factors. -/
theorem squarefree_three : ∀ᶠ N : ℕ in atTop,
    (1/10:ℝ)*((N:ℝ)/(Real.log N)^2) ≤
      ((((Ioc N (2*N)).filter Nat.Prime).filter (fun p =>
        N < ((p+1)/2).minFac^5 ∧ Squarefree ((p+1)/2) ∧ cardFactors ((p+1)/2) ≤ 3)).card : ℝ) := by
  filter_upwards [Erdos287RoughCount.in_open_closed_interval,squareful_bound,marked_bound,
    eventually_ge_atTop (32:ℕ)] with N hrough hsq hmarked hN
  have htotal := finite_count hN
  have hS : Y N ≤ ((S N).card : ℝ) := hrough
  have hc : (1/10:ℝ)*Y N ≤ ((good N).card : ℝ) := by linarith only [hS,htotal,hsq,hmarked]
  simpa only [Y,good_as_filter] using hc

/-- On the smaller sifted set an exact Möbius identity isolates the prime companions. -/
theorem prime_balance {N : ℕ} (hN : 4 ≤ N) :
    2 * ((((good N).filter (fun p => (m p).Prime)).card : ℕ) : ℤ) =
      (good N).card - (∑ p ∈ good N, moebius (m p)) -
      2 * ((((good N).filter (fun p => cardFactors (m p) = 3)).card : ℕ) : ℤ) := by
  have hpoint (p : ℕ) (hp : p ∈ good N) :
      2 * (if (m p).Prime then (1:ℤ) else 0) = 1 - moebius (m p) -
        2*(if cardFactors (m p)=3 then 1 else 0) := by
    obtain ⟨hS,hs,h3⟩ := mem_filter.mp hp
    have hpos := cardFactors_pos_iff_one_lt.mpr (p_spec hN (mem_filter.mp hS).1).1
    simp only [moebius_apply_of_squarefree hs,← cardFactors_eq_one_iff_prime]
    have h : cardFactors (m p) = 1 ∨ cardFactors (m p) = 2 ∨ cardFactors (m p)=3 := by omega
    rcases h with h | h | h <;> norm_num [h]
  have h := Finset.sum_congr rfl hpoint
  simp only [← mul_sum, sum_sub_distrib,Finset.sum_boole,Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact h

theorem prime_conjecture_of_bias (hb : ∀ᶠ N : ℕ in atTop,
    ((∑ p ∈ good N, moebius (m p) : ℤ):ℝ) +
    2*((((good N).filter (fun p => cardFactors (m p) = 3)).card:ℕ):ℝ) < (1/10:ℝ)*Y N) :
    type_of% @Erdos287.erdos_287.variants.prime_conjecture := by
  apply eventually_atTop.mp
  filter_upwards [squarefree_three,hb,eventually_ge_atTop (4:ℕ)] with N hc hb hN
  have hcard : (1/10:ℝ)*Y N ≤ ((good N).card : ℝ) := by
    simpa only [Y,good_as_filter] using hc
  let G := (good N).filter (fun p => (m p).Prime)
  have hi := prime_balance hN
  have hreal : 2*(G.card:ℝ) = ((good N).card:ℝ) - ((∑ p ∈ good N, moebius (m p) : ℤ):ℝ) -
        2*((((good N).filter (fun p => cardFactors (m p)=3)).card:ℕ):ℝ) := by exact_mod_cast hi
  have hG : 0 < (G.card:ℝ) := by linarith only [hcard,hb,hreal]
  obtain ⟨p,hp⟩ := card_pos.mp (show 0<G.card by exact_mod_cast hG)
  obtain ⟨hg,hm⟩ := mem_filter.mp hp
  obtain ⟨hI,hprime⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hg).1).1
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hI
  exact ⟨p,hprime,hl.le,hu,hm⟩

/-- At this finite scale all four retained companions are squarefree semiprimes. -/
theorem window_78 : good 78 = {101,109,113,137} ∧
    ∀ p : ℕ, 78 ≤ p → p ≤ 156 → p.Prime → ¬ (m p).Prime := by
  constructor
  · ext p
    have reduce : p ∈ good 78 ↔ (78 < p ∧ p ≤ 156) ∧ p.Prime ∧
        78 < ((p+1)/2).minFac^5 ∧ ((p+1)/2).primeFactorsList.Nodup ∧
        ((p+1)/2).primeFactorsList.length ≤ 3 := by
      constructor
      · intro hp
        obtain ⟨hS,hs,hc⟩ := Finset.mem_filter.mp hp
        obtain ⟨hP,hr⟩ := Finset.mem_filter.mp hS
        obtain ⟨hI,hprime⟩ := Finset.mem_filter.mp hP
        exact ⟨mem_Ioc.mp hI,hprime,hr,hs.nodup_primeFactorsList,hc⟩
      · rintro ⟨hI,hp,hr,hs,hc⟩
        have hn : (p+1)/2 ≠ 0 := by omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_Ioc.mpr hI,hp⟩,hr⟩,
          (Nat.squarefree_iff_nodup_primeFactorsList hn).mpr hs,hc⟩
    rw [reduce]
    simp only [mem_insert, mem_singleton]
    by_cases h : 78 < p ∧ p ≤ 156
    · obtain ⟨hl,hu⟩ := h
      interval_cases p <;> norm_num <;> simp only [Nat.primeFactorsList_ofNat] <;> decide
    · omega
  · intro p hl hu
    interval_cases p <;> norm_num [m]
end
end Erdos287Three
