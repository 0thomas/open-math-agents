import Erdos287LargeFactor

/-! Any fixed bound on the cofactor accounts for zero limiting proportion of
the dyadic primes. The positive lower bound persists after their deletion. -/
namespace Erdos287Factor
open Finset Filter Real
open OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R3_H1_R1 (sum_errors band_error)
open FifthRootSieve (volume volume_pos volume_limit_nat g primes mem_primes)
open scoped Classical Topology
noncomputable section

def scale (N : ℕ) := log (N:ℝ)/(N:ℝ)

lemma fixed_class (d : ℕ) (hd : 0<d) :
    Tendsto (fun N => (count N d:ℝ)*scale N) atTop (𝓝 ((d.totient:ℝ)⁻¹)) := by
  let err := fun (x k : ℕ) => |(((x.primesLE).filter (fun p => Nat.ModEq k p (k-1))).card:ℝ) -
    (x.primeCounting:ℝ)/k.totient|
  have hg := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<a)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hz := (tendsto_const_nhds (x:=(1/100:ℝ))).div_atTop Erdos287Three.log_top
  have he : Tendsto (fun N : ℕ => ((count N d:ℝ)-(P N).card/d.totient)*scale N) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hz
    filter_upwards [sum_errors Erdos287CountingBv.verified, hg.eventually_ge_atTop (d:ℝ),
      eventually_gt_atTop (1:ℕ)] with N hsum hpow hn
    have hl := log_pos (by exact_mod_cast hn : (1:ℝ)<N)
    have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have hD : d ∈ Icc 1 ⌊(N:ℝ)^a⌋₊ := mem_Icc.mpr ⟨hd,Nat.le_floor hpow⟩
    have hb := band_error N d (d-1)
    change |((((P N).filter (fun p => Nat.ModEq d p (d-1))).card:ℕ):ℝ) - (P N).card/d.totient| ≤ err (2*N) d + err N d at hb
    rw [← count_class hd] at hb
    have hs := hsum (fun k => k-1) (fun k hk => (Nat.coprime_self_sub_left (mem_Icc.mp hk).1).mpr (by simp))
    have ht := single_le_sum (f:=fun k => err (2*N) k + err N k)
      (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) hD
    have he := hb.trans (ht.trans hs)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ scale N from div_nonneg hl.le hN0.le)]
    calc _ ≤ (1/100:ℝ)*N/(log N)^2*scale N := mul_le_mul_of_nonneg_right he (div_nonneg hl.le hN0.le)
         _ = _ := by unfold scale; field_simp [hl.ne',hN0.ne']
  have h := he.add (P_limit.div_const (d.totient:ℝ))
  rw [zero_add,one_div] at h
  apply h.congr
  intro N
  unfold scale
  ring

def avoiding (N d : ℕ) (F : Finset ℕ) :=
  (P N).filter (fun p => d ∣ p+1 ∧ ∀ r ∈ F, ¬r ∣ p+1)

/-- Exact limiting density after forbidding any finite set of prime divisors. -/
lemma avoiding_limit (F : Finset ℕ) (hF : ∀ r ∈ F, r.Prime) (d : ℕ) (hd : 0<d)
    (hcop : ∀ r ∈ F, r.Coprime d) :
    Tendsto (fun N : ℕ => ((avoiding N d F).card:ℝ)*scale N) atTop
      (𝓝 (((d.totient:ℝ)⁻¹)*∏ r ∈ F, (1-g r))) := by
  induction F using Finset.induction_on generalizing d with
  | empty => simpa [avoiding,count] using fixed_class d hd
  | @insert r F hr ih =>
    have hp := hF r (mem_insert_self _ _)
    have hrd := hcop r (mem_insert_self _ _)
    have primeF : ∀ q ∈ F, q.Prime := fun q hq => hF q (mem_insert_of_mem hq)
    have copF : ∀ q ∈ F, q.Coprime d := fun q hq => hcop q (mem_insert_of_mem hq)
    have copM : ∀ q ∈ F, q.Coprime (r*d) := by
      intro q hq
      have hqr : q ≠ r := fun h => hr (h ▸ hq)
      exact ((Nat.coprime_primes (primeF q hq) hp).mpr hqr).mul_right (copF q hq)
    have h := (ih primeF d hd copF).sub (ih primeF (r*d) (Nat.mul_pos hp.pos hd) copM)
    have hu : ∀ N, (avoiding N d F).card = (avoiding N d (insert r F)).card + (avoiding N (r*d) F).card := by
      intro N
      have e1 : (avoiding N d F).filter (fun p => ¬r ∣ p+1) = avoiding N d (insert r F) := by
        ext p
        simp only [avoiding,mem_filter,forall_mem_insert]
        tauto
      have e2 : (avoiding N d F).filter (fun p => r ∣ p+1) = avoiding N (r*d) F := by
        ext p
        simp only [avoiding,mem_filter]
        constructor
        · rintro ⟨⟨hP,hdiv,havoid⟩,hrdiv⟩
          exact ⟨hP,hrd.mul_dvd_of_dvd_of_dvd hrdiv hdiv,havoid⟩
        · rintro ⟨hP,hdiv,havoid⟩
          exact ⟨⟨hP,dvd_trans (dvd_mul_left _ _) hdiv,havoid⟩,dvd_trans (dvd_mul_right _ _) hdiv⟩
      rw [← e1,← e2,add_comm]
      exact (card_filter_add_card_filter_not _).symm
    rw [prod_insert hr]
    convert h.congr (f₂:=fun N : ℕ => ((avoiding N d (insert r F)).card:ℝ)*scale N) (fun N => by
      rw [hu N,Nat.cast_add]
      ring) using 2
    rw [Nat.totient_mul hrd,Nat.cast_mul]
    simp only [g,mul_inv_rev]
    ring

def smallCofactor (K N : ℕ) := (P N).filter fun p =>
  ∃ r k : ℕ, r.Prime ∧ (N:ℝ)^c < r ∧ 0<k ∧ k≤K ∧ (p+1)/2=k*r

lemma volume_vanishes : Tendsto volume atTop (𝓝 0) := by
  apply (volume_limit_nat.div_atTop Erdos287Three.log_top).congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with N hn
  field_simp [(log_pos (by exact_mod_cast hn : (1:ℝ)<N)).ne']

/-- For every fixed K, the candidates with cofactor at most K have zero
density on the N/log N scale. -/
theorem small_cofactor_limit (K : ℕ) :
    Tendsto (fun N : ℕ => ((smallCofactor K N).card:ℝ)*scale N) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
    exact hx.trans_le (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (log_nonneg (by exact_mod_cast hN)) (by positivity)))
  intro ε hε
  obtain ⟨Z,hZ,hv⟩ := ((eventually_ge_atTop K).and
    (volume_vanishes.eventually (gt_mem_nhds (mul_pos hε (volume_pos K))))).exists
  let F := primes Z \ primes K
  have prodF : (∏ r ∈ F, (1-g r)) = volume Z/volume K := by
    apply (eq_div_iff (volume_pos K).ne').mpr
    exact prod_sdiff (FifthRootSieve.primes_mono hZ)
  have lim := avoiding_limit F (fun r hr => (mem_primes.mp (mem_sdiff.mp hr).1).2.1) 1
    (by decide) (fun q _ => Nat.coprime_one_right q)
  simp only [Nat.totient_one,Nat.cast_one,inv_one,one_mul,prodF] at lim
  have hε' := (div_lt_iff₀ (volume_pos K)).mpr hv
  have hp := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<c)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [lim.eventually (gt_mem_nhds hε'),hp.eventually_ge_atTop (Z:ℝ),
    eventually_ge_atTop (4:ℕ)] with N hav hZr hN
  have hsub : smallCofactor K N ⊆ avoiding N 1 F := by
    intro p hmem
    obtain ⟨hp0,r,k,hr,hgt,hk,hkK,he⟩ := mem_filter.mp hmem
    have hpr := (Erdos287Three.p_spec hN hp0).2.2
    change p+1=2*((p+1)/2) at hpr
    rw [he] at hpr
    refine mem_filter.mpr ⟨hp0,one_dvd _,?_⟩
    intro q hq hdiv
    obtain ⟨hqZ,hqK⟩ := mem_sdiff.mp hq
    obtain ⟨hqu,hprim,h2⟩ := mem_primes.mp hqZ
    have hqgt : K < q := lt_of_not_ge fun h => hqK (mem_primes.mpr ⟨h,hprim,h2⟩)
    rw [hpr] at hdiv
    rcases hprim.dvd_mul.mp hdiv with h | h
    · exact h2 ((Nat.prime_dvd_prime_iff_eq hprim Nat.prime_two).mp h)
    rcases hprim.dvd_mul.mp h with h | h
    · exact hqgt.not_ge ((Nat.le_of_dvd hk h).trans hkK)
    have heq := (Nat.prime_dvd_prime_iff_eq hprim hr).mp h
    have hlt : Z < r := by exact_mod_cast lt_of_le_of_lt hZr hgt
    omega
  apply lt_of_le_of_lt _ hav
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsub)
    (div_nonneg (log_nonneg (by exact_mod_cast (show 1≤N by omega))) (by positivity))

/-- The lower bound still holds with a smaller absolute constant after removing
all factorizations with cofactor at most a prescribed fixed K. -/
theorem unbounded_cofactors (K : ℕ) : ∀ᶠ N : ℕ in atTop,
    (N:ℝ)/(200*log N) ≤ ((factored N \ smallCofactor K N).card:ℝ) := by
  filter_upwards [factored_companions,(small_cofactor_limit K).eventually
    (gt_mem_nhds (show (0:ℝ)<1/200 by norm_num)),eventually_gt_atTop (1:ℕ)] with N hbig hsmall hn
  have hN : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hl := log_pos (by exact_mod_cast hn : (1:ℝ)<N)
  have h1 := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<100) hl)).mp hbig
  change ((smallCofactor K N).card:ℝ) * (log N/N) < 1/200 at hsmall
  rw [← mul_div_assoc] at hsmall
  have h2 := (div_lt_iff₀ hN).mp hsmall
  have card : (factored N).card ≤ (factored N \ smallCofactor K N).card+(smallCofactor K N).card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro p hp
    by_cases h : p ∈ smallCofactor K N
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩)
  have h3 := mul_le_mul_of_nonneg_right (by exact_mod_cast card :
    ((factored N).card:ℝ) ≤ ((factored N \ smallCofactor K N).card:ℝ)+(smallCofactor K N).card) hl.le
  apply (div_le_iff₀ (mul_pos (by norm_num) hl)).mpr
  linarith only [h1,h2,h3]

end
end Erdos287Factor

/- A further roughness condition leaves exactly prime companions and products
of two primes, and retains every genuine prime companion on large scales. -/
namespace Erdos287Factor
open Finset Filter Real
open Erdos287Three (m)
open ArithmeticFunction (liouville liouville_apply liouville_apply_mul cardFactors_apply_prime)
open scoped Classical Topology
noncomputable section

def screened (N : ℕ) := (factored N).filter (fun p =>
  ∀ d : ℕ, d.Prime → d ∣ m p → (N:ℝ)^(1/5:ℝ)<d)

lemma screened_factors {N p : ℕ} (hN : 0<N) (hp : p ∈ screened N) :
    ∃ r k : ℕ, r.Prime ∧ (k=1 ∨ k.Prime) ∧ m p=k*r := by
  obtain ⟨hf,hs⟩ := mem_filter.mp hp
  obtain ⟨_,r,k,hr,_,hkp,hkb,he⟩ := mem_filter.mp hf
  refine ⟨r,k,hr,?_,he⟩
  apply or_iff_not_imp_left.mpr
  intro hk
  by_contra hcom
  have hd := Nat.minFac_prime hk
  have hdiv : k ∣ m p := by change k ∣ (p+1)/2; exact he ▸ dvd_mul_right _ _
  have small := hs k.minFac hd (dvd_trans (Nat.minFac_dvd k) hdiv)
  have lim := Nat.minFac_sq_le_self hkp hcom
  have hN0 : (0:ℝ)<N := by exact_mod_cast hN
  have hsquare : (N:ℝ)^(2/5:ℝ) = ((N:ℝ)^(1/5:ℝ))^2 := by rw [pow_two,← rpow_add hN0]; norm_num
  have squ := pow_lt_pow_left₀ small (rpow_nonneg hN0.le _) (by decide : (2:ℕ)≠0)
  rw [← hsquare] at squ
  exact (not_lt_of_ge (by exact_mod_cast lim : (k.minFac:ℝ)^2 ≤ k)) (hkb.trans squ)

lemma all_prime_companions : ∀ᶠ N : ℕ in atTop,
    (screened N).filter (fun p => (m p).Prime) = (P N).filter (fun p => (m p).Prime) := by
  have htop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/5)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [htop.eventually_gt_atTop 2,eventually_ge_atTop (4:ℕ)] with N hpow hN
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  ext p
  constructor
  · intro hp
    obtain ⟨hs,hm⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hs).1).1,hm⟩
  · intro hp
    obtain ⟨hp0,hm⟩ := mem_filter.mp hp
    have hlo := (mem_Ioc.mp (mem_filter.mp hp0).1).1
    have he := (Erdos287Three.p_spec hN hp0).2.2
    have hh : (N:ℝ)<2*(m p:ℝ) := by exact_mod_cast (show N < 2*m p by omega)
    have hmul := mul_lt_mul_of_pos_left hpow (rpow_pos_of_pos hN0 c)
    change (N:ℝ)^c*2 < (N:ℝ)^c*((N:ℝ)^(2/5:ℝ)) at hmul
    rw [← rpow_add hN0,show c+2/5=1 by norm_num,rpow_one] at hmul
    have hgt : (N:ℝ)^c < (m p:ℝ) := by linarith
    have hkg : (1:ℝ)<(N:ℝ)^(2/5:ℝ) := lt_trans (by norm_num) hpow
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hp0,m p,1,hm,hgt,by decide,by simpa using hkg,by simp [m]⟩,?_⟩,hm⟩
    intro d hd hdiv
    rw [(Nat.prime_dvd_prime_iff_eq hd hm).mp hdiv]
    exact (rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1/5:ℝ)≤c)).trans_lt hgt

/-- All genuine prime companions in the whole dyadic interval are recovered
by a signed count on the smaller screened set. -/
theorem screened_prime_balance : ∀ᶠ N : ℕ in atTop,
    2*((((P N).filter (fun p => (m p).Prime)).card:ℕ):ℤ) =
    (screened N).card - ∑ p ∈ screened N, liouville (m p) := by
  filter_upwards [all_prime_companions,eventually_gt_atTop (0:ℕ)] with N hall hN
  have hpoint (p : ℕ) (hp : p ∈ screened N) :
      2*(if (m p).Prime then (1:ℤ) else 0)=1-liouville (m p) := by
    obtain ⟨r,k,hr,hk,he⟩ := screened_factors hN hp
    rcases hk with rfl | hk
    · simp [he,hr,liouville_apply hr.ne_zero,cardFactors_apply_prime hr]
    · have hnot : ¬(k*r).Prime := Nat.not_prime_mul hk.ne_one hr.ne_one
      simp [he,hnot,liouville_apply_mul,liouville_apply hk.ne_zero,liouville_apply hr.ne_zero,
        cardFactors_apply_prime hk,cardFactors_apply_prime hr]
  have h := Finset.sum_congr rfl hpoint
  simp only [← mul_sum,sum_sub_distrib,Finset.sum_boole,Finset.sum_const,nsmul_eq_mul,mul_one,hall] at h
  exact h

theorem prime_conjecture_of_screened_bias (hb : ∀ᶠ N : ℕ in atTop,
    (∑ p ∈ screened N, liouville (m p)) < (screened N).card) :
    type_of% @Erdos287.erdos_287.variants.prime_conjecture := by
  apply eventually_atTop.mp
  filter_upwards [screened_prime_balance,hb] with N hbal hb
  have hpos : 0 < ((P N).filter (fun p => (m p).Prime)).card := by omega
  obtain ⟨p,hp⟩ := card_pos.mp hpos
  obtain ⟨hP,hm⟩ := mem_filter.mp hp
  obtain ⟨hI,hprime⟩ := mem_filter.mp hP
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hI
  exact ⟨p,hprime,hlo.le,hhi,hm⟩

/-- The signed inequality is equivalent to the original closed-interval
statement. Only a prime starting point can be lost when the left endpoint is
opened. In that case the next interval supplies a witness in the overlap. -/
theorem screened_criterion : (type_of% @Erdos287.erdos_287.variants.prime_conjecture) ↔
    ∀ᶠ N : ℕ in atTop, (∑ p ∈ screened N, liouville (m p)) < (screened N).card := by
  refine ⟨?_,prime_conjecture_of_screened_bias⟩
  rintro ⟨N₀,h⟩
  filter_upwards [screened_prime_balance,eventually_ge_atTop (max N₀ 4)] with N hbal hn
  have hn0 := (le_max_left N₀ 4).trans hn
  have hn4 := (le_max_right N₀ 4).trans hn
  obtain ⟨p,hp,hl,hu,hm⟩ := h N hn0
  have exists_open : ∃ t ∈ P N, (m t).Prime := by
    by_cases hpn : p=N
    · subst p
      obtain ⟨t,ht,htl,htu,htm⟩ := h (N+1) (by omega)
      have upper : t ≤ 2*N := by
        obtain ⟨i,hi⟩ := hp.odd_of_ne_two (by omega)
        obtain ⟨j,hj⟩ := ht.odd_of_ne_two (by omega)
        by_contra! hgt
        have hmid : (t+1)/2=N+1 := by omega
        rw [hmid] at htm
        obtain ⟨u,hu'⟩ := htm.odd_of_ne_two (by omega)
        omega
      exact ⟨t,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,upper⟩,ht⟩,htm⟩
    · exact ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hu⟩,hp⟩,hm⟩
  obtain ⟨t,ht,htm⟩ := exists_open
  have hpos : 0 < ((P N).filter (fun v => (m v).Prime)).card := card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,htm⟩⟩
  omega

end
end Erdos287Factor
