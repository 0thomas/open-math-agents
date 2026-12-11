import Erdos287ThreeFactors
import Erdos287Brun
import Mathlib.Analysis.Normed.Group.Tannery

/-! Large prime factors of the companions of primes in a dyadic interval.
For every sufficiently large N, at least N/(100 log N) primes p in (N,2N]
have (p+1)/2 = k r, where r is prime, r > N^(3/5), and 0 < k < N^(2/5).
The logarithmic count uses Bombieri–Vinogradov, interval Brun–Titchmarsh,
and Mertens' first theorem. -/
-- Credit: @0thomas. The interval upper bound adapts ennui2342's BTSharp.bt_cum
-- using the arbitrary starting point in BTSharp.primes_AP_interval.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fb05bd55bc7374a06dca9b521e2ab90dec4a13ce/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L1132 (via LTS Wiki)


section
open Finset Filter Real BTSharp
open scoped Classical
namespace Erdos287Factor
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fb05bd55bc7374a06dca9b521e2ab90dec4a13ce/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L1132 (via LTS Wiki)
-- The real-variable estimates for the cumulative inequality apply to every lower endpoint.
theorem interval_upper (θ : ℝ) (hθ : 0 < θ) :
    ∃ S₀ : ℝ, 1 < S₀ ∧ ∀ q b : ℕ, 1 ≤ q → ∀ t : ℝ, S₀ ≤ t / q → ∀ X : ℕ,
      (((Ioc X (X + ⌊t⌋₊)).filter (fun p => p.Prime ∧ p % q = b % q)).card : ℝ) ≤ (2 + θ) * t / ((Nat.totient q : ℝ) * Real.log (t / q)) := by
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (1 / 8) (θ / 48) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact lt_min (by norm_num) (by linarith)
  have hη8 : η ≤ 1 / 8 := by rw [hη]; exact min_le_left _ _
  have hηθ : η ≤ θ / 48 := by rw [hη]; exact min_le_right _ _
  have hA : 0 < 1 / 2 - η := by linarith
  have e1 : ∀ᶠ s : ℝ in Filter.atTop, Real.log s ≤ θ / 6 * s ^ (2 * η) := by
    have := (isLittleO_log_rpow_atTop (by linarith : (0 : ℝ) < 2 * η)).def
      (by linarith : (0 : ℝ) < θ / 6)
    filter_upwards [this, Filter.eventually_ge_atTop (1 : ℝ)] with s hs hs1
    have h0 : 0 ≤ Real.log s := Real.log_nonneg hs1
    rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hs
    exact hs
  have e2 : ∀ᶠ s : ℝ in Filter.atTop, Real.log 2 ≤ η * Real.log s := by
    have := Real.tendsto_log_atTop.eventually_ge_atTop (Real.log 2 / η)
    filter_upwards [this] with s hs
    rw [div_le_iff₀ hη0] at hs; linarith
  have e3 : ∀ᶠ s : ℝ in Filter.atTop, (3 : ℝ) ≤ s ^ (1 / 2 - η) :=
    (tendsto_rpow_atTop hA).eventually_ge_atTop 3
  obtain ⟨S₁, hS₁⟩ := Filter.eventually_atTop.mp ((((e1.and e2).and e3).and
    (Filter.eventually_ge_atTop (24 / θ))).and (Filter.eventually_ge_atTop 2))
  refine ⟨max S₁ 2, by have := le_max_right S₁ 2; linarith, fun q b hq t ht X => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s, s = t / q := ⟨_, rfl⟩
  rw [← hs] at ht ⊢
  obtain ⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩ := hS₁ s (le_trans (le_max_left _ _) ht)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hs0 : 0 < s := by linarith
  have hts : t = s * q := by rw [hs]; field_simp
  have ht0 : 0 < t := by rw [hts]; positivity
  have hls : 0 < Real.log s := Real.log_pos (by linarith)
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hφq : (Nat.totient q : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  -- the level `z`
  obtain ⟨x, hx⟩ : ∃ x, x = s ^ (1 / 2 - η) := ⟨_, rfl⟩
  rw [← hx] at f3
  obtain ⟨z, hz⟩ : ∃ z, z = ⌊x⌋₊ := ⟨_, rfl⟩
  have hz3 : (3 : ℝ) ≤ z := by
    have := Nat.le_floor (show ((3 : ℕ) : ℝ) ≤ x by norm_num; linarith)
    rw [hz]; exact_mod_cast this
  have hz2 : 2 ≤ z := by exact_mod_cast (show (2 : ℝ) ≤ z by linarith)
  have hzx : (z : ℝ) ≤ x := by rw [hz]; exact Nat.floor_le (by linarith)
  have hxz : x / 2 ≤ z := by
    have := Nat.lt_floor_add_one x
    rw [hz]; linarith
  have hlz : (1 / 2 - 2 * η) * Real.log s ≤ Real.log z := by
    have h1 : Real.log (x / 2) ≤ Real.log z := Real.log_le_log (by linarith) hxz
    rw [Real.log_div (by linarith) (by norm_num), hx, Real.log_rpow hs0] at h1
    nlinarith
  -- the sieve bound
  have hBT := primes_AP_interval X ⌊t⌋₊ q b z hq hz2
  have hdivs : ((⌊t⌋₊ / q : ℕ) : ℝ) ≤ s := by
    calc ((⌊t⌋₊ / q : ℕ) : ℝ) ≤ (⌊t⌋₊ : ℝ) / q := Nat.cast_div_le
      _ ≤ t / q := by gcongr; exact Nat.floor_le ht0.le
      _ = s := hs.symm
  have hz2x : (z : ℝ) ^ 2 ≤ s ^ (1 - 2 * η) := by
    calc (z : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hzx 2
      _ = s ^ (1 - 2 * η) := by
        rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num; ring_nf
  have hzz : (z : ℝ) ≤ (z : ℝ) ^ 2 := by nlinarith
  have hsmall : (z : ℝ) + (z : ℝ) ^ 2 ≤ θ / 3 * s / Real.log s := by
    have hss : s ^ (1 - 2 * η) * s ^ (2 * η) = s := by
      rw [← Real.rpow_add hs0]; simp
    have h1 : 2 * s ^ (1 - 2 * η) * Real.log s ≤ θ / 3 * s := by
      calc 2 * s ^ (1 - 2 * η) * Real.log s ≤ 2 * s ^ (1 - 2 * η) * (θ / 6 * s ^ (2 * η)) :=
            mul_le_mul_of_nonneg_left f1 (by positivity)
        _ = θ / 3 * (s ^ (1 - 2 * η) * s ^ (2 * η)) := by ring
        _ = θ / 3 * s := by rw [hss]
    rw [le_div_iff₀ hls]
    nlinarith
  have := bt_core θ η s q (Nat.totient q) (Real.log z) (Real.log s) ((⌊t⌋₊ / q : ℕ) : ℝ) z hθ
    hη0 hη8 hηθ f4 f5 hls hφ hφq hlz hdivs (Nat.cast_nonneg _) hsmall
  refine (hBT.trans this).trans (le_of_eq ?_)
  rw [hts]
end Erdos287Factor
end

/- Logarithmic mass of distinct prime divisors and the higher-power error. -/
namespace Erdos287Factor
open Finset Filter Real
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime)
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section

abbrev P := Erdos287Three.P
def primesTo (x : ℝ) := (Ioc 0 ⌊x⌋₊).filter Nat.Prime
def model (x : ℝ) := ∑ p ∈ primesTo x, log p / ((p:ℝ)-1)
def count (N d : ℕ) := ((P N).filter (fun p => d ∣ p+1)).card
def extra (d : ℕ) : ℝ := if d.Prime then 0 else vonMangoldt d / d

theorem model_error : ∃ C : ℝ, 0 < C ∧ ∀ x ≥ (1:ℝ), |model x - log x| ≤ C := by
  obtain ⟨B,hB,h⟩ := Mertens.E₁p.bounded
  have hE : 0 ≤ Mertens.E₁ := tsum_nonneg Mertens.E₁.summand_nonneg
  refine ⟨B+Mertens.E₁,by linarith,?_⟩
  intro x hx
  have he : model x = (∑ p ∈ primesTo x, log p/(p:ℝ)) +
      ∑ p ∈ primesTo x, log p/((p:ℝ)*(p-1)) := by
    rw [model, ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have hp' : (1:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
    field_simp [show (p:ℝ) ≠ 0 by linarith, show (p:ℝ)-1 ≠ 0 by linarith]
    ring
  have hC : (∑ p ∈ primesTo x, log p/((p:ℝ)*(p-1))) ≤ Mertens.E₁ := by
    unfold primesTo
    rw [sum_filter]
    exact Mertens.E₁.summable.sum_le_tsum _ (fun n _ => Mertens.E₁.summand_nonneg n)
  have hC0 : 0 ≤ ∑ p ∈ primesTo x, log p/((p:ℝ)*(p-1)) := by
    apply sum_nonneg
    intro p hp
    have hp' : (1:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
    exact div_nonneg (log_nonneg hp'.le) (mul_nonneg (by positivity) (by linarith))
  have ht := abs_le.mp (h x hx)
  change -B ≤ (∑ p ∈ primesTo x, log p/(p:ℝ)) - log x ∧ (∑ p ∈ primesTo x, log p/(p:ℝ)) - log x ≤ B at ht
  rw [he, abs_le]
  constructor <;> linarith [ht.1,ht.2]

theorem model_limit (a : ℝ) (ha : 0 < a) :
    Tendsto (fun N : ℕ => model ((N:ℝ)^a) / log N) atTop (𝓝 a) := by
  obtain ⟨C,hC,h⟩ := model_error
  have h0 := (tendsto_const_nhds (x := C)).div_atTop Erdos287Three.log_top
  have hn := (tendsto_const_nhds (x := -C)).div_atTop Erdos287Three.log_top
  have hlim : Tendsto (fun N : ℕ => (model ((N:ℝ)^a) - log ((N:ℝ)^a)) / log N) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hn h0 <;>
      filter_upwards [eventually_gt_atTop (1:ℕ)] with N hN
    all_goals
      have hN' : (1:ℝ) < N := by exact_mod_cast hN
      have hs := abs_le.mp (h _ (one_le_rpow hN'.le ha.le))
    · exact div_le_div_of_nonneg_right hs.1 (log_nonneg hN'.le)
    · exact div_le_div_of_nonneg_right hs.2 (log_nonneg hN'.le)
  have hh := hlim.add (tendsto_const_nhds (x:=a))
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with N hN
  have hN' : (1:ℝ) < N := by exact_mod_cast hN
  change (model _ - log ((N:ℝ)^a))/log N + a = _
  rw [log_rpow (by linarith : 0 < (N:ℝ))]
  field_simp [(log_pos hN').ne']
  ring

lemma extra_nonneg (d : ℕ) : 0 ≤ extra d := by
  unfold extra
  split_ifs
  · rfl
  · exact div_nonneg vonMangoldt_nonneg (by positivity)

theorem extra_summable : Summable extra := by
  apply summable_of_sum_range_le extra_nonneg (c := Mertens.E₁)
  intro n
  let k := max n 1
  have hk : 1 ≤ k := le_max_right _ _
  have h := Mertens.E₁Λ.le_E₁p_add_E₁ (x := (k:ℝ)) (by exact_mod_cast hk)
  simp only [Mertens.E₁Λ,Mertens.E₁p,Nat.floor_natCast] at h
  have he : (∑ d ∈ Ioc 0 k, extra d) +
      ∑ p ∈ (Ioc 0 k).filter Nat.Prime, log p/(p:ℝ) = ∑ d ∈ Ioc 0 k, vonMangoldt d/d := by
    rw [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    by_cases hd : d.Prime <;> simp [extra,hd,vonMangoldt_apply_prime]
  calc
    (∑ d ∈ range n, extra d) ≤ ∑ d ∈ Icc 0 k, extra d := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro d hd
        exact mem_Icc.mpr ⟨Nat.zero_le _, (mem_range.mp hd).le.trans (le_max_left _ _)⟩
      · exact fun d _ _ => extra_nonneg d
    _ = ∑ d ∈ Ioc 0 k, extra d := by
      rw [← add_sum_Ioc_eq_sum_Icc (Nat.zero_le k)]
      simp [extra]
    _ ≤ _ := by linarith only [h,he]

theorem P_limit : Tendsto (fun N : ℕ => (P N).card * log (N:ℝ) / N) atTop (𝓝 1) := by
  have h := Erdos287Three.halfP_limit.const_mul 2
  convert h using 1
  · ext N; ring
  · norm_num

theorem count_limit (d : ℕ) : Tendsto (fun N : ℕ => (count N d:ℝ)/N) atTop (𝓝 0) := by
  have hp := P_limit.div_atTop Erdos287Three.log_top
  have hP : Tendsto (fun N : ℕ => ((P N).card:ℝ)/N) atTop (𝓝 0) := by
    apply hp.congr'
    filter_upwards [eventually_gt_atTop (1:ℕ)] with N hn
    have hl := log_pos (by exact_mod_cast hn : (1:ℝ)<N)
    field_simp [hl.ne',show (N:ℝ) ≠ 0 by positivity]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hP
  · exact Eventually.of_forall (fun N => by positivity)
  · apply Eventually.of_forall
    intro N
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (show count N d ≤ (P N).card from card_filter_le _ _)

lemma count_le (N d : ℕ) : (count N d:ℝ) ≤ ((2*N+1:ℕ):ℝ)/d := by
  let B := (Ioc 0 (2*N+1)).filter (fun n => d∣n)
  have h : count N d ≤ B.card := by
    apply card_le_card_of_injOn (fun p => p+1)
    · intro p hp
      obtain ⟨hp0, hdiv⟩ := mem_filter.mp hp
      have hu := (mem_Ioc.mp (mem_filter.mp hp0).1).2
      change p+1 ∈ (Ioc 0 (2*N+1)).filter (fun n => d∣n)
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hdiv⟩
    · intro p hp q hq he; simpa using he
  have hb : B.card = (2*N+1)/d := Nat.Ioc_filter_dvd_card_eq_div _ _
  exact (show (count N d:ℝ) ≤ (B.card:ℝ) by exact_mod_cast h).trans (hb ▸ Nat.cast_div_le)

/-- Prime powers of exponent at least two carry negligible logarithmic mass
across the dyadic prime set. -/
theorem powers_negligible : Tendsto (fun N : ℕ => ∑' d : ℕ,
    (if d.Prime then 0 else vonMangoldt d) * ((count N d:ℝ)/N)) atTop (𝓝 0) := by
  let term := fun (N d : ℕ) => (if d.Prime then 0 else vonMangoldt d) * ((count N d:ℝ)/N)
  have hS : Summable (fun d => 3 * extra d) := extra_summable.mul_left 3
  have hab (d : ℕ) : Tendsto (fun N => term N d) atTop (𝓝 0) := by
    simpa [term] using (count_limit d).const_mul (if d.Prime then 0 else vonMangoldt d)
  have hB : ∀ᶠ N : ℕ in atTop, ∀ d, ‖term N d‖ ≤ 3 * extra d := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N hn
    intro d
    by_cases hd : d.Prime
    · simp [extra,term,hd]
    · simp only [term,extra,if_neg hd,Real.norm_eq_abs]
      rw [abs_of_nonneg (mul_nonneg vonMangoldt_nonneg (by positivity))]
      by_cases hz : d = 0
      · simp [hz]
      have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
      have hd' : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
      have hc := count_le N d
      push_cast at hc
      have hc' : (count N d:ℝ)/N ≤ 3/d := by
        rw [div_le_div_iff₀ hn' hd']
        have ht := (le_div_iff₀ hd').mp hc
        linarith [show (1:ℝ) ≤ N by exact_mod_cast hn]
      calc _ ≤ vonMangoldt d * (3/d) := mul_le_mul_of_nonneg_left hc' vonMangoldt_nonneg
           _ = _ := by ring
  simpa [term] using (tendsto_tsum_of_dominated_convergence (g := fun _ => (0:ℝ)) hS hab hB)

end
end Erdos287Factor

/- Contribution of small prime divisors by Bombieri–Vinogradov, and of
intermediate prime divisors by the interval form of Brun–Titchmarsh. -/
namespace Erdos287Factor
open Finset Filter Real
open OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R3_H1_R1 (sum_errors band_error)
open scoped Classical Topology
noncomputable section

abbrev a : ℝ := 999/2000
def primesAt (N : ℕ) (u : ℝ) := primesTo ((N:ℝ)^u)
def mass (N : ℕ) (S : Finset ℕ) := ∑ d ∈ S, log d * (count N d:ℝ)

lemma div_iff {d p : ℕ} (hd : 0 < d) : d ∣ p+1 ↔ Nat.ModEq d p (d-1) := by
  have h0 : Nat.ModEq d (d-1+1) 0 := Nat.modEq_zero_iff_dvd.mpr (by simp [Nat.sub_add_cancel hd])
  exact ⟨fun h => Nat.ModEq.add_right_cancel' 1 ((Nat.modEq_zero_iff_dvd.mpr h).trans h0.symm),
    fun h => Nat.modEq_zero_iff_dvd.mp ((h.add_right 1).trans h0)⟩

lemma count_class {N d : ℕ} (hd : 0 < d) : count N d = ((P N).filter (fun p => Nat.ModEq d p (d-1))).card := by
  unfold count
  congr 1
  ext p
  simp only [mem_filter, div_iff hd]

lemma prime_props {N d : ℕ} {u : ℝ} (hd : d ∈ primesAt N u) :
    d.Prime ∧ (d:ℝ) ≤ (N:ℝ)^u := by
  obtain ⟨hm,hp⟩ := mem_filter.mp hd
  exact ⟨hp, (show (d:ℝ) ≤ (⌊(N:ℝ)^u⌋₊:ℝ) by exact_mod_cast (mem_Ioc.mp hm).2).trans
    (Nat.floor_le (rpow_nonneg (by positivity) _))⟩

lemma primes_mono {N : ℕ} (hn : 1 ≤ N) {s t : ℝ} (hst : s ≤ t) : primesAt N s ⊆ primesAt N t := by
  intro d hd
  obtain ⟨hm,hp⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1,(mem_Ioc.mp hm).2.trans
    (Nat.floor_mono (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ N) hst))⟩,hp⟩

theorem small_bound : ∀ᶠ N : ℕ in atTop, mass N (primesAt N a) / N ≤ 501/1000 := by
  have hlim := (P_limit.mul (model_limit a (by norm_num))).add
    ((tendsto_const_nhds (x:=(1/100:ℝ))).div_atTop Erdos287Three.log_top)
  have hnum : 1 * a + 0 < (501/1000:ℝ) := by norm_num
  filter_upwards [hlim.eventually (gt_mem_nhds hnum), sum_errors Erdos287CountingBv.verified,
    eventually_gt_atTop (1:ℕ)] with N hm hsum hN
  let D := Icc 1 ⌊(N:ℝ)^a⌋₊
  let S := primesAt N a
  let err := fun (x d : ℕ) => |(((x.primesLE).filter (fun p => Nat.ModEq d p (d-1))).card:ℝ) -
    (x.primeCounting:ℝ)/d.totient|
  let E := fun d => err (2*N) d + err N d
  have hN' : (1:ℝ) < N := by exact_mod_cast hN
  have hl := log_pos hN'
  have sub : S ⊆ D := fun d hd => (mem_filter.mp hd).1
  have hes := hsum (fun d => d-1) (fun d hd => (Nat.coprime_self_sub_left (mem_Icc.mp hd).1).mpr (by simp))
  change ∑ d ∈ D, E d ≤ (1:ℝ)/100*N/(log N)^2 at hes
  have hp (d : ℕ) (hd : d ∈ S) : log d*(count N d:ℝ) ≤
      (P N).card * (log d/((d:ℝ)-1)) + log N * E d := by
    obtain ⟨hprime,hdr⟩ := prime_props hd
    have he := band_error N d (d-1)
    change |((((P N).filter (fun p => Nat.ModEq d p (d-1))).card:ℕ):ℝ) - (P N).card/d.totient| ≤ E d at he
    rw [← count_class hprime.pos] at he
    have hd' : (1:ℝ) < d := by exact_mod_cast hprime.one_lt
    have hdφ : (d.totient:ℝ) = (d:ℝ)-1 := by rw [Nat.totient_prime hprime, Nat.cast_sub hprime.one_le]; norm_num
    have hdn : (d:ℝ) ≤ N := hdr.trans (rpow_le_self_of_one_le hN'.le (by norm_num : a ≤ 1))
    have he0 : 0 ≤ E d := (abs_nonneg _).trans he
    have hb : (count N d:ℝ) ≤ (P N).card / ((d:ℝ)-1) + E d := by
      rw [hdφ] at he; linarith only [(abs_le.mp he).2]
    calc _ ≤ log d * ((P N).card / ((d:ℝ)-1) + E d) := mul_le_mul_of_nonneg_left hb (log_nonneg hd'.le)
         _ ≤ _ := by rw [mul_add]; have he' := mul_le_mul_of_nonneg_right (log_le_log (by linarith) hdn) he0; linarith only [he', show log d*((P N).card / ((d:ℝ)-1)) = (P N).card*(log d/((d:ℝ)-1)) by ring]
  have hu : mass N S ≤ (P N).card * model ((N:ℝ)^a) + log N * ((1:ℝ)/100*N/(log N)^2) := by
    calc
      _ ≤ ∑ d ∈ S, ((P N).card*(log d/((d:ℝ)-1)) + log N*E d) := sum_le_sum hp
      _ = (P N).card * model ((N:ℝ)^a) + log N * ∑ d ∈ S, E d := by rw [sum_add_distrib,← mul_sum,← mul_sum]; rfl
      _ ≤ _ := by
        gcongr
        exact (sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))).trans hes
  apply le_trans (div_le_div_of_nonneg_right hu (by positivity))
  change (P N).card * log (N:ℝ) / N * (model ((N:ℝ)^a) / log N) + (1/100:ℝ) / log N < _ at hm
  convert hm.le using 1
  field_simp [hl.ne',show (N:ℝ) ≠ 0 by positivity]

lemma band_model_limit (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) :
    Tendsto (fun N : ℕ => (∑ p ∈ primesAt N t \ primesAt N s, log p/((p:ℝ)-1)) / log N)
      atTop (𝓝 (t-s)) := by
  have hh := (model_limit t (hs.trans_le hst)).sub (model_limit s hs)
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hn
  rw [← sub_div, sum_sdiff_eq_sub (primes_mono hn hst)]
  rfl

/-- Upper bound for the logarithmic mass contributed by a fixed band of prime divisors. -/
theorem medium_bound (s t B : ℝ) (hs : 0 < s) (hst : s ≤ t) (ht : t < 1)
    (hB : (101/50:ℝ)/(1-t)*(t-s) < B) : ∀ᶠ N : ℕ in atTop,
    mass N (primesAt N t \ primesAt N s) / N ≤ B := by
  obtain ⟨S₀,_,hbt⟩ := interval_upper (1/50) (by norm_num)
  have hp := (tendsto_rpow_atTop (sub_pos.mpr ht)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hl := (band_model_limit s t hs hst).const_mul ((101/50:ℝ)/(1-t))
  filter_upwards [hp.eventually_ge_atTop S₀, hl.eventually (gt_mem_nhds hB),
    eventually_gt_atTop (1:ℕ)] with N hn hm hN
  have hN' : (1:ℝ) < N := by exact_mod_cast hN
  have hN0 : 0 < (N:ℝ) := by positivity
  have hlN := log_pos hN'
  let R := primesAt N t \ primesAt N s
  have each (r : ℕ) (hr : r ∈ R) : log r * (count N r:ℝ) ≤
      ((101/50:ℝ)*N/((1-t)*log N)) * (log r/((r:ℝ)-1)) := by
    obtain ⟨hrp,hrle⟩ := prime_props (mem_sdiff.mp hr).1
    have hr' : (1:ℝ) < r := by exact_mod_cast hrp.one_lt
    have hd : (N:ℝ)^(1-t) ≤ (N:ℝ)/r := by
      apply (le_div_iff₀ (by linarith : 0<(r:ℝ))).mpr
      calc _ ≤ (N:ℝ)^(1-t) * (N:ℝ)^t := mul_le_mul_of_nonneg_left hrle (rpow_nonneg hN0.le _)
           _ = _ := by rw [← rpow_add hN0]; simp
    have hlog := log_le_log (rpow_pos_of_pos hN0 (1-t)) hd
    rw [log_rpow hN0] at hlog
    have hbt' := hbt r (r-1) hrp.one_le N (hn.trans hd) N
    rw [Nat.floor_natCast,show N+N = 2*N by omega] at hbt'
    have hc : count N r = ((Ioc N (2*N)).filter (fun p => p.Prime ∧ p % r = (r-1) % r)).card := by
      rw [count_class hrp.pos]
      change (((Ioc N (2*N)).filter Nat.Prime).filter _).card = _
      rw [filter_filter]
      rfl
    rw [←hc, Nat.totient_prime hrp, Nat.cast_sub hrp.one_le, Nat.cast_one, show (2+1/50:ℝ)=101/50 by norm_num] at hbt'
    have hden : 0 < ((r:ℝ)-1)*((1-t)*log N) := mul_pos (by linarith) (mul_pos (sub_pos.mpr ht) hlN)
    have hb : (count N r:ℝ) ≤ (101/50:ℝ)*N/(((r:ℝ)-1)*((1-t)*log N)) :=
      hbt'.trans (div_le_div_of_nonneg_left (by positivity) hden (mul_le_mul_of_nonneg_left hlog (by linarith)))
    calc _ ≤ log r * _ := mul_le_mul_of_nonneg_left hb (log_nonneg hr'.le)
         _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
  have hu : mass N R ≤ ((101/50:ℝ)*N/((1-t)*log N)) * ∑ r ∈ R, log r/((r:ℝ)-1) :=
    (sum_le_sum each).trans_eq (mul_sum _ _ _).symm
  apply le_trans (div_le_div_of_nonneg_right hu hN0.le)
  change (101/50:ℝ)/(1-t) * ((∑ r ∈ R, log r/((r:ℝ)-1)) / log N) < B at hm
  convert hm.le using 1
  field_simp [hN0.ne',hlN.ne',(sub_pos.mpr ht).ne']

end
end Erdos287Factor

/- A positive fraction of the primes in a dyadic interval have a companion
with a prime divisor greater than the three-fifths power of the scale. -/
namespace Erdos287Factor
open Finset Filter Real
open ArithmeticFunction (vonMangoldt vonMangoldt_sum vonMangoldt_nonneg vonMangoldt_apply_prime)
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section

abbrev b : ℝ := 11/20
abbrev c : ℝ := 3/5
def possible (N : ℕ) := Icc 1 (2*N+1)
def powerWeight (d : ℕ) : ℝ := if d.Prime then 0 else vonMangoldt d
def powerMass (N : ℕ) := ∑ d ∈ possible N, powerWeight d * (count N d:ℝ)
def good (N : ℕ) := (P N).filter fun p => ∃ r : ℕ, r.Prime ∧ (N:ℝ)^c < r ∧ r ∣ p+1

lemma span {p d N : ℕ} (hp : p ∈ P N) (hd : d ∣ p+1) : d ∈ possible N := by
  have upper := (mem_Ioc.mp (mem_filter.mp hp).1).2
  exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans (by omega)⟩

lemma power_limit : Tendsto (fun N : ℕ => powerMass N / N) atTop (𝓝 0) := by
  apply powers_negligible.congr
  intro N
  rw [tsum_eq_sum (s:=possible N)]
  · unfold powerMass
    rw [sum_div]
    exact sum_congr rfl fun d _ => by unfold powerWeight; ring
  · intro d hd
    have hc : count N d = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp0, hdiv⟩ := mem_filter.mp hp
      exact hd (span hp0 hdiv)
    simp [hc]

lemma exchange (N : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) :
    ∑ d ∈ S, w d * (count N d:ℝ) = ∑ p ∈ P N, ∑ d ∈ S, if d ∣ p+1 then w d else 0 := by
  rw [sum_comm (s:=P N)]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter]
  simp [count, mul_comm]

lemma powerWeight_nonneg (d : ℕ) : 0 ≤ powerWeight d := by
  unfold powerWeight
  split_ifs <;> first | rfl | exact vonMangoldt_nonneg

lemma logWeight_nonneg (d : ℕ) : 0 ≤ log (d:ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | h
  · simp
  · exact log_nonneg (by exact_mod_cast h)

lemma divisor_estimate {N p : ℕ} (hp : p ∈ P N) :
    log ((p+1:ℕ):ℝ) ≤
      (∑ d ∈ primesAt N c, if d ∣ p+1 then log (d:ℝ) else 0) +
      (∑ d ∈ possible N, if d ∣ p+1 then powerWeight d else 0) +
      (if p ∈ good N then log ((2*N+1:ℕ):ℝ) else 0) := by
  let U := (p+1).divisors
  by_cases hg : p ∈ good N
  · rw [if_pos hg]
    have hn := (mem_Ioc.mp (mem_filter.mp hp).1).2
    have hl := log_le_log (by positivity : 0<((p+1:ℕ):ℝ))
      (show ((p+1:ℕ):ℝ) ≤ ((2*N+1:ℕ):ℝ) by exact_mod_cast Nat.add_le_add_right hn 1)
    exact le_trans hl (le_add_of_nonneg_left (add_nonneg
      (sum_nonneg fun d _ => by split_ifs <;> first | exact logWeight_nonneg d | rfl)
      (sum_nonneg fun d _ => by split_ifs <;> first | exact powerWeight_nonneg d | rfl)))
  · rw [if_neg hg,add_zero,← vonMangoldt_sum]
    change ∑ d ∈ U, vonMangoldt d ≤ _
    rw [← sum_filter_add_sum_filter_not U Nat.Prime]
    apply add_le_add
    · have hsub : U.filter Nat.Prime ⊆ (primesAt N c).filter (fun d => d ∣ p+1) := by
        intro d hd
        obtain ⟨hU,hp'⟩ := mem_filter.mp hd
        have hdiv := (Nat.mem_divisors.mp hU).1
        have hle : (d:ℝ) ≤ (N:ℝ)^c := le_of_not_gt fun h =>
          hg (mem_filter.mpr ⟨hp,d,hp',h,hdiv⟩)
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp'.pos,Nat.le_floor hle⟩,hp'⟩,hdiv⟩
      rw [← sum_filter]
      calc _ = ∑ d ∈ U.filter Nat.Prime, log (d:ℝ) :=
               sum_congr rfl fun d hd => vonMangoldt_apply_prime (mem_filter.mp hd).2
           _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => logWeight_nonneg d
    · have hsub : U.filter (fun d => ¬d.Prime) ⊆ (possible N).filter (fun d => d ∣ p+1) := by
        intro d hd
        have hdiv := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
        exact mem_filter.mpr ⟨span hp hdiv,hdiv⟩
      rw [← sum_filter]
      calc _ = ∑ d ∈ U.filter (fun d => ¬d.Prime), powerWeight d :=
               sum_congr rfl fun d hd => by simp [powerWeight,(mem_filter.mp hd).2]
           _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => powerWeight_nonneg d

lemma total_bound {N : ℕ} (hN : 0<N) :
    (P N).card * log (N:ℝ) ≤ mass N (primesAt N c) + powerMass N + (good N).card * log ((2*N+1:ℕ):ℝ) := by
  calc
    _ = ∑ _p ∈ P N, log (N:ℝ) := by simp
    _ ≤ ∑ p ∈ P N, log ((p+1:ℕ):ℝ) := sum_le_sum fun p hp =>
      log_le_log (by exact_mod_cast hN) (by exact_mod_cast (show N ≤ p+1 by have := (mem_Ioc.mp (mem_filter.mp hp).1).1; omega))
    _ ≤ _ := (sum_le_sum fun p hp => divisor_estimate hp).trans_eq (by
      rw [sum_add_distrib, sum_add_distrib, mass, powerMass, exchange, exchange, ← sum_filter]
      have hsub : (P N).filter (fun p => p ∈ good N) = good N := filter_mem_eq_inter.trans
        (inter_eq_right.mpr (filter_subset _ _))
      rw [hsub]
      simp)

lemma split_mass {N : ℕ} (hn : 1 ≤ N) : mass N (primesAt N c) =
    mass N (primesAt N a) + mass N (primesAt N b \ primesAt N a) + mass N (primesAt N c \ primesAt N b) := by
  unfold mass
  rw [sum_sdiff_eq_sub (primes_mono hn (show a ≤ b by norm_num)),
    sum_sdiff_eq_sub (primes_mono hn (show b ≤ c by norm_num))]
  ring

lemma log_top_endpoint {N : ℕ} (hn : 9 ≤ N) :
    log ((2*N+1:ℕ):ℝ) ≤ (3/2:ℝ)*log N := by
  have h9 := log_le_log (by norm_num : (0:ℝ)<9) (by exact_mod_cast hn : (9:ℝ)≤N)
  have he : log (9:ℝ) = 2*log 3 := by rw [show (9:ℝ) = 3^2 by norm_num,log_pow]; norm_num
  have hu : ((2*N+1:ℕ):ℝ) ≤ 3*(N:ℝ) := by push_cast; linarith [show (9:ℝ)≤N by exact_mod_cast hn]
  have hl := log_le_log (by positivity : 0<((2*N+1:ℕ):ℝ)) hu
  rw [log_mul (by norm_num) (by exact_mod_cast (show N ≠ 0 by omega))] at hl
  linarith

theorem large_divisor_count : ∀ᶠ N : ℕ in atTop, (N:ℝ)/(100*log N) ≤ (good N).card := by
  filter_upwards [P_limit.eventually (lt_mem_nhds (show (999:ℝ)/1000 < 1 by norm_num)),
    power_limit.eventually (gt_mem_nhds (show (0:ℝ)<1/1000 by norm_num)), small_bound,
    medium_bound a b (227/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    medium_bound b c (253/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    eventually_ge_atTop (9:ℕ)] with N hp hpow ha hb hc hn
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hl : 0<log (N:ℝ) := log_pos (by exact_mod_cast (show 1<N by omega))
  have h1 := (lt_div_iff₀ hN0).mp hp
  have h2 := (div_lt_iff₀ hN0).mp hpow
  have h3 := (div_le_iff₀ hN0).mp ha
  have h4 := (div_le_iff₀ hN0).mp hb
  have h5 := (div_le_iff₀ hN0).mp hc
  have total := total_bound (show 0<N by omega)
  rw [split_mass (by omega)] at total
  have last := mul_le_mul_of_nonneg_left (log_top_endpoint hn) (by positivity : 0≤((good N).card:ℝ))
  apply (div_le_iff₀ (mul_pos (by norm_num) hl)).mpr
  linarith only [h1,h2,h3,h4,h5,total,last,hN0]

def factored (N : ℕ) := ((Ioc N (2*N)).filter Nat.Prime).filter fun p =>
  ∃ r k : ℕ, r.Prime ∧ (N:ℝ)^(3/5:ℝ)<r ∧ 0<k ∧ (k:ℝ)<(N:ℝ)^(2/5:ℝ) ∧ (p+1)/2=k*r

/-- On every sufficiently large dyadic scale, many actual primes have a
companion that is a prime times a positive cofactor less than N^(2/5). -/
theorem factored_companions : ∀ᶠ N : ℕ in atTop, (N:ℝ)/(100*log N) ≤ (factored N).card := by
  have hp := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<c)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [large_divisor_count,hp.eventually_gt_atTop 2,eventually_ge_atTop (3:ℕ)] with N hc hrN hN
  apply hc.trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hgood
  obtain ⟨hpP,r,hr,hrgt,hd⟩ := mem_filter.mp hgood
  obtain ⟨hwi,hp'⟩ := mem_filter.mp hpP
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hwi
  obtain ⟨j,hj⟩ := hp'.odd_of_ne_two (by omega)
  have he : p+1 = 2*((p+1)/2) := by omega
  have hr2 : (2:ℕ)<r := by exact_mod_cast lt_trans hrN hrgt
  rw [he] at hd
  have hdm : r ∣ (p+1)/2 := (hr.dvd_mul.mp hd).resolve_left fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega
  obtain ⟨k,hk⟩ := hdm
  have hkpos : 0 < k := by
    by_contra! h
    have hz : k=0 := by omega
    rw [hz,Nat.mul_zero] at hk
    omega
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hproduct : (N:ℝ)^(2/5:ℝ)*(N:ℝ)^c = N := by rw [← rpow_add hN0]; norm_num [c]
  have hku : k*r ≤ N := by rw [Nat.mul_comm,← hk]; omega
  have hks : (k:ℝ)<(N:ℝ)^(2/5:ℝ) := by
    by_contra! h
    have hlt : (N:ℝ) < (k:ℝ)*r := calc
      _ = (N:ℝ)^(2/5:ℝ)*(N:ℝ)^c := hproduct.symm
      _ < (N:ℝ)^(2/5:ℝ)*r := mul_lt_mul_of_pos_left hrgt (rpow_pos_of_pos hN0 _)
      _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
    exact (not_lt_of_ge (by exact_mod_cast hku : (k:ℝ)*r ≤ N)) hlt
  exact mem_filter.mpr ⟨hpP,r,k,hr,hrgt,hkpos,hks,hk.trans (Nat.mul_comm _ _)⟩

end
end Erdos287Factor
