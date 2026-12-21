import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R3
import Mathlib
/-!
# Separating a signed fifth-root sifted correlation
Credit: @0thomas

Set n = 2m-1. Split the exact divisor formula for Λ(n)/log n at N^0.49.
In the short part use a reference density a log m / log² N. The extra
1/1000 in the signed mass pays for replacing the scalar sum by this weight.
Only composite n can give a nonzero long term for positive cutoffs. The
prime powers lost by replacing the prime indicator are paid for using ψ−θ.

H1 concerns unshifted prime factors. H2 is a scalar Euler product estimate,
H3 a distribution estimate for products of primes, and H4 a complementary
Möbius correlation.
The use of complementary divisors was inspired by @joewandy's split of
the corresponding unsigned triple sum.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/027a483f46d5e059f02e8fb9ab9b10024e0fbd25/reductions/Erdos287.erdos_287.variants.prime_conjecture.R3.H2.R1.lean (via LTS Wiki)
open ArithmeticFunction Finset Filter
open scoped ArithmeticFunction

namespace OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R3_H3_R1

/-- Signed logarithmic mass before the test on the shift. -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in atTop,
    (∑ m ∈ (Ioc (N/2) N).filter (fun m => N < m.minFac^5),
      ((liouville m : ℝ)+1/1000) * Real.log m) ≤ (3/25 : ℝ) * N

/-- Uniform evaluation of the odd scalar density with a small relative error. -/
def H2 : Prop :=
    ∃ a : ℝ, a ∈ Set.Icc (0:ℝ) (133/100) ∧ ∀ᶠ N : ℕ in atTop,
      let D := ⌊(N : ℝ)^(49/100 : ℝ)⌋₊
      ∀ m ∈ Ioc (N/2) N, let n := 2*m-1
        |(∑ d ∈ (Icc 1 D).filter Odd,
          (moebius d : ℝ) * (Real.log ((n : ℝ) / d) / d.totient)) / Real.log n -
          a / (Real.log N)^2 * Real.log m| ≤ 1/1000 * (a / (Real.log N)^2 * Real.log m)

/-- Distribution of the signed products in the inverse-of-two classes. -/
def H3 : Prop :=
  ∀ᶠ N : ℕ in atTop,
    let T := (Ioc (N/2) N).filter (fun m => N < m.minFac^5)
    let D := ⌊(N:ℝ)^(49/100:ℝ)⌋₊
    (∑ q ∈ (Icc 1 D).filter Odd, |∑ m ∈ T,
      (liouville m : ℝ) * ((if q ∣ 2*m-1 then (1:ℝ) else 0) - 1/q.totient) *
        (Real.log (((2*m-1:ℕ):ℝ)/q) / Real.log ↑(2*m-1:ℕ))|) ≤
      (1/100 : ℝ) * (N / (Real.log N)^2)

/-- The complementary sum is supported on composites, since log 1 = 0. -/
def H4 : Prop :=
  ∀ᶠ N : ℕ in atTop,
    let T := (Ioc (N/2) N).filter (fun m => N < m.minFac^5)
    let D := ⌊(N:ℝ)^(49/100:ℝ)⌋₊
    (∑ m ∈ T,
      let n := 2*m-1
      (liouville m : ℝ) * (
        (∑ k ∈ n.divisors.filter (fun k => D < n/k),
          (moebius (n/k) : ℝ) * Real.log k) / Real.log n)) ≤
      (1/40 : ℝ) * (N / (Real.log N)^2)

lemma split_lambda (n D : ℕ) :
    vonMangoldt n =
      (∑ d ∈ n.divisors.filter (· ≤ D), (moebius d : ℝ) * Real.log ↑(n/d)) +
      ∑ k ∈ n.divisors.filter (fun k => D < n/k), (moebius (n/k) : ℝ) * Real.log k := by
  rw [← moebius_mul_log_eq_vonMangoldt, ArithmeticFunction.mul_apply]
  simp only [intCoe_apply, log_apply]
  rw [← sum_filter_add_sum_filter_not _ (fun a : ℕ × ℕ => a.1 ≤ D),
    sum_filter, sum_filter,
    Nat.sum_divisorsAntidiagonal (fun i j => if i ≤ D then
      (moebius i : ℝ) * Real.log j else 0),
    Nat.sum_divisorsAntidiagonal' (fun i j => if ¬ i ≤ D then
      (moebius i : ℝ) * Real.log j else 0)]
  simp only [sum_filter,not_le]

lemma reindex_primes {N : ℕ} (hN : 4 ≤ N) :
    let P := (Icc N (2*N)).filter Nat.Prime
    let T := (Ioc (N/2) N).filter (fun m => N < m.minFac^5)
    ((∑ p ∈ P.filter (fun p => N < ((p+1)/2).minFac ^ 5),
        liouville ((p+1)/2) : ℤ) : ℝ) =
      ∑ m ∈ T, if (2*m-1).Prime then (liouville m : ℝ) else 0 := by
  intro P T
  have hp (p : ℕ) (h : p ∈ P) : N ≤ p ∧ p ≤ 2*N ∧ p % 2 = 1 := by
    obtain ⟨hb,hpr⟩ := mem_filter.mp h
    obtain ⟨hl,hu⟩ := mem_Icc.mp hb
    exact ⟨hl,hu,Nat.odd_iff.mp (hpr.odd_of_ne_two (by omega))⟩
  rw [Int.cast_sum, ← sum_filter]
  refine sum_bij' (fun p _ => (p+1)/2) (fun m _ => 2*m-1) ?_ ?_ ?_ ?_ ?_
  · intro p h
    obtain ⟨h,hc⟩ := mem_filter.mp h
    have := hp p h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr (by omega),hc⟩,
      by rw [show 2*((p+1)/2)-1 = p by omega]; exact (mem_filter.mp h).2⟩
  · intro m h
    obtain ⟨h,hpr⟩ := mem_filter.mp h
    obtain ⟨h,hc⟩ := mem_filter.mp h
    have := mem_Ioc.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr (by omega),hpr⟩,
      by rwa [show (2*m-1+1)/2 = m by omega]⟩
  · intro p h
    have := hp p (mem_filter.mp h).1
    omega
  · intro m h
    have := mem_Ioc.mp (mem_filter.mp (mem_filter.mp h).1).1
    omega
  · intro p _
    rfl

lemma power_loss {N : ℕ} {T : Finset ℕ} (ht : T ⊆ Ioc (N/2) N) (hN : 4 ≤ N) :
    (∑ m ∈ T, if (2*m-1).Prime then (liouville m : ℝ) else 0) ≤
      (∑ m ∈ T, (liouville m : ℝ) * (vonMangoldt (2*m-1) / Real.log ↑(2*m-1:ℕ))) +
      (Chebyshev.psi ↑(2*N) - Chebyshev.theta ↑(2*N)) / Real.log N := by
  let f (n : ℕ) := if n.Prime then (0:ℝ) else vonMangoldt n
  let g (m : ℕ) := 2*m-1
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hg (m : ℕ) (h : m ∈ T) : N ≤ g m ∧ g m ≤ 2*N := by
    have := mem_Ioc.mp (ht h)
    unfold g
    omega
  have he : (∑ m ∈ T, f (g m)) ≤ Chebyshev.psi ↑(2*N) - Chebyshev.theta ↑(2*N) := by
    have hi : Set.InjOn g T := by
      intro a ha b hb hab
      have := hg a ha
      have := hg b hb
      unfold g at *
      omega
    rw [← sum_image hi]
    have hsub : T.image g ⊆ Ioc 0 (2*N) := by
      intro n hn
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
      have := hg m hm
      exact mem_Ioc.mpr (by omega)
    apply le_trans (sum_le_sum_of_subset_of_nonneg (f:=f) hsub (by
      intro n _ _
      unfold f
      split
      · exact le_rfl
      · exact vonMangoldt_nonneg))
    rw [Chebyshev.psi,Chebyshev.theta,Nat.floor_natCast,sum_filter,← sum_sub_distrib]
    apply sum_le_sum
    intro n _
    by_cases hn : n.Prime
    · simp [f,hn,vonMangoldt_apply_prime hn]
    · simp [f,hn]
  apply le_trans _ (add_le_add_right (div_le_div_of_nonneg_right he hL.le) _)
  rw [sum_div,← sum_add_distrib]
  apply sum_le_sum
  intro m hm
  obtain ⟨hlo,_⟩ := hg m hm
  have hm0 : m ≠ 0 := by unfold g at hlo; omega
  have hL' := Real.log_le_log (by positivity : (0:ℝ) < N)
    (by exact_mod_cast hlo : (N:ℝ) ≤ g m)
  have hg0 := hL.trans_le hL'
  change (if (g m).Prime then (liouville m : ℝ) else 0) ≤
    (liouville m : ℝ) * (vonMangoldt (g m) / Real.log (g m)) + f (g m) / Real.log N
  by_cases hp : (g m).Prime
  · simp [hp,f,vonMangoldt_apply_prime hp,hg0.ne']
  · have hh : -1 ≤ (liouville m : ℝ) := by
      rw [liouville_apply hm0,Int.cast_pow,Int.cast_neg,Int.cast_one]
      exact (by simpa using neg_abs_le ((-1:ℝ)^cardFactors m))
    have hj := mul_le_mul_of_nonneg_right hh (div_nonneg (vonMangoldt_nonneg (n:=g m)) hg0.le)
    have hk := div_le_div_of_nonneg_left (vonMangoldt_nonneg (n:=g m)) hL hL'
    simp only [f,if_neg hp]
    linarith

lemma loss_small : ∀ᶠ N : ℕ in atTop,
    (Chebyshev.psi ↑(2*N) - Chebyshev.theta ↑(2*N)) / Real.log N ≤
    (1/200:ℝ) * (N / (Real.log N)^2) := by
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have ht := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hs := ht.const_mul (C * Real.sqrt 2)
  rw [mul_zero] at hs
  filter_upwards [hs.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/200)),
    eventually_gt_atTop (1:ℕ)] with N h hN
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have hn0 := zero_lt_one.trans hn
  have hl := Real.log_pos hn
  change C * Real.sqrt 2 * (Real.log N / (N:ℝ)^(1/2:ℝ)) < 1/200 at h
  rw [← Real.sqrt_eq_rpow,← mul_div_assoc,div_lt_iff₀ (Real.sqrt_pos.mpr hn0)] at h
  have ha := mul_le_mul_of_nonneg_right h.le (Real.sqrt_nonneg (N:ℝ))
  have hb : (Chebyshev.psi ↑(2*N) - Chebyshev.theta ↑(2*N)) * Real.log N ≤
      1/200 * (N:ℝ) := by
    refine (mul_le_mul_of_nonneg_right (hC ↑(2*N:ℕ)) hl.le).trans ?_
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.sqrt_mul (by norm_num)]
    rw [mul_assoc (1/200:ℝ),Real.mul_self_sqrt hn0.le] at ha
    linarith
  rw [← mul_div_assoc, div_le_div_iff₀ hl (by positivity)]
  simpa only [pow_two,mul_assoc] using mul_le_mul_of_nonneg_right hb hl.le

lemma short_congruence {n : ℕ} (D : ℕ) (hn : 0 < n) (ho : Odd n) :
    (∑ d ∈ n.divisors.filter (· ≤ D), (moebius d : ℝ) * Real.log ↑(n/d)) =
      ∑ d ∈ (Icc 1 D).filter Odd,
        (moebius d : ℝ) * (if d ∣ n then Real.log ((n : ℝ) / d) else 0) := by
  apply sum_subset_zero_on_sdiff
  · intro d hd
    obtain ⟨hd, hD⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, hD⟩,
      ho.of_dvd_nat (Nat.mem_divisors.mp hd).1⟩
  · intro d hd
    obtain ⟨hmem, hnot⟩ := mem_sdiff.mp hd
    have hnd : ¬ d ∣ n := fun h => hnot (mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨h, hn.ne'⟩, (mem_Icc.mp (mem_filter.mp hmem).1).2⟩)
    rw [if_neg hnd, mul_zero]
  · intro d hd
    have hd' := (mem_filter.mp hd).1
    have hdv := (Nat.mem_divisors.mp hd').1
    have hp := Nat.pos_of_mem_divisors hd'
    rw [if_pos hdv, Nat.cast_div hdv (by positivity : (d : ℝ) ≠ 0)]

lemma signed_scalar {m : ℕ} (hm : 0 < m) {b c : ℝ} (h : |b-c| ≤ 1/1000 * c) :
    (liouville m : ℝ) * b ≤ ((liouville m : ℝ) + 1/1000) * c := by
  have hh : |(liouville m : ℝ)| = 1 := by
    rw [liouville_apply hm.ne']
    simp
  have he := le_abs_self ((liouville m : ℝ) * (b-c))
  rw [abs_mul,hh,one_mul] at he
  linarith

lemma combine_short {N D : ℕ} {T : Finset ℕ} (hN : 4 ≤ N) (ht : T ⊆ Ioc (N/2) N)
    {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) (133/100))
    (hm : (∑ m ∈ T, ((liouville m : ℝ) + 1/1000) * Real.log m) ≤ (3/25 : ℝ) * N)
    (hc : ∀ m ∈ Ioc (N/2) N, let n := 2*m-1
        |(∑ d ∈ (Icc 1 D).filter Odd,
          (moebius d : ℝ) * (Real.log ((n : ℝ) / d) / d.totient)) / Real.log n -
          a / (Real.log N)^2 * Real.log m| ≤ 1/1000 * (a / (Real.log N)^2 * Real.log m))
    (hd : (∑ q ∈ (Icc 1 D).filter Odd, |∑ m ∈ T,
      (liouville m : ℝ) * ((if q ∣ 2*m-1 then (1:ℝ) else 0) - 1/q.totient) *
        (Real.log (((2*m-1:ℕ):ℝ)/q) / Real.log ↑(2*m-1:ℕ))|) ≤
      (1/100 : ℝ) * (N / (Real.log N)^2)) :
    (∑ m ∈ T,
      let n := 2*m-1
      (liouville m : ℝ) * ((∑ d ∈ n.divisors.filter (· ≤ D),
        (moebius d : ℝ) * Real.log ↑(n/d)) / Real.log n)) ≤
      (133/100 * (3/25) + 1/100 : ℝ) * (N / (Real.log N)^2) := by
  let Q := (Icc 1 D).filter Odd
  let y (m : ℕ) :=
    let n := 2*m-1
    (∑ d ∈ Q, (moebius d : ℝ) * (Real.log ((n : ℝ) / d) / d.totient)) / Real.log n
  let e (q m : ℕ) :=
    (liouville m : ℝ) * ((if q ∣ 2*m-1 then (1:ℝ) else 0) - 1/q.totient) *
      (Real.log (((2*m-1:ℕ):ℝ)/q) / Real.log ↑(2*m-1:ℕ))
  have hid (m : ℕ) (h : m ∈ T) :
      (liouville m : ℝ) * ((∑ d ∈ (2*m-1).divisors.filter (· ≤ D),
        (moebius d : ℝ) * Real.log ↑((2*m-1)/d)) / Real.log ↑(2*m-1:ℕ)) =
      (liouville m : ℝ) * y m + ∑ d ∈ Q, (moebius d : ℝ) * e d m := by
    have hh := mem_Ioc.mp (ht h)
    have ho : Odd (2*m-1) := ⟨m-1, by omega⟩
    rw [short_congruence D (by omega) ho]
    dsimp only [y]
    rw [sum_div,sum_div,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro q _
    unfold e
    split <;> ring
  have hmodel : (∑ m ∈ T, (liouville m : ℝ)*y m) ≤
      (133/100 * (3/25) : ℝ) * (N / (Real.log N)^2) := by
    have ha0 := ha.1
    calc
      _ ≤ a / (Real.log N)^2 * (∑ m ∈ T, ((liouville m : ℝ) + 1/1000) * Real.log m) := by
        rw [mul_sum]
        apply sum_le_sum
        intro m h
        have hh := mem_Ioc.mp (ht h)
        exact (signed_scalar (by omega : 0 < m) (hc m (ht h))).trans_eq (by ring)
      _ ≤ (133/100 : ℝ) / (Real.log N)^2 * (3/25 * N) :=
        (mul_le_mul_of_nonneg_left hm (by positivity)).trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right ha.2 (by positivity)) (by positivity))
      _ = _ := by ring
  have herr : (∑ m ∈ T, ∑ d ∈ Q, (moebius d : ℝ) * e d m) ≤
      (1/100 : ℝ) * (N / (Real.log N)^2) := by
    rw [sum_comm]
    apply le_trans _ hd
    apply sum_le_sum
    intro d _
    rw [← mul_sum]
    have hμ : |(moebius d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hμ)
  dsimp only
  rw [sum_congr rfl hid,sum_add_distrib, add_mul]
  exact add_le_add hmodel herr

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R3.H3 := by
  intro h1 h2 h3 h4
  unfold H1 at h1
  unfold H2 at h2
  obtain ⟨a,ha,h2⟩ := h2
  unfold H3 at h3
  unfold H4 at h4
  unfold OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R3.H3
  filter_upwards [h1,h2,h3,h4,loss_small,eventually_ge_atTop (4:ℕ)] with N hm hc hd hl he hN
  let T := (Ioc (N/2) N).filter (fun m => N < m.minFac^5)
  let D := ⌊(N:ℝ)^(49/100:ℝ)⌋₊
  let Y := (N:ℝ) / (Real.log N)^2
  let S (m : ℕ) :=
    let n := 2*m-1
    (∑ d ∈ n.divisors.filter (· ≤ D), (moebius d : ℝ) * Real.log ↑(n/d)) / Real.log n
  let L (m : ℕ) :=
    let n := 2*m-1
    (∑ k ∈ n.divisors.filter (fun k => D < n/k),
      (moebius (n/k) : ℝ) * Real.log k) / Real.log n
  have hs := combine_short (D:=D) (T:=T) hN (filter_subset _ _) ha hm hc hd
  change (∑ m ∈ T, (liouville m : ℝ) * S m) ≤ (133/100*(3/25)+1/100) * Y at hs
  change (∑ m ∈ T, (liouville m : ℝ) * L m) ≤ 1/40 * Y at hl
  have hsum : (∑ m ∈ T, (liouville m : ℝ) *
      (vonMangoldt (2*m-1) / Real.log ↑(2*m-1:ℕ))) =
      (∑ m ∈ T, (liouville m : ℝ) * S m) +
      (∑ m ∈ T, (liouville m : ℝ) * L m) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro m _
    rw [split_lambda (2*m-1) D,add_div,mul_add]
  have hY : 0 < Y := div_pos (by positivity) (pow_pos
    (Real.log_pos (by exact_mod_cast (show 1 < N by omega))) _)
  have hp := power_loss (T:=T) (filter_subset _ _) hN
  rw [hsum] at hp
  dsimp only
  rw [reindex_primes hN]
  apply hp.trans_lt
  change _ ≤ (1/200:ℝ)*Y at he
  change _ < 1/5*Y
  linarith only [hs,hl,he,hY]

end OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R3_H3_R1
