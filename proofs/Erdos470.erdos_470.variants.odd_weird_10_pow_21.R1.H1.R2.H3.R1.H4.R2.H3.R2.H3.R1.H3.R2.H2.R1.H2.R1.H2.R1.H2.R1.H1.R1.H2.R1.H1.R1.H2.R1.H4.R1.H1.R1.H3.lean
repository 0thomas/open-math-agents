import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H3.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H3:
-- hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H3.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1_H4_R1_H1_R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- adapts the audited pure-ℕ divisor-sum, `GoodCov` interval-lifting, linear composite-witness
-- prime certificate, AM-GM elimination, and early-exit `decide +kernel` framework from @bdolan02's
-- previously checked Erdős #470 proofs (including cutoff 861 H3).

/-!
# Closure of `[(3,1,true),(5,2,true),(7,1,true),(37,1,false),(43,1,false),(271,1,false)]`, Cutoff 273, 3 Tails (`n < 10^21`)

Proves `H3` in four self-contained steps:
1. **Base `GoodCov18` on `525 · 37^e37` and prime-power interval lifting:**
   Divisors of `525 = 3·5²·7` represent every integer in `[0, 449] \ {2, 14, 17}`. Since
   `{2, 14, 17}` contains no two consecutive integers, combining `525.divisors` with
   `37 * 525.divisors` covers `[18, 16631]`, and induction on `e37 ≥ 1` covers
   `[18, 16631 · 37^(e37 - 1)]`. Lifting successively by `43^e43`, `271^e271`, `p^a`, `q^b`, and
   `r^c` covers `[18, U]` with `19425 · U = 16631 · n`. Deficiency of `n / r^c` with `r ≥ 277`
   forces `E * 276 < 2 * n`, so `E ≤ U` and weirdness forces `E ∈ {2, 14, 17}`.
2. **Modular reduction of small excess:**
   Since `32 ∣ 992 = σ(525) ∣ σ(n)` and `n` is odd, `E % 4 = 2`, forcing `E = 2 ∨ E = 14`.
3. **Elimination of `(e37, e43, e271)` cases:**
   The size cap `n < 10^21` bounds `e37 ≤ 4`, `e43 ≤ 4`, `e271 ≤ 3`. Because `3 ∣ n`, `5 ∣ n`,
   and `3, 5 ∤ E`, the values `e37 ∈ {2, 3}`, `e43 ∈ {2, 3}`, `e271 = 2` are immediately
   eliminated (`3 ∣ σ` or `5 ∣ σ`). Of the 8 remaining triples in `{1,4} × {1,4} × {1,3}`,
   4 violate `10^21` and 3 (`(1,1,3)`, `(1,4,1)`, `(4,1,1)`) are closed purely algebraically via
   AM-GM on deficiency of `M · p^a · q^b`.
4. **Closure of `(1,1,1)` (`M = 226359525`, `S = 451145728`):**
   AM-GM on deficiency of `M · p^a · q^b` forces `a + b + c ≤ 4`, leaving only
   `(a,b,c) ∈ {(1,1,1), (1,1,2), (1,2,1), (2,1,1)}`. Modular filtering (`3, 5, 37, 43, 271 ∤ σ`)
   with two linear-witness prime cover certificates (`goodPrimes1`, `goodPrimes2`) closes all four
   cases in 4 single-shard `decide +kernel` checks (4,569 total pairs).
-/

namespace Erdos470Cutoff273H3

/- ### 1. Pure-ℕ divisor-sum helpers -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    change sigmaPE p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring

private lemma sigmaPE_one (q : ℕ) : sigmaPE q 1 = q + 1 := by
  simp only [sigmaPE]; ring

private lemma sigmaPE_two (q : ℕ) : sigmaPE q 2 = q ^ 2 + q + 1 := by
  simp only [sigmaPE]; ring

private lemma sigmaPE_mul_sub_lt {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p * p ^ e := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    rw [sigmaPE_succ_eq]
    have h1 : (1 + p * sigmaPE p e) * (p - 1) = (p - 1) + p * (sigmaPE p e * (p - 1)) := by ring
    rw [h1, pow_succ']
    have h2 : p * (sigmaPE p e * (p - 1)) + p ≤ p * (p * p ^ e) := by
      have := Nat.mul_le_mul_left p (Nat.succ_le_of_lt ih)
      simpa [Nat.mul_succ] using this
    omega

private lemma sigmaPE_ge_mul_add_one (p : ℕ) : ∀ e, 1 ≤ e → p ^ (e - 1) * (p + 1) ≤ sigmaPE p e
  | 0, h => by omega
  | 1, _ => by simp [sigmaPE]
  | e + 2, _ => by
    have ih := sigmaPE_ge_mul_add_one p (e + 1) (by omega)
    rw [sigmaPE_succ_eq]
    have hpow : p ^ (e + 1) * (p + 1) = p * (p ^ e * (p + 1)) := by rw [pow_succ']; ring
    have hmul : p * (p ^ e * (p + 1)) ≤ p * sigmaPE p (e + 1) := Nat.mul_le_mul_left p ih
    simpa [Nat.add_sub_cancel, hpow] using Nat.le_add_left_of_le hmul

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma sig_mul_pow {m q : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ m) (e : ℕ) :
    ∑ d ∈ (m * q ^ e).divisors, d = (∑ d ∈ m.divisors, d) * sigmaPE q e := by
  have hcop : Nat.Coprime m (q ^ e) := ((hq.coprime_iff_not_dvd.mpr hnd).symm).pow_right e
  rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hq]

private lemma ndvd_pow {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) (e : ℕ) :
    ¬ q ∣ p ^ e := by
  intro h
  have h1 := hq.dvd_of_dvd_pow h
  exact hne ((hp.eq_one_or_self_of_dvd q h1).resolve_left hq.ne_one)

private lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (ha : ¬ q ∣ a) (hb : ¬ q ∣ b) :
    ¬ q ∣ a * b := fun h => (hq.dvd_mul.mp h).elim ha hb

private lemma ndvd_525 {q : ℕ} (hq : q.Prime) (hge : 8 ≤ q) : ¬ q ∣ 525 := by
  intro h
  have : 525 = 3 * 5 * 5 * 7 := by norm_num
  rw [this] at h
  rcases hq.dvd_mul.mp h with h1 | h7
  · rcases hq.dvd_mul.mp h1 with h2 | h5b
    · rcases hq.dvd_mul.mp h2 with h3 | h5a
      · exact absurd (Nat.le_of_dvd (by norm_num) h3) (by omega)
      · exact absurd (Nat.le_of_dvd (by norm_num) h5a) (by omega)
    · exact absurd (Nat.le_of_dvd (by norm_num) h5b) (by omega)
  · exact absurd (Nat.le_of_dvd (by norm_num) h7) (by omega)

private lemma nd_contra {n d : ℕ} (hdef : ∀ x ∈ n.properDivisors, x.Deficient)
    (hdvd : d ∣ n) (hlt : d < n) (hab : 2 * d ≤ ∑ x ∈ d.divisors, x) : False := by
  have hmem : d ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩
  have hlt2 : ∑ x ∈ d.divisors, x < 2 * d := by
    have hd := hdef d hmem
    rw [Nat.Deficient] at hd
    have hsplit : ∑ x ∈ d.divisors, x = (∑ x ∈ d.properDivisors, x) + d := by
      have hdpos : d ≠ 0 := by
        intro h0; subst h0; omega
      rw [← Nat.insert_self_properDivisors hdpos, Finset.sum_insert Nat.self_notMem_properDivisors]
      omega
    omega
  omega

private lemma def_lt_sigma {n d : ℕ} (hdef : ∀ x ∈ n.properDivisors, x.Deficient)
    (hdvd : d ∣ n) (hlt : d < n) :
    ∑ x ∈ d.divisors, x < 2 * d := by
  by_contra h
  exact nd_contra hdef hdvd hlt (by omega)

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega

private lemma abundant_lt_sigma {n : ℕ} (hAb : n.Abundant) :
    2 * n < ∑ d ∈ n.divisors, d := by
  have hn : 0 < n := by
    by_contra h0
    have hzero : n = 0 := by omega
    subst hzero
    simp [Nat.Abundant] at hAb
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    omega
  rw [Nat.Abundant] at hAb
  omega

/- ### 2. Base `525 · 37^e37` coverage over `[18, U]` and prime-power lifting -/

private def HasSum (D : Finset ℕ) (s : ℕ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, d = s

private def GoodCov18 (D : Finset ℕ) (U : ℕ) : Prop :=
  ∀ s, 18 ≤ s → s ≤ U → HasSum D s

private def canMake : List ℕ → ℕ → Bool
  | [], t => t == 0
  | d :: ds, t => if d ≤ t then canMake ds (t - d) || canMake ds t else canMake ds t

private lemma canMake_sound {l : List ℕ} {t : ℕ} (hnd : l.Nodup) (h : canMake l t = true) :
    HasSum l.toFinset t := by
  induction l generalizing t with
  | nil =>
    simp only [canMake, beq_iff_eq] at h
    exact ⟨∅, Finset.empty_subset _, by simp [h]⟩
  | cons d ds ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hd_not, hds_nd⟩
    simp only [canMake] at h
    split_ifs at h with hle
    · rw [Bool.or_eq_true] at h
      rcases h with h1 | h2
      · rcases ih hds_nd h1 with ⟨S, hSsub, hSsum⟩
        have hd_notS : d ∉ S := fun hm => hd_not (List.mem_toFinset.mp (hSsub hm))
        refine ⟨insert d S, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · exact List.mem_toFinset.mpr (List.mem_cons_self ..)
          · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hSsub hxS)))
        · rw [Finset.sum_insert hd_notS, hSsum]; omega
      · rcases ih hds_nd h2 with ⟨S, hSsub, hSsum⟩
        refine ⟨S, fun x hx => List.mem_toFinset.mpr
          (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hSsub hx))), hSsum⟩
    · rcases ih hds_nd h with ⟨S, hSsub, hSsum⟩
      refine ⟨S, fun x hx => List.mem_toFinset.mpr
        (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hSsub hx))), hSsum⟩

private def divs525List : List ℕ := [1, 3, 5, 7, 15, 21, 25, 35, 75, 105, 175, 525]

private lemma base525_hasSum {s : ℕ} (hs : s ≤ 449) (h2 : s ≠ 2) (h14 : s ≠ 14) (h17 : s ≠ 17) :
    HasSum (525 : ℕ).divisors s := by
  have hchk : (List.range 450).all
      (fun x => decide (x = 2 ∨ x = 14 ∨ x = 17) || canMake divs525List x) = true := by
    decide +kernel
  have hnd : divs525List.Nodup := by decide
  have hsub : divs525List.toFinset ⊆ (525 : ℕ).divisors := by
    have hall : divs525List.all (fun d => decide (525 % d = 0 ∧ d ≠ 0)) = true := by decide
    intro d hd
    have hmem : d ∈ divs525List := List.mem_toFinset.mp hd
    have h1 := List.all_eq_true.mp hall d hmem
    simp only [decide_eq_true_eq] at h1
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, by norm_num⟩
  have hmem : s ∈ List.range 450 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp hchk s hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with hbad | hmk
  · omega
  · rcases canMake_sound hnd hmk with ⟨S, hSsub, hSsum⟩
    exact ⟨S, Finset.Subset.trans hSsub hsub, hSsum⟩

private lemma hasSum_disjoint_union {D1 D2 : Finset ℕ} {a b : ℕ}
    (hdisj : Disjoint D1 D2) (h1 : HasSum D1 a) (h2 : HasSum D2 b) :
    HasSum (D1 ∪ D2) (a + b) := by
  rcases h1 with ⟨S1, hS1, hs1⟩
  rcases h2 with ⟨S2, hS2, hs2⟩
  refine ⟨S1 ∪ S2, Finset.union_subset_union hS1 hS2, ?_⟩
  rw [Finset.sum_union (Disjoint.mono hS1 hS2 hdisj), hs1, hs2]

private lemma hasSum_image_mul {D : Finset ℕ} {p a : ℕ} (hp : 0 < p) (h : HasSum D a) :
    HasSum (D.image (p * ·)) (p * a) := by
  rcases h with ⟨S, hS, hs⟩
  refine ⟨S.image (p * ·), Finset.image_subset_image hS, ?_⟩
  rw [Finset.sum_image (fun x _ y _ hxy => mul_left_cancel₀ hp.ne' hxy), ← Finset.mul_sum, hs]

private lemma base19425_goodCov : GoodCov18 (525 * 37 ^ 1).divisors 16631 := by
  have hM0_sub : (525 : ℕ).divisors ⊆ (525 * 37 ^ 1).divisors := by
    intro x hx
    exact Nat.mem_divisors.mpr
      ⟨dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hx) _, by norm_num⟩
  have hM1_sub : (525 : ℕ).divisors.image (37 * ·) ⊆ (525 * 37 ^ 1).divisors := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
    refine Nat.mem_divisors.mpr ⟨?_, by norm_num⟩
    rw [show (525 : ℕ) * 37 ^ 1 = 37 * 525 by norm_num]
    exact mul_dvd_mul_left 37 (Nat.dvd_of_mem_divisors hd)
  have hdisj : Disjoint (525 : ℕ).divisors ((525 : ℕ).divisors.image (37 * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx2 with ⟨d, _, rfl⟩
    have h37 : (37 : ℕ) ∣ 525 := dvd_trans (dvd_mul_right 37 d) (Nat.dvd_of_mem_divisors hx1)
    omega
  intro s hlo hhi
  set q0 := (s - 18) / 37
  set t0 := 18 + (s - 18) % 37
  have hdecomp0 : t0 + 37 * q0 = s := by omega
  have hq0_le : q0 ≤ 449 := by omega
  have ht0_lo : 18 ≤ t0 := by omega
  have ht0_hi : t0 ≤ 54 := by omega
  by_cases hbad : q0 = 2 ∨ q0 = 14 ∨ q0 = 17
  · set q1 := q0 - 1
    set t1 := t0 + 37
    have hdecomp1 : t1 + 37 * q1 = s := by omega
    have ht1 : HasSum (525 : ℕ).divisors t1 := base525_hasSum (by omega) (by omega) (by omega) (by omega)
    have hq1 : HasSum (525 : ℕ).divisors q1 := base525_hasSum (by omega) (by omega) (by omega) (by omega)
    have hcomb := hasSum_disjoint_union hdisj ht1 (hasSum_image_mul (by norm_num) hq1)
    rw [hdecomp1] at hcomb
    rcases hcomb with ⟨S, hSsub, hSsum⟩
    exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset hM0_sub hM1_sub), hSsum⟩
  · have ht0 : HasSum (525 : ℕ).divisors t0 := base525_hasSum (by omega) (by omega) (by omega) (by omega)
    have hq0 : HasSum (525 : ℕ).divisors q0 := base525_hasSum hq0_le (by omega) (by omega) (by omega)
    have hcomb := hasSum_disjoint_union hdisj ht0 (hasSum_image_mul (by norm_num) hq0)
    rw [hdecomp0] at hcomb
    rcases hcomb with ⟨S, hSsub, hSsum⟩
    exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset hM0_sub hM1_sub), hSsum⟩

private lemma base525_pow37_goodCov :
    ∀ k, GoodCov18 (525 * 37 ^ (k + 1)).divisors (16631 * 37 ^ k)
  | 0 => by simpa using base19425_goodCov
  | k + 1 => by
    have ih := base525_pow37_goodCov k
    have hprev_sub : (525 * 37 ^ (k + 1)).divisors ⊆ (525 * 37 ^ (k + 2)).divisors := by
      intro x hx
      refine Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors hx) ?_, by positivity⟩
      exact mul_dvd_mul_left 525 (pow_dvd_pow 37 (by omega))
    have h525_sub : (525 : ℕ).divisors ⊆ (525 * 37 ^ (k + 2)).divisors := by
      intro x hx
      exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hx) _, by positivity⟩
    have himg_sub : (525 * 37 ^ (k + 1)).divisors.image (37 * ·) ⊆ (525 * 37 ^ (k + 2)).divisors := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
      refine Nat.mem_divisors.mpr ⟨?_, by positivity⟩
      rw [show (525 : ℕ) * 37 ^ (k + 2) = 37 * (525 * 37 ^ (k + 1)) by rw [pow_succ]; ring]
      exact mul_dvd_mul_left 37 (Nat.dvd_of_mem_divisors hd)
    have hdisj : Disjoint (525 : ℕ).divisors ((525 * 37 ^ (k + 1)).divisors.image (37 * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨d, _, rfl⟩
      have h37 : (37 : ℕ) ∣ 525 := dvd_trans (dvd_mul_right 37 d) (Nat.dvd_of_mem_divisors hx1)
      omega
    intro s hlo hhi
    by_cases hsU : s ≤ 16631 * 37 ^ k
    · rcases ih s hlo hsU with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub hprev_sub, hSsum⟩
    · set t := 18 + (s - 18) % 37
      have hpow_ge : 1 ≤ 37 ^ k := Nat.one_le_pow k 37 (by norm_num)
      have hU_ge : 16631 ≤ 16631 * 37 ^ k := by nlinarith
      have ht_lo : 18 ≤ t := by omega
      have ht_hi : t ≤ 54 := by omega
      have hq_lo : 18 ≤ (s - t) / 37 := by omega
      have hq_hi : (s - t) / 37 ≤ 16631 * 37 ^ k := by
        apply Nat.div_le_of_le_mul
        have : 37 * (16631 * 37 ^ k) = 16631 * 37 ^ (k + 1) := by rw [pow_succ]; ring
        omega
      have hdecomp : t + 37 * ((s - t) / 37) = s := by omega
      have htSum : HasSum (525 : ℕ).divisors t :=
        base525_hasSum (by omega) (by omega) (by omega) (by omega)
      have hqSum := ih ((s - t) / 37) hq_lo hq_hi
      have hcomb := hasSum_disjoint_union hdisj htSum (hasSum_image_mul (by norm_num) hqSum)
      rw [hdecomp] at hcomb
      rcases hcomb with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset h525_sub himg_sub), hSsum⟩

private lemma goodCov18_mul_prime_pow {m U p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hnd : ¬ p ∣ m) (hcov : GoodCov18 m.divisors U) (hstep : 19 * p + 17 ≤ U) (e : ℕ) :
    GoodCov18 (m * p ^ e).divisors (U * p ^ e) := by
  induction e with
  | zero => simpa using hcov
  | succ e ih =>
    have hppos : 0 < p := hp.pos
    have hM0_sub : m.divisors ⊆ (m * p ^ (e + 1)).divisors := by
      intro x hx
      exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hx) _, by positivity⟩
    have hMe_sub : (m * p ^ e).divisors.image (p * ·) ⊆ (m * p ^ (e + 1)).divisors := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
      have hdvd : d ∣ m * p ^ e := Nat.dvd_of_mem_divisors hd
      refine Nat.mem_divisors.mpr ⟨?_, by positivity⟩
      rw [show m * p ^ (e + 1) = p * (m * p ^ e) by rw [pow_succ]; ring]
      exact mul_dvd_mul_left p hdvd
    have hdisj : Disjoint m.divisors ((m * p ^ e).divisors.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨d, _, rfl⟩
      exact hnd (dvd_trans (dvd_mul_right p d) (Nat.dvd_of_mem_divisors hx1))
    intro s hlo hhi
    by_cases hsU : s ≤ U
    · rcases hcov s hlo hsU with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub hM0_sub, hSsum⟩
    · set t := 18 + (s - 18) % p
      have hmod_lt : (s - 18) % p < p := Nat.mod_lt _ hppos
      have ht1 : 18 ≤ t := by omega
      have ht2 : t ≤ U := by omega
      have hsub_ge : 18 * p ≤ s - t := by omega
      have hq_lo : 18 ≤ (s - t) / p := (Nat.le_div_iff_mul_le hppos).mpr hsub_ge
      have hq_hi : (s - t) / p ≤ U * p ^ e := by
        apply Nat.div_le_of_le_mul
        have : p * (U * p ^ e) = U * p ^ (e + 1) := by rw [pow_succ]; ring
        omega
      have hdecomp : t + p * ((s - t) / p) = s := by
        have h1 : (s - t) % p = 0 := by
          have : s - t = (s - 18) - (s - 18) % p := by omega
          rw [this]
          have hdiv := Nat.div_add_mod (s - 18) p
          have : (s - 18) - (s - 18) % p = p * ((s - 18) / p) := by omega
          rw [this, Nat.mul_mod_right]
        have h2 := Nat.div_add_mod (s - t) p
        omega
      have htSum := hcov t ht1 ht2
      have hqSum := ih ((s - t) / p) hq_lo hq_hi
      have hcomb := hasSum_disjoint_union hdisj htSum (hasSum_image_mul hppos hqSum)
      rw [hdecomp] at hcomb
      rcases hcomb with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset hM0_sub hMe_sub), hSsum⟩

/- ### 3. Step 1 & Step 2: Force `σ(n) = 2 * n + 2 ∨ σ(n) = 2 * n + 14` -/

private lemma sigma_525 : ∑ d ∈ (525 : ℕ).divisors, d = 992 := by
  have h3 : ∑ d ∈ (3 : ℕ).divisors, d = 4 := by decide
  have h25 : ∑ d ∈ (25 : ℕ).divisors, d = 31 := by decide
  have h7 : ∑ d ∈ (7 : ℕ).divisors, d = 8 := by decide
  have h75 : ∑ d ∈ (75 : ℕ).divisors, d = 124 := by
    rw [show (75 : ℕ) = 3 * 25 by norm_num, sum_divisors_mul_coprime (by norm_num), h3, h25]
  rw [show (525 : ℕ) = 75 * 7 by norm_num, sum_divisors_mul_coprime (by norm_num), h75, h7]

private lemma sig_n_formula {e37 e43 e271 p a q b r c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp273 : 273 ≤ p) (hqlt : p + 2 ≤ q) (hrlt : q + 2 ≤ r) :
    ∑ d ∈ (525 * 37 ^ e37 * 43 ^ e43 * 271 ^ e271 * p ^ a * q ^ b * r ^ c).divisors, d =
      992 * sigmaPE 37 e37 * sigmaPE 43 e43 * sigmaPE 271 e271 * sigmaPE p a * sigmaPE q b * sigmaPE r c := by
  have hp37 : Nat.Prime 37 := by norm_num
  have hp43 : Nat.Prime 43 := by norm_num
  have hp271 : Nat.Prime 271 := by norm_num
  have hnd37 : ¬ 37 ∣ 525 := by norm_num
  have hnd43 : ¬ 43 ∣ 525 * 37 ^ e37 :=
    ndvd_mul2 hp43 (by norm_num) (ndvd_pow hp43 hp37 (by omega) e37)
  have hnd271 : ¬ 271 ∣ 525 * 37 ^ e37 * 43 ^ e43 :=
    ndvd_mul2 hp271 (ndvd_mul2 hp271 (by norm_num) (ndvd_pow hp271 hp37 (by omega) e37))
      (ndvd_pow hp271 hp43 (by omega) e43)
  have hndp : ¬ p ∣ 525 * 37 ^ e37 * 43 ^ e43 * 271 ^ e271 :=
    ndvd_mul2 hp (ndvd_mul2 hp (ndvd_mul2 hp (ndvd_525 hp (by omega))
      (ndvd_pow hp hp37 (by omega) e37)) (ndvd_pow hp hp43 (by omega) e43))
      (ndvd_pow hp hp271 (by omega) e271)
  have hndq : ¬ q ∣ 525 * 37 ^ e37 * 43 ^ e43 * 271 ^ e271 * p ^ a :=
    ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_525 hq (by omega))
      (ndvd_pow hq hp37 (by omega) e37)) (ndvd_pow hq hp43 (by omega) e43))
      (ndvd_pow hq hp271 (by omega) e271)) (ndvd_pow hq hp (by omega) a)
  have hndr : ¬ r ∣ 525 * 37 ^ e37 * 43 ^ e43 * 271 ^ e271 * p ^ a * q ^ b :=
    ndvd_mul2 hr (ndvd_mul2 hr (ndvd_mul2 hr (ndvd_mul2 hr (ndvd_mul2 hr (ndvd_525 hr (by omega))
      (ndvd_pow hr hp37 (by omega) e37)) (ndvd_pow hr hp43 (by omega) e43))
      (ndvd_pow hr hp271 (by omega) e271)) (ndvd_pow hr hp (by omega) a))
      (ndvd_pow hr hq (by omega) b)
  rw [sig_mul_pow hr hndr c, sig_mul_pow hq hndq b, sig_mul_pow hp hndp a,
      sig_mul_pow hp271 hnd271 e271, sig_mul_pow hp43 hnd43 e43, sig_mul_pow hp37 hnd37 e37, sigma_525]

private lemma force_excess_2_or_14 {e37 e43 e271 p a q b r c : ℕ}
    (he37 : 1 ≤ e37) (he43 : 1 ≤ e43) (he271 : 1 ≤ e271)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp_odd : Odd p) (hq_odd : Odd q) (hr_odd : Odd r)
    (hp273 : 273 ≤ p) (hqlt : p + 2 ≤ q) (hrlt : q + 2 ≤ r)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hlt : 525 * 37 ^ e37 * 43 ^ e43 * 271 ^ e271 * p ^ a * q ^ b * r ^ c < 10 ^ 21)
    (hw : (525 * 37 ^ e37 * 43 ^ e43 * 271 ^ e271 * p ^ a * q ^ b * r ^ c).Weird)
    (hdef : ∀ d ∈ (525 * 37 ^ e37 * 43 ^ e43 * 271 ^ e271 * p ^ a * q ^ b * r ^ c).properDivisors, d.Deficient) :
    let n := 525 * 37 ^ e37 * 43 ^ e43 * 271 ^ e271 * p ^ a * q ^ b * r ^ c
    ∑ d ∈ n.divisors, d = 2 * n + 2 ∨ ∑ d ∈ n.divisors, d = 2 * n + 14 := by
  dsimp only
  obtain ⟨k37, rfl⟩ : ∃ k, e37 = k + 1 := ⟨e37 - 1, by omega⟩
  set n := 525 * 37 ^ (k37 + 1) * 43 ^ e43 * 271 ^ e271 * p ^ a * q ^ b * r ^ c
  have hp_pos : 0 < p := by omega
  have hq_pos : 0 < q := by omega
  have hr_pos : 0 < r := by omega
  have hn_pos : 0 < n := by positivity
  have hAb : 2 * n < ∑ d ∈ n.divisors, d := abundant_lt_sigma hw.1
  have hp37 : Nat.Prime 37 := by norm_num
  have hp43 : Nat.Prime 43 := by norm_num
  have hp271 : Nat.Prime 271 := by norm_num
  have h37k_ge : 1 ≤ 37 ^ k37 := Nat.one_le_pow k37 37 (by norm_num)
  have h37_ge : 37 ≤ 37 ^ (k37 + 1) := by
    calc 37 = 37 ^ 1 := by norm_num
      _ ≤ 37 ^ (k37 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h43_ge : 43 ≤ 43 ^ e43 := by
    calc 43 = 43 ^ 1 := by norm_num
      _ ≤ 43 ^ e43 := Nat.pow_le_pow_right (by norm_num) he43
  have h271_ge : 271 ≤ 271 ^ e271 := by
    calc 271 = 271 ^ 1 := by norm_num
      _ ≤ 271 ^ e271 := Nat.pow_le_pow_right (by norm_num) he271
  have hpa_ge : p ≤ p ^ a := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ a := Nat.pow_le_pow_right (by omega) ha
  have hqb_ge : q ≤ q ^ b := by
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ b := Nat.pow_le_pow_right (by omega) hb
  have hrc_ge : r ≤ r ^ c := by
    calc r = r ^ 1 := (pow_one r).symm
      _ ≤ r ^ c := Nat.pow_le_pow_right (by omega) hc
  have hM0_le : 226359525 ≤ 525 * 37 ^ (k37 + 1) * 43 ^ e43 * 271 ^ e271 := by
    have h1 : 525 * 37 ≤ 525 * 37 ^ (k37 + 1) := Nat.mul_le_mul_left _ h37_ge
    have h2 : 525 * 37 * 43 ≤ 525 * 37 ^ (k37 + 1) * 43 ^ e43 := Nat.mul_le_mul h1 h43_ge
    have h3 : 525 * 37 * 43 * 271 ≤ 525 * 37 ^ (k37 + 1) * 43 ^ e43 * 271 ^ e271 :=
      Nat.mul_le_mul h2 h271_ge
    exact le_trans (by norm_num) h3
  have hp_lt : p < 2 * 10 ^ 4 := by
    by_contra h
    have h1 := Nat.mul_le_mul hM0_le (le_trans (by omega : 2 * 10 ^ 4 ≤ p) hpa_ge)
    have h2 := Nat.mul_le_mul h1 (le_trans (by omega : 2 * 10 ^ 4 ≤ q) hqb_ge)
    have h3 : 226359525 * (2 * 10 ^ 4) * (2 * 10 ^ 4) * (2 * 10 ^ 4) ≤ n :=
      Nat.mul_le_mul h2 (le_trans (by omega : 2 * 10 ^ 4 ≤ r) hrc_ge)
    have hbig : 10 ^ 21 ≤ 226359525 * (2 * 10 ^ 4) * (2 * 10 ^ 4) * (2 * 10 ^ 4) := by norm_num
    exact absurd (le_trans hbig h3) (not_le_of_gt hlt)
  have hq_lt : q < 10 ^ 6 := by
    by_contra h
    have h1 := Nat.mul_le_mul hM0_le (le_trans hp273 hpa_ge)
    have h2 := Nat.mul_le_mul h1 (le_trans (by omega : 10 ^ 6 ≤ q) hqb_ge)
    have h3 : 226359525 * 273 * 10 ^ 6 * 10 ^ 6 ≤ n :=
      Nat.mul_le_mul h2 (le_trans (by omega : 10 ^ 6 ≤ r) hrc_ge)
    have hbig : 10 ^ 21 ≤ 226359525 * 273 * 10 ^ 6 * 10 ^ 6 := by norm_num
    exact absurd (le_trans hbig h3) (not_le_of_gt hlt)
  have hr_lt : r < 10 ^ 8 := by
    by_contra h
    have h1 := Nat.mul_le_mul hM0_le (le_trans hp273 hpa_ge)
    have h2 := Nat.mul_le_mul h1 (le_trans (by omega : 275 ≤ q) hqb_ge)
    have h3 : 226359525 * 273 * 275 * 10 ^ 8 ≤ n :=
      Nat.mul_le_mul h2 (le_trans (by omega : 10 ^ 8 ≤ r) hrc_ge)
    have hbig : 10 ^ 21 ≤ 226359525 * 273 * 275 * 10 ^ 8 := by norm_num
    exact absurd (le_trans hbig h3) (not_le_of_gt hlt)
  -- Lift GoodCov18 from 525 * 37^(k37+1) through 43^e43, 271^e271, p^a, q^b, r^c
  have hcov1 : GoodCov18 (525 * 37 ^ (k37 + 1)).divisors (16631 * 37 ^ k37) :=
    base525_pow37_goodCov k37
  have hU1_ge : 16631 ≤ 16631 * 37 ^ k37 := by nlinarith
  have hnd43 : ¬ 43 ∣ 525 * 37 ^ (k37 + 1) :=
    ndvd_mul2 hp43 (by norm_num) (ndvd_pow hp43 hp37 (by omega) (k37 + 1))
  have hcov2 : GoodCov18 (525 * 37 ^ (k37 + 1) * 43 ^ e43).divisors (16631 * 37 ^ k37 * 43 ^ e43) :=
    goodCov18_mul_prime_pow (by positivity) hp43 hnd43 hcov1 (le_trans (by norm_num) hU1_ge) e43
  have hU2_ge : 16631 * 43 ≤ 16631 * 37 ^ k37 * 43 ^ e43 := Nat.mul_le_mul hU1_ge h43_ge
  have hnd271 : ¬ 271 ∣ 525 * 37 ^ (k37 + 1) * 43 ^ e43 :=
    ndvd_mul2 hp271 (ndvd_mul2 hp271 (by norm_num) (ndvd_pow hp271 hp37 (by omega) (k37 + 1)))
      (ndvd_pow hp271 hp43 (by omega) e43)
  have hcov3 : GoodCov18 (525 * 37 ^ (k37 + 1) * 43 ^ e43 * 271 ^ e271).divisors
      (16631 * 37 ^ k37 * 43 ^ e43 * 271 ^ e271) :=
    goodCov18_mul_prime_pow (by positivity) hp271 hnd271 hcov2 (le_trans (by norm_num) hU2_ge) e271
  have hU3_ge : 16631 * 43 * 271 ≤ 16631 * 37 ^ k37 * 43 ^ e43 * 271 ^ e271 :=
    Nat.mul_le_mul hU2_ge h271_ge
  have hndp : ¬ p ∣ 525 * 37 ^ (k37 + 1) * 43 ^ e43 * 271 ^ e271 :=
    ndvd_mul2 hp (ndvd_mul2 hp (ndvd_mul2 hp (ndvd_525 hp (by omega))
      (ndvd_pow hp hp37 (by omega) (k37 + 1))) (ndvd_pow hp hp43 (by omega) e43))
      (ndvd_pow hp hp271 (by omega) e271)
  have hstep_p : 19 * p + 17 ≤ 16631 * 37 ^ k37 * 43 ^ e43 * 271 ^ e271 :=
    le_trans (by omega : 19 * p + 17 ≤ 19 * (2 * 10 ^ 4) + 17) (le_trans (by norm_num) hU3_ge)
  have hcov4 : GoodCov18 (525 * 37 ^ (k37 + 1) * 43 ^ e43 * 271 ^ e271 * p ^ a).divisors
      (16631 * 37 ^ k37 * 43 ^ e43 * 271 ^ e271 * p ^ a) :=
    goodCov18_mul_prime_pow (by positivity) hp hndp hcov3 hstep_p a
  have hU4_ge : 16631 * 43 * 271 * 273 ≤ 16631 * 37 ^ k37 * 43 ^ e43 * 271 ^ e271 * p ^ a :=
    Nat.mul_le_mul hU3_ge (le_trans hp273 hpa_ge)
  have hndq : ¬ q ∣ 525 * 37 ^ (k37 + 1) * 43 ^ e43 * 271 ^ e271 * p ^ a :=
    ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_525 hq (by omega))
      (ndvd_pow hq hp37 (by omega) (k37 + 1))) (ndvd_pow hq hp43 (by omega) e43))
      (ndvd_pow hq hp271 (by omega) e271)) (ndvd_pow hq hp (by omega) a)
  have hstep_q : 19 * q + 17 ≤ 16631 * 37 ^ k37 * 43 ^ e43 * 271 ^ e271 * p ^ a :=
    le_trans (by omega : 19 * q + 17 ≤ 19 * 10 ^ 6 + 17) (le_trans (by norm_num) hU4_ge)
  have hcov5 : GoodCov18 (525 * 37 ^ (k37 + 1) * 43 ^ e43 * 271 ^ e271 * p ^ a * q ^ b).divisors
      (16631 * 37 ^ k37 * 43 ^ e43 * 271 ^ e271 * p ^ a * q ^ b) :=
    goodCov18_mul_prime_pow (by positivity) hq hndq hcov4 hstep_q b
  have hU5_ge : 16631 * 43 * 271 * 273 * 275 ≤
      16631 * 37 ^ k37 * 43 ^ e43 * 271 ^ e271 * p ^ a * q ^ b :=
    Nat.mul_le_mul hU4_ge (le_trans (by omega : 275 ≤ q) hqb_ge)
  have hndr : ¬ r ∣ 525 * 37 ^ (k37 + 1) * 43 ^ e43 * 271 ^ e271 * p ^ a * q ^ b :=
    ndvd_mul2 hr (ndvd_mul2 hr (ndvd_mul2 hr (ndvd_mul2 hr (ndvd_mul2 hr (ndvd_525 hr (by omega))
      (ndvd_pow hr hp37 (by omega) (k37 + 1))) (ndvd_pow hr hp43 (by omega) e43))
      (ndvd_pow hr hp271 (by omega) e271)) (ndvd_pow hr hp (by omega) a))
      (ndvd_pow hr hq (by omega) b)
  have hstep_r : 19 * r + 17 ≤ 16631 * 37 ^ k37 * 43 ^ e43 * 271 ^ e271 * p ^ a * q ^ b :=
    le_trans (by omega : 19 * r + 17 ≤ 19 * 10 ^ 8 + 17) (le_trans (by norm_num) hU5_ge)
  set U := 16631 * 37 ^ k37 * 43 ^ e43 * 271 ^ e271 * p ^ a * q ^ b * r ^ c
  have hcovn : GoodCov18 n.divisors U :=
    goodCov18_mul_prime_pow (by positivity) hr hndr hcov5 hstep_r c
  have hUn : 19425 * U = 16631 * n := by
    dsimp only [U, n]; rw [pow_succ]; ring
  -- Bound E = σ(n) - 2n using deficiency of m = n / r^c
  set m := 525 * 37 ^ (k37 + 1) * 43 ^ e43 * 271 ^ e271 * p ^ a * q ^ b
  have hm_pos : 0 < m := by positivity
  have hm_lt : m < n := by
    have hrc_gt : 1 < r ^ c := by omega
    change m < m * r ^ c
    nlinarith
  have hm_def : ∑ d ∈ m.divisors, d < 2 * m :=
    def_lt_sigma hdef ⟨r ^ c, rfl⟩ hm_lt
  have hsig_split : ∑ d ∈ n.divisors, d = (∑ d ∈ m.divisors, d) * sigmaPE r c :=
    sig_mul_pow hr hndr c
  have hr_bound : sigmaPE r c * (r - 1) < r * r ^ c := sigmaPE_mul_sub_lt (by omega) c
  have hsig_ub : (∑ d ∈ n.divisors, d) * (r - 1) < 2 * n * r := by
    rw [hsig_split]
    calc (∑ d ∈ m.divisors, d) * sigmaPE r c * (r - 1)
        = (∑ d ∈ m.divisors, d) * (sigmaPE r c * (r - 1)) := by ring
      _ ≤ (2 * m) * (sigmaPE r c * (r - 1)) := Nat.mul_le_mul_right _ (le_of_lt hm_def)
      _ < (2 * m) * (r * r ^ c) := Nat.mul_lt_mul_of_pos_left hr_bound (by omega)
      _ = 2 * n * r := by dsimp only [m, n]; ring
  set E := (∑ d ∈ n.divisors, d) - 2 * n
  have hE_bound : E * (r - 1) < 2 * n := by
    have h1 : (2 * n + E) * (r - 1) < 2 * n * r := by
      have : 2 * n + E = ∑ d ∈ n.divisors, d := by omega
      rw [this]; exact hsig_ub
    have h2 : (2 * n + E) * (r - 1) + 2 * n = 2 * n * r + E * (r - 1) := by
      zify [show 1 ≤ r by omega]; ring
    linarith
  have hE_276 : E * 276 < 2 * n :=
    lt_of_le_of_lt (Nat.mul_le_mul_left E (by omega)) hE_bound
  have hE_lt_n : E < n := by linarith
  have hE_le_U : E ≤ U := by linarith
  -- Weirdness rules out every E represented by n.divisors
  have hnot_hasSum : ¬ HasSum n.divisors E := by
    intro ⟨T, hTdiv, hTsum⟩
    have hTprop : T ⊆ n.properDivisors := by
      intro x hx
      have hxd := hTdiv hx
      have hne : x ≠ n := by
        intro hxn
        subst hxn
        have hle : n ≤ ∑ d ∈ T, d :=
          Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) hx
        omega
      exact Nat.mem_properDivisors.mpr
        ⟨Nat.dvd_of_mem_divisors hxd, lt_of_le_of_ne (Nat.le_of_dvd hn_pos (Nat.dvd_of_mem_divisors hxd)) hne⟩
    exact hw.2 (pseudoperfect_of_complement hn_pos hAb hTprop hTsum)
  have hE_lt_18 : E < 18 := by
    by_contra hge
    exact hnot_hasSum (hcovn E (by omega) hE_le_U)
  -- Since 525.divisors ⊆ n.divisors, E must be one of the missing values {2, 14, 17}
  have h525_sub_n : (525 : ℕ).divisors ⊆ n.divisors := by
    intro x hx
    have hdvd : x ∣ 525 := Nat.dvd_of_mem_divisors hx
    have h525_n : (525 : ℕ) ∣ n :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_right 525 _) _) _) _) _) _
    exact Nat.mem_divisors.mpr ⟨dvd_trans hdvd h525_n, hn_pos.ne'⟩
  have hE_bad : E = 2 ∨ E = 14 ∨ E = 17 := by
    by_contra h
    have h2 : E ≠ 2 := fun h' => h (Or.inl h')
    have h14 : E ≠ 14 := fun h' => h (Or.inr (Or.inl h'))
    have h17 : E ≠ 17 := fun h' => h (Or.inr (Or.inr h'))
    rcases base525_hasSum (by omega) h2 h14 h17 with ⟨S, hSsub, hSsum⟩
    exact hnot_hasSum ⟨S, Finset.Subset.trans hSsub h525_sub_n, hSsum⟩
  -- 4 ∣ 992 ∣ σ(n) and Odd n forces E % 4 = 2, eliminating E = 17
  have hsig_eq := sig_n_formula (e37 := k37 + 1) (e43 := e43) (e271 := e271)
    (a := a) (b := b) (c := c) hp hq hr hp273 hqlt hrlt
  have h4_dvd_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
    change 4 ∣ ∑ d ∈ (525 * 37 ^ (k37 + 1) * 43 ^ e43 * 271 ^ e271 * p ^ a * q ^ b * r ^ c).divisors, d
    rw [hsig_eq]
    have h1 : (4 : ℕ) ∣ 992 := by norm_num
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _) _) _) _) _
  have hn_odd : Odd n := by
    have h1 : Odd (525 : ℕ) := by decide
    have h2 : Odd (37 ^ (k37 + 1)) := (by decide : Odd (37 : ℕ)).pow
    have h3 : Odd (43 ^ e43) := (by decide : Odd (43 : ℕ)).pow
    have h4 : Odd (271 ^ e271) := (by decide : Odd (271 : ℕ)).pow
    exact (((((h1.mul h2).mul h3).mul h4).mul hp_odd.pow).mul hq_odd.pow).mul hr_odd.pow
  have hE_eq : ∑ d ∈ n.divisors, d = 2 * n + E := (Nat.add_sub_of_le (le_of_lt hAb)).symm
  rcases h4_dvd_sig with ⟨ks, hks⟩
  rcases hn_odd with ⟨ko, hko⟩
  rcases hE_bad with h2 | h14 | h17
  · left; rw [hE_eq, h2]
  · right; rw [hE_eq, h14]
  · rw [hks, hko, h17] at hE_eq
    clear * - hE_eq
    omega

/- ### 4. Linear-witness prime cover certificates and sorted early-exit checkers -/

private def isSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isSorted (b :: rest)

private lemma isSorted_head_lt {a : ℕ} {rest : List ℕ}
    (hs : isSorted (a :: rest) = true) {x : ℕ} (hx : x ∈ rest) : a < x := by
  induction rest generalizing a with
  | nil => simp at hx
  | cons b tl ih =>
    simp only [isSorted, Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hs.1
    · exact lt_trans hs.1 (ih hs.2 hx')

private lemma isSorted_tail {a : ℕ} {rest : List ℕ}
    (hs : isSorted (a :: rest) = true) : isSorted rest = true := by
  cases rest with
  | nil => rfl
  | cons b tl =>
    simp only [isSorted, Bool.and_eq_true] at hs
    exact hs.2

private def good1 (x : ℕ) : Bool :=
  (x + 1) % 3 != 0 && (x + 1) % 5 != 0 && (x + 1) % 37 != 0 &&
    (x + 1) % 43 != 0 && (x + 1) % 271 != 0

private def good2 (x : ℕ) : Bool :=
  (x * x + x + 1) % 3 != 0 && (x * x + x + 1) % 5 != 0 && (x * x + x + 1) % 37 != 0 &&
    (x * x + x + 1) % 43 != 0 && (x * x + x + 1) % 271 != 0

private lemma good_factor_of_eq {Mp A B : ℕ}
    (h3 : 3 ∣ Mp) (h5 : 5 ∣ Mp) (h37 : 37 ∣ Mp) (h43 : 43 ∣ Mp) (h271 : 271 ∣ Mp)
    (heq : A = Mp * B + 1 ∨ A = Mp * B + 7) {f : ℕ} (hf : f ∣ A) :
    f % 3 ≠ 0 ∧ f % 5 ≠ 0 ∧ f % 37 ≠ 0 ∧ f % 43 ≠ 0 ∧ f % 271 ≠ 0 := by
  have ndvd : ∀ d, d ∣ Mp → ¬ (d ∣ 1) → ¬ (d ∣ 7) → f % d ≠ 0 := by
    intro d hdM hnd1 hnd7 hmod
    have hdA : d ∣ A := dvd_trans (Nat.dvd_of_mod_eq_zero hmod) hf
    have hdR : d ∣ Mp * B := dvd_mul_of_dvd_left hdM B
    rcases heq with h1 | h7
    · rw [h1] at hdA; exact hnd1 ((Nat.dvd_add_right hdR).mp hdA)
    · rw [h7] at hdA; exact hnd7 ((Nat.dvd_add_right hdR).mp hdA)
  exact ⟨ndvd 3 h3 (by decide) (by decide), ndvd 5 h5 (by decide) (by decide),
    ndvd 37 h37 (by decide) (by decide), ndvd 43 h43 (by decide) (by decide),
    ndvd 271 h271 (by decide) (by decide)⟩

private lemma good1_of_dvd {Mp A B x : ℕ}
    (h3 : 3 ∣ Mp) (h5 : 5 ∣ Mp) (h37 : 37 ∣ Mp) (h43 : 43 ∣ Mp) (h271 : 271 ∣ Mp)
    (heq : A = Mp * B + 1 ∨ A = Mp * B + 7) (hf : x + 1 ∣ A) : good1 x = true := by
  have h := good_factor_of_eq h3 h5 h37 h43 h271 heq hf
  simp only [good1, Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2⟩

private lemma good2_of_dvd {Mp A B x : ℕ}
    (h3 : 3 ∣ Mp) (h5 : 5 ∣ Mp) (h37 : 37 ∣ Mp) (h43 : 43 ∣ Mp) (h271 : 271 ∣ Mp)
    (heq : A = Mp * B + 1 ∨ A = Mp * B + 7) (hf : x * x + x + 1 ∣ A) : good2 x = true := by
  have h := good_factor_of_eq h3 h5 h37 h43 h271 heq hf
  simp only [good2, Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2⟩

private def checkFiltPrimeCover (filt : ℕ → Bool) (lo : ℕ) (ps : List ℕ) : List ℕ → Bool
  | [] => true
  | w :: rest =>
    if !filt lo then checkFiltPrimeCover filt (lo + 2) ps rest
    else if w == 0 then
      match ps with
      | p :: ps' => (p == lo) && checkFiltPrimeCover filt (lo + 2) ps' rest
      | [] => false
    else
      decide (2 ≤ w ∧ w < lo ∧ lo % w = 0) && checkFiltPrimeCover filt (lo + 2) ps rest

private lemma checkFiltPrimeCover_sound {filt : ℕ → Bool} {lo : ℕ} {ps wits : List ℕ}
    (hchk : checkFiltPrimeCover filt lo ps wits = true)
    {n : ℕ} (hn : n.Prime) (hodd : Odd n) (hfilt : filt n = true)
    (hlo_odd : lo % 2 = 1) (hlo : lo ≤ n) (hhi : n < lo + 2 * wits.length) :
    n ∈ ps := by
  induction wits generalizing lo ps with
  | nil => simp at hhi; omega
  | cons w rest ih =>
    simp only [checkFiltPrimeCover] at hchk
    by_cases hg : filt lo = true
    · simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hw : w = 0
      · simp only [hw, beq_self_eq_true, ↓reduceIte] at hchk
        cases ps with
        | nil => simp at hchk
        | cons p ps' =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hchk
          rcases hchk with ⟨hp_eq, hrest⟩
          rw [hp_eq]
          by_cases heq : n = lo
          · subst heq; exact List.mem_cons_self ..
          · have hlo2 : lo + 2 ≤ n := by rcases hodd with ⟨m, rfl⟩; omega
            have hhi2 : n < (lo + 2) + 2 * rest.length := by simp only [List.length_cons] at hhi; omega
            exact List.mem_cons_of_mem _ (ih hrest (by omega) hlo2 hhi2)
      · have hw_beq : (w == 0) = false := beq_false_of_ne hw
        simp only [hw_beq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with ⟨⟨hw2, hwlt, hwmod⟩, hrest⟩
        by_cases heq : n = lo
        · subst heq
          have hdvd : w ∣ n := Nat.dvd_of_mod_eq_zero hwmod
          rcases hn.eq_one_or_self_of_dvd w hdvd with h1 | h2 <;> omega
        · have hlo2 : lo + 2 ≤ n := by rcases hodd with ⟨m, rfl⟩; omega
          have hhi2 : n < (lo + 2) + 2 * rest.length := by simp only [List.length_cons] at hhi; omega
          exact ih hrest (by omega) hlo2 hhi2
    · have hgf : filt lo = false := Bool.eq_false_iff.mpr hg
      simp only [hgf, Bool.not_false, ↓reduceIte] at hchk
      have hne : n ≠ lo := by intro h; subst h; rw [hfilt] at hgf; cases hgf
      have hlo2 : lo + 2 ≤ n := by rcases hodd with ⟨m, rfl⟩; omega
      have hhi2 : n < (lo + 2) + 2 * rest.length := by simp only [List.length_cons] at hhi; omega
      exact ih hchk (by omega) hlo2 hhi2

-- Sorted filtered prime lists and linear composite-witness arrays
private def goodPrimes1 : List ℕ := [
  307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 547, 571, 577, 607, 613, 631, 643,
  661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967, 991, 997, 1021, 1033,
  1051, 1063, 1087, 1093, 1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321, 1327, 1381, 1423, 1447, 1453,
  1471, 1483, 1531, 1543, 1567, 1597, 1621, 1657, 1663, 1693, 1723, 1741, 1747, 1753, 1777, 1783, 1801, 1831, 1861, 1867,
  1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053, 2083, 2113, 2131, 2137, 2143, 2161, 2203, 2221, 2251, 2281, 2287, 2311,
  2341, 2347, 2371, 2377, 2383, 2437, 2467, 2473, 2503, 2521, 2551, 2557, 2593, 2617, 2647, 2671, 2677, 2683, 2707, 2713,
  2731, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3037, 3061, 3067, 3121, 3163, 3187, 3217,
  3253, 3271, 3301, 3307, 3313, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3511, 3517, 3541, 3547, 3571, 3583, 3607,
  3613, 3631, 3637, 3643, 3673, 3691, 3727, 3733, 3823, 3853, 3877, 3907, 3931, 3943, 3967, 4003, 4021, 4027, 4051, 4057,
  4093, 4111, 4153, 4177, 4201, 4231, 4243, 4261, 4273, 4297, 4327, 4357, 4363, 4423, 4441, 4447, 4483, 4507, 4561, 4567,
  4591, 4597, 4603, 4621, 4651, 4657, 4663, 4723, 4783, 4801, 4813, 4831, 4861, 4903, 4933, 4951, 4993, 5011, 5023, 5077,
  5101, 5107, 5113, 5167, 5197, 5227, 5233, 5281, 5323, 5347, 5407, 5413, 5431, 5437, 5443, 5521, 5527, 5557, 5563, 5581,
  5641, 5647, 5653, 5683, 5701, 5737, 5743, 5791, 5821, 5827, 5851, 5857, 5881, 5923, 5953, 6007, 6037, 6043, 6073, 6091,
  6121, 6133, 6151, 6163, 6211, 6217, 6247, 6271, 6301, 6337, 6343, 6361, 6367, 6373, 6397, 6421, 6427, 6451, 6481, 6547,
  6553, 6571, 6577, 6607, 6637, 6661, 6673, 6691, 6703, 6763, 6781, 6823, 6841, 6871, 6883, 6907, 6961, 6967, 6991, 6997,
  7027, 7057, 7207, 7213, 7237, 7243, 7297, 7321, 7333, 7351, 7393, 7411, 7417, 7477, 7507, 7537, 7561, 7573, 7591, 7603,
  7681, 7687, 7717, 7723, 7741, 7753, 7867, 7873, 7927, 7933, 7951, 7963, 7993, 8011, 8017, 8053, 8101, 8161, 8167, 8191,
  8221, 8233, 8263, 8293, 8311, 8317, 8353, 8377, 8431, 8443, 8461, 8467, 8521, 8527, 8563, 8581, 8623, 8641, 8647, 8677,
  8707, 8713
]

private def witsGood1 : List ℕ := [
  1, 1, 3, 1, 1, 3, 1, 7, 3, 1, 0, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 1, 3,
  1, 1, 3, 1, 5, 3, 1, 19, 3, 1, 0, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 17, 3, 1, 0, 1, 1, 13, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 7, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 11, 3, 1, 0, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 13, 3, 1, 0, 1, 1, 17, 3, 1, 1, 3, 1, 5, 3, 1, 7, 3, 1, 1, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 1, 3, 1, 0, 1, 1, 7, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 11, 3,
  1, 1, 1, 1, 5, 3, 1, 1, 3, 1, 0, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 7, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 23, 1, 1, 0, 3, 1, 1, 3, 1, 5, 1, 1, 0, 3, 1, 17, 1, 1, 19, 3,
  1, 1, 3, 1, 5, 3, 1, 7, 3, 1, 0, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 7, 3,
  1, 1, 3, 1, 5, 3, 1, 11, 3, 1, 0, 1, 1, 13, 3, 1, 1, 3, 1, 5, 3, 1, 0, 1, 1, 19, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 29, 3, 1, 7, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 13, 3, 1, 0, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 17, 3, 1, 0, 1, 1, 11, 3, 1, 1, 3, 1, 5, 3, 1, 7, 3, 1, 0, 1, 1, 23, 1,
  1, 1, 3, 1, 5, 3, 1, 1, 3, 1, 0, 1, 1, 7, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 17, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 13, 1, 1, 0, 1, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 7, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 23, 1, 1, 0, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 11, 3, 1, 1, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 7, 3, 1, 31, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 11, 1, 1, 1, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 1, 1, 17, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 11, 3,
  1, 1, 3, 1, 5, 1, 1, 13, 3, 1, 7, 1, 1, 19, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 31, 3, 1, 1, 3, 1, 5, 3, 1, 7, 3, 1, 23, 1, 1, 29, 3,
  1, 1, 3, 1, 1, 3, 1, 0, 3, 1, 19, 1, 1, 7, 3, 1, 1, 3, 1, 1, 3, 1, 17, 3, 1, 13, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 11, 3, 1, 0, 1, 1, 0, 3, 1, 1, 1, 1, 5, 3, 1, 0, 3, 1, 7, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 19, 3, 1, 11, 1, 1, 17, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 29, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 7, 3, 1, 0, 1, 1, 11, 3, 1, 1, 3, 1, 5, 3, 1, 37, 3, 1, 0, 1, 1, 7, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 1, 1, 1, 1, 3, 1, 1, 3, 1, 5, 3, 1, 13, 3, 1, 0, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 41, 3, 1, 7, 1, 1, 0, 3, 1, 1, 1, 1, 5, 3, 1, 29, 3, 1, 17, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 7, 3, 1, 0, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 13, 1, 1, 7, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 11, 1, 1, 19, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 1, 3, 1, 7, 1, 1, 11, 3,
  1, 1, 3, 1, 5, 3, 1, 17, 1, 1, 41, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 19, 1, 1, 13, 3,
  1, 1, 3, 1, 5, 1, 1, 7, 3, 1, 0, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 7, 3,
  1, 1, 3, 1, 5, 3, 1, 13, 3, 1, 23, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 1, 3, 1, 31, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 11, 3, 1, 7, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 0, 1,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 1, 1, 1, 41, 3, 1, 1, 3, 1, 5, 3, 1, 7, 3, 1, 13, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 17, 1, 1, 7, 1, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 37, 1, 1, 31, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 1, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 7, 1, 1, 23, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 13, 3, 1, 1, 3, 1, 5, 1, 1, 0, 3, 1, 0, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 7, 3, 1, 1, 1, 1, 19, 3, 1, 1, 3, 1, 5, 3, 1, 11, 3, 1, 0, 1, 1, 7, 3,
  1, 1, 3, 1, 5, 3, 1, 23, 3, 1, 0, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 47, 1, 1, 11, 1, 1, 0, 3,
  1, 1, 3, 1, 1, 3, 1, 0, 3, 1, 7, 1, 1, 17, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 11, 3,
  1, 1, 3, 1, 5, 3, 1, 29, 3, 1, 13, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 7, 3, 1, 0, 1, 1, 43, 3,
  1, 1, 3, 1, 5, 3, 1, 19, 3, 1, 0, 1, 1, 7, 3, 1, 1, 3, 1, 1, 3, 1, 0, 3, 1, 0, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 37, 3, 1, 0, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 1, 1, 1, 13, 3,
  1, 1, 1, 1, 5, 3, 1, 11, 3, 1, 0, 1, 1, 47, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 0, 3,
  1, 1, 1, 1, 5, 3, 1, 7, 3, 1, 11, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 7, 3,
  1, 1, 3, 1, 5, 3, 1, 43, 3, 1, 0, 1, 1, 11, 3, 1, 1, 3, 1, 5, 3, 1, 41, 3, 1, 0, 1, 1, 1, 3,
  1, 1, 3, 1, 5, 3, 1, 17, 3, 1, 7, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 13, 1, 1, 19, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 31, 1, 1, 23, 3, 1, 1, 3, 1, 5, 3, 1, 7, 1, 1, 0, 1, 1, 17, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 7, 3, 1, 1, 3, 1, 5, 3, 1, 11, 3, 1, 19, 1, 1, 29, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 53, 1, 1, 13, 3, 1, 1, 3, 1, 5, 3, 1, 23, 3, 1, 7, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 1, 3, 1, 0, 1, 1, 31, 3, 1, 1, 3, 1, 5, 3, 1, 13, 3, 1, 0, 1, 1, 11, 3,
  1, 1, 3, 1, 5, 3, 1, 7, 3, 1, 17, 1, 1, 0, 1, 1, 1, 3, 1, 5, 1, 1, 0, 3, 1, 29, 1, 1, 7, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 47, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 7, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 43, 1, 1, 1, 3,
  1, 1, 3, 1, 5, 3, 1, 11, 3, 1, 23, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 7, 3, 1, 0, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 1, 1, 59, 3, 1, 11, 1, 1, 7, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 13, 1,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 11, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 7, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 13, 3, 1, 0, 1, 1, 0, 3, 1, 1, 3, 1, 1, 3, 1, 0, 3, 1, 0, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 7, 3, 1, 19, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 1, 1, 1, 7, 3,
  1, 1, 3, 1, 5, 3, 1, 61, 3, 1, 0, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 11, 3, 1, 13, 1, 1, 53, 3,
  1, 1, 3, 1, 5, 3, 1, 19, 1, 1, 7, 1, 1, 1, 3, 1, 1, 3, 1, 5, 3, 1, 37, 3, 1, 11, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 23, 3, 1, 1, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 7, 3, 1, 0, 1, 1, 11, 3,
  1, 1, 3, 1, 5, 3, 1, 47, 3, 1, 0, 1, 1, 7, 3, 1, 1, 1, 1, 5, 3, 1, 0, 3, 1, 31, 1, 1, 0, 3,
  1, 1, 3, 1, 1, 3, 1, 17, 3, 1, 0, 1, 1, 29, 3, 1, 1, 3, 1, 5, 3, 1, 13, 3, 1, 7, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 37, 3, 1, 1, 1, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 17, 3,
  1, 1, 3, 1, 5, 3, 1, 7, 3, 1, 61, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 23, 1, 1, 7, 3,
  1, 1, 3, 1, 5, 3, 1, 41, 1, 1, 11, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 43, 3, 1, 0, 1, 1, 47, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 7, 1, 1, 1, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 19, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 17, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 1, 3, 1, 0, 1, 1, 13, 3,
  1, 1, 3, 1, 5, 3, 1, 29, 3, 1, 0, 1, 1, 7, 1, 1, 1, 3, 1, 5, 3, 1, 19, 3, 1, 0, 1, 1, 0, 1,
  1, 1, 3, 1, 5, 3, 1, 13, 3, 1, 41, 1, 1, 23, 3, 1, 1, 3, 1, 5, 3, 1, 11, 3, 1, 7, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 61, 3, 1, 1, 3, 1, 5, 3, 1, 1, 3, 1, 11, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 7, 3, 1, 0, 1, 1, 1, 3, 1, 1, 3, 1, 5, 3, 1, 23, 3, 1, 13, 1, 1, 7, 3,
  1, 1, 3, 1, 5, 1, 1, 0, 3, 1, 0, 1, 1, 17, 3, 1, 1, 3, 1, 5, 1, 1, 0, 3, 1, 0, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 7, 1, 1, 41, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 31, 3, 1, 43, 1, 1, 13, 3, 1, 1, 3, 1, 5, 3, 1, 7, 3, 1, 53, 1, 1, 0, 3,
  1, 1, 3, 1, 1, 3, 1, 11, 3, 1, 47, 1, 1, 7, 3, 1, 1, 3, 1, 5, 3, 1, 13, 3, 1, 17, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 11, 1, 1, 0, 1, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 7, 1, 1, 29, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 31, 1, 1, 11, 3, 1, 1, 3, 1, 5, 3, 1, 67, 3, 1, 59, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 7, 3, 1, 13, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 1, 1, 1, 7, 3,
  1, 1, 3, 1, 5, 3, 1, 17, 3, 1, 1, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 29, 1, 1, 0, 3,
  1, 1, 1, 1, 5, 3, 1, 71, 3, 1, 7, 1, 1, 31, 3, 1, 1, 3, 1, 5, 3, 1, 11, 1, 1, 0, 1, 1, 13, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 7, 3, 1, 11, 1, 1, 37, 3,
  1, 1, 3, 1, 5, 3, 1, 13, 3, 1, 0, 1, 1, 7, 3, 1, 1, 3, 1, 5, 3, 1, 29, 3, 1, 0, 1, 1, 11, 3,
  1, 1, 3, 1, 5, 3, 1, 23, 3, 1, 0, 1, 1, 0, 3, 1, 1, 3, 1, 1, 3, 1, 59, 1, 1, 7, 1, 1, 19, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 17, 1, 1, 67, 3, 1, 1, 3, 1, 5, 3, 1, 47, 3, 1, 13, 1, 1, 0, 3,
  1, 1, 1, 1, 5, 3, 1, 7, 3, 1, 0, 1, 1, 53, 3, 1, 1, 3, 1, 5, 3, 1, 41, 3, 1, 19, 1, 1, 7, 3,
  1, 1, 3, 1, 5, 3, 1, 1, 3, 1, 0, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 43, 3, 1, 7, 1, 1, 13, 1, 1, 1, 3, 1, 5, 3, 1, 17, 3, 1, 23, 1, 1, 1, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 11, 3, 1, 1, 3, 1, 5, 3, 1, 7, 3, 1, 0, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 37, 1, 1, 7, 3, 1, 1, 3, 1, 5, 3, 1, 31, 3, 1, 41, 1, 1, 1, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 53, 3, 1, 7, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 1, 1, 0, 3, 1, 13, 1, 1, 29, 3, 1, 1, 3, 1, 5, 3, 1, 11, 3, 1, 0, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 1, 3, 1, 73, 1, 1, 23, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 11, 1, 1, 7, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 19, 3, 1, 1, 3, 1, 1, 1, 1, 0, 3, 1, 0, 1, 1, 11, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 7, 1, 1, 71, 3, 1, 1, 3, 1, 5, 3, 1, 23, 3, 1, 61, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 13, 3, 1, 19, 1, 1, 0, 3, 1, 1, 1, 1, 5, 3, 1, 7, 3, 1, 43, 1, 1, 31, 3,
  1, 1, 3, 1, 5, 3, 1, 17, 3, 1, 0, 1, 1, 7, 3, 1, 1, 3, 1, 5, 3, 1, 37, 3, 1, 0, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 11, 3, 1, 1, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 7, 1, 1, 17, 1,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 11, 1, 1, 0, 3, 1, 1, 1, 1, 5, 3, 1, 0, 3, 1, 47, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 7, 3, 1, 23, 1, 1, 11, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 7, 3,
  1, 1, 3, 1, 5, 3, 1, 79, 3, 1, 0, 1, 1, 13, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 1, 1, 1, 61, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 7, 1, 1, 59, 3, 1, 1, 3, 1, 5, 3, 1, 13, 3, 1, 0, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 1, 1, 0, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 7, 3, 1, 0, 1, 1, 19, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 7, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 11, 1, 1, 23, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 13, 1, 1, 43, 3, 1, 1, 3, 1, 5, 3, 1, 1, 3, 1, 7, 1, 1, 11, 3,
  1, 1, 3, 1, 1, 3, 1, 31, 3, 1, 0, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 29, 1,
  1, 1, 3, 1, 5, 3, 1, 7, 3, 1, 0, 1, 1, 17, 3, 1, 1, 1, 1, 5, 3, 1, 19, 3, 1, 0, 1, 1, 7, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 59, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 37, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 11, 3, 1, 7, 1, 1, 1, 3, 1, 1, 3, 1, 5, 3, 1, 43, 3, 1, 29, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 11, 1, 1, 1, 3, 1, 1, 3, 1, 5, 1, 1, 7, 3, 1, 17, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 41, 1, 1, 7, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 13, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 67, 3, 1, 0, 1, 1, 31, 3, 1, 1, 3, 1, 5, 3, 1, 29, 3, 1, 7, 1, 1, 53, 3,
  1, 1, 3, 1, 1, 3, 1, 0, 3, 1, 0, 1, 1, 19, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 47, 3,
  1, 1, 3, 1, 5, 3, 1, 7, 3, 1, 0, 1, 1, 13, 3, 1, 1, 3, 1, 1, 3, 1, 1, 3, 1, 0, 1, 1, 7, 3,
  1, 1, 3, 1, 5, 3, 1, 73, 3, 1, 19, 1, 1, 41, 3, 1, 1, 3, 1, 5, 3, 1, 13, 3, 1, 11, 1, 1, 17, 3,
  1, 1, 3, 1, 5, 1, 1, 37, 3, 1, 7, 1, 1, 23, 3, 1, 1, 3, 1, 5, 3, 1, 71, 3, 1, 1, 1, 1, 11, 3,
  1, 1, 3, 1, 5, 3, 1, 19, 3, 1, 0, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 7, 3, 1, 0, 1, 1, 0, 3,
  1, 1, 1, 1, 5, 3, 1, 53, 3, 1, 13, 1, 1, 7, 3, 1, 1, 3, 1, 5, 3, 1, 23, 3, 1, 0, 1, 1, 67, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 17, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 7, 1, 1, 37, 3,
  1, 1, 3, 1, 5, 3, 1, 11, 3, 1, 83, 1, 1, 0, 1, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 13, 3,
  1, 1, 3, 1, 5, 3, 1, 7, 3, 1, 11, 1, 1, 29, 3, 1, 1, 3, 1, 5, 3, 1, 31, 1, 1, 0, 1, 1, 7, 3,
  1, 1, 3, 1, 5, 3, 1, 13, 3, 1, 0, 1, 1, 11, 3, 1, 1, 3, 1, 5, 3, 1, 17, 3, 1, 0, 1, 1, 19, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 1, 1, 1, 0, 3, 1, 1, 3, 1, 5, 1, 1, 0, 3, 1, 71, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 1, 3, 1, 29, 1, 1, 17, 3, 1, 1, 3, 1, 5, 3, 1, 7, 1, 1, 13, 1, 1, 79, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 7, 1, 1, 1, 3, 1, 5, 3, 1, 11, 3, 1, 0, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 61, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 19, 3, 1, 7, 1, 1, 43, 3,
  1, 1, 3, 1, 5, 3, 1, 29, 3, 1, 37, 1, 1, 13, 3, 1, 1, 3, 1, 1, 3, 1, 41, 3, 1, 17, 1, 1, 1, 3,
  1, 1, 3, 1, 5, 3, 1, 7, 3, 1, 0, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 13, 3, 1, 53, 1, 1, 7, 3,
  1, 1, 1, 1, 5, 1, 1, 89, 3, 1, 0, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 73, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 23, 3, 1, 7, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 71, 3,
  1, 1, 3, 1, 5, 3, 1, 11, 3, 1, 13, 1, 1, 0, 3, 1, 1, 3, 1, 1, 3, 1, 7, 3, 1, 41, 1, 1, 1, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 11, 1, 1, 7, 3, 1, 1, 3, 1, 5, 3, 1, 47, 3, 1, 79, 1, 1, 17, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 11, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 7, 1, 1, 13, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 19, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 37, 3, 1, 23, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 7, 3, 1, 1, 1, 1, 0, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 7, 3,
  1, 1, 3, 1, 5, 3, 1, 1, 3, 1, 17, 1, 1, 0, 3, 1, 1, 1, 1, 5, 3, 1, 11, 3, 1, 0, 1, 1, 83, 3,
  1, 1, 3, 1, 5, 3, 1, 31, 3, 1, 7, 1, 1, 47, 3, 1, 1, 3, 1, 5, 1, 1, 0, 3, 1, 11, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 37, 3, 1, 1, 3, 1, 5, 3, 1, 7, 3, 1, 29, 1, 1, 11, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 7, 3, 1, 1, 3, 1, 5, 3, 1, 17, 3, 1, 43, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 1, 1, 31, 1, 1, 13, 3, 1, 1, 3, 1, 5, 3, 1, 79, 3, 1, 7, 1, 1, 0, 3,
  1, 1, 3, 1, 5, 3, 1, 0, 3, 1, 0, 1, 1, 17, 3, 1, 1, 3, 1, 5, 3, 1, 1, 3, 1, 0, 1, 1, 19, 1,
  1, 1, 3, 1, 5, 3, 1, 7, 3, 1, 0, 1, 1, 0, 3, 1, 1, 3
]

private def goodPrimes2 : List ℕ := [
  293, 311, 317, 347, 353, 383, 389, 401, 419, 431, 443, 449, 461, 467, 503, 521, 557, 563, 569, 587,
  593, 599, 617, 641, 647, 653, 659, 677, 683, 701, 719, 743, 761, 773, 797, 809, 821, 827, 839, 857,
  863, 881, 887, 911, 929, 941, 947, 953, 971, 977, 983, 1013, 1019, 1031, 1049, 1061, 1091, 1097, 1103, 1109,
  1151, 1163, 1181, 1187, 1193, 1217, 1223, 1229, 1259, 1277, 1289, 1301, 1307, 1319, 1361, 1367, 1373, 1409, 1427, 1433,
  1439, 1451, 1481, 1487, 1493, 1499, 1523, 1553, 1559, 1571, 1583, 1607, 1613, 1619, 1637, 1667, 1697, 1709, 1721, 1733,
  1787, 1811, 1847, 1871, 1877, 1889, 1901, 1907, 1931, 1949, 1973, 1979, 1997, 2003, 2039, 2063, 2069, 2081, 2087, 2099,
  2111, 2129, 2141, 2153, 2207, 2213, 2237, 2243, 2273, 2297, 2309, 2333, 2339, 2351, 2381, 2393, 2399, 2411, 2417, 2423,
  2441, 2447, 2459, 2477
]

private def witsGood2 : List ℕ := [
  1, 3, 0, 1, 3, 1, 1, 3, 5, 1, 3, 0, 1, 3, 0, 1, 3, 17, 1, 3, 7, 1, 3, 5, 1, 3, 11, 1, 3, 0,
  1, 3, 0, 1, 3, 1, 1, 3, 5, 1, 3, 7, 1, 3, 13, 1, 3, 0, 1, 3, 0, 1, 1, 5, 1, 3, 0, 1, 3, 11,
  1, 3, 7, 1, 1, 0, 1, 1, 5, 1, 3, 0, 1, 3, 19, 1, 3, 0, 1, 3, 0, 1, 3, 5, 1, 3, 0, 1, 3, 0,
  1, 3, 11, 1, 3, 1, 1, 3, 5, 1, 3, 1, 1, 3, 7, 1, 3, 0, 1, 1, 1, 1, 1, 5, 1, 3, 0, 1, 3, 17,
  1, 3, 13, 1, 3, 7, 1, 3, 5, 1, 3, 19, 1, 3, 0, 1, 3, 0, 1, 3, 0, 1, 3, 5, 1, 3, 1, 1, 3, 0,
  1, 3, 0, 1, 3, 0, 1, 3, 5, 1, 3, 13, 1, 3, 0, 1, 3, 7, 1, 3, 17, 1, 3, 5, 1, 1, 0, 1, 3, 0,
  1, 1, 0, 1, 3, 0, 1, 3, 5, 1, 3, 11, 1, 3, 0, 1, 1, 0, 1, 3, 13, 1, 3, 5, 1, 3, 0, 1, 3, 7,
  1, 3, 1, 1, 3, 0, 1, 3, 5, 1, 1, 17, 1, 3, 1, 1, 3, 0, 1, 3, 7, 1, 3, 5, 1, 3, 0, 1, 3, 1,
  1, 3, 0, 1, 3, 19, 1, 3, 5, 1, 3, 7, 1, 3, 0, 1, 3, 1, 1, 3, 0, 1, 3, 5, 1, 3, 0, 1, 3, 0,
  1, 3, 7, 1, 3, 0, 1, 3, 5, 1, 3, 23, 1, 3, 0, 1, 1, 0, 1, 3, 11, 1, 3, 5, 1, 3, 0, 1, 3, 0,
  1, 3, 19, 1, 3, 29, 1, 3, 5, 1, 1, 0, 1, 3, 7, 1, 3, 13, 1, 3, 0, 1, 3, 1, 1, 1, 0, 1, 3, 0,
  1, 1, 0, 1, 3, 7, 1, 3, 5, 1, 3, 0, 1, 3, 0, 1, 3, 0, 1, 3, 23, 1, 3, 1, 1, 3, 7, 1, 3, 19,
  1, 3, 0, 1, 3, 0, 1, 3, 1, 1, 3, 0, 1, 3, 17, 1, 3, 7, 1, 3, 0, 1, 3, 1, 1, 3, 0, 1, 3, 11,
  1, 3, 29, 1, 3, 13, 1, 1, 5, 1, 3, 0, 1, 3, 0, 1, 3, 0, 1, 3, 0, 1, 3, 5, 1, 3, 19, 1, 3, 7,
  1, 3, 11, 1, 3, 17, 1, 3, 5, 1, 3, 0, 1, 3, 1, 1, 3, 0, 1, 1, 7, 1, 1, 5, 1, 3, 0, 1, 3, 0,
  1, 3, 0, 1, 1, 11, 1, 3, 5, 1, 3, 7, 1, 3, 0, 1, 3, 0, 1, 3, 0, 1, 3, 5, 1, 3, 17, 1, 3, 1,
  1, 3, 1, 1, 3, 0, 1, 3, 5, 1, 3, 31, 1, 3, 0, 1, 3, 1, 1, 3, 0, 1, 3, 5, 1, 3, 0, 1, 1, 0,
  1, 3, 13, 1, 3, 0, 1, 3, 5, 1, 3, 11, 1, 3, 7, 1, 3, 17, 1, 3, 19, 1, 3, 5, 1, 3, 0, 1, 3, 0,
  1, 3, 0, 1, 3, 1, 1, 1, 5, 1, 3, 13, 1, 1, 11, 1, 3, 23, 1, 3, 0, 1, 3, 5, 1, 3, 7, 1, 1, 0,
  1, 3, 0, 1, 3, 0, 1, 3, 5, 1, 3, 0, 1, 1, 31, 1, 3, 7, 1, 3, 1, 1, 3, 5, 1, 3, 0, 1, 3, 0,
  1, 3, 0, 1, 3, 0, 1, 3, 5, 1, 3, 1, 1, 3, 37, 1, 3, 0, 1, 1, 11, 1, 3, 5, 1, 3, 1, 1, 3, 7,
  1, 3, 0, 1, 3, 0, 1, 3, 5, 1, 3, 0, 1, 3, 19, 1, 3, 0, 1, 3, 7, 1, 3, 5, 1, 3, 1, 1, 3, 0,
  1, 3, 0, 1, 1, 0, 1, 3, 5, 1, 3, 7, 1, 3, 0, 1, 3, 31, 1, 3, 17, 1, 3, 5, 1, 3, 11, 1, 3, 0,
  1, 3, 7, 1, 3, 23, 1, 1, 5, 1, 3, 1, 1, 3, 0, 1, 3, 13, 1, 3, 0, 1, 1, 5, 1, 3, 0, 1, 3, 11,
  1, 3, 0, 1, 3, 37, 1, 3, 5, 1, 1, 17, 1, 3, 7, 1, 3, 41, 1, 3, 1, 1, 3, 5, 1, 3, 13, 1, 3, 0,
  1, 3, 11, 1, 3, 1, 1, 3, 5, 1, 3, 0, 1, 3, 23, 1, 3, 1, 1, 3, 31, 1, 3, 5, 1, 1, 7, 1, 3, 0,
  1, 3, 17, 1, 3, 11, 1, 3, 5, 1, 3, 0, 1, 3, 0, 1, 3, 7, 1, 3, 0, 1, 3, 5, 1, 3, 0, 1, 3, 0,
  1, 3, 1, 1, 3, 19, 1, 3, 1, 1, 3, 0, 1, 3, 13, 1, 1, 29, 1, 3, 0, 1, 3, 5, 1, 3, 37, 1, 3, 7,
  1, 1, 0, 1, 3, 0, 1, 3, 5, 1, 3, 11, 1, 3, 0, 1, 3, 0, 1, 3, 7, 1, 3, 5, 1, 3, 43, 1, 3, 1,
  1, 3, 19, 1, 3, 0, 1, 3, 1, 1, 3, 7, 1, 3, 1, 1, 1, 0, 1, 3, 0, 1, 3, 5, 1, 3, 0, 1, 3, 0,
  1, 3, 7, 1, 3, 0, 1, 3, 5, 1, 3, 0, 1, 3, 29, 1, 3, 11, 1, 3, 0, 1, 3, 1, 1, 1, 0, 1, 3, 19,
  1, 3, 0, 1, 3, 17, 1, 3, 5, 1, 3, 13, 1, 3, 7, 1, 3, 37, 1, 3, 11, 1, 1, 5, 1, 1, 31, 1, 3, 0,
  1, 3, 0, 1, 3, 7, 1, 3, 5, 1, 1, 23, 1, 3, 0, 1, 3, 0, 1, 3, 13, 1, 3, 5, 1, 3, 7, 1, 3, 1,
  1, 3, 0, 1, 3, 43, 1, 1, 1, 1, 3, 29, 1, 3, 0, 1, 3, 7, 1, 3, 0, 1, 3, 1, 1, 3, 11, 1, 3, 13,
  1, 3, 0, 1, 3, 0, 1, 3, 5, 1, 3, 0, 1, 3, 1, 1, 3, 17, 1, 3, 23, 1, 3, 5, 1, 3, 0, 1, 3, 7,
  1, 3, 0, 1, 3, 0, 1, 3, 5, 1, 3, 0, 1, 1, 0, 1, 3, 0, 1, 3, 7, 1, 3, 5, 1, 3, 0, 1, 3, 0,
  1, 3, 11, 1, 1, 0, 1, 3, 5, 1, 3, 7, 1, 3, 0, 1, 3, 13, 1, 1, 1
]

private lemma goodPrimes1_sorted : isSorted goodPrimes1 = true := by decide +kernel
private lemma goodPrimes1_cover : checkFiltPrimeCover good1 287 goodPrimes1 witsGood1 = true := by
  decide +kernel
private lemma witsGood1_len : witsGood1.length = 4218 := by decide +kernel
private lemma goodPrimes1_ge_307 : goodPrimes1.all (fun x => decide (307 ≤ x)) = true := by
  decide +kernel

private lemma goodPrimes2_sorted : isSorted goodPrimes2 = true := by decide +kernel
private lemma goodPrimes2_cover : checkFiltPrimeCover good2 289 goodPrimes2 witsGood2 = true := by
  decide +kernel
private lemma witsGood2_len : witsGood2.length = 1101 := by decide +kernel
private lemma goodPrimes2_ge_293 : goodPrimes2.all (fun x => decide (293 ≤ x)) = true := by
  decide +kernel

-- Early-exit checkers handling both E' = 1 and E' = 7
private def checkQ111 (p d1 sp : ℕ) : List ℕ → Bool
  | [] => true
  | q :: rest =>
    if 2 * sp ≤ d1 * q then true
    else if d1 * q ≤ sp || q < p + 2 then checkQ111 p d1 sp rest
    else
      let sm := sp * (q + 1)
      let D := d1 * q - sp
      ((sm - 1) % D != 0) && ((sm - 7) % D != 0) && checkQ111 p d1 sp rest

private lemma checkQ111_sound {p d1 sp q : ℕ} {qs : List ℕ}
    (hchk : checkQ111 p d1 sp qs = true) (hsort : isSorted qs = true)
    (hq_mem : q ∈ qs) (hqlt : p + 2 ≤ q) (hlo : sp < d1 * q) (hhi : d1 * q < 2 * sp) :
    (sp * (q + 1) - 1) % (d1 * q - sp) ≠ 0 ∧ (sp * (q + 1) - 7) % (d1 * q - sp) ≠ 0 := by
  induction qs with
  | nil => simp at hq_mem
  | cons q0 rest ih =>
    simp only [checkQ111] at hchk
    by_cases hstop : 2 * sp ≤ d1 * q0
    · rcases List.mem_cons.mp hq_mem with rfl | hq_rest
      · omega
      · have hlt : q0 < q := isSorted_head_lt hsort hq_rest
        have : d1 * q0 ≤ d1 * q := Nat.mul_le_mul_left d1 (le_of_lt hlt)
        omega
    · simp only [hstop, ↓reduceIte] at hchk
      by_cases hskip : d1 * q0 ≤ sp ∨ q0 < p + 2
      · have hskip_b : (decide (d1 * q0 ≤ sp) || decide (q0 < p + 2)) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hskip
        simp only [hskip_b, ↓reduceIte] at hchk
        rcases List.mem_cons.mp hq_mem with rfl | hq_rest
        · omega
        · exact ih hchk (isSorted_tail hsort) hq_rest
      · have hskip_b : (decide (d1 * q0 ≤ sp) || decide (q0 < p + 2)) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact not_or.mp hskip
        simp only [hskip_b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
        rcases List.mem_cons.mp hq_mem with rfl | hq_rest
        · exact ⟨hchk.1.1, hchk.1.2⟩
        · exact ih hchk.2 (isSorted_tail hsort) hq_rest

private def checkP111 (Mp Sp pHi : ℕ) (ps qs : List ℕ) : Bool :=
  ps.all fun p =>
    if pHi < p then true
    else
      let sp := Sp * (p + 1)
      let d1 := Mp * p - sp
      checkQ111 p d1 sp qs

private lemma checkP111_sound {Mp Sp pHi p q : ℕ} {ps qs : List ℕ}
    (hchk : checkP111 Mp Sp pHi ps qs = true) (hsort : isSorted qs = true)
    (hp_mem : p ∈ ps) (hq_mem : q ∈ qs) (hphi : p ≤ pHi) (hqlt : p + 2 ≤ q)
    (hlo : Sp * (p + 1) < (Mp * p - Sp * (p + 1)) * q)
    (hhi : (Mp * p - Sp * (p + 1)) * q < 2 * (Sp * (p + 1))) :
    (Sp * (p + 1) * (q + 1) - 1) % ((Mp * p - Sp * (p + 1)) * q - Sp * (p + 1)) ≠ 0 ∧
    (Sp * (p + 1) * (q + 1) - 7) % ((Mp * p - Sp * (p + 1)) * q - Sp * (p + 1)) ≠ 0 := by
  have h1 := List.all_eq_true.mp hchk p hp_mem
  have hnot : ¬ (pHi < p) := by omega
  simp only [hnot, ↓reduceIte] at h1
  exact checkQ111_sound h1 hsort hq_mem hqlt hlo hhi

private def checkQ112 (p d1 sp : ℕ) : List ℕ → Bool
  | [] => true
  | q :: rest =>
    if 2 * sp ≤ d1 * q then true
    else if d1 * q ≤ sp || q < p + 2 then checkQ112 p d1 sp rest
    else
      let sm := sp * (q + 1)
      let D := d1 * q - sp
      let r0 := sm / D + 1
      (D * (r0 * r0) + 1 != sm * r0 + sm) &&
        (D * (r0 * r0) + 7 != sm * r0 + sm) && checkQ112 p d1 sp rest

private lemma checkQ112_sound {p d1 sp q : ℕ} {qs : List ℕ}
    (hchk : checkQ112 p d1 sp qs = true) (hsort : isSorted qs = true)
    (hq_mem : q ∈ qs) (hqlt : p + 2 ≤ q) (hlo : sp < d1 * q) (hhi : d1 * q < 2 * sp) :
    let sm := sp * (q + 1)
    let D := d1 * q - sp
    let r0 := sm / D + 1
    D * (r0 * r0) + 1 ≠ sm * r0 + sm ∧ D * (r0 * r0) + 7 ≠ sm * r0 + sm := by
  induction qs with
  | nil => simp at hq_mem
  | cons q0 rest ih =>
    simp only [checkQ112] at hchk
    by_cases hstop : 2 * sp ≤ d1 * q0
    · rcases List.mem_cons.mp hq_mem with rfl | hq_rest
      · omega
      · have hlt : q0 < q := isSorted_head_lt hsort hq_rest
        have : d1 * q0 ≤ d1 * q := Nat.mul_le_mul_left d1 (le_of_lt hlt)
        omega
    · simp only [hstop, ↓reduceIte] at hchk
      by_cases hskip : d1 * q0 ≤ sp ∨ q0 < p + 2
      · have hskip_b : (decide (d1 * q0 ≤ sp) || decide (q0 < p + 2)) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hskip
        simp only [hskip_b, ↓reduceIte] at hchk
        rcases List.mem_cons.mp hq_mem with rfl | hq_rest
        · omega
        · exact ih hchk (isSorted_tail hsort) hq_rest
      · have hskip_b : (decide (d1 * q0 ≤ sp) || decide (q0 < p + 2)) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact not_or.mp hskip
        simp only [hskip_b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
        rcases List.mem_cons.mp hq_mem with rfl | hq_rest
        · exact ⟨hchk.1.1, hchk.1.2⟩
        · exact ih hchk.2 (isSorted_tail hsort) hq_rest

private def checkP112 (Mp Sp pHi : ℕ) (ps qs : List ℕ) : Bool :=
  ps.all fun p =>
    if pHi < p then true
    else
      let sp := Sp * (p + 1)
      let d1 := Mp * p - sp
      checkQ112 p d1 sp qs

private lemma checkP112_sound {Mp Sp pHi p q : ℕ} {ps qs : List ℕ}
    (hchk : checkP112 Mp Sp pHi ps qs = true) (hsort : isSorted qs = true)
    (hp_mem : p ∈ ps) (hq_mem : q ∈ qs) (hphi : p ≤ pHi) (hqlt : p + 2 ≤ q)
    (hlo : Sp * (p + 1) < (Mp * p - Sp * (p + 1)) * q)
    (hhi : (Mp * p - Sp * (p + 1)) * q < 2 * (Sp * (p + 1))) :
    let sm := Sp * (p + 1) * (q + 1)
    let D := (Mp * p - Sp * (p + 1)) * q - Sp * (p + 1)
    let r0 := sm / D + 1
    D * (r0 * r0) + 1 ≠ sm * r0 + sm ∧ D * (r0 * r0) + 7 ≠ sm * r0 + sm := by
  have h1 := List.all_eq_true.mp hchk p hp_mem
  have hnot : ¬ (pHi < p) := by omega
  simp only [hnot, ↓reduceIte] at h1
  exact checkQ112_sound h1 hsort hq_mem hqlt hlo hhi

private def checkQ121 (Mp p d1 sp : ℕ) : List ℕ → Bool
  | [] => true
  | q :: rest =>
    if 579 * sp ≤ 289 * d1 * q then true
    else if q < p + 2 then checkQ121 Mp p d1 sp rest
    else
      let sm := sp * (q * q + q + 1)
      let mv := Mp * p * (q * q)
      if mv ≤ sm then checkQ121 Mp p d1 sp rest
      else
        let D := mv - sm
        ((sm - 1) % D != 0) && ((sm - 7) % D != 0) && checkQ121 Mp p d1 sp rest

private lemma checkQ121_sound {Mp p d1 sp q : ℕ} {qs : List ℕ}
    (hchk : checkQ121 Mp p d1 sp qs = true) (hsort : isSorted qs = true)
    (hq_mem : q ∈ qs) (hqlt : p + 2 ≤ q)
    (hdef : sp * (q * q + q + 1) < Mp * p * (q * q))
    (hhi : 289 * d1 * q < 579 * sp) :
    (sp * (q * q + q + 1) - 1) % (Mp * p * (q * q) - sp * (q * q + q + 1)) ≠ 0 ∧
    (sp * (q * q + q + 1) - 7) % (Mp * p * (q * q) - sp * (q * q + q + 1)) ≠ 0 := by
  induction qs with
  | nil => simp at hq_mem
  | cons q0 rest ih =>
    simp only [checkQ121] at hchk
    by_cases hstop : 579 * sp ≤ 289 * d1 * q0
    · rcases List.mem_cons.mp hq_mem with rfl | hq_rest
      · omega
      · have hlt : q0 < q := isSorted_head_lt hsort hq_rest
        have : 289 * d1 * q0 ≤ 289 * d1 * q := Nat.mul_le_mul_left (289 * d1) (le_of_lt hlt)
        omega
    · simp only [hstop, ↓reduceIte] at hchk
      by_cases hq0 : q0 < p + 2
      · simp only [hq0, ↓reduceIte] at hchk
        rcases List.mem_cons.mp hq_mem with rfl | hq_rest
        · omega
        · exact ih hchk (isSorted_tail hsort) hq_rest
      · simp only [hq0, ↓reduceIte] at hchk
        by_cases hmv : Mp * p * (q0 * q0) ≤ sp * (q0 * q0 + q0 + 1)
        · simp only [hmv, ↓reduceIte] at hchk
          rcases List.mem_cons.mp hq_mem with rfl | hq_rest
          · omega
          · exact ih hchk (isSorted_tail hsort) hq_rest
        · simp only [hmv, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
          rcases List.mem_cons.mp hq_mem with rfl | hq_rest
          · exact ⟨hchk.1.1, hchk.1.2⟩
          · exact ih hchk.2 (isSorted_tail hsort) hq_rest

private def checkP121 (Mp Sp pHi : ℕ) (ps qs : List ℕ) : Bool :=
  ps.all fun p =>
    if pHi < p then true
    else
      let sp := Sp * (p + 1)
      let d1 := Mp * p - sp
      checkQ121 Mp p d1 sp qs

private lemma checkP121_sound {Mp Sp pHi p q : ℕ} {ps qs : List ℕ}
    (hchk : checkP121 Mp Sp pHi ps qs = true) (hsort : isSorted qs = true)
    (hp_mem : p ∈ ps) (hq_mem : q ∈ qs) (hphi : p ≤ pHi) (hqlt : p + 2 ≤ q)
    (hdef : Sp * (p + 1) * (q * q + q + 1) < Mp * p * (q * q))
    (hhi : 289 * (Mp * p - Sp * (p + 1)) * q < 579 * (Sp * (p + 1))) :
    (Sp * (p + 1) * (q * q + q + 1) - 1) % (Mp * p * (q * q) - Sp * (p + 1) * (q * q + q + 1)) ≠ 0 ∧
    (Sp * (p + 1) * (q * q + q + 1) - 7) % (Mp * p * (q * q) - Sp * (p + 1) * (q * q + q + 1)) ≠ 0 := by
  have h1 := List.all_eq_true.mp hchk p hp_mem
  have hnot : ¬ (pHi < p) := by omega
  simp only [hnot, ↓reduceIte] at h1
  exact checkQ121_sound h1 hsort hq_mem hqlt hdef hhi

private def checkP211 (Mp Sp pHi : ℕ) (ps qs : List ℕ) : Bool :=
  ps.all fun p =>
    if pHi < p then true
    else
      let sp := Sp * (p * p + p + 1)
      let d1 := Mp * (p * p) - sp
      checkQ111 p d1 sp qs

private lemma checkP211_sound {Mp Sp pHi p q : ℕ} {ps qs : List ℕ}
    (hchk : checkP211 Mp Sp pHi ps qs = true) (hsort : isSorted qs = true)
    (hp_mem : p ∈ ps) (hq_mem : q ∈ qs) (hphi : p ≤ pHi) (hqlt : p + 2 ≤ q)
    (hlo : Sp * (p * p + p + 1) < (Mp * (p * p) - Sp * (p * p + p + 1)) * q)
    (hhi : (Mp * (p * p) - Sp * (p * p + p + 1)) * q < 2 * (Sp * (p * p + p + 1))) :
    (Sp * (p * p + p + 1) * (q + 1) - 1) %
      ((Mp * (p * p) - Sp * (p * p + p + 1)) * q - Sp * (p * p + p + 1)) ≠ 0 ∧
    (Sp * (p * p + p + 1) * (q + 1) - 7) %
      ((Mp * (p * p) - Sp * (p * p + p + 1)) * q - Sp * (p * p + p + 1)) ≠ 0 := by
  have h1 := List.all_eq_true.mp hchk p hp_mem
  have hnot : ¬ (pHi < p) := by omega
  simp only [hnot, ↓reduceIte] at h1
  exact checkQ111_sound h1 hsort hq_mem hqlt hlo hhi

-- Four single-shard decide +kernel certificates for (1,1,1): M' = 226359525, S' = 225572864
private lemma chk_111 :
    checkP111 226359525 225572864 859 goodPrimes1 goodPrimes1 = true := by decide +kernel

private lemma chk_112 :
    checkP112 226359525 225572864 859 goodPrimes1 goodPrimes1 = true := by decide +kernel

private lemma chk_121 :
    checkP121 226359525 225572864 859 goodPrimes1 goodPrimes2 = true := by decide +kernel

private lemma chk_211 :
    checkP211 226359525 225572864 859 goodPrimes2 goodPrimes1 = true := by decide +kernel

/- ### 5. Algebraic helper lemmas -/

private lemma div2_eq_1_or_7 {A B : ℕ}
    (h : 2 * A = 2 * B + 2 ∨ 2 * A = 2 * B + 14) : A = B + 1 ∨ A = B + 7 := by
  rcases h with h1 | h7 <;> [left; right] <;> omega

private lemma div2_lt {A B : ℕ} (h : 2 * A < 2 * B) : A < B := by omega

private lemma close_r1_gen {mv sm r E' : ℕ}
    (hdef : sm < mv) (hsmE : E' ≤ sm)
    (heq : sm * (r + 1) = mv * r + E')
    (hndiv : (sm - E') % (mv - sm) ≠ 0) : False := by
  have hmul : (mv - sm) * r = sm - E' := by
    zify [le_of_lt hdef, hsmE] at heq ⊢
    linarith
  exact hndiv (by rw [← hmul, Nat.mul_mod_right])

private lemma close_r1_1_or_7 {mv sm r : ℕ}
    (hdef : sm < mv) (hsm7 : 7 ≤ sm)
    (heq : sm * (r + 1) = mv * r + 1 ∨ sm * (r + 1) = mv * r + 7)
    (hndiv : (sm - 1) % (mv - sm) ≠ 0 ∧ (sm - 7) % (mv - sm) ≠ 0) : False := by
  rcases heq with h1 | h7
  · exact close_r1_gen hdef (by omega) h1 hndiv.1
  · exact close_r1_gen hdef hsm7 h7 hndiv.2

private lemma close_r2_gen {mv sm r E' : ℕ}
    (hE'1 : 1 ≤ E') (hsmE : E' < sm) (hdef : sm < mv)
    (heq : sm * (r * r + r + 1) = mv * (r * r) + E')
    (hneq :
      let D := mv - sm
      let r0 := sm / D + 1
      D * (r0 * r0) + E' ≠ sm * r0 + sm) : False := by
  set D := mv - sm
  have hD_pos : 0 < D := by omega
  have hquad : D * (r * r) + E' = sm * r + sm := by
    have h1 : (D + sm) * (r * r) + E' = sm * (r * r + r + 1) := by
      have : D + sm = mv := by omega
      rw [this]; exact heq.symm
    nlinarith
  have hDr_gt : sm < D * r := by
    by_contra hle
    have h1 : D * (r * r) ≤ sm * r := by
      calc D * (r * r) = (D * r) * r := by ring
        _ ≤ sm * r := Nat.mul_le_mul_right r (by omega)
    omega
  set r0 := sm / D + 1
  have hr_ge : r0 ≤ r := by
    have hdiv := Nat.div_add_mod sm D
    have hmod := Nat.mod_lt sm hD_pos
    have : D * (sm / D) < D * r := by omega
    have : sm / D < r := Nat.lt_of_mul_lt_mul_left this
    omega
  have hr_lt : r < r0 + 1 := by
    by_contra hge
    have hr2 : sm / D + 2 ≤ r := by omega
    have hdiv := Nat.div_add_mod sm D
    have hmod := Nat.mod_lt sm hD_pos
    have hDr_ge : sm + D + 1 ≤ D * r := by
      have h1 : D * (sm / D + 2) ≤ D * r := Nat.mul_le_mul_left D hr2
      nlinarith
    have hdiff_ge : D + 1 ≤ D * r - sm := by omega
    have hprod_ge : sm + 1 ≤ r * (D * r - sm) := by
      have h1 : (sm / D + 2) * (D + 1) ≤ r * (D * r - sm) := Nat.mul_le_mul hr2 hdiff_ge
      nlinarith
    have hprod_eq : r * (D * r - sm) = sm - E' := by
      zify [le_of_lt hDr_gt, le_of_lt hsmE] at hquad ⊢
      nlinarith
    omega
  have hr_eq : r = r0 := by omega
  subst hr_eq
  exact hneq hquad

private lemma close_r2_1_or_7 {mv sm r : ℕ}
    (hsm7 : 7 < sm) (hdef : sm < mv)
    (heq : sm * (r * r + r + 1) = mv * (r * r) + 1 ∨ sm * (r * r + r + 1) = mv * (r * r) + 7)
    (hneq :
      let D := mv - sm
      let r0 := sm / D + 1
      D * (r0 * r0) + 1 ≠ sm * r0 + sm ∧ D * (r0 * r0) + 7 ≠ sm * r0 + sm) : False := by
  rcases heq with h1 | h7
  · exact close_r2_gen (by norm_num) (by omega) hdef h1 hneq.1
  · exact close_r2_gen (by norm_num) hsm7 hdef h7 hneq.2

private lemma frac_mono_1 {x y : ℕ} (hxy : x ≤ y) : (y + 1) * x ≤ (x + 1) * y := by
  nlinarith

private lemma frac_mono_2 {x y : ℕ} (hxy : x ≤ y) :
    (y * y + y + 1) * (x * x) ≤ (x * x + x + 1) * (y * y) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hxy
  have hident : (x * x + x + 1) * ((x + k) * (x + k)) =
      ((x + k) * (x + k) + (x + k) + 1) * (x * x) + (k * x * (x + k) + k * (2 * x + k)) := by ring
  rw [hident]; exact Nat.le_add_right _ _

private lemma ub_r1 {mv sm r0 r : ℕ} (hr0 : r0 ≤ r) (hr0_pos : 0 < r0)
    (hab : mv * r < sm * (r + 1)) : mv * r0 < sm * (r0 + 1) := by
  have hr_pos : 0 < r := by omega
  have h1 := frac_mono_1 hr0
  have h2 : mv * r0 * r < sm * (r0 + 1) * r := by
    calc mv * r0 * r = (mv * r) * r0 := by ring
      _ < (sm * (r + 1)) * r0 := Nat.mul_lt_mul_of_pos_right hab hr0_pos
      _ = sm * ((r + 1) * r0) := by ring
      _ ≤ sm * ((r0 + 1) * r) := Nat.mul_le_mul_left sm h1
      _ = sm * (r0 + 1) * r := by ring
  exact Nat.lt_of_mul_lt_mul_right h2

private lemma ub_r2 {mv sm r0 r : ℕ} (hr0 : r0 ≤ r) (hr0_pos : 0 < r0)
    (hab : mv * (r * r) < sm * (r * r + r + 1)) : mv * (r0 * r0) < sm * (r0 * r0 + r0 + 1) := by
  have hr_pos : 0 < r := by omega
  have hr2_pos : 0 < r * r := by positivity
  have h1 := frac_mono_2 hr0
  have h2 : mv * (r0 * r0) * (r * r) < sm * (r0 * r0 + r0 + 1) * (r * r) := by
    calc mv * (r0 * r0) * (r * r) = (mv * (r * r)) * (r0 * r0) := by ring
      _ < (sm * (r * r + r + 1)) * (r0 * r0) := Nat.mul_lt_mul_of_pos_right hab (by positivity)
      _ = sm * ((r * r + r + 1) * (r0 * r0)) := by ring
      _ ≤ sm * ((r0 * r0 + r0 + 1) * (r * r)) := Nat.mul_le_mul_left sm h1
      _ = sm * (r0 * r0 + r0 + 1) * (r * r) := by ring
  exact Nat.lt_of_mul_lt_mul_right h2

private lemma q_hi_from_r1 {mv_p sp q : ℕ} (hsp_lt : sp < mv_p)
    (hab : mv_p * q * (q + 2) < sp * (q + 1) * (q + 3)) :
    (mv_p - sp) * q < 2 * sp := by
  set d1 := mv_p - sp
  have hsum : d1 + sp = mv_p := by omega
  have h1 : d1 * q * (q + 2) < 2 * sp * (q + 2) := by
    have heq1 : (d1 + sp) * q * (q + 2) = d1 * q * (q + 2) + sp * q * (q + 2) := by ring
    have heq2 : sp * (q + 1) * (q + 3) = sp * q * (q + 2) + sp * (2 * q + 3) := by ring
    rw [← hsum] at hab
    nlinarith
  exact Nat.lt_of_mul_lt_mul_right h1

private lemma q_hi_from_r2 {mv_p sp q : ℕ} (hsp_lt : sp < mv_p)
    (hab : mv_p * q * ((q + 2) * (q + 2)) < sp * (q + 1) * ((q + 2) * (q + 2) + (q + 2) + 1)) :
    (mv_p - sp) * q < 2 * sp := by
  set d1 := mv_p - sp
  have hsum : d1 + sp = mv_p := by omega
  have h1 : d1 * q * ((q + 2) * (q + 2)) < 2 * sp * ((q + 2) * (q + 2)) := by
    have heq1 : (d1 + sp) * q * ((q + 2) * (q + 2)) =
        d1 * q * ((q + 2) * (q + 2)) + sp * q * ((q + 2) * (q + 2)) := by ring
    have heq2 : sp * (q + 1) * ((q + 2) * (q + 2) + (q + 2) + 1) + sp =
        sp * q * ((q + 2) * (q + 2)) + 2 * sp * ((q + 2) * (q + 2)) := by ring
    rw [← hsum] at hab
    nlinarith
  exact Nat.lt_of_mul_lt_mul_right h1

private lemma q_hi_from_b2_r1 {mv_p sp q : ℕ} (hsp_lt : sp < mv_p) (hq289 : 289 ≤ q)
    (hab : mv_p * (q * q) * (q + 2) < sp * (q * q + q + 1) * (q + 3)) :
    289 * (mv_p - sp) * q < 579 * sp := by
  set d1 := mv_p - sp
  have hsum : d1 + sp = mv_p := by omega
  have h1 : d1 * (q * q) * (q + 2) < sp * (2 * q + 1) * (q + 2) := by
    have heq1 : (d1 + sp) * (q * q) * (q + 2) =
        d1 * (q * q) * (q + 2) + sp * (q * q) * (q + 2) := by ring
    have heq2 : sp * (2 * q + 1) * (q + 2) + sp * (q * q) * (q + 2) =
        sp * (q * q + q + 1) * (q + 3) + sp * (q - 1) := by
      zify [show 1 ≤ q by omega]; ring
    rw [← hsum] at hab
    nlinarith
  have h2 : d1 * (q * q) < sp * (2 * q + 1) := Nat.lt_of_mul_lt_mul_right h1
  have h3 : (289 * d1 * q) * q < (579 * sp) * q := by nlinarith
  exact Nat.lt_of_mul_lt_mul_right h3

-- Generic AM-GM deficiency lower bound: S * sigmaPE p a * sigmaPE q b < 2 * (M * p^a * q^b) => p * q ≥ K
private lemma amgm_pq_lb {M S K p a q b : ℕ}
    (hp_pos : 0 < p) (hq_pos : 0 < q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hdef : S * sigmaPE p a * sigmaPE q b < 2 * (M * p ^ a * q ^ b))
    (hS_lt : S < 2 * M) (hK : (2 * M - S) ^ 2 * (K - 1) ≤ 4 * S ^ 2) :
    K ≤ p * q := by
  have hpa : p ^ (a - 1) * (p + 1) ≤ sigmaPE p a := sigmaPE_ge_mul_add_one p a ha
  have hqb : q ^ (b - 1) * (q + 1) ≤ sigmaPE q b := sigmaPE_ge_mul_add_one q b hb
  have hpa_eq : p ^ a = p ^ (a - 1) * p := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
  have hqb_eq : q ^ b = q ^ (b - 1) * q := by
    conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
  have hfac_pos : 0 < p ^ (a - 1) * q ^ (b - 1) := by positivity
  have hdef1 : S * (p + 1) * (q + 1) < 2 * M * p * q := by
    have hle : S * (p + 1) * (q + 1) * (p ^ (a - 1) * q ^ (b - 1)) ≤ S * sigmaPE p a * sigmaPE q b := by
      have : S * (p + 1) * (q + 1) * (p ^ (a - 1) * q ^ (b - 1)) =
          S * (p ^ (a - 1) * (p + 1)) * (q ^ (b - 1) * (q + 1)) := by ring
      rw [this]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left S hpa) hqb
    have hlt : S * (p + 1) * (q + 1) * (p ^ (a - 1) * q ^ (b - 1)) <
        2 * M * p * q * (p ^ (a - 1) * q ^ (b - 1)) := by
      have : 2 * M * p * q * (p ^ (a - 1) * q ^ (b - 1)) = 2 * (M * p ^ a * q ^ b) := by
        rw [hpa_eq, hqb_eq]; ring
      omega
    exact Nat.lt_of_mul_lt_mul_right hlt
  set D := 2 * M - S
  have h1 : S * (p + q) < D * (p * q) := by
    have hsum : D + S = 2 * M := by omega
    have : (D + S) * p * q = D * (p * q) + S * (p * q) := by ring
    rw [← hsum] at hdef1
    nlinarith
  have h2 : (S * (p + q)) ^ 2 < (D * (p * q)) ^ 2 := Nat.pow_lt_pow_left h1 (by norm_num)
  have hamgm : 4 * (p * q) ≤ (p + q) ^ 2 := by
    have : (p + q : ℤ) ^ 2 - 4 * (p * q : ℤ) = ((p : ℤ) - q) ^ 2 := by ring
    have hnn : (0 : ℤ) ≤ ((p : ℤ) - q) ^ 2 := sq_nonneg _
    zify; linarith
  by_contra hltK
  have hle : p * q ≤ K - 1 := by omega
  have hsq : 4 * S ^ 2 * (p * q) ≤ (S * (p + q)) ^ 2 := by
    have : (S * (p + q)) ^ 2 = S ^ 2 * (p + q) ^ 2 := by ring
    rw [this]
    have := Nat.mul_le_mul_left (S ^ 2) hamgm
    linarith
  have hpq_pos : 0 < p * q := Nat.mul_pos hp_pos hq_pos
  have hlt2 : 4 * S ^ 2 * (p * q) < (D ^ 2 * (p * q)) * (p * q) := by
    have : (D * (p * q)) ^ 2 = (D ^ 2 * (p * q)) * (p * q) := by ring
    omega
  have h3 : 4 * S ^ 2 < D ^ 2 * (p * q) := Nat.lt_of_mul_lt_mul_right hlt2
  have h4 : D ^ 2 * (p * q) ≤ D ^ 2 * (K - 1) := Nat.mul_le_mul_left _ hle
  omega

private lemma amgm_contra_base {M S K p a q b r c : ℕ}
    (hp_pos : 0 < p) (hqlt : p + 2 ≤ q) (hrlt : q + 2 ≤ r)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hdef : S * sigmaPE p a * sigmaPE q b < 2 * (M * p ^ a * q ^ b))
    (hlt : M * p ^ a * q ^ b * r ^ c < 10 ^ 21)
    (hS_lt : S < 2 * M) (hK : (2 * M - S) ^ 2 * (K - 1) ≤ 4 * S ^ 2)
    (hbig : (10 ^ 21) ^ 2 ≤ M ^ 2 * K ^ 3) : False := by
  have hq_pos : 0 < q := by omega
  have hpq_ge : K ≤ p * q := amgm_pq_lb hp_pos hq_pos ha hb hdef hS_lt hK
  have hr2_ge : K ≤ r * r := le_trans hpq_ge (Nat.mul_le_mul (by omega) (by omega))
  have hpa : p ≤ p ^ a := by calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ a := Nat.pow_le_pow_right (by omega) ha
  have hqb : q ≤ q ^ b := by calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ b := Nat.pow_le_pow_right (by omega) hb
  have hrc : r ≤ r ^ c := by calc r = r ^ 1 := (pow_one r).symm
    _ ≤ r ^ c := Nat.pow_le_pow_right (by omega) hc
  have hn_ge : M * p * q * r ≤ M * p ^ a * q ^ b * r ^ c :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M hpa) hqb) hrc
  have hstep : K ^ 3 ≤ (p * q) ^ 2 * (r * r) := by
    have h1' : K ^ 2 ≤ (p * q) ^ 2 := Nat.pow_le_pow_left hpq_ge 2
    have h2' : K ^ 2 * K ≤ (p * q) ^ 2 * (r * r) := Nat.mul_le_mul h1' hr2_ge
    simpa [pow_succ] using h2'
  have hprod2 : M ^ 2 * K ^ 3 ≤ (M * p * q * r) ^ 2 := by
    have h3' := Nat.mul_le_mul_left (M ^ 2) hstep
    have heq : M ^ 2 * ((p * q) ^ 2 * (r * r)) = (M * p * q * r) ^ 2 := by ring
    rw [← heq]; exact h3'
  have hlt_sq : (M * p * q * r) ^ 2 < (10 ^ 21) ^ 2 :=
    Nat.pow_lt_pow_left (lt_of_le_of_lt hn_ge hlt) (by norm_num)
  exact absurd (le_trans hbig hprod2) (not_le_of_gt hlt_sq)

private lemma amgm_sum5_111 {p a q b r c : ℕ}
    (hp273 : 273 ≤ p) (hqlt : p + 2 ≤ q) (hrlt : q + 2 ≤ r)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hsum5 : 5 ≤ a + b + c)
    (hdef : 451145728 * sigmaPE p a * sigmaPE q b < 2 * (226359525 * p ^ a * q ^ b))
    (hlt : 226359525 * p ^ a * q ^ b * r ^ c < 10 ^ 21) : False := by
  have hp_pos : 0 < p := by omega
  have hq_pos : 0 < q := by omega
  have hpq_ge : 328896 ≤ p * q :=
    amgm_pq_lb (M := 226359525) (S := 451145728) (K := 328896)
      hp_pos hq_pos ha hb hdef (by norm_num) (by norm_num)
  have hr2_ge : 328896 ≤ r * r := le_trans hpq_ge (Nat.mul_le_mul (by omega) (by omega))
  -- Split off two extra factors ≥ 273 from p^(a-1) * q^(b-1) * r^(c-1)
  have hextra : 273 ^ 2 ≤ p ^ (a - 1) * q ^ (b - 1) * r ^ (c - 1) := by
    have h1 : 273 ^ (a - 1) ≤ p ^ (a - 1) := Nat.pow_le_pow_left hp273 (a - 1)
    have h2 : 273 ^ (b - 1) ≤ q ^ (b - 1) := Nat.pow_le_pow_left (by omega) (b - 1)
    have h3 : 273 ^ (c - 1) ≤ r ^ (c - 1) := Nat.pow_le_pow_left (by omega) (c - 1)
    have hmul : 273 ^ ((a - 1) + (b - 1) + (c - 1)) ≤ p ^ (a - 1) * q ^ (b - 1) * r ^ (c - 1) := by
      rw [pow_add, pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hmul
  have hpa_eq : p ^ a = p * p ^ (a - 1) := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
  have hqb_eq : q ^ b = q * q ^ (b - 1) := by
    conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
  have hrc_eq : r ^ c = r * r ^ (c - 1) := by
    conv_lhs => rw [show c = (c - 1) + 1 by omega, pow_succ']
  have hn_ge : 226359525 * p * q * r * 273 ^ 2 ≤ 226359525 * p ^ a * q ^ b * r ^ c := by
    have heq : 226359525 * p ^ a * q ^ b * r ^ c =
        (226359525 * p * q * r) * (p ^ (a - 1) * q ^ (b - 1) * r ^ (c - 1)) := by
      rw [hpa_eq, hqb_eq, hrc_eq]; ring
    rw [heq]
    exact Nat.mul_le_mul_left _ hextra
  have hstep : 328896 ^ 3 ≤ (p * q) ^ 2 * (r * r) := by
    have h1' : 328896 ^ 2 ≤ (p * q) ^ 2 := Nat.pow_le_pow_left hpq_ge 2
    have h2' : 328896 ^ 2 * 328896 ≤ (p * q) ^ 2 * (r * r) := Nat.mul_le_mul h1' hr2_ge
    simpa [pow_succ] using h2'
  have hprod2 : 226359525 ^ 2 * 328896 ^ 3 * 273 ^ 4 ≤ (226359525 * p * q * r * 273 ^ 2) ^ 2 := by
    have h3' := Nat.mul_le_mul_right (273 ^ 4) (Nat.mul_le_mul_left (226359525 ^ 2) hstep)
    have heq : 226359525 ^ 2 * ((p * q) ^ 2 * (r * r)) * 273 ^ 4 =
        (226359525 * p * q * r * 273 ^ 2) ^ 2 := by ring
    rw [← heq]; exact h3'
  have hlt_sq : (226359525 * p * q * r * 273 ^ 2) ^ 2 < (10 ^ 21) ^ 2 :=
    Nat.pow_lt_pow_left (lt_of_le_of_lt hn_ge hlt) (by norm_num)
  have hbig : (10 ^ 21) ^ 2 ≤ 226359525 ^ 2 * 328896 ^ 3 * 273 ^ 4 := by norm_num
  exact absurd (le_trans hbig hprod2) (not_le_of_gt hlt_sq)

/- ### 6. Modular helper lemmas for the 4 surviving `(1,1,1)` subcases -/

private lemma close_111_111 {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp_odd : Odd p) (hq_odd : Odd q)
    (hp273 : 273 ≤ p) (hqlt : p + 2 ≤ q) (hrlt : q + 2 ≤ r)
    (hm_def_gen : 451145728 * (p + 1) * (q + 1) < 2 * (226359525 * p * q))
    (heq_main : 451145728 * (p + 1) * (q + 1) * (r + 1) = 2 * (226359525 * p * q * r) + 2 ∨
      451145728 * (p + 1) * (q + 1) * (r + 1) = 2 * (226359525 * p * q * r) + 14) : False := by
  have heq2 : 225572864 * (p + 1) * (q + 1) * (r + 1) = 226359525 * p * q * r + 1 ∨
      225572864 * (p + 1) * (q + 1) * (r + 1) = 226359525 * p * q * r + 7 :=
    div2_eq_1_or_7 (by rcases heq_main with h | h <;> [left; right] <;> linarith)
  have hdef2 : 225572864 * (p + 1) * (q + 1) < 226359525 * p * q := div2_lt (by linarith [hm_def_gen])
  have hab_all : 226359525 * p * q * r < 225572864 * (p + 1) * (q + 1) * (r + 1) := by
    rcases heq2 with h | h <;> linarith
  have hab_r : 226359525 * p * q * (q + 2) < 225572864 * (p + 1) * (q + 1) * (q + 3) :=
    ub_r1 hrlt (by omega) hab_all
  have hab_p : 226359525 * p * (p + 2) * (p + 4) < 225572864 * (p + 1) * (p + 3) * (p + 5) := by
    have h1 : (q + 1) * (p + 2) ≤ (p + 3) * q := frac_mono_1 hqlt
    have h2 : (q + 3) * (p + 4) ≤ (p + 5) * (q + 2) := frac_mono_1 (by omega)
    have hmul : 226359525 * p * (p + 2) * (p + 4) * (q * (q + 2)) <
        225572864 * (p + 1) * (p + 3) * (p + 5) * (q * (q + 2)) := by
      calc 226359525 * p * (p + 2) * (p + 4) * (q * (q + 2))
          = (226359525 * p * q * (q + 2)) * ((p + 2) * (p + 4)) := by ring
        _ < (225572864 * (p + 1) * (q + 1) * (q + 3)) * ((p + 2) * (p + 4)) :=
            Nat.mul_lt_mul_of_pos_right hab_r (by positivity)
        _ = 225572864 * (p + 1) * (((q + 1) * (p + 2)) * ((q + 3) * (p + 4))) := by ring
        _ ≤ 225572864 * (p + 1) * (((p + 3) * q) * ((p + 5) * (q + 2))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
        _ = 225572864 * (p + 1) * (p + 3) * (p + 5) * (q * (q + 2)) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hp_le : p ≤ 859 := by
    by_contra h
    have hge : 861 ≤ p := by rcases hp_odd with ⟨m, rfl⟩; omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
    have hid : 226359525 * (861 + k) * (861 + k + 2) * (861 + k + 4) =
        225572864 * (861 + k + 1) * (861 + k + 3) * (861 + k + 5) +
        (1029990779343 + 588946023899 * k + 1359946737 * k ^ 2 + 786661 * k ^ 3) := by ring
    have hle : 225572864 * (861 + k + 1) * (861 + k + 3) * (861 + k + 5) ≤
        226359525 * (861 + k) * (861 + k + 2) * (861 + k + 4) := by
      rw [hid]; exact Nat.le_add_right _ _
    exact absurd hle (not_le_of_gt hab_p)
  have hsp_lt : 225572864 * (p + 1) < 226359525 * p := by
    have h1 : 225572864 * (p + 1) * q < 226359525 * p * q := by nlinarith [hdef2]
    exact Nat.lt_of_mul_lt_mul_right h1
  have hp_ge287 : 287 ≤ p := by linarith [hsp_lt]
  have heq2_fac : 225572864 * (p + 1) * (q + 1) * (r + 1) = 226359525 * (p * q * r) + 1 ∨
      225572864 * (p + 1) * (q + 1) * (r + 1) = 226359525 * (p * q * r) + 7 := by
    rcases heq2 with h | h <;> [left; right] <;> linarith
  have hgp : good1 p = true :=
    good1_of_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) heq2_fac
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  have hgq : good1 q = true :=
    good1_of_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) heq2_fac
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hp_mem : p ∈ goodPrimes1 :=
    checkFiltPrimeCover_sound goodPrimes1_cover hp hp_odd hgp rfl hp_ge287
      (by rw [witsGood1_len]; omega)
  have hp_ge307 : 307 ≤ p := by
    have := List.all_eq_true.mp goodPrimes1_ge_307 p hp_mem
    simpa using this
  have hq_lo : 225572864 * (p + 1) < (226359525 * p - 225572864 * (p + 1)) * q := by
    zify [le_of_lt hsp_lt] at hdef2 ⊢; nlinarith
  have hq_hi : (226359525 * p - 225572864 * (p + 1)) * q < 2 * (225572864 * (p + 1)) :=
    q_hi_from_r1 hsp_lt hab_r
  have hq_lt : q < 8723 := by
    by_contra h
    have h8723 : 8723 ≤ q := by omega
    have h1 : (226359525 * p - 225572864 * (p + 1)) * 8723 ≤
        (226359525 * p - 225572864 * (p + 1)) * q := Nat.mul_le_mul_left _ h8723
    have h2 : 8725 * (225572864 * (p + 1)) ≤ 8723 * (226359525 * p) := by linarith [hp_ge307]
    have hsum_eq : (226359525 * p - 225572864 * (p + 1)) * 8723 +
        8723 * (225572864 * (p + 1)) = 8723 * (226359525 * p) := by
      zify [le_of_lt hsp_lt]; ring
    linarith [h1, h2, hsum_eq, hq_hi]
  have hq_mem : q ∈ goodPrimes1 :=
    checkFiltPrimeCover_sound goodPrimes1_cover hq hq_odd hgq rfl (by omega)
      (by rw [witsGood1_len]; omega)
  have hndiv := checkP111_sound chk_111 goodPrimes1_sorted hp_mem hq_mem hp_le hqlt hq_lo hq_hi
  have hD_eq : (226359525 * p - 225572864 * (p + 1)) * q - 225572864 * (p + 1) =
      226359525 * p * q - 225572864 * (p + 1) * (q + 1) := by
    zify [le_of_lt hsp_lt, le_of_lt hq_lo, le_of_lt hdef2]; ring
  rw [hD_eq] at hndiv
  have hsm7 : 7 ≤ 225572864 * (p + 1) * (q + 1) := by
    have h1 : 1 ≤ (p + 1) * (q + 1) := Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos p) (Nat.succ_pos q))
    have h2 : 225572864 * 1 ≤ 225572864 * ((p + 1) * (q + 1)) := Nat.mul_le_mul_left _ h1
    linarith
  exact close_r1_1_or_7 (r := r) hdef2 hsm7 heq2 hndiv

private lemma close_111_112 {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp_odd : Odd p) (hq_odd : Odd q)
    (hp273 : 273 ≤ p) (hqlt : p + 2 ≤ q) (hrlt : q + 2 ≤ r)
    (hm_def_gen : 451145728 * (p + 1) * (q + 1) < 2 * (226359525 * p * q))
    (heq_main : 451145728 * (p + 1) * (q + 1) * (r * r + r + 1) = 2 * (226359525 * p * q * (r * r)) + 2 ∨
      451145728 * (p + 1) * (q + 1) * (r * r + r + 1) = 2 * (226359525 * p * q * (r * r)) + 14) : False := by
  have heq2 : 225572864 * (p + 1) * (q + 1) * (r * r + r + 1) = 226359525 * p * q * (r * r) + 1 ∨
      225572864 * (p + 1) * (q + 1) * (r * r + r + 1) = 226359525 * p * q * (r * r) + 7 :=
    div2_eq_1_or_7 (by rcases heq_main with h | h <;> [left; right] <;> linarith)
  have hdef2 : 225572864 * (p + 1) * (q + 1) < 226359525 * p * q := div2_lt (by linarith [hm_def_gen])
  have hab_all : 226359525 * p * q * (r * r) < 225572864 * (p + 1) * (q + 1) * (r * r + r + 1) := by
    rcases heq2 with h | h <;> linarith
  have hab_r : 226359525 * p * q * ((q + 2) * (q + 2)) <
      225572864 * (p + 1) * (q + 1) * ((q + 2) * (q + 2) + (q + 2) + 1) :=
    ub_r2 hrlt (by omega) hab_all
  have hab_p : 226359525 * p * (p + 2) * ((p + 4) * (p + 4)) <
      225572864 * (p + 1) * (p + 3) * ((p + 4) * (p + 4) + (p + 4) + 1) := by
    have h1 : (q + 1) * (p + 2) ≤ (p + 3) * q := frac_mono_1 hqlt
    have h2 : ((q + 2) * (q + 2) + (q + 2) + 1) * ((p + 4) * (p + 4)) ≤
        ((p + 4) * (p + 4) + (p + 4) + 1) * ((q + 2) * (q + 2)) := frac_mono_2 (by omega)
    have hmul : 226359525 * p * (p + 2) * ((p + 4) * (p + 4)) * (q * ((q + 2) * (q + 2))) <
        225572864 * (p + 1) * (p + 3) * ((p + 4) * (p + 4) + (p + 4) + 1) * (q * ((q + 2) * (q + 2))) := by
      calc 226359525 * p * (p + 2) * ((p + 4) * (p + 4)) * (q * ((q + 2) * (q + 2)))
          = (226359525 * p * q * ((q + 2) * (q + 2))) * ((p + 2) * ((p + 4) * (p + 4))) := by ring
        _ < (225572864 * (p + 1) * (q + 1) * ((q + 2) * (q + 2) + (q + 2) + 1)) *
              ((p + 2) * ((p + 4) * (p + 4))) :=
            Nat.mul_lt_mul_of_pos_right hab_r (by positivity)
        _ = 225572864 * (p + 1) * (((q + 1) * (p + 2)) *
              (((q + 2) * (q + 2) + (q + 2) + 1) * ((p + 4) * (p + 4)))) := by ring
        _ ≤ 225572864 * (p + 1) * (((p + 3) * q) *
              (((p + 4) * (p + 4) + (p + 4) + 1) * ((q + 2) * (q + 2)))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
        _ = 225572864 * (p + 1) * (p + 3) * ((p + 4) * (p + 4) + (p + 4) + 1) *
              (q * ((q + 2) * (q + 2))) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hp_le : p ≤ 859 := by
    by_contra h
    have hge : 861 ≤ p := by rcases hp_odd with ⟨m, rfl⟩; omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
    have hid : 226359525 * (861 + k) * (861 + k + 2) * ((861 + k + 4) * (861 + k + 4)) =
        225572864 * (861 + k + 1) * (861 + k + 3) * ((861 + k + 4) * (861 + k + 4) + (861 + k + 4) + 1) +
        (722942573356143 + 510078962688714 * k + 1765074378540 * k ^ 2 + 2040408502 * k ^ 3 + 786661 * k ^ 4) := by ring
    have hle : 225572864 * (861 + k + 1) * (861 + k + 3) *
          ((861 + k + 4) * (861 + k + 4) + (861 + k + 4) + 1) ≤
        226359525 * (861 + k) * (861 + k + 2) * ((861 + k + 4) * (861 + k + 4)) := by
      rw [hid]; exact Nat.le_add_right _ _
    exact absurd hle (not_le_of_gt hab_p)
  have hsp_lt : 225572864 * (p + 1) < 226359525 * p := by
    have h1 : 225572864 * (p + 1) * q < 226359525 * p * q := by nlinarith [hdef2]
    exact Nat.lt_of_mul_lt_mul_right h1
  have hp_ge287 : 287 ≤ p := by linarith [hsp_lt]
  have heq2_fac : 225572864 * (p + 1) * (q + 1) * (r * r + r + 1) = 226359525 * (p * q * (r * r)) + 1 ∨
      225572864 * (p + 1) * (q + 1) * (r * r + r + 1) = 226359525 * (p * q * (r * r)) + 7 := by
    rcases heq2 with h | h <;> [left; right] <;> linarith
  have hgp : good1 p = true :=
    good1_of_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) heq2_fac
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  have hgq : good1 q = true :=
    good1_of_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) heq2_fac
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hp_mem : p ∈ goodPrimes1 :=
    checkFiltPrimeCover_sound goodPrimes1_cover hp hp_odd hgp rfl hp_ge287
      (by rw [witsGood1_len]; omega)
  have hp_ge307 : 307 ≤ p := by
    have := List.all_eq_true.mp goodPrimes1_ge_307 p hp_mem
    simpa using this
  have hq_lo : 225572864 * (p + 1) < (226359525 * p - 225572864 * (p + 1)) * q := by
    zify [le_of_lt hsp_lt] at hdef2 ⊢; nlinarith
  have hq_hi : (226359525 * p - 225572864 * (p + 1)) * q < 2 * (225572864 * (p + 1)) :=
    q_hi_from_r2 hsp_lt hab_r
  have hq_lt : q < 8723 := by
    by_contra h
    have h8723 : 8723 ≤ q := by omega
    have h1 : (226359525 * p - 225572864 * (p + 1)) * 8723 ≤
        (226359525 * p - 225572864 * (p + 1)) * q := Nat.mul_le_mul_left _ h8723
    have h2 : 8725 * (225572864 * (p + 1)) ≤ 8723 * (226359525 * p) := by linarith [hp_ge307]
    have hsum_eq : (226359525 * p - 225572864 * (p + 1)) * 8723 +
        8723 * (225572864 * (p + 1)) = 8723 * (226359525 * p) := by
      zify [le_of_lt hsp_lt]; ring
    linarith [h1, h2, hsum_eq, hq_hi]
  have hq_mem : q ∈ goodPrimes1 :=
    checkFiltPrimeCover_sound goodPrimes1_cover hq hq_odd hgq rfl (by omega)
      (by rw [witsGood1_len]; omega)
  have hneq := checkP112_sound chk_112 goodPrimes1_sorted hp_mem hq_mem hp_le hqlt hq_lo hq_hi
  have hD_eq : (226359525 * p - 225572864 * (p + 1)) * q - 225572864 * (p + 1) =
      226359525 * p * q - 225572864 * (p + 1) * (q + 1) := by
    zify [le_of_lt hsp_lt, le_of_lt hq_lo, le_of_lt hdef2]; ring
  dsimp only at hneq
  rw [hD_eq] at hneq
  have hsm7 : 7 < 225572864 * (p + 1) * (q + 1) := by
    have h1 : 1 ≤ (p + 1) * (q + 1) := Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos p) (Nat.succ_pos q))
    have h2 : 225572864 * 1 ≤ 225572864 * ((p + 1) * (q + 1)) := Nat.mul_le_mul_left _ h1
    linarith
  exact close_r2_1_or_7 (r := r) hsm7 hdef2 heq2 hneq

private lemma close_111_121 {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp_odd : Odd p) (hq_odd : Odd q)
    (hp273 : 273 ≤ p) (hqlt : p + 2 ≤ q) (hrlt : q + 2 ≤ r)
    (hlt : 226359525 * p * (q * q) * r < 10 ^ 21)
    (hm_def_gen : 451145728 * (p + 1) * (q * q + q + 1) < 2 * (226359525 * p * (q * q)))
    (heq_main : 451145728 * (p + 1) * (q * q + q + 1) * (r + 1) = 2 * (226359525 * p * (q * q) * r) + 2 ∨
      451145728 * (p + 1) * (q * q + q + 1) * (r + 1) = 2 * (226359525 * p * (q * q) * r) + 14) : False := by
  have heq2 : 225572864 * (p + 1) * (q * q + q + 1) * (r + 1) = 226359525 * p * (q * q) * r + 1 ∨
      225572864 * (p + 1) * (q * q + q + 1) * (r + 1) = 226359525 * p * (q * q) * r + 7 :=
    div2_eq_1_or_7 (by rcases heq_main with h | h <;> [left; right] <;> linarith)
  have hdef2 : 225572864 * (p + 1) * (q * q + q + 1) < 226359525 * p * (q * q) := div2_lt (by linarith [hm_def_gen])
  have hab_all : 226359525 * p * (q * q) * r < 225572864 * (p + 1) * (q * q + q + 1) * (r + 1) := by
    rcases heq2 with h | h <;> linarith
  have hab_r : 226359525 * p * (q * q) * (q + 2) <
      225572864 * (p + 1) * (q * q + q + 1) * (q + 3) :=
    ub_r1 hrlt (by omega) hab_all
  have hab_p : 226359525 * p * ((p + 2) * (p + 2)) * (p + 4) <
      225572864 * (p + 1) * ((p + 2) * (p + 2) + (p + 2) + 1) * (p + 5) := by
    have h1 : (q * q + q + 1) * ((p + 2) * (p + 2)) ≤
        ((p + 2) * (p + 2) + (p + 2) + 1) * (q * q) := frac_mono_2 hqlt
    have h2 : (q + 3) * (p + 4) ≤ (p + 5) * (q + 2) := frac_mono_1 (by omega)
    have hmul : 226359525 * p * ((p + 2) * (p + 2)) * (p + 4) * ((q * q) * (q + 2)) <
        225572864 * (p + 1) * ((p + 2) * (p + 2) + (p + 2) + 1) * (p + 5) * ((q * q) * (q + 2)) := by
      calc 226359525 * p * ((p + 2) * (p + 2)) * (p + 4) * ((q * q) * (q + 2))
          = (226359525 * p * (q * q) * (q + 2)) * (((p + 2) * (p + 2)) * (p + 4)) := by ring
        _ < (225572864 * (p + 1) * (q * q + q + 1) * (q + 3)) * (((p + 2) * (p + 2)) * (p + 4)) :=
            Nat.mul_lt_mul_of_pos_right hab_r (by positivity)
        _ = 225572864 * (p + 1) * (((q * q + q + 1) * ((p + 2) * (p + 2))) * ((q + 3) * (p + 4))) := by ring
        _ ≤ 225572864 * (p + 1) * ((((p + 2) * (p + 2) + (p + 2) + 1) * (q * q)) * ((p + 5) * (q + 2))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
        _ = 225572864 * (p + 1) * ((p + 2) * (p + 2) + (p + 2) + 1) * (p + 5) * ((q * q) * (q + 2)) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hp_le : p ≤ 859 := by
    by_contra h
    have hge : 861 ≤ p := by rcases hp_odd with ⟨m, rfl⟩; omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
    have hid : 226359525 * (861 + k) * ((861 + k + 2) * (861 + k + 2)) * (861 + k + 4) =
        225572864 * (861 + k + 1) * ((861 + k + 2) * (861 + k + 2) + (861 + k + 2) + 1) * (861 + k + 5) +
        (720493704179921 + 508900619495188 * k + 1762354485066 * k ^ 2 + 2038835180 * k ^ 3 + 786661 * k ^ 4) := by ring
    have hle : 225572864 * (861 + k + 1) *
          ((861 + k + 2) * (861 + k + 2) + (861 + k + 2) + 1) * (861 + k + 5) ≤
        226359525 * (861 + k) * ((861 + k + 2) * (861 + k + 2)) * (861 + k + 4) := by
      rw [hid]; exact Nat.le_add_right _ _
    exact absurd hle (not_le_of_gt hab_p)
  have hsp_lt : 225572864 * (p + 1) < 226359525 * p := by
    have h1 : 225572864 * (p + 1) * (q * q) < 226359525 * p * (q * q) := by nlinarith [hdef2]
    exact Nat.lt_of_mul_lt_mul_right h1
  have hp_ge287 : 287 ≤ p := by linarith [hsp_lt]
  have hq_ge289 : 289 ≤ q := by omega
  have hq_lt : q < 2491 := by
    by_contra h
    have h2489 : 2489 ≤ q := by omega
    have hr2491 : 2491 ≤ r := by omega
    have h1 : 226359525 * 287 * (2489 * 2489) * 2491 ≤ 226359525 * p * (q * q) * r :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp_ge287)
        (Nat.mul_le_mul h2489 h2489)) hr2491
    have hbig : 10 ^ 21 ≤ 226359525 * 287 * (2489 * 2489) * 2491 := by norm_num
    exact absurd (le_trans hbig h1) (not_le_of_gt hlt)
  have heq2_fac : 225572864 * (p + 1) * (q * q + q + 1) * (r + 1) = 226359525 * (p * (q * q) * r) + 1 ∨
      225572864 * (p + 1) * (q * q + q + 1) * (r + 1) = 226359525 * (p * (q * q) * r) + 7 := by
    rcases heq2 with h | h <;> [left; right] <;> linarith
  have hgp : good1 p = true :=
    good1_of_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) heq2_fac
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  have hgq : good2 q = true :=
    good2_of_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) heq2_fac
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hp_mem : p ∈ goodPrimes1 :=
    checkFiltPrimeCover_sound goodPrimes1_cover hp hp_odd hgp rfl hp_ge287
      (by rw [witsGood1_len]; omega)
  have hq_mem : q ∈ goodPrimes2 :=
    checkFiltPrimeCover_sound goodPrimes2_cover hq hq_odd hgq rfl hq_ge289
      (by rw [witsGood2_len]; omega)
  have hq_hi : 289 * (226359525 * p - 225572864 * (p + 1)) * q < 579 * (225572864 * (p + 1)) :=
    q_hi_from_b2_r1 hsp_lt hq_ge289 hab_r
  have hndiv := checkP121_sound chk_121 goodPrimes2_sorted hp_mem hq_mem hp_le hqlt hdef2 hq_hi
  have hsm7 : 7 ≤ 225572864 * (p + 1) * (q * q + q + 1) := by
    have h1 : 1 ≤ (p + 1) * (q * q + q + 1) :=
      Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos p) (Nat.succ_pos _))
    have h2 : 225572864 * 1 ≤ 225572864 * ((p + 1) * (q * q + q + 1)) := Nat.mul_le_mul_left _ h1
    linarith
  exact close_r1_1_or_7 (r := r) hdef2 hsm7 heq2 hndiv

private lemma close_111_211 {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp_odd : Odd p) (hq_odd : Odd q)
    (hp273 : 273 ≤ p) (hqlt : p + 2 ≤ q) (hrlt : q + 2 ≤ r)
    (hlt : 226359525 * (p * p) * q * r < 10 ^ 21)
    (hm_def_gen : 451145728 * (p * p + p + 1) * (q + 1) < 2 * (226359525 * (p * p) * q))
    (heq_main : 451145728 * (p * p + p + 1) * (q + 1) * (r + 1) = 2 * (226359525 * (p * p) * q * r) + 2 ∨
      451145728 * (p * p + p + 1) * (q + 1) * (r + 1) = 2 * (226359525 * (p * p) * q * r) + 14) : False := by
  have heq2 : 225572864 * (p * p + p + 1) * (q + 1) * (r + 1) = 226359525 * (p * p) * q * r + 1 ∨
      225572864 * (p * p + p + 1) * (q + 1) * (r + 1) = 226359525 * (p * p) * q * r + 7 :=
    div2_eq_1_or_7 (by rcases heq_main with h | h <;> [left; right] <;> linarith)
  have hdef2 : 225572864 * (p * p + p + 1) * (q + 1) < 226359525 * (p * p) * q := div2_lt (by linarith [hm_def_gen])
  have hab_all : 226359525 * (p * p) * q * r < 225572864 * (p * p + p + 1) * (q + 1) * (r + 1) := by
    rcases heq2 with h | h <;> linarith
  have hab_r : 226359525 * (p * p) * q * (q + 2) <
      225572864 * (p * p + p + 1) * (q + 1) * (q + 3) :=
    ub_r1 hrlt (by omega) hab_all
  have hab_p : 226359525 * (p * p) * (p + 2) * (p + 4) <
      225572864 * (p * p + p + 1) * (p + 3) * (p + 5) := by
    have h1 : (q + 1) * (p + 2) ≤ (p + 3) * q := frac_mono_1 hqlt
    have h2 : (q + 3) * (p + 4) ≤ (p + 5) * (q + 2) := frac_mono_1 (by omega)
    have hmul : 226359525 * (p * p) * (p + 2) * (p + 4) * (q * (q + 2)) <
        225572864 * (p * p + p + 1) * (p + 3) * (p + 5) * (q * (q + 2)) := by
      calc 226359525 * (p * p) * (p + 2) * (p + 4) * (q * (q + 2))
          = (226359525 * (p * p) * q * (q + 2)) * ((p + 2) * (p + 4)) := by ring
        _ < (225572864 * (p * p + p + 1) * (q + 1) * (q + 3)) * ((p + 2) * (p + 4)) :=
            Nat.mul_lt_mul_of_pos_right hab_r (by positivity)
        _ = 225572864 * (p * p + p + 1) * (((q + 1) * (p + 2)) * ((q + 3) * (p + 4))) := by ring
        _ ≤ 225572864 * (p * p + p + 1) * (((p + 3) * q) * ((p + 5) * (q + 2))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
        _ = 225572864 * (p * p + p + 1) * (p + 3) * (p + 5) * (q * (q + 2)) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hp_le : p ≤ 859 := by
    by_contra h
    have hge : 861 ≤ p := by rcases hp_odd with ⟨m, rfl⟩; omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
    have hid : 226359525 * ((861 + k) * (861 + k)) * (861 + k + 2) * (861 + k + 4) =
        225572864 * ((861 + k) * (861 + k) + (861 + k) + 1) * (861 + k + 3) * (861 + k + 5) +
        (718043030420787 + 507722276301662 * k + 1759634591592 * k ^ 2 + 2037261858 * k ^ 3 + 786661 * k ^ 4) := by ring
    have hle : 225572864 * ((861 + k) * (861 + k) + (861 + k) + 1) * (861 + k + 3) * (861 + k + 5) ≤
        226359525 * ((861 + k) * (861 + k)) * (861 + k + 2) * (861 + k + 4) := by
      rw [hid]; exact Nat.le_add_right _ _
    exact absurd hle (not_le_of_gt hab_p)
  have hsp_lt : 225572864 * (p * p + p + 1) < 226359525 * (p * p) := by
    have h1 : 225572864 * (p * p + p + 1) * q < 226359525 * (p * p) * q := by nlinarith [hdef2]
    exact Nat.lt_of_mul_lt_mul_right h1
  have hp_ge289 : 289 ≤ p := by
    by_contra h
    have hle : p ≤ 287 := by rcases hp_odd with ⟨m, rfl⟩; omega
    have h1 : 786661 * (p * p) ≤ 786661 * 287 * p := by nlinarith
    have h2 : 198843 * p ≤ 198843 * 287 := by omega
    linarith [hsp_lt, h1, h2]
  have heq2_fac : 225572864 * (p * p + p + 1) * (q + 1) * (r + 1) = 226359525 * ((p * p) * q * r) + 1 ∨
      225572864 * (p * p + p + 1) * (q + 1) * (r + 1) = 226359525 * ((p * p) * q * r) + 7 := by
    rcases heq2 with h | h <;> [left; right] <;> linarith
  have hgp : good2 p = true :=
    good2_of_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) heq2_fac
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  have hgq : good1 q = true :=
    good1_of_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) heq2_fac
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hp_mem : p ∈ goodPrimes2 :=
    checkFiltPrimeCover_sound goodPrimes2_cover hp hp_odd hgp rfl hp_ge289
      (by rw [witsGood2_len]; omega)
  have hp_ge293 : 293 ≤ p := by
    have := List.all_eq_true.mp goodPrimes2_ge_293 p hp_mem
    simpa using this
  have hq_lt : q < 8723 := by
    by_contra h
    have h7174 : 7174 ≤ q := by omega
    have hr7176 : 7176 ≤ r := by omega
    have h1 : 226359525 * (293 * 293) * 7174 * 7176 ≤ 226359525 * (p * p) * q * r :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (Nat.mul_le_mul hp_ge293 hp_ge293)) h7174) hr7176
    have hbig : 10 ^ 21 ≤ 226359525 * (293 * 293) * 7174 * 7176 := by norm_num
    exact absurd (le_trans hbig h1) (not_le_of_gt hlt)
  have hq_mem : q ∈ goodPrimes1 :=
    checkFiltPrimeCover_sound goodPrimes1_cover hq hq_odd hgq rfl (by omega)
      (by rw [witsGood1_len]; omega)
  have hq_lo : 225572864 * (p * p + p + 1) < (226359525 * (p * p) - 225572864 * (p * p + p + 1)) * q := by
    zify [le_of_lt hsp_lt] at hdef2 ⊢; nlinarith
  have hq_hi : (226359525 * (p * p) - 225572864 * (p * p + p + 1)) * q < 2 * (225572864 * (p * p + p + 1)) :=
    q_hi_from_r1 hsp_lt hab_r
  have hndiv := checkP211_sound chk_211 goodPrimes1_sorted hp_mem hq_mem hp_le hqlt hq_lo hq_hi
  have hD_eq : (226359525 * (p * p) - 225572864 * (p * p + p + 1)) * q - 225572864 * (p * p + p + 1) =
      226359525 * (p * p) * q - 225572864 * (p * p + p + 1) * (q + 1) := by
    zify [le_of_lt hsp_lt, le_of_lt hq_lo, le_of_lt hdef2]; ring
  rw [hD_eq] at hndiv
  have hsm7 : 7 ≤ 225572864 * (p * p + p + 1) * (q + 1) := by
    have h1 : 1 ≤ (p * p + p + 1) * (q + 1) :=
      Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos q))
    have h2 : 225572864 * 1 ≤ 225572864 * ((p * p + p + 1) * (q + 1)) := Nat.mul_le_mul_left _ h1
    linarith
  exact close_r1_1_or_7 (r := r) hdef2 hsm7 heq2 hndiv

/- ### 7. Main case dispatch on `(e37, e43, e271, a, b, c)` for `E ∈ {2, 14}` -/

private lemma sigmaPE_37_1 : sigmaPE 37 1 = 38 := by decide
private lemma sigmaPE_37_2 : sigmaPE 37 2 = 1407 := by decide
private lemma sigmaPE_37_3 : sigmaPE 37 3 = 52060 := by decide
private lemma sigmaPE_37_4 : sigmaPE 37 4 = 1926221 := by decide
private lemma sigmaPE_43_1 : sigmaPE 43 1 = 44 := by decide
private lemma sigmaPE_43_2 : sigmaPE 43 2 = 1893 := by decide
private lemma sigmaPE_43_3 : sigmaPE 43 3 = 81400 := by decide
private lemma sigmaPE_43_4 : sigmaPE 43 4 = 3500201 := by decide
private lemma sigmaPE_271_1 : sigmaPE 271 1 = 272 := by decide
private lemma sigmaPE_271_2 : sigmaPE 271 2 = 73713 := by decide
private lemma sigmaPE_271_3 : sigmaPE 271 3 = 19976224 := by decide

private lemma contra_dvd_E {d A B : ℕ} (hdA : d ∣ A) (hdB : d ∣ B)
    (hnd2 : ¬ d ∣ 2) (hnd14 : ¬ d ∣ 14) (heq : A = B + 2 ∨ A = B + 14) : False := by
  rcases heq with h2 | h14
  · rw [h2] at hdA; exact hnd2 ((Nat.dvd_add_right hdB).mp hdA)
  · rw [h14] at hdA; exact hnd14 ((Nat.dvd_add_right hdB).mp hdA)

private lemma close_excess_2_or_14 {e37 e43 e271 p a q b r c : ℕ}
    (he37 : 1 ≤ e37) (he43 : 1 ≤ e43) (he271 : 1 ≤ e271)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp_odd : Odd p) (hq_odd : Odd q)
    (hp273 : 273 ≤ p) (hqlt : p + 2 ≤ q) (hrlt : q + 2 ≤ r)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hlt : 525 * 37 ^ e37 * 43 ^ e43 * 271 ^ e271 * p ^ a * q ^ b * r ^ c < 10 ^ 21)
    (hdef : ∀ d ∈ (525 * 37 ^ e37 * 43 ^ e43 * 271 ^ e271 * p ^ a * q ^ b * r ^ c).properDivisors, d.Deficient)
    (hsigE :
      let n := 525 * 37 ^ e37 * 43 ^ e43 * 271 ^ e271 * p ^ a * q ^ b * r ^ c
      ∑ d ∈ n.divisors, d = 2 * n + 2 ∨ ∑ d ∈ n.divisors, d = 2 * n + 14) : False := by
  have hsig_form := sig_n_formula (e37 := e37) (e43 := e43) (e271 := e271)
    (a := a) (b := b) (c := c) hp hq hr hp273 hqlt hrlt
  have hpa_ge : 273 ≤ p ^ a := le_trans hp273 (by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ a := Nat.pow_le_pow_right (by omega) ha)
  have hqb_ge : 275 ≤ q ^ b := le_trans (by omega : 275 ≤ q) (by
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ b := Nat.pow_le_pow_right (by omega) hb)
  have hrc_ge : 277 ≤ r ^ c := le_trans (by omega : 277 ≤ r) (by
    calc r = r ^ 1 := (pow_one r).symm
      _ ≤ r ^ c := Nat.pow_le_pow_right (by omega) hc)
  have hM_lt : 525 * 37 ^ e37 * 43 ^ e43 * 271 ^ e271 * 273 * 275 * 277 < 10 ^ 21 := by
    have h1 := Nat.mul_le_mul_left (525 * 37 ^ e37 * 43 ^ e43 * 271 ^ e271) hpa_ge
    have h2 := Nat.mul_le_mul h1 hqb_ge
    have h3 := Nat.mul_le_mul h2 hrc_ge
    exact lt_of_le_of_lt h3 hlt
  have h37_ge : 37 ≤ 37 ^ e37 := by
    calc 37 = 37 ^ 1 := by norm_num
      _ ≤ 37 ^ e37 := Nat.pow_le_pow_right (by norm_num) he37
  have h43_ge : 43 ≤ 43 ^ e43 := by
    calc 43 = 43 ^ 1 := by norm_num
      _ ≤ 43 ^ e43 := Nat.pow_le_pow_right (by norm_num) he43
  have h271_ge : 271 ≤ 271 ^ e271 := by
    calc 271 = 271 ^ 1 := by norm_num
      _ ≤ 271 ^ e271 := Nat.pow_le_pow_right (by norm_num) he271
  have he37_le : e37 ≤ 4 := by
    by_contra h
    have hge : 37 ^ 5 ≤ 37 ^ e37 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : 525 * 37 ^ 5 * 43 * 271 * 273 * 275 * 277 ≤
        525 * 37 ^ e37 * 43 ^ e43 * 271 ^ e271 * 273 * 275 * 277 :=
      Nat.mul_le_mul_right 277 (Nat.mul_le_mul_right 275 (Nat.mul_le_mul_right 273
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 525 hge) h43_ge) h271_ge)))
    omega
  have he43_le : e43 ≤ 4 := by
    by_contra h
    have hge : 43 ^ 5 ≤ 43 ^ e43 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : 525 * 37 * 43 ^ 5 * 271 * 273 * 275 * 277 ≤
        525 * 37 ^ e37 * 43 ^ e43 * 271 ^ e271 * 273 * 275 * 277 :=
      Nat.mul_le_mul_right 277 (Nat.mul_le_mul_right 275 (Nat.mul_le_mul_right 273
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 525 h37_ge) hge) h271_ge)))
    omega
  have he271_le : e271 ≤ 3 := by
    by_contra h
    have hge : 271 ^ 4 ≤ 271 ^ e271 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : 525 * 37 * 43 * 271 ^ 4 * 273 * 275 * 277 ≤
        525 * 37 ^ e37 * 43 ^ e43 * 271 ^ e271 * 273 * 275 * 277 :=
      Nat.mul_le_mul_right 277 (Nat.mul_le_mul_right 275 (Nat.mul_le_mul_right 273
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 525 h37_ge) h43_ge) hge)))
    omega
  -- Deficiency of m = n / r^c
  have hm_def_gen :
      992 * sigmaPE 37 e37 * sigmaPE 43 e43 * sigmaPE 271 e271 * sigmaPE p a * sigmaPE q b <
        2 * (525 * 37 ^ e37 * 43 ^ e43 * 271 ^ e271 * p ^ a * q ^ b) := by
    set m := 525 * 37 ^ e37 * 43 ^ e43 * 271 ^ e271 * p ^ a * q ^ b
    have hp_pos : 0 < p := by omega
    have hq_pos : 0 < q := by omega
    have hm_pos : 0 < m := by positivity
    have hm_lt : m < m * r ^ c := by
      have : 1 < r ^ c := by omega
      nlinarith
    have hdef_m := def_lt_sigma hdef ⟨r ^ c, rfl⟩ hm_lt
    have hp37 : Nat.Prime 37 := by norm_num
    have hp43 : Nat.Prime 43 := by norm_num
    have hp271 : Nat.Prime 271 := by norm_num
    have hnd37 : ¬ 37 ∣ 525 := by norm_num
    have hnd43 : ¬ 43 ∣ 525 * 37 ^ e37 :=
      ndvd_mul2 hp43 (by norm_num) (ndvd_pow hp43 hp37 (by omega) e37)
    have hnd271 : ¬ 271 ∣ 525 * 37 ^ e37 * 43 ^ e43 :=
      ndvd_mul2 hp271 (ndvd_mul2 hp271 (by norm_num) (ndvd_pow hp271 hp37 (by omega) e37))
        (ndvd_pow hp271 hp43 (by omega) e43)
    have hndp : ¬ p ∣ 525 * 37 ^ e37 * 43 ^ e43 * 271 ^ e271 :=
      ndvd_mul2 hp (ndvd_mul2 hp (ndvd_mul2 hp (ndvd_525 hp (by omega))
        (ndvd_pow hp hp37 (by omega) e37)) (ndvd_pow hp hp43 (by omega) e43))
        (ndvd_pow hp hp271 (by omega) e271)
    have hndq : ¬ q ∣ 525 * 37 ^ e37 * 43 ^ e43 * 271 ^ e271 * p ^ a :=
      ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_525 hq (by omega))
        (ndvd_pow hq hp37 (by omega) e37)) (ndvd_pow hq hp43 (by omega) e43))
        (ndvd_pow hq hp271 (by omega) e271)) (ndvd_pow hq hp (by omega) a)
    have hsig_m : ∑ d ∈ m.divisors, d =
        992 * sigmaPE 37 e37 * sigmaPE 43 e43 * sigmaPE 271 e271 * sigmaPE p a * sigmaPE q b := by
      dsimp only [m]
      rw [sig_mul_pow hq hndq b, sig_mul_pow hp hndp a, sig_mul_pow hp271 hnd271 e271,
          sig_mul_pow hp43 hnd43 e43, sig_mul_pow hp37 hnd37 e37, sigma_525]
    rw [hsig_m] at hdef_m
    exact hdef_m
  -- Rewrite main E ∈ {2, 14} equation
  have heq_main :
      992 * sigmaPE 37 e37 * sigmaPE 43 e43 * sigmaPE 271 e271 * sigmaPE p a * sigmaPE q b * sigmaPE r c =
        2 * (525 * 37 ^ e37 * 43 ^ e43 * 271 ^ e271 * p ^ a * q ^ b * r ^ c) + 2 ∨
      992 * sigmaPE 37 e37 * sigmaPE 43 e43 * sigmaPE 271 e271 * sigmaPE p a * sigmaPE q b * sigmaPE r c =
        2 * (525 * 37 ^ e37 * 43 ^ e43 * 271 ^ e271 * p ^ a * q ^ b * r ^ c) + 14 := by
    dsimp only at hsigE
    rw [hsig_form] at hsigE
    exact hsigE
  clear hdef hsigE hsig_form
  -- Immediately eliminate e37 ∈ {2, 3}, e43 ∈ {2, 3}, e271 = 2 via 3 ∣ n, 5 ∣ n, 3,5 ∤ E
  have h3_dvd_R : 3 ∣ 2 * (525 * 37 ^ e37 * 43 ^ e43 * 271 ^ e271 * p ^ a * q ^ b * r ^ c) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num : (3 : ℕ) ∣ 525) _) _) _) _) _) _) _
  have h5_dvd_R : 5 ∣ 2 * (525 * 37 ^ e37 * 43 ^ e43 * 271 ^ e271 * p ^ a * q ^ b * r ^ c) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num : (5 : ℕ) ∣ 525) _) _) _) _) _) _) _
  have he37_cases : e37 = 1 ∨ e37 = 4 := by
    have hne2 : e37 ≠ 2 := by
      intro h; subst h
      have h3L : 3 ∣ 992 * sigmaPE 37 2 * sigmaPE 43 e43 * sigmaPE 271 e271 * sigmaPE p a * sigmaPE q b * sigmaPE r c :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by rw [sigmaPE_37_2]; norm_num) _) _) _) _) _) _
      exact contra_dvd_E h3L h3_dvd_R (by decide) (by decide) heq_main
    have hne3 : e37 ≠ 3 := by
      intro h; subst h
      have h5L : 5 ∣ 992 * sigmaPE 37 3 * sigmaPE 43 e43 * sigmaPE 271 e271 * sigmaPE p a * sigmaPE q b * sigmaPE r c :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by rw [sigmaPE_37_3]; norm_num) _) _) _) _) _) _
      exact contra_dvd_E h5L h5_dvd_R (by decide) (by decide) heq_main
    omega
  have he43_cases : e43 = 1 ∨ e43 = 4 := by
    have hne2 : e43 ≠ 2 := by
      intro h; subst h
      have h3L : 3 ∣ 992 * sigmaPE 37 e37 * sigmaPE 43 2 * sigmaPE 271 e271 * sigmaPE p a * sigmaPE q b * sigmaPE r c :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (by rw [sigmaPE_43_2]; norm_num) _) _) _) _) _
      exact contra_dvd_E h3L h3_dvd_R (by decide) (by decide) heq_main
    have hne3 : e43 ≠ 3 := by
      intro h; subst h
      have h5L : 5 ∣ 992 * sigmaPE 37 e37 * sigmaPE 43 3 * sigmaPE 271 e271 * sigmaPE p a * sigmaPE q b * sigmaPE r c :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (by rw [sigmaPE_43_3]; norm_num) _) _) _) _) _
      exact contra_dvd_E h5L h5_dvd_R (by decide) (by decide) heq_main
    omega
  have he271_cases : e271 = 1 ∨ e271 = 3 := by
    have hne2 : e271 ≠ 2 := by
      intro h; subst h
      have h3L : 3 ∣ 992 * sigmaPE 37 e37 * sigmaPE 43 e43 * sigmaPE 271 2 * sigmaPE p a * sigmaPE q b * sigmaPE r c :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (by rw [sigmaPE_271_2]; norm_num) _) _) _) _
      exact contra_dvd_E h3L h3_dvd_R (by decide) (by decide) heq_main
    omega
  -- Only 8 triples remain in {1,4} × {1,4} × {1,3}!
  rcases he37_cases with rfl | rfl <;> rcases he43_cases with rfl | rfl <;> rcases he271_cases with rfl | rfl
  · -- 1. (1, 1, 1): M = 226359525, S = 451145728
    norm_num [sigmaPE_37_1, sigmaPE_43_1, sigmaPE_271_1] at heq_main hm_def_gen hlt
    have hsum_le : a + b + c ≤ 4 := by
      by_contra h
      exact amgm_sum5_111 hp273 hqlt hrlt ha hb hc (by omega) hm_def_gen hlt
    have ha_le : a ≤ 2 := by omega
    have hb_le : b ≤ 2 := by omega
    have hc_le : c ≤ 2 := by omega
    interval_cases a <;> interval_cases b <;> interval_cases c
    · rw [sigmaPE_one, sigmaPE_one, sigmaPE_one, pow_one, pow_one, pow_one] at heq_main
      rw [sigmaPE_one, sigmaPE_one, pow_one, pow_one] at hm_def_gen
      exact close_111_111 hp hq hp_odd hq_odd hp273 hqlt hrlt hm_def_gen heq_main
    · rw [sigmaPE_one, sigmaPE_one, sigmaPE_two, pow_one, pow_one, sq] at heq_main
      rw [sigmaPE_one, sigmaPE_one, pow_one, pow_one] at hm_def_gen
      exact close_111_112 hp hq hp_odd hq_odd hp273 hqlt hrlt hm_def_gen heq_main
    · rw [sigmaPE_one, sigmaPE_two, sigmaPE_one, pow_one, sq, pow_one] at heq_main
      rw [sigmaPE_one, sigmaPE_two, pow_one, sq] at hm_def_gen
      rw [pow_one, sq, pow_one] at hlt
      exact close_111_121 hp hq hp_odd hq_odd hp273 hqlt hrlt (by linarith) hm_def_gen heq_main
    · omega
    · rw [sigmaPE_two, sigmaPE_one, sigmaPE_one, sq, pow_one, pow_one] at heq_main
      rw [sigmaPE_two, sigmaPE_one, sq, pow_one] at hm_def_gen
      rw [sq, pow_one, pow_one] at hlt
      exact close_111_211 hp hq hp_odd hq_odd hp273 hqlt hrlt (by linarith) hm_def_gen heq_main
    · omega
    · omega
    · omega
  · -- 2. (1, 1, 3): M = 16624069875525, S = 33133044555776, K = 331489 (AM-GM kill)
    norm_num [sigmaPE_37_1, sigmaPE_43_1, sigmaPE_271_3] at hm_def_gen hlt
    exact amgm_contra_base (M := 16624069875525) (S := 33133044555776) (K := 331489)
      (by omega) hqlt hrlt ha hb hc hm_def_gen hlt (by norm_num) (by norm_num) (by norm_num)
  · -- 3. (1, 4, 1): M = 17997166754175, S = 35888652915712, K = 461301 (AM-GM kill)
    norm_num [sigmaPE_37_1, sigmaPE_43_4, sigmaPE_271_1] at hm_def_gen hlt
    exact amgm_contra_base (M := 17997166754175) (S := 35888652915712) (K := 461301)
      (by omega) hqlt hrlt ha hb hc hm_def_gen hlt (by norm_num) (by norm_num) (by norm_num)
  · -- 4. (1, 4, 3): size violation
    norm_num at hM_lt
  · -- 5. (4, 1, 1): M = 11465789019825, S = 22868588824576, K = 527238 (AM-GM kill)
    norm_num [sigmaPE_37_4, sigmaPE_43_1, sigmaPE_271_1] at hm_def_gen hlt
    exact amgm_contra_base (M := 11465789019825) (S := 22868588824576) (K := 527238)
      (by omega) hqlt hrlt ha hb hc hm_def_gen hlt (by norm_num) (by norm_num) (by norm_num)
  · -- 6. (4, 1, 3): size violation
    norm_num at hM_lt
  · -- 7. (4, 4, 1): size violation
    norm_num at hM_lt
  · -- 8. (4, 4, 3): size violation
    norm_num at hM_lt

/- ### 8. Unpack H3 specification and assemble final theorem -/

private lemma h3_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro xs ys hspec _hp n hlt hw hdef
  rcases hspec with ⟨hfor, hfold, hlen⟩
  rcases xs with _ | ⟨⟨r0, f0⟩, xs1⟩; · cases hfor
  rcases xs1 with _ | ⟨⟨r1, f1⟩, xs2⟩; · cases hfor with | cons _ h => cases h
  rcases xs2 with _ | ⟨⟨r2, f2⟩, xs3⟩
  · cases hfor with | cons _ h => cases h with | cons _ h => cases h
  rcases xs3 with _ | ⟨⟨r3, e37⟩, xs4⟩
  · cases hfor with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs4 with _ | ⟨⟨r4, e43⟩, xs5⟩
  · cases hfor with
    | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs5 with _ | ⟨⟨r5, e271⟩, xs6⟩
  · cases hfor with
    | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs6 with _ | ⟨_, _⟩
  swap
  · cases hfor with
    | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases List.forall₂_cons.mp hfor with ⟨⟨_, hr0, _, hf0⟩, hfor1⟩
  rcases List.forall₂_cons.mp hfor1 with ⟨⟨_, hr1, _, hf1⟩, hfor2⟩
  rcases List.forall₂_cons.mp hfor2 with ⟨⟨_, hr2, _, hf2⟩, hfor3⟩
  rcases List.forall₂_cons.mp hfor3 with ⟨⟨_, hr3, he37, _⟩, hfor4⟩
  rcases List.forall₂_cons.mp hfor4 with ⟨⟨_, hr4, he43, _⟩, hfor5⟩
  rcases List.forall₂_cons.mp hfor5 with ⟨⟨_, hr5, he271, _⟩, _⟩
  dsimp only at hr0 hf0 hr1 hf1 hr2 hf2 hr3 he37 hr4 he43 hr5 he271
  have hf0_eq : f0 = 1 := (hf0 rfl).symm
  have hf1_eq : f1 = 2 := (hf1 rfl).symm
  have hf2_eq : f2 = 1 := (hf2 rfl).symm
  subst hr0; subst hf0_eq; subst hr1; subst hf1_eq; subst hr2; subst hf2_eq
  subst hr3; subst hr4; subst hr5
  rcases ys with _ | ⟨⟨p, a⟩, ys1⟩; · simp at hlen
  rcases ys1 with _ | ⟨⟨q, b⟩, ys2⟩; · simp at hlen
  rcases ys2 with _ | ⟨⟨r, c⟩, ys3⟩; · simp at hlen
  rcases ys3 with _ | ⟨_, _⟩; swap; · simp at hlen
  dsimp only [List.foldr] at hfold
  rcases hfold with ⟨hp273, _, hp, hp_odd, ha, hqlt, _, hq, hq_odd, hb, hrlt, _, hr, hr_odd, hc, _⟩
  have hn_eq : n = 525 * 37 ^ e37 * 43 ^ e43 * 271 ^ e271 * p ^ a * q ^ b * r ^ c := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [hn_eq] at hlt hw hdef
  have hsigE := force_excess_2_or_14 he37 he43 he271 hp hq hr hp_odd hq_odd hr_odd
    hp273 hqlt hrlt ha hb hc hlt hw hdef
  exact close_excess_2_or_14 he37 he43 he271 hp hq hr hp_odd hq_odd
    hp273 hqlt hrlt ha hb hc hlt hdef hsigE

end Erdos470Cutoff273H3

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 :=
  Erdos470Cutoff273H3.h3_proof
