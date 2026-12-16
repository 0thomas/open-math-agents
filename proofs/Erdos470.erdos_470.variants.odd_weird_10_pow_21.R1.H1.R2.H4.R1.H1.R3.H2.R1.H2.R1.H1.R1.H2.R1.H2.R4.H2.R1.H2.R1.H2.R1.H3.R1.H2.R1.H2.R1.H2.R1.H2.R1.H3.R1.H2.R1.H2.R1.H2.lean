import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2:
-- hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- adapts the audited pure-ℕ divisor-sum and GoodCov interval-lifting framework
-- from @bdolan02's checked Erdős #470 siblings (including cutoffs 711, 721, 735).

/-!
# Closure of `[(3,1,true),(5,1,true),(13,1,false),(19,1,false),(41,1,false),(47,1,false),(53,1,false),(59,1,false)]`, Cutoff 61, 2 Tails (`n < 10^21`)

Proves `H2`: no primitive abundant odd weird number `n < 10^21` has prime factorization
`3 · 5 · 13^a · 19^b · 41^c · 47^d · 53^e · 59^f · q₁^e₁ · q₂^e₂` with
`a, b, c, d, e, f, e₁, e₂ ≥ 1` and odd primes `61 ≤ q₁ < q₂`.

1. **Abundance upper bound:** Deficiency of `n / q₂^e₂` and `63 ≤ q₂` give `31 · Δ < n`,
   where `Δ = σ(n) - 2n`.
2. **Unified `GoodCov` divisor-sum lifting (including raised `13, 19` powers):**
   `3705 = 3 · 5 · 13 · 19` covers `[0, 2965] \ {2, 7, 10, 11, 12, 26, 30, 46, 49}`.
   - Raised powers `13^(a-1)` lift via explicit complete residue sums mod `13` from
     `285 = 3 · 5 · 19 ∣ 3705` (`B = 25`, `50·13 + 25 = 675 ≤ 2965`).
   - Raised powers `19^(b-1)` lift via explicit complete residue sums mod `19` from
     `195 = 3 · 5 · 13 ∣ 3705 · 13^(a-1)` (`B = 68`, `50·19 + 68 = 1018 ≤ 2965`).
   - Coprime prime powers `41^c, 47^d, 53^e, 59^f, q₁^e₁, q₂^e₂` lift multiplicatively to
     `GoodCov n.divisors Uₙ` with `3705 · Uₙ = 2965 · n > 3705 · Δ`, forcing `isGap Δ = true`.
3. **Modular reduction to `Δ = 30`:** `3 ∣ n`, `3 ∣ σ(5) = 6 ∣ σ(n)`, `4 ∣ σ(3) = 4 ∣ σ(n)`,
   and `Odd n` give `3 ∣ Δ` and `Δ % 4 = 2`, leaving uniquely `Δ = 30` (`σ(n) = 2n + 30`).
4. **Exact verified recursive refutation of `σ(n) = 2n + 30`:**
   A generic sound exponent loop (`checkExp_sound`) nested over `13, 19, 41, 47, 53, 59`,
   combined with odd-`q₁` deficiency/abundance bounding (`checkQ1_sound`) and exact `q₂`
   pinning (`checkQ2_sound`, covering both `e₂ = 1` via `D₁ ∣ (S₁ - 30)` and `e₂ ≥ 2` via
   unique `q₂ = S₁ / D₁ + 1` with `q₂ ∣ (S₁ - 30)`), refutes all cases via three compact
   `decide +kernel` certificates (`cert_a1`, `cert_a2`, `cert_a3`).
-/

namespace Erdos470Cutoff61H2

private abbrev LIMIT : ℕ := 10 ^ 21

/- ### 1. Pure-ℕ divisor-sum and arithmetic helpers -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _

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

private lemma sigmaPE_ratio_step (p k : ℕ) :
    sigmaPE p k * p ^ (k + 1) ≤ sigmaPE p (k + 1) * p ^ k := by
  rw [sigmaPE_succ_eq, pow_succ]
  calc sigmaPE p k * (p ^ k * p)
      = p * sigmaPE p k * p ^ k := by ring
    _ ≤ (1 + p * sigmaPE p k) * p ^ k := Nat.mul_le_mul_right _ (by omega)

private lemma sigmaPE_ratio_mono {p : ℕ} (hp : 0 < p) {k e : ℕ} (hke : k ≤ e) :
    sigmaPE p k * p ^ e ≤ sigmaPE p e * p ^ k := by
  induction e with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; exact le_refl _
  | succ e ih =>
    rcases eq_or_lt_of_le hke with rfl | hlt
    · exact le_refl _
    · have hk_le : k ≤ e := by omega
      have h1 := ih hk_le
      have h2 := sigmaPE_ratio_step p e
      have hpe : 0 < p ^ e := pow_pos hp e
      have h3 : sigmaPE p k * p ^ (e + 1) * p ^ e ≤ sigmaPE p (e + 1) * p ^ k * p ^ e := by
        calc sigmaPE p k * p ^ (e + 1) * p ^ e
            = (sigmaPE p k * p ^ e) * p ^ (e + 1) := by ring
          _ ≤ (sigmaPE p e * p ^ k) * p ^ (e + 1) := Nat.mul_le_mul_right _ h1
          _ = (sigmaPE p e * p ^ (e + 1)) * p ^ k := by ring
          _ ≤ (sigmaPE p (e + 1) * p ^ e) * p ^ k := Nat.mul_le_mul_right _ h2
          _ = sigmaPE p (e + 1) * p ^ k * p ^ e := by ring
      exact Nat.le_of_mul_le_mul_right h3 hpe

private lemma le_pow_of_pos (q : ℕ) {e : ℕ} (he : 0 < e) : q ≤ q ^ e :=
  Nat.le_self_pow he.ne' q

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

private lemma nd_contra {n d : ℕ} (hdef : ∀ x ∈ n.properDivisors, x.Deficient)
    (hdvd : d ∣ n) (hlt : d < n) (hab : 2 * d ≤ ∑ x ∈ d.divisors, x) : False := by
  have hmem : d ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩
  have hlt2 : ∑ x ∈ d.divisors, x < 2 * d := by
    have hd := hdef d hmem
    rw [Nat.Deficient] at hd
    have hsplit : ∑ x ∈ d.divisors, x = (∑ x ∈ d.properDivisors, x) + d := by
      have hdpos : d ≠ 0 := by
        intro h0; subst h0; simp at hd
      rw [← Nat.insert_self_properDivisors hdpos, Finset.sum_insert Nat.self_notMem_properDivisors]
      omega
    omega
  omega

private lemma def_of_proper {n d : ℕ} (hdef : ∀ x ∈ n.properDivisors, x.Deficient)
    (hdvd : d ∣ n) (hlt : d < n) : ∑ x ∈ d.divisors, x < 2 * d := by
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

/- ### 2. Subset-sum coverage `GoodCov` from `3705 = 3 * 5 * 13 * 19` and lifting -/

private def HasSum (D : Finset ℕ) (s : ℕ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, d = s

private def isGap (s : ℕ) : Bool :=
  s == 2 || s == 7 || s == 10 || s == 11 || s == 12 || s == 26 || s == 30 || s == 46 || s == 49

private lemma isGap_false_of_ge50 {s : ℕ} (hs : 50 ≤ s) : isGap s = false := by
  simp only [isGap, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  omega

private def GoodCov (D : Finset ℕ) (U : ℕ) : Prop :=
  ∀ s ≤ U, isGap s = false → HasSum D s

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

private def seed10List : List ℕ := [1, 3, 5, 13, 15, 19, 39, 57, 65, 95]

private def extra5List : List ℕ := [195, 247, 285, 741, 1235]

private lemma seed10_goodCov : GoodCov seed10List.toFinset 262 := by
  have hchk : (List.range 263).all
      (fun s => isGap s || canMake seed10List s) = true := by
    decide +kernel
  have hnd : seed10List.Nodup := by decide
  intro s hs hgap
  have hmem : s ∈ List.range 263 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp hchk s hmem
  rw [Bool.or_eq_true, hgap] at h1
  rcases h1 with hfalse | hmk
  · cases hfalse
  · exact canMake_sound hnd hmk

private lemma goodCov_insert {D : Finset ℕ} {U d : ℕ}
    (hcov : GoodCov D U) (hU : 262 ≤ U) (hd_not : d ∉ D) (hd_le : d ≤ U - 49) :
    GoodCov (insert d D) (U + d) := by
  intro s hs hgap
  by_cases hsU : s ≤ U
  · rcases hcov s hsU hgap with ⟨S, hSsub, hSsum⟩
    exact ⟨S, Finset.Subset.trans hSsub (Finset.subset_insert d D), hSsum⟩
  · have ht_lo : 50 ≤ s - d := by omega
    have ht_hi : s - d ≤ U := by omega
    rcases hcov (s - d) ht_hi (isGap_false_of_ge50 ht_lo) with ⟨S, hSsub, hSsum⟩
    have hd_notS : d ∉ S := fun hm => hd_not (hSsub hm)
    refine ⟨insert d S, Finset.insert_subset_insert d hSsub, ?_⟩
    rw [Finset.sum_insert hd_notS, hSsum]; omega

private def checkInsertChain : ℕ → List ℕ → Bool
  | _, [] => true
  | u, d :: ds => decide (d ≤ u - 49) && checkInsertChain (u + d) ds

private lemma goodCov_chain {D : Finset ℕ} {U : ℕ} {ds : List ℕ}
    (hcov : GoodCov D U) (hU : 262 ≤ U) (hnd : ds.Nodup)
    (hdisj : ∀ d ∈ ds, d ∉ D) (hchk : checkInsertChain U ds = true) :
    GoodCov (D ∪ ds.toFinset) (U + ds.sum) := by
  induction ds generalizing D U with
  | nil => simpa using hcov
  | cons d rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hd_not_rest, hrest_nd⟩
    simp only [checkInsertChain, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hd_le, hrest_chk⟩
    have hd_notD : d ∉ D := hdisj d (List.mem_cons_self ..)
    have hcov1 : GoodCov (insert d D) (U + d) := goodCov_insert hcov hU hd_notD hd_le
    have hdisj1 : ∀ x ∈ rest, x ∉ insert d D := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hxD
      · exact hd_not_rest hx
      · exact hdisj x (List.mem_cons_of_mem _ hx) hxD
    have hih := ih hcov1 (by omega) hrest_nd hdisj1 hrest_chk
    have hunion : insert d D ∪ rest.toFinset = D ∪ (d :: rest).toFinset := by
      ext x; simp
    rw [hunion] at hih
    simpa [List.sum_cons, Nat.add_assoc] using hih

private lemma base3705_goodCov : GoodCov (3705 : ℕ).divisors 2965 := by
  have hchk : checkInsertChain 262 extra5List = true := by decide
  have hnd : extra5List.Nodup := by decide
  have hdisj : ∀ d ∈ extra5List, d ∉ seed10List.toFinset := by decide
  have hsum : 262 + extra5List.sum = 2965 := by decide
  have hcov := goodCov_chain seed10_goodCov (le_refl 262) hnd hdisj hchk
  rw [hsum] at hcov
  have hsub : seed10List.toFinset ∪ extra5List.toFinset ⊆ (3705 : ℕ).divisors := by
    have hall : (seed10List ++ extra5List).all (fun d => decide (3705 % d = 0 ∧ d ≠ 0)) = true := by
      decide
    intro d hd
    have hmem : d ∈ seed10List ++ extra5List := by
      rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hd
      exact List.mem_append.mpr hd
    have h1 := List.all_eq_true.mp hall d hmem
    simp only [decide_eq_true_eq] at h1
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, by norm_num⟩
  intro s hs hgap
  rcases hcov s hs hgap with ⟨S, hSsub, hSsum⟩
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

private lemma goodCov_mul_prime_pow {m U p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hnd : ¬ p ∣ m) (hcov : GoodCov m.divisors U) (hstep : 51 * p + 48 ≤ U) (e : ℕ) :
    GoodCov (m * p ^ e).divisors (U * p ^ e) := by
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
    intro s hs hgap
    by_cases hsU : s ≤ U
    · rcases hcov s hsU hgap with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub hM0_sub, hSsum⟩
    · set t := 50 + (s - 50) % p
      have hmod_lt : (s - 50) % p < p := Nat.mod_lt _ hppos
      have ht1 : 50 ≤ t := by omega
      have ht2 : t ≤ U := by omega
      have hsub_ge : 50 * p ≤ s - t := by omega
      have hq_lo : 50 ≤ (s - t) / p := (Nat.le_div_iff_mul_le hppos).mpr hsub_ge
      have hq_hi : (s - t) / p ≤ U * p ^ e := by
        apply Nat.div_le_of_le_mul
        have : p * (U * p ^ e) = U * p ^ (e + 1) := by rw [pow_succ]; ring
        omega
      have hdecomp : t + p * ((s - t) / p) = s := by
        have h1 : (s - t) % p = 0 := by
          have : s - t = (s - 50) - (s - 50) % p := by omega
          rw [this]
          have hdiv := Nat.div_add_mod (s - 50) p
          have : (s - 50) - (s - 50) % p = p * ((s - 50) / p) := by omega
          rw [this, Nat.mul_mod_right]
        have h2 := Nat.div_add_mod (s - t) p
        omega
      have htSum := hcov t ht2 (isGap_false_of_ge50 ht1)
      have hqSum := ih ((s - t) / p) hq_hi (isGap_false_of_ge50 hq_lo)
      have hcomb := hasSum_disjoint_union hdisj htSum (hasSum_image_mul hppos hqSum)
      rw [hdecomp] at hcomb
      rcases hcomb with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset hM0_sub hMe_sub), hSsum⟩

private lemma goodCov_mul_res_pow {m r U p B : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hr_dvd : r ∣ m) (hnd : ¬ p ∣ r)
    (hres : ∀ j < p, ∃ s ≤ B, s % p = j ∧ HasSum r.divisors s)
    (hcov : GoodCov m.divisors U) (hstep : 50 * p + B ≤ U) (e : ℕ) :
    GoodCov (m * p ^ e).divisors (U * p ^ e) := by
  induction e with
  | zero => simpa using hcov
  | succ e ih =>
    have hppos : 0 < p := hp.pos
    have hM0_sub : m.divisors ⊆ (m * p ^ (e + 1)).divisors := by
      intro x hx
      exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hx) _, by positivity⟩
    have hR_sub : r.divisors ⊆ (m * p ^ (e + 1)).divisors := by
      intro x hx
      exact Nat.mem_divisors.mpr
        ⟨dvd_mul_of_dvd_left (dvd_trans (Nat.dvd_of_mem_divisors hx) hr_dvd) _, by positivity⟩
    have hMe_sub : (m * p ^ e).divisors.image (p * ·) ⊆ (m * p ^ (e + 1)).divisors := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
      have hdvd : d ∣ m * p ^ e := Nat.dvd_of_mem_divisors hd
      refine Nat.mem_divisors.mpr ⟨?_, by positivity⟩
      rw [show m * p ^ (e + 1) = p * (m * p ^ e) by rw [pow_succ]; ring]
      exact mul_dvd_mul_left p hdvd
    have hdisj : Disjoint r.divisors ((m * p ^ e).divisors.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨d, _, rfl⟩
      exact hnd (dvd_trans (dvd_mul_right p d) (Nat.dvd_of_mem_divisors hx1))
    intro s hs hgap
    by_cases hsU : s ≤ U
    · rcases hcov s hsU hgap with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub hM0_sub, hSsum⟩
    · rcases hres (s % p) (Nat.mod_lt s hppos) with ⟨t, htB, htmod, htSum⟩
      have hsub_ge : 50 * p ≤ s - t := by omega
      have hq_lo : 50 ≤ (s - t) / p := (Nat.le_div_iff_mul_le hppos).mpr hsub_ge
      have hq_hi : (s - t) / p ≤ U * p ^ e := by
        apply Nat.div_le_of_le_mul
        have : p * (U * p ^ e) = U * p ^ (e + 1) := by rw [pow_succ]; ring
        omega
      have hdecomp : t + p * ((s - t) / p) = s := by
        have hts : t ≤ s := by omega
        have hdvd : p ∣ s - t := (Nat.modEq_iff_dvd' hts).mp htmod
        rcases hdvd with ⟨k, hk⟩
        have hk' : (s - t) / p = k := by rw [hk, Nat.mul_div_right k hppos]
        rw [hk', ← hk]; omega
      have hqSum := ih ((s - t) / p) hq_hi (isGap_false_of_ge50 hq_lo)
      have hcomb := hasSum_disjoint_union hdisj htSum (hasSum_image_mul hppos hqSum)
      rw [hdecomp] at hcomb
      rcases hcomb with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset hR_sub hMe_sub), hSsum⟩

private def isNodupB : List ℕ → Bool
  | [] => true
  | x :: xs => xs.all (fun y => y != x) && isNodupB xs

private lemma isNodupB_sound {l : List ℕ} (h : isNodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [isNodupB, Bool.and_eq_true] at h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih h.2⟩
    have h1 := List.all_eq_true.mp h.1 x hm
    simp at h1

private lemma sum_toFinset_eq_list_sum {l : List ℕ} (hnd : l.Nodup) :
    ∑ d ∈ l.toFinset, d = l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, Finset.sum_insert (by simpa [List.mem_toFinset] using hnd.1),
      ih hnd.2, List.sum_cons]

private def checkResTable (r p B : ℕ) (tbl : List (List ℕ)) : Bool :=
  (List.range p).all (fun j =>
    let l := tbl.getD j []
    isNodupB l &&
    l.all (fun d => decide (r % d = 0 ∧ d ≠ 0)) &&
    decide (l.sum ≤ B) &&
    decide (l.sum % p = j))

private lemma resCover_of_table {r p B : ℕ} (hr : r ≠ 0) {tbl : List (List ℕ)}
    (hchk : checkResTable r p B tbl = true) :
    ∀ j < p, ∃ s ≤ B, s % p = j ∧ HasSum r.divisors s := by
  intro j hj
  have hmem : j ∈ List.range p := List.mem_range.mpr hj
  have h1 := List.all_eq_true.mp hchk j hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  rcases h1 with ⟨⟨⟨hndB, hall⟩, hle⟩, hmod⟩
  set l := tbl.getD j []
  have hnd : l.Nodup := isNodupB_sound hndB
  refine ⟨l.sum, hle, hmod, l.toFinset, ?_, sum_toFinset_eq_list_sum hnd⟩
  intro d hd
  have hd_l : d ∈ l := List.mem_toFinset.mp hd
  have h2 := List.all_eq_true.mp hall d hd_l
  simp only [decide_eq_true_eq] at h2
  exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h2.1, hr⟩

private def res13Tbl : List (List ℕ) :=
  [[], [1], [15], [3], [1, 3], [5], [1, 5], [5, 15], [3, 5], [1, 3, 5],
   [3, 5, 15], [1, 3, 5, 15], [1, 5, 19]]

private def res19Tbl : List (List ℕ) :=
  [[], [1], [3, 5, 13], [3], [1, 3], [5], [1, 5], [1, 5, 39], [3, 5], [1, 3, 5],
   [1, 13, 15], [1, 13, 15, 39], [3, 13, 15], [13], [1, 13], [15], [3, 13], [1, 3, 13], [5, 13]]

private lemma res13_cover :
    ∀ j < 13, ∃ s ≤ 25, s % 13 = j ∧ HasSum (285 : ℕ).divisors s :=
  resCover_of_table (by norm_num) (by decide : checkResTable 285 13 25 res13Tbl = true)

private lemma res19_cover :
    ∀ j < 19, ∃ s ≤ 68, s % 19 = j ∧ HasSum (195 : ℕ).divisors s :=
  resCover_of_table (by norm_num) (by decide : checkResTable 195 19 68 res19Tbl = true)

/- ### 3. Prime facts, divisor-sum formula, and reduction to `σ(n) = 2 * n + 30` -/

private lemma prime_3 : (3 : ℕ).Prime := by norm_num
private lemma prime_5 : (5 : ℕ).Prime := by norm_num
private lemma prime_13 : (13 : ℕ).Prime := by norm_num
private lemma prime_19 : (19 : ℕ).Prime := by norm_num
private lemma prime_41 : (41 : ℕ).Prime := by norm_num
private lemma prime_47 : (47 : ℕ).Prime := by norm_num
private lemma prime_53 : (53 : ℕ).Prime := by norm_num
private lemma prime_59 : (59 : ℕ).Prime := by norm_num

private lemma sig_15 : ∑ d ∈ (15 : ℕ).divisors, d = 24 := by decide

private lemma ndvd_15_of_gt5 {p : ℕ} (hp : p.Prime) (hgt : 5 < p) : ¬ p ∣ 15 := by
  have h15 : (15 : ℕ) = 3 * 5 := by norm_num
  rw [h15]
  have h3 : ¬ p ∣ 3 := by simpa using ndvd_pow hp prime_3 (by omega) 1
  have h5 : ¬ p ∣ 5 := by simpa using ndvd_pow hp prime_5 (by omega) 1
  exact ndvd_mul2 hp h3 h5

private lemma sig_prefix6 {a b c d e f : ℕ} :
    ∑ x ∈ (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f).divisors, x =
      24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 53 e * sigmaPE 59 f := by
  have h13 : ¬ 13 ∣ 15 := ndvd_15_of_gt5 prime_13 (by omega)
  have h19 : ¬ 19 ∣ 15 * 13 ^ a :=
    ndvd_mul2 prime_19 (ndvd_15_of_gt5 prime_19 (by omega)) (ndvd_pow prime_19 prime_13 (by omega) a)
  have h41 : ¬ 41 ∣ 15 * 13 ^ a * 19 ^ b :=
    ndvd_mul2 prime_41
      (ndvd_mul2 prime_41 (ndvd_15_of_gt5 prime_41 (by omega)) (ndvd_pow prime_41 prime_13 (by omega) a))
      (ndvd_pow prime_41 prime_19 (by omega) b)
  have h47 : ¬ 47 ∣ 15 * 13 ^ a * 19 ^ b * 41 ^ c :=
    ndvd_mul2 prime_47
      (ndvd_mul2 prime_47
        (ndvd_mul2 prime_47 (ndvd_15_of_gt5 prime_47 (by omega)) (ndvd_pow prime_47 prime_13 (by omega) a))
        (ndvd_pow prime_47 prime_19 (by omega) b))
      (ndvd_pow prime_47 prime_41 (by omega) c)
  have h53 : ¬ 53 ∣ 15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d :=
    ndvd_mul2 prime_53
      (ndvd_mul2 prime_53
        (ndvd_mul2 prime_53
          (ndvd_mul2 prime_53 (ndvd_15_of_gt5 prime_53 (by omega)) (ndvd_pow prime_53 prime_13 (by omega) a))
          (ndvd_pow prime_53 prime_19 (by omega) b))
        (ndvd_pow prime_53 prime_41 (by omega) c))
      (ndvd_pow prime_53 prime_47 (by omega) d)
  have h59 : ¬ 59 ∣ 15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e :=
    ndvd_mul2 prime_59
      (ndvd_mul2 prime_59
        (ndvd_mul2 prime_59
          (ndvd_mul2 prime_59
            (ndvd_mul2 prime_59 (ndvd_15_of_gt5 prime_59 (by omega)) (ndvd_pow prime_59 prime_13 (by omega) a))
            (ndvd_pow prime_59 prime_19 (by omega) b))
          (ndvd_pow prime_59 prime_41 (by omega) c))
        (ndvd_pow prime_59 prime_47 (by omega) d))
      (ndvd_pow prime_59 prime_53 (by omega) e)
  rw [sig_mul_pow prime_59 h59 f, sig_mul_pow prime_53 h53 e, sig_mul_pow prime_47 h47 d,
      sig_mul_pow prime_41 h41 c, sig_mul_pow prime_19 h19 b, sig_mul_pow prime_13 h13 a, sig_15]

private lemma ndvd_prefix6_of_gt59 {a b c d e f q : ℕ} (hq : q.Prime) (hgt : 59 < q) :
    ¬ q ∣ 15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f :=
  ndvd_mul2 hq
    (ndvd_mul2 hq
      (ndvd_mul2 hq
        (ndvd_mul2 hq
          (ndvd_mul2 hq
            (ndvd_mul2 hq (ndvd_15_of_gt5 hq (by omega)) (ndvd_pow hq prime_13 (by omega) a))
            (ndvd_pow hq prime_19 (by omega) b))
          (ndvd_pow hq prime_41 (by omega) c))
        (ndvd_pow hq prime_47 (by omega) d))
      (ndvd_pow hq prime_53 (by omega) e))
    (ndvd_pow hq prime_59 (by omega) f)

private lemma mod4_sub_two_mul_odd {s n : ℕ} (hs : s % 4 = 0) (hn : Odd n) (hlt : 2 * n < s) :
    (s - 2 * n) % 4 = 2 := by
  rcases hn with ⟨k, rfl⟩
  omega

private lemma gap_eq_30 {Δ : ℕ} (hgap : isGap Δ = true) (h3 : 3 ∣ Δ) (h4 : Δ % 4 = 2) :
    Δ = 30 := by
  simp only [isGap, Bool.or_eq_true, beq_iff_eq] at hgap
  rcases hgap with (((((((h | h) | h) | h) | h) | h) | h) | h) | h <;> omega

private lemma goodCov_n_of_box {a b c d e f q1 e1 q2 e2 : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq1_lo : 61 ≤ q1) (hq12 : q1 + 2 ≤ q2)
    (hn_lt : 15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1 * q2 ^ e2 < LIMIT) :
    ∃ U, 3705 * U = 2965 * (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1 * q2 ^ e2) ∧
      GoodCov (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1 * q2 ^ e2).divisors U := by
  have ha_eq : 13 ^ a = 13 * 13 ^ (a - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ']
  have hb_eq : 19 ^ b = 19 * 19 ^ (b - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hb, pow_succ']
  have hM2_eq : 15 * 13 ^ a * 19 ^ b = 3705 * 13 ^ (a - 1) * 19 ^ (b - 1) := by
    rw [ha_eq, hb_eq]; ring
  have h13p : 1 ≤ 13 ^ (a - 1) := Nat.one_le_pow _ _ (by norm_num)
  have h19p : 1 ≤ 19 ^ (b - 1) := Nat.one_le_pow _ _ (by norm_num)
  have h41p : 41 ≤ 41 ^ c := le_pow_of_pos 41 hc
  have h47p : 47 ≤ 47 ^ d := le_pow_of_pos 47 hd
  have h53p : 53 ≤ 53 ^ e := le_pow_of_pos 53 he
  have h59p : 59 ≤ 59 ^ f := le_pow_of_pos 59 hf
  have hq1_pow : q1 ≤ q1 ^ e1 := le_pow_of_pos q1 he1
  have hq2_pow : q2 ≤ q2 ^ e2 := le_pow_of_pos q2 he2
  -- Lift 13^(a-1)
  have hcov1 : GoodCov (3705 * 13 ^ (a - 1)).divisors (2965 * 13 ^ (a - 1)) :=
    goodCov_mul_res_pow (by norm_num) prime_13 (by norm_num : 285 ∣ 3705)
      (by norm_num : ¬ 13 ∣ 285) res13_cover base3705_goodCov (by norm_num) (a - 1)
  -- Lift 19^(b-1)
  have hU1_ge : 2965 ≤ 2965 * 13 ^ (a - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hcov2 : GoodCov (3705 * 13 ^ (a - 1) * 19 ^ (b - 1)).divisors
      (2965 * 13 ^ (a - 1) * 19 ^ (b - 1)) :=
    goodCov_mul_res_pow (by positivity) prime_19
      (dvd_mul_of_dvd_left (by norm_num : 195 ∣ 3705) _)
      (by norm_num : ¬ 19 ∣ 195) res19_cover hcov1 (by omega) (b - 1)
  rw [← hM2_eq] at hcov2
  set M2 := 15 * 13 ^ a * 19 ^ b
  set U2 := 2965 * 13 ^ (a - 1) * 19 ^ (b - 1)
  have hU2_ge : 2965 ≤ U2 := by
    have : 2965 * 1 ≤ 2965 * 13 ^ (a - 1) * 19 ^ (b - 1) := by nlinarith
    omega
  have hM2_pos : 0 < M2 := by positivity
  -- Lift 41^c
  have hnd41 : ¬ 41 ∣ M2 :=
    ndvd_mul2 prime_41
      (ndvd_mul2 prime_41 (ndvd_15_of_gt5 prime_41 (by omega)) (ndvd_pow prime_41 prime_13 (by omega) a))
      (ndvd_pow prime_41 prime_19 (by omega) b)
  have hcov3 : GoodCov (M2 * 41 ^ c).divisors (U2 * 41 ^ c) :=
    goodCov_mul_prime_pow hM2_pos prime_41 hnd41 hcov2 (by omega) c
  have hU3_ge : 121565 ≤ U2 * 41 ^ c := by nlinarith
  -- Lift 47^d
  have hnd47 : ¬ 47 ∣ M2 * 41 ^ c :=
    ndvd_mul2 prime_47
      (ndvd_mul2 prime_47
        (ndvd_mul2 prime_47 (ndvd_15_of_gt5 prime_47 (by omega)) (ndvd_pow prime_47 prime_13 (by omega) a))
        (ndvd_pow prime_47 prime_19 (by omega) b))
      (ndvd_pow prime_47 prime_41 (by omega) c)
  have hcov4 : GoodCov (M2 * 41 ^ c * 47 ^ d).divisors (U2 * 41 ^ c * 47 ^ d) :=
    goodCov_mul_prime_pow (by positivity) prime_47 hnd47 hcov3 (by omega) d
  have hU4_ge : 5713555 ≤ U2 * 41 ^ c * 47 ^ d := by nlinarith
  -- Lift 53^e
  have hnd53 : ¬ 53 ∣ M2 * 41 ^ c * 47 ^ d :=
    ndvd_mul2 prime_53
      (ndvd_mul2 prime_53
        (ndvd_mul2 prime_53
          (ndvd_mul2 prime_53 (ndvd_15_of_gt5 prime_53 (by omega)) (ndvd_pow prime_53 prime_13 (by omega) a))
          (ndvd_pow prime_53 prime_19 (by omega) b))
        (ndvd_pow prime_53 prime_41 (by omega) c))
      (ndvd_pow prime_53 prime_47 (by omega) d)
  have hcov5 : GoodCov (M2 * 41 ^ c * 47 ^ d * 53 ^ e).divisors
      (U2 * 41 ^ c * 47 ^ d * 53 ^ e) :=
    goodCov_mul_prime_pow (by positivity) prime_53 hnd53 hcov4 (by omega) e
  have hU5_ge : 302818415 ≤ U2 * 41 ^ c * 47 ^ d * 53 ^ e := by nlinarith
  -- Lift 59^f
  have hnd59 : ¬ 59 ∣ M2 * 41 ^ c * 47 ^ d * 53 ^ e :=
    ndvd_mul2 prime_59
      (ndvd_mul2 prime_59
        (ndvd_mul2 prime_59
          (ndvd_mul2 prime_59
            (ndvd_mul2 prime_59 (ndvd_15_of_gt5 prime_59 (by omega)) (ndvd_pow prime_59 prime_13 (by omega) a))
            (ndvd_pow prime_59 prime_19 (by omega) b))
          (ndvd_pow prime_59 prime_41 (by omega) c))
        (ndvd_pow prime_59 prime_47 (by omega) d))
      (ndvd_pow prime_59 prime_53 (by omega) e)
  have hcov6 : GoodCov (M2 * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f).divisors
      (U2 * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f) :=
    goodCov_mul_prime_pow (by positivity) prime_59 hnd59 hcov5 (by omega) f
  set P := M2 * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f
  set U6 := U2 * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f
  have hU6_ge : 17866286485 ≤ U6 := by
    dsimp only [U6]
    have := Nat.mul_le_mul hU5_ge h59p
    omega
  have hP_ge : 22325325945 ≤ P := by
    have h13g : 13 ≤ 13 ^ a := le_pow_of_pos 13 ha
    have h19g : 19 ≤ 19 ^ b := le_pow_of_pos 19 hb
    have hM2g : 3705 ≤ M2 := by
      have : 15 * 13 * 19 ≤ 15 * 13 ^ a * 19 ^ b := by
        have h1 : 15 * 13 ≤ 15 * 13 ^ a := Nat.mul_le_mul_left 15 h13g
        exact Nat.mul_le_mul h1 h19g
      simpa [M2] using this
    have h3 : 3705 * 41 ≤ M2 * 41 ^ c := Nat.mul_le_mul hM2g h41p
    have h4 : 3705 * 41 * 47 ≤ M2 * 41 ^ c * 47 ^ d := Nat.mul_le_mul h3 h47p
    have h5 : 3705 * 41 * 47 * 53 ≤ M2 * 41 ^ c * 47 ^ d * 53 ^ e := Nat.mul_le_mul h4 h53p
    have h6 : 3705 * 41 * 47 * 53 * 59 ≤ P := Nat.mul_le_mul h5 h59p
    omega
  -- Size bounds on q1 and q2
  have hq1_le : q1 ≤ 211642 := by
    by_contra h
    have hq1g : 211643 ≤ q1 := by omega
    have hq2g : 211645 ≤ q2 := by omega
    have hq1e : 211643 ≤ q1 ^ e1 := le_trans hq1g hq1_pow
    have hq2e : 211645 ≤ q2 ^ e2 := le_trans hq2g hq2_pow
    have hprod1 : 22325325945 * 211643 ≤ P * q1 ^ e1 := Nat.mul_le_mul hP_ge hq1e
    have hprod2 : 22325325945 * 211643 * 211645 ≤ P * q1 ^ e1 * q2 ^ e2 :=
      Nat.mul_le_mul hprod1 hq2e
    have hbig : LIMIT ≤ 22325325945 * 211643 * 211645 := by norm_num [LIMIT]
    have : P * q1 ^ e1 * q2 ^ e2 < LIMIT := hn_lt
    omega
  -- Lift q1^e1
  have hndq1 : ¬ q1 ∣ P := ndvd_prefix6_of_gt59 hq1p (by omega)
  have hcov7 : GoodCov (P * q1 ^ e1).divisors (U6 * q1 ^ e1) :=
    goodCov_mul_prime_pow (by positivity) hq1p hndq1 hcov6 (by omega) e1
  have hU7_ge : 1089843475585 ≤ U6 * q1 ^ e1 := by
    have : 17866286485 * 61 ≤ U6 * q1 ^ e1 := Nat.mul_le_mul hU6_ge (le_trans hq1_lo hq1_pow)
    omega
  have hq2_le : q2 ≤ 734298020 := by
    by_contra h
    have hq2g : 734298021 ≤ q2 := by omega
    have hq1e : 61 ≤ q1 ^ e1 := le_trans hq1_lo hq1_pow
    have hq2e : 734298021 ≤ q2 ^ e2 := le_trans hq2g hq2_pow
    have hprod1 : 22325325945 * 61 ≤ P * q1 ^ e1 := Nat.mul_le_mul hP_ge hq1e
    have hprod2 : 22325325945 * 61 * 734298021 ≤ P * q1 ^ e1 * q2 ^ e2 :=
      Nat.mul_le_mul hprod1 hq2e
    have hbig : LIMIT ≤ 22325325945 * 61 * 734298021 := by norm_num [LIMIT]
    have : P * q1 ^ e1 * q2 ^ e2 < LIMIT := hn_lt
    omega
  -- Lift q2^e2
  have hndq2 : ¬ q2 ∣ P * q1 ^ e1 :=
    ndvd_mul2 hq2p (ndvd_prefix6_of_gt59 hq2p (by omega)) (ndvd_pow hq2p hq1p (by omega) e1)
  have hcov8 : GoodCov (P * q1 ^ e1 * q2 ^ e2).divisors (U6 * q1 ^ e1 * q2 ^ e2) :=
    goodCov_mul_prime_pow (by positivity) hq2p hndq2 hcov7 (by omega) e2
  refine ⟨U6 * q1 ^ e1 * q2 ^ e2, ?_, hcov8⟩
  have hM2U2 : 3705 * U2 = 2965 * M2 := by
    dsimp only [U2, M2]
    rw [ha_eq, hb_eq]; ring
  dsimp only [U6, P]
  calc 3705 * (U2 * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1 * q2 ^ e2)
      = (3705 * U2) * (41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1 * q2 ^ e2) := by ring
    _ = (2965 * M2) * (41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1 * q2 ^ e2) := by rw [hM2U2]
    _ = 2965 * (M2 * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1 * q2 ^ e2) := by ring

private lemma delta_eq_30_of_box {a b c d e f q1 e1 q2 e2 : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq1_lo : 61 ≤ q1) (hq12 : q1 + 2 ≤ q2)
    (hq1_odd : Odd q1) (hq2_odd : Odd q2)
    (hn_lt : 15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1 * q2 ^ e2 < LIMIT)
    (hw : (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1 * q2 ^ e2).Weird)
    (hdef : ∀ x ∈ (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1 * q2 ^ e2).properDivisors,
      x.Deficient) :
    ∑ x ∈ (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1 * q2 ^ e2).divisors, x =
      2 * (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1 * q2 ^ e2) + 30 := by
  set P := 15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f
  set M1 := P * q1 ^ e1
  set n := M1 * q2 ^ e2
  have hq1_pos : 0 < q1 := by omega
  have hq2_pos : 0 < q2 := by omega
  have hM1_pos : 0 < M1 := by positivity
  have hn_pos : 0 < n := by positivity
  have hAb : 2 * n < ∑ x ∈ n.divisors, x := abundant_lt_sigma hw.1
  have hndq2 : ¬ q2 ∣ M1 :=
    ndvd_mul2 hq2p (ndvd_prefix6_of_gt59 hq2p (by omega)) (ndvd_pow hq2p hq1p (by omega) e1)
  have hsig_n : ∑ x ∈ n.divisors, x = (∑ x ∈ M1.divisors, x) * sigmaPE q2 e2 :=
    sig_mul_pow hq2p hndq2 e2
  -- Deficiency of M1 = n / q2^e2 gives 31 * Δ < n
  have hM1_lt : M1 < n := by
    have hq2g : 1 < q2 ^ e2 := by
      have : 63 ≤ q2 ^ e2 := le_trans (by omega) (le_pow_of_pos q2 he2)
      omega
    exact lt_mul_of_one_lt_right hM1_pos hq2g
  have hM1_def : ∑ x ∈ M1.divisors, x < 2 * M1 := def_of_proper hdef (dvd_mul_right M1 _) hM1_lt
  have hsig_bound : (∑ x ∈ n.divisors, x) * (q2 - 1) < 2 * n * q2 := by
    rw [hsig_n]
    have h1 := sigmaPE_mul_sub_lt (p := q2) (by omega) e2
    have h2 : (∑ x ∈ M1.divisors, x) * (sigmaPE q2 e2 * (q2 - 1)) < (2 * M1) * (q2 * q2 ^ e2) :=
      Nat.mul_lt_mul'' hM1_def h1
    calc (∑ x ∈ M1.divisors, x) * sigmaPE q2 e2 * (q2 - 1)
        = (∑ x ∈ M1.divisors, x) * (sigmaPE q2 e2 * (q2 - 1)) := by ring
      _ < 2 * M1 * (q2 * q2 ^ e2) := h2
      _ = 2 * n * q2 := by dsimp only [n]; ring
  set Δ := (∑ x ∈ n.divisors, x) - 2 * n
  have hΔ_lt : 31 * Δ < n := by
    have hq2_63 : 63 ≤ q2 := by omega
    have h1 : Δ * (q2 - 1) < 2 * n := by
      have hsub : (∑ x ∈ n.divisors, x) = 2 * n + Δ := by omega
      rw [hsub] at hsig_bound
      have hmul : (2 * n + Δ) * (q2 - 1) + 2 * n = 2 * n * q2 + Δ * (q2 - 1) := by
        zify [show 1 ≤ q2 by omega]; ring
      omega
    have h2 : 62 * Δ ≤ Δ * (q2 - 1) := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left Δ (by omega)
    omega
  -- Apply GoodCov
  rcases goodCov_n_of_box ha hb hc hd he hf he1 he2 hq1p hq2p hq1_lo hq12 hn_lt with ⟨U, hUeq, hcov⟩
  have hUeq' : 3705 * U = 2965 * n := hUeq
  have hΔ_le_U : Δ ≤ U := by
    have : 3705 * Δ < 3705 * U := by omega
    omega
  have hgap : isGap Δ = true := by
    by_contra hfalse
    have hf' : isGap Δ = false := by cases h : isGap Δ <;> simp_all
    rcases hcov Δ hΔ_le_U hf' with ⟨S, hSsub, hSsum⟩
    have hSprop : S ⊆ n.properDivisors := by
      intro x hx
      have hxdiv := hSsub hx
      have hxle : x ≤ Δ := by
        calc x ≤ ∑ y ∈ S, y := Finset.single_le_sum (f := fun y : ℕ => y) (fun _ _ => Nat.zero_le _) hx
          _ = Δ := hSsum
      exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mem_divisors hxdiv, by omega⟩
    exact hw.2 (pseudoperfect_of_complement hn_pos hAb hSprop hSsum)
  -- Modular constraints: 3 ∣ Δ and Δ % 4 = 2
  have hsig_full : ∑ x ∈ n.divisors, x =
      24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 53 e * sigmaPE 59 f *
      sigmaPE q1 e1 * sigmaPE q2 e2 := by
    rw [hsig_n, sig_mul_pow hq1p (ndvd_prefix6_of_gt59 hq1p (by omega)) e1, sig_prefix6]
  have h24_sig : 24 ∣ ∑ x ∈ n.divisors, x := by
    rw [hsig_full]
    refine ⟨sigmaPE 13 a * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 53 e * sigmaPE 59 f *
      sigmaPE q1 e1 * sigmaPE q2 e2, by ring⟩
  have h3_n : 3 ∣ n := by
    dsimp only [n, M1, P]
    refine ⟨5 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1 * q2 ^ e2, by ring⟩
  have h3_Δ : 3 ∣ Δ := by
    have h3_sig : 3 ∣ ∑ x ∈ n.divisors, x := dvd_trans (by norm_num) h24_sig
    exact Nat.dvd_sub h3_sig (dvd_mul_of_dvd_right h3_n 2)
  have hn_odd : Odd n := by
    dsimp only [n, M1, P]
    have o15 : Odd (15 : ℕ) := by decide
    have o13 : Odd (13 ^ a) := Odd.pow (by decide)
    have o19 : Odd (19 ^ b) := Odd.pow (by decide)
    have o41 : Odd (41 ^ c) := Odd.pow (by decide)
    have o47 : Odd (47 ^ d) := Odd.pow (by decide)
    have o53 : Odd (53 ^ e) := Odd.pow (by decide)
    have o59 : Odd (59 ^ f) := Odd.pow (by decide)
    exact (((((((o15.mul o13).mul o19).mul o41).mul o47).mul o53).mul o59).mul
      (Odd.pow hq1_odd)).mul (Odd.pow hq2_odd)
  have h4_Δ : Δ % 4 = 2 :=
    mod4_sub_two_mul_odd (Nat.mod_eq_zero_of_dvd (dvd_trans (by norm_num) h24_sig)) hn_odd hAb
  have hΔ30 : Δ = 30 := gap_eq_30 hgap h3_Δ h4_Δ
  have hfinal : ∑ x ∈ n.divisors, x = 30 + 2 * n :=
    (Nat.sub_eq_iff_eq_add (le_of_lt hAb)).mp hΔ30
  rw [Nat.add_comm] at hfinal
  exact hfinal

/- ### 4. Generic sound recursive refutation of `σ(n) = 2 * n + 30` -/

private def checkQ2 (q1 M1 S1 : ℕ) : Bool :=
  let D1 := 2 * M1 - S1
  let bad1 :=
    30 < S1 && (S1 - 30) % D1 == 0 &&
    (let q2 := (S1 - 30) / D1
     q1 + 2 ≤ q2 && q2 % 2 == 1 && q2 % 3 != 0 && M1 * q2 < LIMIT)
  let q2b := S1 / D1 + 1
  let bad2 :=
    q1 + 2 ≤ q2b && q2b % 2 == 1 && q2b % 3 != 0 && M1 * q2b * q2b < LIMIT &&
    30 < S1 && (S1 - 30) % q2b == 0
  !bad1 && !bad2

private lemma checkQ2_sound {q1 M1 S1 q2 e2 : ℕ}
    (hq1_lo : 61 ≤ q1) (hq12 : q1 + 2 ≤ q2) (hq2p : q2.Prime) (hq2_odd : Odd q2)
    (he2 : 1 ≤ e2) (hS1_gt : 30 < S1) (hM1_def : S1 < 2 * M1)
    (hsize : M1 * q2 ^ e2 < LIMIT)
    (hM1q2_def : 2 ≤ e2 → S1 * (q2 + 1) < 2 * (M1 * q2))
    (heq : S1 * sigmaPE q2 e2 = 2 * (M1 * q2 ^ e2) + 30)
    (hchk : checkQ2 q1 M1 S1 = true) : False := by
  set D1 := 2 * M1 - S1
  have hD1_pos : 0 < D1 := by omega
  have hq2_odd_mod : q2 % 2 = 1 := by rcases hq2_odd with ⟨k, hk⟩; omega
  have hq2_mod3 : q2 % 3 ≠ 0 := by
    intro h0
    have hdvd : 3 ∣ q2 := Nat.dvd_of_mod_eq_zero h0
    rcases hq2p.eq_one_or_self_of_dvd 3 hdvd with h1 | h3
    · omega
    · omega
  simp only [checkQ2, Bool.and_eq_true, Bool.not_eq_true'] at hchk
  rcases hchk with ⟨hnot1, hnot2⟩
  by_cases he2_1 : e2 = 1
  · subst he2_1
    rw [sigmaPE_one, pow_one] at heq
    have hD1q2 : D1 * q2 = S1 - 30 := by
      have hsum : D1 * q2 + 30 = S1 := by
        have : 2 * M1 = S1 + D1 := by omega
        nlinarith
      omega
    have hmod : (S1 - 30) % D1 = 0 := by rw [← hD1q2, Nat.mul_mod_right]
    have hdiv : (S1 - 30) / D1 = q2 := by rw [← hD1q2, Nat.mul_div_right q2 hD1_pos]
    have hsize1 : M1 * q2 < LIMIT := by simpa [pow_one] using hsize
    have hbad1_true :
        (30 < S1 && (S1 - 30) % D1 == 0 &&
          (let q2' := (S1 - 30) / D1
           q1 + 2 ≤ q2' && q2' % 2 == 1 && q2' % 3 != 0 && M1 * q2' < LIMIT)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, hdiv]
      exact ⟨⟨hS1_gt, hmod⟩, ⟨⟨⟨hq12, hq2_odd_mod⟩, hq2_mod3⟩, hsize1⟩⟩
    exact Bool.false_ne_true (hnot1.symm.trans hbad1_true)
  · have he2_ge2 : 2 ≤ e2 := by omega
    have hdef2 : S1 * (q2 + 1) < 2 * (M1 * q2) := hM1q2_def he2_ge2
    have hlo : S1 < D1 * q2 := by
      have : 2 * M1 = S1 + D1 := by omega
      nlinarith
    have hhi : D1 * q2 < S1 + D1 := by
      have h1 := sigmaPE_mul_sub_lt (p := q2) (by omega) e2
      have h2 : 2 * (M1 * q2 ^ e2) * (q2 - 1) < S1 * (q2 * q2 ^ e2) := by
        calc 2 * (M1 * q2 ^ e2) * (q2 - 1)
            < (2 * (M1 * q2 ^ e2) + 30) * (q2 - 1) :=
              Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          _ = S1 * sigmaPE q2 e2 * (q2 - 1) := by rw [heq]
          _ = S1 * (sigmaPE q2 e2 * (q2 - 1)) := by ring
          _ < S1 * (q2 * q2 ^ e2) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      have hq2epos : 0 < q2 ^ e2 := pow_pos (by omega) e2
      have h3 : 2 * M1 * (q2 - 1) < S1 * q2 := by
        apply Nat.lt_of_mul_lt_mul_right (a := q2 ^ e2)
        calc 2 * M1 * (q2 - 1) * q2 ^ e2 = 2 * (M1 * q2 ^ e2) * (q2 - 1) := by ring
          _ < S1 * (q2 * q2 ^ e2) := h2
          _ = S1 * q2 * q2 ^ e2 := by ring
      have : 2 * M1 = S1 + D1 := by omega
      zify [show 1 ≤ q2 by omega] at h3
      nlinarith
    have hq2_eq : q2 = S1 / D1 + 1 := by
      have hdm := Nat.div_add_mod S1 D1
      have hmlt := Nat.mod_lt S1 hD1_pos
      have h1 : D1 * (S1 / D1) < D1 * q2 := by omega
      have h2 : S1 / D1 < q2 := Nat.lt_of_mul_lt_mul_left h1
      have h3 : D1 * q2 < D1 * (S1 / D1 + 2) := by rw [Nat.mul_add]; omega
      have h4 : q2 < S1 / D1 + 2 := Nat.lt_of_mul_lt_mul_left h3
      omega
    have hsz2 : M1 * q2 * q2 < LIMIT := by
      have hsq : q2 * q2 ≤ q2 ^ e2 := by
        rw [← sq]
        exact Nat.pow_le_pow_right (by omega) he2_ge2
      have : M1 * (q2 * q2) ≤ M1 * q2 ^ e2 := Nat.mul_le_mul_left M1 hsq
      nlinarith
    have hq2_dvd : (S1 - 30) % q2 = 0 := by
      have he2_sub : e2 = (e2 - 1) + 1 := by omega
      rw [he2_sub, sigmaPE_succ_eq, pow_succ'] at heq
      have hmul : S1 - 30 = q2 * (2 * M1 * q2 ^ (e2 - 1) - S1 * sigmaPE q2 (e2 - 1)) := by
        zify [show 30 ≤ S1 by omega]
        have h1 : (S1 : ℤ) * (1 + (q2 : ℤ) * (sigmaPE q2 (e2 - 1) : ℤ)) =
            2 * ((M1 : ℤ) * ((q2 : ℤ) * (q2 ^ (e2 - 1) : ℤ))) + 30 := by exact_mod_cast heq
        have h2 : (S1 : ℤ) - 30 =
            (q2 : ℤ) * (2 * (M1 : ℤ) * (q2 ^ (e2 - 1) : ℤ) - (S1 : ℤ) * (sigmaPE q2 (e2 - 1) : ℤ)) := by
          linarith
        have hge : S1 * sigmaPE q2 (e2 - 1) ≤ 2 * M1 * q2 ^ (e2 - 1) := by
          have : (0 : ℤ) ≤ (q2 : ℤ) * (2 * (M1 : ℤ) * (q2 ^ (e2 - 1) : ℤ) - (S1 : ℤ) * (sigmaPE q2 (e2 - 1) : ℤ)) := by
            linarith
          have hq2z : (0 : ℤ) < (q2 : ℤ) := by omega
          have hnn : (0 : ℤ) ≤ 2 * (M1 : ℤ) * (q2 ^ (e2 - 1) : ℤ) - (S1 : ℤ) * (sigmaPE q2 (e2 - 1) : ℤ) :=
            nonneg_of_mul_nonneg_right this hq2z
          exact_mod_cast (show (S1 : ℤ) * (sigmaPE q2 (e2 - 1) : ℤ) ≤ 2 * (M1 : ℤ) * (q2 ^ (e2 - 1) : ℤ) by linarith)
        zify [hge]
        exact h2
      rw [hmul, Nat.mul_mod_right]
    have hbad2_true :
        (let q2b := S1 / D1 + 1
         q1 + 2 ≤ q2b && q2b % 2 == 1 && q2b % 3 != 0 && M1 * q2b * q2b < LIMIT &&
         30 < S1 && (S1 - 30) % q2b == 0) = true := by
      simp only [← hq2_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne]
      exact ⟨⟨⟨⟨⟨hq12, hq2_odd_mod⟩, hq2_mod3⟩, hsz2⟩, hS1_gt⟩, hq2_dvd⟩
    exact Bool.false_ne_true (hnot2.symm.trans hbad2_true)

private def checkExp (p rp : ℕ) (cont : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, P, S, pe, se => decide (LIMIT ≤ P * pe * rp) || decide (2 * (P * pe) ≤ S * se)
  | fuel + 1, P, S, pe, se =>
      if LIMIT ≤ P * pe * rp then true
      else if 2 * (P * pe) ≤ S * se then true
      else cont (P * pe) (S * se) && checkExp p rp cont fuel P S (pe * p) (se + pe * p)

private lemma checkExp_sound {p rp : ℕ} {cont : ℕ → ℕ → Bool} {Bad : ℕ → ℕ → Prop}
    (hp : 2 ≤ p)
    (hcont : ∀ P' S', cont P' S' = true → Bad P' S')
    {fuel P S k : ℕ} (_hP : 0 < P)
    (hchk : checkExp p rp cont fuel P S (p ^ k) (sigmaPE p k) = true) :
    ∀ e, k ≤ e → P * p ^ e * rp < LIMIT → S * sigmaPE p e < 2 * (P * p ^ e) →
      Bad (P * p ^ e) (S * sigmaPE p e) := by
  induction fuel generalizing k with
  | zero =>
    intro e hke hsz hdef
    simp only [checkExp, Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hlim | hab
    · have hpow : p ^ k ≤ p ^ e := Nat.pow_le_pow_right (by omega) hke
      have : P * p ^ k * rp ≤ P * p ^ e * rp :=
        Nat.mul_le_mul_right rp (Nat.mul_le_mul_left P hpow)
      omega
    · have hmono := sigmaPE_ratio_mono (p := p) (by omega) hke
      have h1 : 2 * (P * p ^ e) * p ^ k ≤ S * sigmaPE p e * p ^ k := by
        calc 2 * (P * p ^ e) * p ^ k
            = 2 * (P * p ^ k) * p ^ e := by ring
          _ ≤ (S * sigmaPE p k) * p ^ e := Nat.mul_le_mul_right _ hab
          _ = S * (sigmaPE p k * p ^ e) := by ring
          _ ≤ S * (sigmaPE p e * p ^ k) := Nat.mul_le_mul_left S hmono
          _ = S * sigmaPE p e * p ^ k := by ring
      have h2 := Nat.le_of_mul_le_mul_right h1 (pow_pos (by omega : 0 < p) k)
      omega
  | succ fuel ih =>
    intro e hke hsz hdef
    simp only [checkExp] at hchk
    by_cases hlim : LIMIT ≤ P * p ^ k * rp
    · have hpow : p ^ k ≤ p ^ e := Nat.pow_le_pow_right (by omega) hke
      have : P * p ^ k * rp ≤ P * p ^ e * rp :=
        Nat.mul_le_mul_right rp (Nat.mul_le_mul_left P hpow)
      omega
    · rw [if_neg hlim] at hchk
      by_cases hab : 2 * (P * p ^ k) ≤ S * sigmaPE p k
      · have hmono := sigmaPE_ratio_mono (p := p) (by omega) hke
        have h1 : 2 * (P * p ^ e) * p ^ k ≤ S * sigmaPE p e * p ^ k := by
          calc 2 * (P * p ^ e) * p ^ k
              = 2 * (P * p ^ k) * p ^ e := by ring
            _ ≤ (S * sigmaPE p k) * p ^ e := Nat.mul_le_mul_right _ hab
            _ = S * (sigmaPE p k * p ^ e) := by ring
            _ ≤ S * (sigmaPE p e * p ^ k) := Nat.mul_le_mul_left S hmono
            _ = S * sigmaPE p e * p ^ k := by ring
        have h2 := Nat.le_of_mul_le_mul_right h1 (pow_pos (by omega : 0 < p) k)
        omega
      · rw [if_neg hab, Bool.and_eq_true] at hchk
        rcases hchk with ⟨hc, hnext⟩
        rcases eq_or_lt_of_le hke with rfl | hlt
        · exact hcont _ _ hc
        · have hpe : p ^ k * p = p ^ (k + 1) := by rw [pow_succ]
          have hse : sigmaPE p k + p ^ k * p = sigmaPE p (k + 1) := by
            rw [hpe]; rfl
          rw [hpe] at hnext
          have hnext' : checkExp p rp cont fuel P S (p ^ (k + 1)) (sigmaPE p (k + 1)) = true := by
            simpa [sigmaPE] using hnext
          exact ih hnext' e (by omega) hsz hdef

private def checkQ1 (P S : ℕ) : ℕ → ℕ → Bool
  | 0, q1 =>
      let D := 2 * P - S
      decide (LIMIT ≤ P * q1 * (q1 + 2)) || decide (2 * S * q1 + 2 * P ≤ D * q1 * q1)
  | steps + 1, q1 =>
      let D := 2 * P - S
      if LIMIT ≤ P * q1 * (q1 + 2) then true
      else if 2 * S * q1 + 2 * P ≤ D * q1 * q1 then true
      else
        ((q1 % 3 == 0 || q1 % 5 == 0 || q1 % 7 == 0) ||
          checkExp q1 (q1 + 2) (checkQ2 q1) 5 P S q1 (1 + q1)) &&
        checkQ1 P S steps (q1 + 2)

private lemma q1_abund_ineq {P S q1 e1 q2 e2 : ℕ}
    (hS_lt : S < 2 * P) (hq1 : 2 ≤ q1) (hq12 : q1 + 2 ≤ q2)
    (hab : 2 * (P * q1 ^ e1 * q2 ^ e2) < S * sigmaPE q1 e1 * sigmaPE q2 e2) :
    (2 * P - S) * q1 * q1 < 2 * S * q1 + 2 * P := by
  have h1 := sigmaPE_mul_sub_lt (p := q1) hq1 e1
  have h2 := sigmaPE_mul_sub_lt (p := q2) (by omega) e2
  have hq1epos : 0 < q1 ^ e1 := pow_pos (by omega) e1
  have hq2epos : 0 < q2 ^ e2 := pow_pos (by omega) e2
  have h3 : 2 * P * (q1 - 1) * (q2 - 1) < S * q1 * q2 := by
    apply Nat.lt_of_mul_lt_mul_right (a := q1 ^ e1 * q2 ^ e2)
    have hprod : sigmaPE q1 e1 * (q1 - 1) * (sigmaPE q2 e2 * (q2 - 1)) <
        (q1 * q1 ^ e1) * (q2 * q2 ^ e2) := Nat.mul_lt_mul'' h1 h2
    have hmul : 2 * (P * q1 ^ e1 * q2 ^ e2) * ((q1 - 1) * (q2 - 1)) <
        S * sigmaPE q1 e1 * sigmaPE q2 e2 * ((q1 - 1) * (q2 - 1)) :=
      Nat.mul_lt_mul_of_pos_right hab (Nat.mul_pos (by omega) (by omega))
    have hSpos : 0 < S := by
      by_contra h0; have : S = 0 := by omega
      subst this; simp at hab
    have hmul2 : S * (sigmaPE q1 e1 * (q1 - 1) * (sigmaPE q2 e2 * (q2 - 1))) <
        S * ((q1 * q1 ^ e1) * (q2 * q2 ^ e2)) := Nat.mul_lt_mul_of_pos_left hprod hSpos
    calc 2 * P * (q1 - 1) * (q2 - 1) * (q1 ^ e1 * q2 ^ e2)
        = 2 * (P * q1 ^ e1 * q2 ^ e2) * ((q1 - 1) * (q2 - 1)) := by ring
      _ < S * sigmaPE q1 e1 * sigmaPE q2 e2 * ((q1 - 1) * (q2 - 1)) := hmul
      _ = S * (sigmaPE q1 e1 * (q1 - 1) * (sigmaPE q2 e2 * (q2 - 1))) := by ring
      _ < S * ((q1 * q1 ^ e1) * (q2 * q2 ^ e2)) := hmul2
      _ = S * q1 * q2 * (q1 ^ e1 * q2 ^ e2) := by ring
  have hq2_ratio : q2 * (q1 + 1) ≤ (q2 - 1) * (q1 + 2) := by
    zify [show 1 ≤ q2 by omega]; nlinarith
  have h4 : 2 * P * (q1 - 1) * (q1 + 1) * (q2 - 1) < S * q1 * (q1 + 2) * (q2 - 1) := by
    calc 2 * P * (q1 - 1) * (q1 + 1) * (q2 - 1)
        = (2 * P * (q1 - 1) * (q2 - 1)) * (q1 + 1) := by ring
      _ < (S * q1 * q2) * (q1 + 1) := Nat.mul_lt_mul_of_pos_right h3 (by omega)
      _ = S * q1 * (q2 * (q1 + 1)) := by ring
      _ ≤ S * q1 * ((q2 - 1) * (q1 + 2)) := Nat.mul_le_mul_left _ hq2_ratio
      _ = S * q1 * (q1 + 2) * (q2 - 1) := by ring
  have h5 : 2 * P * (q1 - 1) * (q1 + 1) < S * q1 * (q1 + 2) :=
    Nat.lt_of_mul_lt_mul_right h4
  set D := 2 * P - S
  have h2P : 2 * P = S + D := by omega
  zify [show 1 ≤ q1 by omega] at h5
  have h6 : (2 * (P : ℤ)) * ((q1 : ℤ) - 1) * ((q1 : ℤ) + 1) < (S : ℤ) * (q1 : ℤ) * ((q1 : ℤ) + 2) := h5
  have h2Pz : (2 * (P : ℤ)) = (S : ℤ) + (D : ℤ) := by exact_mod_cast h2P
  have h7 : (D : ℤ) * (q1 : ℤ) * (q1 : ℤ) < 2 * (S : ℤ) * (q1 : ℤ) + 2 * (P : ℤ) := by
    have hlhs : ((S : ℤ) + (D : ℤ)) * ((q1 : ℤ) - 1) * ((q1 : ℤ) + 1) =
        (S : ℤ) * (q1 : ℤ) * (q1 : ℤ) + (D : ℤ) * (q1 : ℤ) * (q1 : ℤ) - ((S : ℤ) + (D : ℤ)) := by ring
    have hrhs : (S : ℤ) * (q1 : ℤ) * ((q1 : ℤ) + 2) =
        (S : ℤ) * (q1 : ℤ) * (q1 : ℤ) + 2 * (S : ℤ) * (q1 : ℤ) := by ring
    rw [h2Pz, hlhs, hrhs] at h6
    linarith
  exact_mod_cast h7

private lemma q1_stop_mono {P S q0 q : ℕ}
    (_hS_lt : S < 2 * P) (hlo : S < (2 * P - S) * q0) (hle : q0 ≤ q)
    (hstop : 2 * S * q0 + 2 * P ≤ (2 * P - S) * q0 * q0) :
    2 * S * q + 2 * P ≤ (2 * P - S) * q * q := by
  set D := 2 * P - S
  have hdz : (S : ℤ) < (D : ℤ) * (q0 : ℤ) := by exact_mod_cast hlo
  have hlez : (q0 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hle
  have hsz : 2 * (S : ℤ) * (q0 : ℤ) + 2 * (P : ℤ) ≤ (D : ℤ) * (q0 : ℤ) * (q0 : ℤ) := by
    exact_mod_cast hstop
  have hdiff : (0 : ℤ) ≤ ((q : ℤ) - (q0 : ℤ)) *
      ((D : ℤ) * ((q : ℤ) + (q0 : ℤ)) - 2 * (S : ℤ)) := by
    have h1 : (0 : ℤ) ≤ (q : ℤ) - (q0 : ℤ) := by linarith
    have h2 : (0 : ℤ) ≤ (D : ℤ) * ((q : ℤ) + (q0 : ℤ)) - 2 * (S : ℤ) := by
      have : (D : ℤ) * (q0 : ℤ) ≤ (D : ℤ) * (q : ℤ) :=
        mul_le_mul_of_nonneg_left hlez (by omega)
      linarith
    exact mul_nonneg h1 h2
  have hres : 2 * (S : ℤ) * (q : ℤ) + 2 * (P : ℤ) ≤ (D : ℤ) * (q : ℤ) * (q : ℤ) := by nlinarith
  exact_mod_cast hres

private lemma checkQ1_sound {P S steps qStart : ℕ}
    (hP : 0 < P) (hS_gt : 30 < S) (hS_lt : S < 2 * P)
    (hqS_odd : qStart % 2 = 1) (hqS_lo : S < (2 * P - S) * qStart)
    (hchk : checkQ1 P S steps qStart = true) :
    ∀ q1 e1 q2 e2, qStart ≤ q1 → 61 ≤ q1 → q1 + 2 ≤ q2 →
      q1.Prime → q2.Prime → Odd q1 → Odd q2 → 1 ≤ e1 → 1 ≤ e2 →
      P * q1 ^ e1 * q2 ^ e2 < LIMIT →
      S * sigmaPE q1 e1 < 2 * (P * q1 ^ e1) →
      (2 ≤ e2 → S * sigmaPE q1 e1 * (q2 + 1) < 2 * (P * q1 ^ e1 * q2)) →
      S * sigmaPE q1 e1 * sigmaPE q2 e2 = 2 * (P * q1 ^ e1 * q2 ^ e2) + 30 →
      False := by
  induction steps generalizing qStart with
  | zero =>
    intro q1 e1 q2 e2 hle h61 hq12 hq1p hq2p hq1o hq2o he1 he2 hsz hdef1 hdef2 heq
    simp only [checkQ1, Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hlim | hab
    · have hq1e : qStart ≤ q1 ^ e1 := le_trans hle (le_pow_of_pos q1 he1)
      have hq2e : qStart + 2 ≤ q2 ^ e2 := le_trans (by omega) (le_pow_of_pos q2 he2)
      have : P * qStart * (qStart + 2) ≤ P * q1 ^ e1 * q2 ^ e2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left P hq1e) hq2e
      omega
    · have hab_q1 := q1_abund_ineq hS_lt (by omega) hq12 (by rw [heq]; omega)
      have hmono := q1_stop_mono hS_lt hqS_lo hle hab
      omega
  | succ steps ih =>
    intro q1 e1 q2 e2 hle h61 hq12 hq1p hq2p hq1o hq2o he1 he2 hsz hdef1 hdef2 heq
    simp only [checkQ1] at hchk
    by_cases hlim : LIMIT ≤ P * qStart * (qStart + 2)
    · have hq1e : qStart ≤ q1 ^ e1 := le_trans hle (le_pow_of_pos q1 he1)
      have hq2e : qStart + 2 ≤ q2 ^ e2 := le_trans (by omega) (le_pow_of_pos q2 he2)
      have : P * qStart * (qStart + 2) ≤ P * q1 ^ e1 * q2 ^ e2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left P hq1e) hq2e
      omega
    · rw [if_neg hlim] at hchk
      by_cases hab : 2 * S * qStart + 2 * P ≤ (2 * P - S) * qStart * qStart
      · have hab_q1 := q1_abund_ineq hS_lt (by omega) hq12 (by rw [heq]; omega)
        have hmono := q1_stop_mono hS_lt hqS_lo hle hab
        omega
      · rw [if_neg hab, Bool.and_eq_true] at hchk
        rcases hchk with ⟨hhere, hnext⟩
        rcases eq_or_lt_of_le hle with hq_eq | hlt
        · rw [hq_eq] at hhere
          have h3 : q1 % 3 ≠ 0 := by
            intro h0
            rcases hq1p.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
          have h5 : q1 % 5 ≠ 0 := by
            intro h0
            rcases hq1p.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
          have h7 : q1 % 7 ≠ 0 := by
            intro h0
            rcases hq1p.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
          simp only [Bool.or_eq_true, beq_iff_eq] at hhere
          have hce : checkExp q1 (q1 + 2) (checkQ2 q1) 5 P S (q1 ^ 1) (sigmaPE q1 1) = true := by
            rcases hhere with ((h | h) | h) | h
            · exact absurd h h3
            · exact absurd h h5
            · exact absurd h h7
            · simpa [pow_one, sigmaPE_one, Nat.add_comm] using h
          have hsz_e1 : P * q1 ^ e1 * (q1 + 2) < LIMIT := by
            have : q1 + 2 ≤ q2 ^ e2 := le_trans hq12 (le_pow_of_pos q2 he2)
            have : P * q1 ^ e1 * (q1 + 2) ≤ P * q1 ^ e1 * q2 ^ e2 :=
              Nat.mul_le_mul_left _ this
            omega
          have hBad : ∀ M1 S1, checkQ2 q1 M1 S1 = true →
              (M1 = P * q1 ^ e1 ∧ S1 = S * sigmaPE q1 e1 → False) := by
            intro M1 S1 hcq ⟨hM, hS⟩
            subst hM; subst hS
            have hS1_gt' : 30 < S * sigmaPE q1 e1 := by
              have := sigmaPE_pos q1 e1
              nlinarith
            exact checkQ2_sound h61 hq12 hq2p hq2o he2 hS1_gt' hdef1 hsz hdef2 heq hcq
          exact checkExp_sound (p := q1) (rp := q1 + 2) (by omega) hBad hP hce e1 he1 hsz_e1 hdef1
            ⟨rfl, rfl⟩
        · have hq1_odd_mod : q1 % 2 = 1 := by rcases hq1o with ⟨k, hk⟩; omega
          have hle2 : qStart + 2 ≤ q1 := by omega
          have hlo2 : S < (2 * P - S) * (qStart + 2) := by
            have : (2 * P - S) * qStart ≤ (2 * P - S) * (qStart + 2) :=
              Nat.mul_le_mul_left _ (by omega)
            omega
          exact ih (by omega) hlo2 hnext q1 e1 q2 e2 hle2 h61 hq12 hq1p hq2p hq1o hq2o
            he1 he2 hsz hdef1 hdef2 heq

private def checkTail (P S : ℕ) : Bool :=
  if LIMIT ≤ P * 3843 then true
  else if 2 * P ≤ S then true
  else
    let D := 2 * P - S
    let q0 := max 61 (S / D + 1)
    let qStart := if q0 % 2 == 0 then q0 + 1 else q0
    checkQ1 P S 100 qStart

private def BadTail (P S : ℕ) : Prop :=
  ∀ q1 e1 q2 e2, 61 ≤ q1 → q1 + 2 ≤ q2 →
    q1.Prime → q2.Prime → Odd q1 → Odd q2 → 1 ≤ e1 → 1 ≤ e2 →
    P * q1 ^ e1 * q2 ^ e2 < LIMIT →
    S * (q1 + 1) < 2 * (P * q1) →
    S * sigmaPE q1 e1 < 2 * (P * q1 ^ e1) →
    (2 ≤ e2 → S * sigmaPE q1 e1 * (q2 + 1) < 2 * (P * q1 ^ e1 * q2)) →
    S * sigmaPE q1 e1 * sigmaPE q2 e2 = 2 * (P * q1 ^ e1 * q2 ^ e2) + 30 →
    False

private lemma checkTail_sound {P S : ℕ} (hP : 0 < P) (hS_gt : 30 < S)
    (hS_lt : S < 2 * P) (hchk : checkTail P S = true) : BadTail P S := by
  intro q1 e1 q2 e2 h61 hq12 hq1p hq2p hq1o hq2o he1 he2 hsz hdef_q1 hdef1 hdef2 heq
  simp only [checkTail] at hchk
  by_cases hlim : LIMIT ≤ P * 3843
  · have h1 : 61 ≤ q1 ^ e1 := le_trans h61 (le_pow_of_pos q1 he1)
    have h2 : 63 ≤ q2 ^ e2 := le_trans (by omega) (le_pow_of_pos q2 he2)
    have h3 : P * 61 * 63 ≤ P * q1 ^ e1 * q2 ^ e2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left P h1) h2
    have h4 : P * 3843 = P * 61 * 63 := by ring
    omega
  · rw [if_neg hlim, if_neg (by omega : ¬ 2 * P ≤ S)] at hchk
    set D := 2 * P - S
    have hDpos : 0 < D := by omega
    set q0 := max 61 (S / D + 1)
    set qStart := if q0 % 2 == 0 then q0 + 1 else q0
    have hq1_gt_SD : S / D + 1 ≤ q1 := by
      have hSq1 : S < D * q1 := by
        have : 2 * P = S + D := by omega
        nlinarith
      have hdm := Nat.div_add_mod S D
      have h1 : D * (S / D) < D * q1 := by omega
      have h2 : S / D < q1 := Nat.lt_of_mul_lt_mul_left h1
      omega
    have hq0_le : q0 ≤ q1 := max_le h61 hq1_gt_SD
    have hq1_odd_mod : q1 % 2 = 1 := by rcases hq1o with ⟨k, hk⟩; omega
    have hqStart_le : qStart ≤ q1 := by
      dsimp only [qStart]; split_ifs with h
      · simp only [beq_iff_eq] at h; omega
      · omega
    have hqStart_odd : qStart % 2 = 1 := by
      dsimp only [qStart]; split_ifs with h
      · simp only [beq_iff_eq] at h; omega
      · simp only [beq_iff_eq] at h; omega
    have hqStart_lo : S < D * qStart := by
      have h1 : S / D + 1 ≤ qStart := by
        have : S / D + 1 ≤ q0 := le_max_right _ _
        dsimp only [qStart]; split_ifs <;> omega
      have hdm := Nat.div_add_mod S D
      have hmlt := Nat.mod_lt S hDpos
      have h2 := Nat.mul_le_mul_left D h1
      rw [Nat.mul_add, mul_one] at h2
      omega
    exact checkQ1_sound hP hS_gt hS_lt hqStart_odd hqStart_lo hchk
      q1 e1 q2 e2 hqStart_le h61 hq12 hq1p hq2p hq1o hq2o he1 he2 hsz hdef1 hdef2 heq

private def chkF (P S : ℕ) : Bool := checkExp 59 3843 checkTail 5 P S 59 60
private def chkE (P S : ℕ) : Bool := checkExp 53 226737 chkF 6 P S 53 54
private def chkD (P S : ℕ) : Bool := checkExp 47 12017061 chkE 6 P S 47 48
private def chkC (P S : ℕ) : Bool := checkExp 41 564801867 chkD 6 P S 41 42
private def chkB (P S : ℕ) : Bool := checkExp 19 23156876547 chkC 7 P S 19 20

private lemma cert_a1 : chkB (15 * 13) (24 * 14) = true := by decide +kernel
private lemma cert_a2 : chkB (15 * 169) (24 * 183) = true := by decide +kernel
private lemma cert_a3 :
    checkExp 13 439980654393 chkB 6 15 24 (13 ^ 3) (sigmaPE 13 3) = true := by
  decide +kernel

private lemma chkB_sound {P1 S1 b c d e f q1 e1 q2 e2 : ℕ}
    (hP1 : 0 < P1) (hS1 : 30 < S1)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq1_lo : 61 ≤ q1) (hq12 : q1 + 2 ≤ q2)
    (hq1_odd : Odd q1) (hq2_odd : Odd q2)
    (hsz : P1 * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1 * q2 ^ e2 < LIMIT)
    (hdefB : S1 * sigmaPE 19 b < 2 * (P1 * 19 ^ b))
    (hdefC : S1 * sigmaPE 19 b * sigmaPE 41 c < 2 * (P1 * 19 ^ b * 41 ^ c))
    (hdefD : S1 * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d <
      2 * (P1 * 19 ^ b * 41 ^ c * 47 ^ d))
    (hdefE : S1 * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 53 e <
      2 * (P1 * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e))
    (hdefF : S1 * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 53 e * sigmaPE 59 f <
      2 * (P1 * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f))
    (hdef_q1 : S1 * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 53 e * sigmaPE 59 f * (q1 + 1) <
      2 * (P1 * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1))
    (hdef1 : S1 * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 53 e * sigmaPE 59 f * sigmaPE q1 e1 <
      2 * (P1 * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1))
    (hdef2 : 2 ≤ e2 →
      S1 * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 53 e * sigmaPE 59 f * sigmaPE q1 e1 * (q2 + 1) <
      2 * (P1 * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1 * q2))
    (heq : S1 * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 53 e * sigmaPE 59 f *
      sigmaPE q1 e1 * sigmaPE q2 e2 =
      2 * (P1 * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1 * q2 ^ e2) + 30)
    (hchk : chkB P1 S1 = true) : False := by
  have h41g : 41 ≤ 41 ^ c := le_pow_of_pos 41 hc
  have h47g : 47 ≤ 47 ^ d := le_pow_of_pos 47 hd
  have h53g : 53 ≤ 53 ^ e := le_pow_of_pos 53 he
  have h59g : 59 ≤ 59 ^ f := le_pow_of_pos 59 hf
  have hq1g : 61 ≤ q1 ^ e1 := le_trans hq1_lo (le_pow_of_pos q1 he1)
  have hq2g : 63 ≤ q2 ^ e2 := le_trans (by omega) (le_pow_of_pos q2 he2)
  have htail_ge : 3843 ≤ q1 ^ e1 * q2 ^ e2 := by
    have := Nat.mul_le_mul hq1g hq2g; omega
  have hremF_ge : 226737 ≤ 59 ^ f * (q1 ^ e1 * q2 ^ e2) := by
    have := Nat.mul_le_mul h59g htail_ge; omega
  have hremE_ge : 12017061 ≤ 53 ^ e * (59 ^ f * (q1 ^ e1 * q2 ^ e2)) := by
    have := Nat.mul_le_mul h53g hremF_ge; omega
  have hremD_ge : 564801867 ≤ 47 ^ d * (53 ^ e * (59 ^ f * (q1 ^ e1 * q2 ^ e2))) := by
    have := Nat.mul_le_mul h47g hremE_ge; omega
  have hremC_ge : 23156876547 ≤ 41 ^ c * (47 ^ d * (53 ^ e * (59 ^ f * (q1 ^ e1 * q2 ^ e2)))) := by
    have := Nat.mul_le_mul h41g hremD_ge; omega
  -- Unwind B -> C -> D -> E -> F -> Tail via checkExp_sound
  have hBsz : P1 * 19 ^ b * 23156876547 < LIMIT := by
    have h1 : P1 * 19 ^ b * 23156876547 ≤
        P1 * 19 ^ b * (41 ^ c * (47 ^ d * (53 ^ e * (59 ^ f * (q1 ^ e1 * q2 ^ e2))))) :=
      Nat.mul_le_mul_left _ hremC_ge
    have h2 : P1 * 19 ^ b * (41 ^ c * (47 ^ d * (53 ^ e * (59 ^ f * (q1 ^ e1 * q2 ^ e2))))) =
        P1 * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1 * q2 ^ e2 := by ring
    exact lt_of_le_of_lt (h2 ▸ h1) hsz
  have hchkC : chkC (P1 * 19 ^ b) (S1 * sigmaPE 19 b) = true :=
    checkExp_sound (p := 19) (rp := 23156876547) (Bad := fun P S => chkC P S = true)
      (by norm_num) (fun _ _ h => h) hP1
      (by simpa [chkB, pow_one, sigmaPE_one] using hchk) b hb hBsz hdefB
  have hCsz : (P1 * 19 ^ b) * 41 ^ c * 564801867 < LIMIT := by
    have h1 : (P1 * 19 ^ b) * 41 ^ c * 564801867 ≤
        (P1 * 19 ^ b * 41 ^ c) * (47 ^ d * (53 ^ e * (59 ^ f * (q1 ^ e1 * q2 ^ e2)))) :=
      Nat.mul_le_mul_left _ hremD_ge
    have h2 : (P1 * 19 ^ b * 41 ^ c) * (47 ^ d * (53 ^ e * (59 ^ f * (q1 ^ e1 * q2 ^ e2)))) =
        P1 * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1 * q2 ^ e2 := by ring
    exact lt_of_le_of_lt (h2 ▸ h1) hsz
  have hchkD : chkD (P1 * 19 ^ b * 41 ^ c) (S1 * sigmaPE 19 b * sigmaPE 41 c) = true :=
    checkExp_sound (p := 41) (rp := 564801867) (Bad := fun P S => chkD P S = true)
      (by norm_num) (fun _ _ h => h) (by positivity)
      (by simpa [chkC, pow_one, sigmaPE_one] using hchkC) c hc hCsz hdefC
  have hDsz : (P1 * 19 ^ b * 41 ^ c) * 47 ^ d * 12017061 < LIMIT := by
    have h1 : (P1 * 19 ^ b * 41 ^ c) * 47 ^ d * 12017061 ≤
        (P1 * 19 ^ b * 41 ^ c * 47 ^ d) * (53 ^ e * (59 ^ f * (q1 ^ e1 * q2 ^ e2))) :=
      Nat.mul_le_mul_left _ hremE_ge
    have h2 : (P1 * 19 ^ b * 41 ^ c * 47 ^ d) * (53 ^ e * (59 ^ f * (q1 ^ e1 * q2 ^ e2))) =
        P1 * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1 * q2 ^ e2 := by ring
    exact lt_of_le_of_lt (h2 ▸ h1) hsz
  have hchkE : chkE (P1 * 19 ^ b * 41 ^ c * 47 ^ d)
      (S1 * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d) = true :=
    checkExp_sound (p := 47) (rp := 12017061) (Bad := fun P S => chkE P S = true)
      (by norm_num) (fun _ _ h => h) (by positivity)
      (by simpa [chkD, pow_one, sigmaPE_one] using hchkD) d hd hDsz hdefD
  have hEsz : (P1 * 19 ^ b * 41 ^ c * 47 ^ d) * 53 ^ e * 226737 < LIMIT := by
    have h1 : (P1 * 19 ^ b * 41 ^ c * 47 ^ d) * 53 ^ e * 226737 ≤
        (P1 * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e) * (59 ^ f * (q1 ^ e1 * q2 ^ e2)) :=
      Nat.mul_le_mul_left _ hremF_ge
    have h2 : (P1 * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e) * (59 ^ f * (q1 ^ e1 * q2 ^ e2)) =
        P1 * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1 * q2 ^ e2 := by ring
    exact lt_of_le_of_lt (h2 ▸ h1) hsz
  have hchkF : chkF (P1 * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e)
      (S1 * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 53 e) = true :=
    checkExp_sound (p := 53) (rp := 226737) (Bad := fun P S => chkF P S = true)
      (by norm_num) (fun _ _ h => h) (by positivity)
      (by simpa [chkE, pow_one, sigmaPE_one] using hchkE) e he hEsz hdefE
  have hFsz : (P1 * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e) * 59 ^ f * 3843 < LIMIT := by
    have h1 : (P1 * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e) * 59 ^ f * 3843 ≤
        (P1 * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f) * (q1 ^ e1 * q2 ^ e2) :=
      Nat.mul_le_mul_left _ htail_ge
    have h2 : (P1 * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f) * (q1 ^ e1 * q2 ^ e2) =
        P1 * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1 * q2 ^ e2 := by ring
    exact lt_of_le_of_lt (h2 ▸ h1) hsz
  have hchkT : checkTail (P1 * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f)
      (S1 * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 53 e * sigmaPE 59 f) = true :=
    checkExp_sound (p := 59) (rp := 3843) (Bad := fun P S => checkTail P S = true)
      (by norm_num) (fun _ _ h => h) (by positivity)
      (by simpa [chkF, pow_one, sigmaPE_one] using hchkF) f hf hFsz hdefF
  have hSF_gt : 30 < S1 * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 53 e * sigmaPE 59 f := by
    have h1 : 0 < sigmaPE 19 b := sigmaPE_pos 19 b
    have h2 : 0 < sigmaPE 41 c := sigmaPE_pos 41 c
    have h3 : 0 < sigmaPE 47 d := sigmaPE_pos 47 d
    have h4 : 0 < sigmaPE 53 e := sigmaPE_pos 53 e
    have h5 : 0 < sigmaPE 59 f := sigmaPE_pos 59 f
    have hprod : 0 < sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 53 e * sigmaPE 59 f := by
      positivity
    have hle : S1 * 1 ≤ S1 * (sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 53 e * sigmaPE 59 f) :=
      Nat.mul_le_mul_left S1 (Nat.succ_le_of_lt hprod)
    have hassoc : S1 * (sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 53 e * sigmaPE 59 f) =
        S1 * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 53 e * sigmaPE 59 f := by ring
    rw [hassoc] at hle
    exact lt_of_lt_of_le (by omega : 30 < S1 * 1) hle
  exact checkTail_sound (by positivity) hSF_gt hdefF hchkT
    q1 e1 q2 e2 hq1_lo hq12 hq1p hq2p hq1_odd hq2_odd he1 he2 hsz hdef_q1 hdef1 hdef2 heq

/- ### 5. Assembly and main theorem -/

private lemma one_lt_mul_of_ge {a b : ℕ} (ha : 2 ≤ a) (hb : 0 < b) : 1 < a * b := by
  have h1 : 2 * 1 ≤ a * b := Nat.mul_le_mul ha (Nat.succ_le_of_lt hb)
  omega

private lemma def_of_mul_factor {n d k : ℕ} (hdef : ∀ x ∈ n.properDivisors, x.Deficient)
    (hd : 0 < d) (hk : 1 < k) (heq : d * k = n) : ∑ x ∈ d.divisors, x < 2 * d :=
  def_of_proper hdef ⟨k, heq.symm⟩ (heq ▸ lt_mul_of_one_lt_right hd hk)

private lemma close_box {a b c d e f q1 e1 q2 e2 : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq1_lo : 61 ≤ q1) (hq12 : q1 + 2 ≤ q2)
    (hq1_odd : Odd q1) (hq2_odd : Odd q2)
    (hn_lt : 15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1 * q2 ^ e2 < LIMIT)
    (hw : (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1 * q2 ^ e2).Weird)
    (hdef : ∀ x ∈ (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1 * q2 ^ e2).properDivisors,
      x.Deficient) : False := by
  have heq_n := delta_eq_30_of_box ha hb hc hd he hf he1 he2 hq1p hq2p hq1_lo hq12
    hq1_odd hq2_odd hn_lt hw hdef
  have hq1_pos : 0 < q1 := by omega
  have hq2_pos : 0 < q2 := by omega
  have hsig_P0 : ∑ x ∈ (15 * 13 ^ a).divisors, x = 24 * sigmaPE 13 a := by
    rw [sig_mul_pow prime_13 (ndvd_15_of_gt5 prime_13 (by omega)) a, sig_15]
  have hsig_P1 : ∑ x ∈ (15 * 13 ^ a * 19 ^ b).divisors, x = 24 * sigmaPE 13 a * sigmaPE 19 b := by
    rw [sig_mul_pow prime_19
      (ndvd_mul2 prime_19 (ndvd_15_of_gt5 prime_19 (by omega)) (ndvd_pow prime_19 prime_13 (by omega) a)) b,
      hsig_P0]
  have hsig_P2 : ∑ x ∈ (15 * 13 ^ a * 19 ^ b * 41 ^ c).divisors, x =
      24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 41 c := by
    rw [sig_mul_pow prime_41
      (ndvd_mul2 prime_41
        (ndvd_mul2 prime_41 (ndvd_15_of_gt5 prime_41 (by omega)) (ndvd_pow prime_41 prime_13 (by omega) a))
        (ndvd_pow prime_41 prime_19 (by omega) b)) c, hsig_P1]
  have hsig_P3 : ∑ x ∈ (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d).divisors, x =
      24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d := by
    rw [sig_mul_pow prime_47
      (ndvd_mul2 prime_47
        (ndvd_mul2 prime_47
          (ndvd_mul2 prime_47 (ndvd_15_of_gt5 prime_47 (by omega)) (ndvd_pow prime_47 prime_13 (by omega) a))
          (ndvd_pow prime_47 prime_19 (by omega) b))
        (ndvd_pow prime_47 prime_41 (by omega) c)) d, hsig_P2]
  have hsig_P4 : ∑ x ∈ (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e).divisors, x =
      24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 53 e := by
    rw [sig_mul_pow prime_53
      (ndvd_mul2 prime_53
        (ndvd_mul2 prime_53
          (ndvd_mul2 prime_53
            (ndvd_mul2 prime_53 (ndvd_15_of_gt5 prime_53 (by omega)) (ndvd_pow prime_53 prime_13 (by omega) a))
            (ndvd_pow prime_53 prime_19 (by omega) b))
          (ndvd_pow prime_53 prime_41 (by omega) c))
        (ndvd_pow prime_53 prime_47 (by omega) d)) e, hsig_P3]
  have hsig_P5 : ∑ x ∈ (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f).divisors, x =
      24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 53 e * sigmaPE 59 f :=
    sig_prefix6
  have hndq1 : ¬ q1 ∣ 15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f :=
    ndvd_prefix6_of_gt59 hq1p (by omega)
  have hsig_M1 : ∑ x ∈ (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1).divisors, x =
      (∑ x ∈ (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f).divisors, x) * sigmaPE q1 e1 :=
    sig_mul_pow hq1p hndq1 e1
  have hndq2 : ¬ q2 ∣ 15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1 :=
    ndvd_mul2 hq2p (ndvd_prefix6_of_gt59 hq2p (by omega)) (ndvd_pow hq2p hq1p (by omega) e1)
  have hsig_n : ∑ x ∈ (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1 * q2 ^ e2).divisors, x =
      (∑ x ∈ (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1).divisors, x) * sigmaPE q2 e2 :=
    sig_mul_pow hq2p hndq2 e2
  -- Proper divisor deficiencies
  have h19g : 2 ≤ 19 ^ b := le_trans (by norm_num) (le_pow_of_pos 19 hb)
  have h41g : 2 ≤ 41 ^ c := le_trans (by norm_num) (le_pow_of_pos 41 hc)
  have h47g : 2 ≤ 47 ^ d := le_trans (by norm_num) (le_pow_of_pos 47 hd)
  have h53g : 2 ≤ 53 ^ e := le_trans (by norm_num) (le_pow_of_pos 53 he)
  have h59g : 2 ≤ 59 ^ f := le_trans (by norm_num) (le_pow_of_pos 59 hf)
  have hq1g : 2 ≤ q1 ^ e1 := le_trans (by omega) (le_pow_of_pos q1 he1)
  have hq2_gt1 : 1 < q2 ^ e2 := lt_of_lt_of_le (by omega) (le_pow_of_pos q2 he2)
  have hdef_A : 24 * sigmaPE 13 a < 2 * (15 * 13 ^ a) := by
    rw [← hsig_P0]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge h19g (by positivity : 0 < 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1 * q2 ^ e2))
      (by ring)
  have hdef_B : 24 * sigmaPE 13 a * sigmaPE 19 b < 2 * (15 * 13 ^ a * 19 ^ b) := by
    rw [← hsig_P1]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge h41g (by positivity : 0 < 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1 * q2 ^ e2))
      (by ring)
  have hdef_C : 24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 41 c < 2 * (15 * 13 ^ a * 19 ^ b * 41 ^ c) := by
    rw [← hsig_P2]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge h47g (by positivity : 0 < 53 ^ e * 59 ^ f * q1 ^ e1 * q2 ^ e2))
      (by ring)
  have hdef_D : 24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d <
      2 * (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d) := by
    rw [← hsig_P3]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge h53g (by positivity : 0 < 59 ^ f * q1 ^ e1 * q2 ^ e2))
      (by ring)
  have hdef_E : 24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 53 e <
      2 * (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e) := by
    rw [← hsig_P4]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge h59g (by positivity : 0 < q1 ^ e1 * q2 ^ e2))
      (by ring)
  have hdef_F : 24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 53 e * sigmaPE 59 f <
      2 * (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f) := by
    rw [← hsig_P5]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge hq1g (by positivity : 0 < q2 ^ e2))
      (by ring)
  have hdef_q1 : 24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 53 e * sigmaPE 59 f *
      (q1 + 1) < 2 * (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1) := by
    have hsig_P5q1 : ∑ x ∈ (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1).divisors, x =
        (∑ x ∈ (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f).divisors, x) * (q1 + 1) := by
      have := sig_mul_pow hq1p hndq1 1
      simpa [pow_one, sigmaPE_one] using this
    rw [← hsig_P5, ← hsig_P5q1]
    have hpow_eq : q1 ^ e1 = q1 * q1 ^ (e1 - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel he1, pow_succ']
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge (by omega : 2 ≤ q2 ^ e2) (by positivity : 0 < q1 ^ (e1 - 1)))
      (by rw [hpow_eq]; ring)
  have hdef_M1 : 24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 53 e * sigmaPE 59 f *
      sigmaPE q1 e1 < 2 * (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1) := by
    rw [← hsig_P5, ← hsig_M1]
    exact def_of_mul_factor hdef (by positivity) hq2_gt1 rfl
  have hdef_M1q2 : 2 ≤ e2 →
      24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 53 e * sigmaPE 59 f *
      sigmaPE q1 e1 * (q2 + 1) <
      2 * (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1 * q2) := by
    intro he2_ge2
    have hsig_M1q2 :
        ∑ x ∈ (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1 * q2).divisors, x =
        (∑ x ∈ (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1).divisors, x) * (q2 + 1) := by
      have := sig_mul_pow hq2p hndq2 1
      simpa [pow_one, sigmaPE_one] using this
    rw [← hsig_P5, ← hsig_M1, ← hsig_M1q2]
    have hpow_eq : q2 ^ e2 = q2 * q2 ^ (e2 - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ e2), pow_succ']
    have hgt1 : 1 < q2 ^ (e2 - 1) := lt_of_lt_of_le (by omega) (le_pow_of_pos q2 (by omega))
    exact def_of_mul_factor hdef (by positivity) hgt1 (by rw [hpow_eq]; ring)
  have heq' : 24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 53 e * sigmaPE 59 f *
      sigmaPE q1 e1 * sigmaPE q2 e2 =
      2 * (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1 * q2 ^ e2) + 30 := by
    rw [← hsig_P5, ← hsig_M1, ← hsig_n]; exact heq_n
  -- Dispatch on a = 1, a = 2, or a ≥ 3
  have hchkB : chkB (15 * 13 ^ a) (24 * sigmaPE 13 a) = true := by
    by_cases ha1 : a = 1
    · subst ha1; simpa [pow_one, sigmaPE_one] using cert_a1
    · by_cases ha2 : a = 2
      · subst ha2
        have h1 : (13 : ℕ) ^ 2 = 169 := by norm_num
        have h2 : sigmaPE 13 2 = 183 := by decide
        simpa [h1, h2] using cert_a2
      · have ha3 : 3 ≤ a := by omega
        have hAsz : 15 * 13 ^ a * 439980654393 < LIMIT := by
          have r1 := Nat.mul_le_mul (le_pow_of_pos 19 hb) (le_pow_of_pos 41 hc)
          have r2 := Nat.mul_le_mul r1 (le_pow_of_pos 47 hd)
          have r3 := Nat.mul_le_mul r2 (le_pow_of_pos 53 he)
          have r4 := Nat.mul_le_mul r3 (le_pow_of_pos 59 hf)
          have r5 := Nat.mul_le_mul r4 (le_trans hq1_lo (le_pow_of_pos q1 he1))
          have r6 := Nat.mul_le_mul r5 (le_trans (by omega : 63 ≤ q2) (le_pow_of_pos q2 he2))
          have hrem : 439980654393 ≤
              19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1 * q2 ^ e2 := by
            simpa only [show 19 * 41 * 47 * 53 * 59 * 61 * 63 = 439980654393 by norm_num] using r6
          have hmul := Nat.mul_le_mul_left (15 * 13 ^ a) hrem
          have hassoc : 15 * 13 ^ a * (19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1 * q2 ^ e2) =
              15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 53 ^ e * 59 ^ f * q1 ^ e1 * q2 ^ e2 := by ring
          exact lt_of_le_of_lt (hassoc ▸ hmul) hn_lt
        exact checkExp_sound (p := 13) (rp := 439980654393) (Bad := fun P S => chkB P S = true)
          (by norm_num) (fun _ _ h => h) (by norm_num : 0 < 15) cert_a3 a ha3 hAsz hdef_A
  have hS0_gt : 30 < 24 * sigmaPE 13 a := by
    have h2 : 2 ≤ sigmaPE 13 a := by
      rcases Nat.exists_eq_add_of_le' ha with ⟨k, rfl⟩
      rw [sigmaPE_succ_eq]
      have := sigmaPE_pos 13 k
      omega
    omega
  exact chkB_sound (by positivity) hS0_gt hb hc hd he hf he1 he2 hq1p hq2p hq1_lo hq12
    hq1_odd hq2_odd hn_lt hdef_B hdef_C hdef_D hdef_E hdef_F hdef_q1 hdef_M1 hdef_M1q2 heq' hchkB

private lemma h2_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro xs ys ⟨hxs, hys, hylen⟩ _
  dsimp only
  intro hn_lt hw hdef
  rcases xs with _ | ⟨x3, _ | ⟨x5, _ | ⟨x13, _ | ⟨x19, _ | ⟨x41, _ | ⟨x47, _ | ⟨x53, _ | ⟨x59, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hxs; done)
  simp only [List.forall₂_cons, List.forall₂_nil_left_iff, and_true] at hxs
  rcases hxs with ⟨⟨_, h3eq, _, h3fix⟩, ⟨_, h5eq, _, h5fix⟩, ⟨_, h13eq, ha, _⟩,
    ⟨_, h19eq, hb, _⟩, ⟨_, h41eq, hc, _⟩, ⟨_, h47eq, hd, _⟩, ⟨_, h53eq, he, _⟩, ⟨_, h59eq, hf, _⟩⟩
  rcases ys with _ | ⟨y1, ys1⟩; · simp at hylen
  rcases ys1 with _ | ⟨y2, ys2⟩; · simp at hylen
  rcases ys2 with _ | ⟨_, _⟩; swap; · simp at hylen
  simp only [List.foldr] at hys
  rcases hys with ⟨hq1_lo, _, hq1p, hq1_odd, he1, hq12, _, hq2p, hq2_odd, he2, _⟩
  have h3e : x3.2 = 1 := (h3fix trivial).symm
  have h5e : x5.2 = 1 := (h5fix trivial).symm
  have hn_eq :
      (([x3, x5, x13, x19, x41, x47, x53, x59] ++ [y1, y2]).map fun (p, e) => p ^ e).prod =
        15 * 13 ^ x13.2 * 19 ^ x19.2 * 41 ^ x41.2 * 47 ^ x47.2 * 53 ^ x53.2 * 59 ^ x59.2 *
        y1.1 ^ y1.2 * y2.1 ^ y2.2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ← h3eq, ← h5eq, ← h13eq, ← h19eq,
      ← h41eq, ← h47eq, ← h53eq, ← h59eq, h3e, h5e]
    ring
  rw [hn_eq] at hn_lt hw hdef
  exact close_box ha hb hc hd he hf he1 he2 hq1p hq2p hq1_lo hq12 hq1_odd hq2_odd hn_lt hw hdef

end Erdos470Cutoff61H2

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 :=
  Erdos470Cutoff61H2.h2_proof
