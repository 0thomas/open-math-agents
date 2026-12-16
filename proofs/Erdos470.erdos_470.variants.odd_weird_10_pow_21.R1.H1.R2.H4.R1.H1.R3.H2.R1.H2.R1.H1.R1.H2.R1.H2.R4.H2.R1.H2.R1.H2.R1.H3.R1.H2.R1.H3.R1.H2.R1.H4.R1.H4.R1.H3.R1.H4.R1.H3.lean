import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3:
-- hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.R1.H4.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- adapts the audited pure-ℕ divisor-sum, `GoodCov` interval-lifting, linear composite-witness
-- prime certificate, and sharded `decide +kernel` framework from @bdolan02's previously checked
-- Erdős #470 proofs (including cutoff 789 H2 and cutoff 711 H1).

/-!
# Closure of `[(3,1,true),(5,1,true),(13,1,true),(19,1,true),(23,1,true),(31,1,false),(47,1,false)]`, Cutoff 861, 3 Tails (`n < 10^21`)

Proves `H3` in four self-contained steps:
1. **Base `GoodCov` and prime-power interval lifting:**
   Divisors of `3705 = 3·5·13·19` cover `[50, 2965]`. Lifting successively by `23`, `31^e31`,
   `47^e47`, `p^a`, `q^b`, and `r^c` covers `[50, U]` with `85215 · U = 68195 · n`. Deficiency of
   `n / r^c` with `r ≥ 865` forces `E * 864 < 2 * n` for `E = σ(n) - 2n`, so `E ≤ U` and weirdness
   forces `E < 50`.
2. **Modular reduction of small excess:**
   `60 ∣ 161280 ∣ σ(n)`, `15 ∣ n`, and `Odd n` force `E = 30`. Dividing by `30` gives the reduced
   identity `M' · p^a · q^b · r^c + 1 = S' · sigmaPE p a · sigmaPE q b · sigmaPE r c`.
3. **Elimination of `(e31, e47)` cases:**
   The size cap `n < 10^21` restricts `e31 ≤ 3` and `e47 ≤ 3`:
   - `(2,3)`, `(3,2)`, `(3,3)` violate `n < 10^21`.
   - `(1,3)` and `(3,1)` satisfy `13 ∣ σ(M)` and `13 ∣ M`, forcing `13 ∣ 30`.
   - `(2,2)` forces `a = b = c = 1` and is eliminated purely algebraically via AM-GM on deficiency
     of `M · p · q` (`p · q ≥ 4622085`, giving `M² · 4622085³ > (10^21)²`).
   - The remaining 3 pairs `(1,1)` (`(a,b,c) ∈ {(1,1,1),(1,1,2),(1,2,1),(2,1,1)}`), `(1,2)`
     (`a=b=c=1`), and `(2,1)` (`a=b=c=1`) are closed using linear-witness prime cover certificates,
     modular filtering (`p, q ≢ -1 mod 13, 19, 23, 31, 47` for `a=b=c=1`), and early-exit sharded
     `decide +kernel` checks.
-/

namespace Erdos470Cutoff861H3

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

private lemma ndvd_85215 {q : ℕ} (hq : q.Prime) (hge : 24 ≤ q) : ¬ q ∣ 85215 := by
  intro h
  have : 85215 = 3 * 5 * 13 * 19 * 23 := by norm_num
  rw [this] at h
  rcases hq.dvd_mul.mp h with h1 | h23
  · rcases hq.dvd_mul.mp h1 with h2 | h19
    · rcases hq.dvd_mul.mp h2 with h3 | h13
      · rcases hq.dvd_mul.mp h3 with h3' | h5
        · exact absurd (Nat.le_of_dvd (by norm_num) h3') (by omega)
        · exact absurd (Nat.le_of_dvd (by norm_num) h5) (by omega)
      · exact absurd (Nat.le_of_dvd (by norm_num) h13) (by omega)
    · exact absurd (Nat.le_of_dvd (by norm_num) h19) (by omega)
  · exact absurd (Nat.le_of_dvd (by norm_num) h23) (by omega)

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

/- ### 2. Subset-sum coverage `GoodCov` over `[50, U]` and prime-power lifting -/

private def HasSum (D : Finset ℕ) (s : ℕ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, d = s

private def GoodCov (D : Finset ℕ) (U : ℕ) : Prop :=
  ∀ s, 50 ≤ s → s ≤ U → HasSum D s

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

private def seed9List : List ℕ := [1, 3, 5, 13, 15, 19, 39, 57, 65]

private def extra6List : List ℕ := [95, 195, 247, 285, 741, 1235]

private lemma seed9_goodCov : GoodCov seed9List.toFinset 167 := by
  have hchk : (List.range 168).all (fun s => decide (s < 50) || canMake seed9List s) = true := by
    decide +kernel
  have hnd : seed9List.Nodup := by decide
  intro s hlo hhi
  have hmem : s ∈ List.range 168 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp hchk s hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with hlt | hmk
  · omega
  · exact canMake_sound hnd hmk

private lemma goodCov_insert {D : Finset ℕ} {U d : ℕ}
    (hcov : GoodCov D U) (hd_not : d ∉ D) (hd_le : d ≤ U - 49) :
    GoodCov (insert d D) (U + d) := by
  intro s hlo hhi
  by_cases hsU : s ≤ U
  · rcases hcov s hlo hsU with ⟨S, hSsub, hSsum⟩
    exact ⟨S, Finset.Subset.trans hSsub (Finset.subset_insert d D), hSsum⟩
  · have ht_lo : 50 ≤ s - d := by omega
    have ht_hi : s - d ≤ U := by omega
    rcases hcov (s - d) ht_lo ht_hi with ⟨S, hSsub, hSsum⟩
    have hd_notS : d ∉ S := fun hm => hd_not (hSsub hm)
    refine ⟨insert d S, Finset.insert_subset_insert d hSsub, ?_⟩
    rw [Finset.sum_insert hd_notS, hSsum]; omega

private def checkInsertChain : ℕ → List ℕ → Bool
  | _, [] => true
  | u, d :: ds => decide (d ≤ u - 49) && checkInsertChain (u + d) ds

private lemma goodCov_chain {D : Finset ℕ} {U : ℕ} {ds : List ℕ}
    (hcov : GoodCov D U) (hnd : ds.Nodup)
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
    have hcov1 : GoodCov (insert d D) (U + d) := goodCov_insert hcov hd_notD hd_le
    have hdisj1 : ∀ x ∈ rest, x ∉ insert d D := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hxD
      · exact hd_not_rest hx
      · exact hdisj x (List.mem_cons_of_mem _ hx) hxD
    have hih := ih hcov1 hrest_nd hdisj1 hrest_chk
    have hunion : insert d D ∪ rest.toFinset = D ∪ (d :: rest).toFinset := by
      ext x; simp
    rw [hunion] at hih
    simpa [List.sum_cons, Nat.add_assoc] using hih

private lemma base3705_goodCov : GoodCov (3705 : ℕ).divisors 2965 := by
  have hchk : checkInsertChain 167 extra6List = true := by decide
  have hnd : extra6List.Nodup := by decide
  have hdisj : ∀ d ∈ extra6List, d ∉ seed9List.toFinset := by decide
  have hsum : 167 + extra6List.sum = 2965 := by decide
  have hcov := goodCov_chain seed9_goodCov hnd hdisj hchk
  rw [hsum] at hcov
  have hsub : seed9List.toFinset ∪ extra6List.toFinset ⊆ (3705 : ℕ).divisors := by
    have hall : (seed9List ++ extra6List).all (fun d => decide (3705 % d = 0 ∧ d ≠ 0)) = true := by
      decide
    intro d hd
    have hmem : d ∈ seed9List ++ extra6List := by
      rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hd
      exact List.mem_append.mpr hd
    have h1 := List.all_eq_true.mp hall d hmem
    simp only [decide_eq_true_eq] at h1
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, by norm_num⟩
  intro s hlo hhi
  rcases hcov s hlo hhi with ⟨S, hSsub, hSsum⟩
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
    (hnd : ¬ p ∣ m) (hcov : GoodCov m.divisors U) (hstep : 51 * p + 49 ≤ U) (e : ℕ) :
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
    intro s hlo hhi
    by_cases hsU : s ≤ U
    · rcases hcov s hlo hsU with ⟨S, hSsub, hSsum⟩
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
      have htSum := hcov t ht1 ht2
      have hqSum := ih ((s - t) / p) hq_lo hq_hi
      have hcomb := hasSum_disjoint_union hdisj htSum (hasSum_image_mul hppos hqSum)
      rw [hdecomp] at hcomb
      rcases hcomb with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset hM0_sub hMe_sub), hSsum⟩

private lemma base85215_goodCov : GoodCov (85215 : ℕ).divisors 68195 := by
  have h1 := goodCov_mul_prime_pow (m := 3705) (U := 2965) (p := 23)
    (by norm_num) (by norm_num) (by norm_num) base3705_goodCov (by norm_num) 1
  simpa using h1

/- ### 3. Step 1 & Step 2: Force `σ(n) = 2 * n + 30` -/

private lemma sigma_85215 : ∑ d ∈ (85215 : ℕ).divisors, d = 161280 := by
  have h3 : ∑ d ∈ (3 : ℕ).divisors, d = 4 := by decide
  have h5 : ∑ d ∈ (5 : ℕ).divisors, d = 6 := by decide
  have h13 : ∑ d ∈ (13 : ℕ).divisors, d = 14 := by decide
  have h19 : ∑ d ∈ (19 : ℕ).divisors, d = 20 := by decide
  have h23 : ∑ d ∈ (23 : ℕ).divisors, d = 24 := by decide
  have h15 : ∑ d ∈ (15 : ℕ).divisors, d = 24 := by
    rw [show (15 : ℕ) = 3 * 5 by norm_num, sum_divisors_mul_coprime (by norm_num), h3, h5]
  have h195 : ∑ d ∈ (195 : ℕ).divisors, d = 336 := by
    rw [show (195 : ℕ) = 15 * 13 by norm_num, sum_divisors_mul_coprime (by norm_num), h15, h13]
  have h3705 : ∑ d ∈ (3705 : ℕ).divisors, d = 6720 := by
    rw [show (3705 : ℕ) = 195 * 19 by norm_num, sum_divisors_mul_coprime (by norm_num), h195, h19]
  rw [show (85215 : ℕ) = 3705 * 23 by norm_num, sum_divisors_mul_coprime (by norm_num), h3705, h23]

private lemma sig_n_formula {e31 e47 p a q b r c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp861 : 861 ≤ p) (hqlt : p + 2 ≤ q) (hrlt : q + 2 ≤ r) :
    ∑ d ∈ (85215 * 31 ^ e31 * 47 ^ e47 * p ^ a * q ^ b * r ^ c).divisors, d =
      161280 * sigmaPE 31 e31 * sigmaPE 47 e47 * sigmaPE p a * sigmaPE q b * sigmaPE r c := by
  have hp31 : Nat.Prime 31 := by norm_num
  have hp47 : Nat.Prime 47 := by norm_num
  have hnd31 : ¬ 31 ∣ 85215 := by norm_num
  have hnd47 : ¬ 47 ∣ 85215 * 31 ^ e31 :=
    ndvd_mul2 hp47 (by norm_num) (ndvd_pow hp47 hp31 (by omega) e31)
  have hndp : ¬ p ∣ 85215 * 31 ^ e31 * 47 ^ e47 :=
    ndvd_mul2 hp (ndvd_mul2 hp (ndvd_85215 hp (by omega)) (ndvd_pow hp hp31 (by omega) e31))
      (ndvd_pow hp hp47 (by omega) e47)
  have hndq : ¬ q ∣ 85215 * 31 ^ e31 * 47 ^ e47 * p ^ a :=
    ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_85215 hq (by omega))
      (ndvd_pow hq hp31 (by omega) e31)) (ndvd_pow hq hp47 (by omega) e47))
      (ndvd_pow hq hp (by omega) a)
  have hndr : ¬ r ∣ 85215 * 31 ^ e31 * 47 ^ e47 * p ^ a * q ^ b :=
    ndvd_mul2 hr (ndvd_mul2 hr (ndvd_mul2 hr (ndvd_mul2 hr (ndvd_85215 hr (by omega))
      (ndvd_pow hr hp31 (by omega) e31)) (ndvd_pow hr hp47 (by omega) e47))
      (ndvd_pow hr hp (by omega) a)) (ndvd_pow hr hq (by omega) b)
  rw [sig_mul_pow hr hndr c, sig_mul_pow hq hndq b, sig_mul_pow hp hndp a,
      sig_mul_pow hp47 hnd47 e47, sig_mul_pow hp31 hnd31 e31, sigma_85215]

private lemma mod60_force_30 {n S : ℕ}
    (hAb : 2 * n < S) (hE50 : S - 2 * n < 50)
    (h60 : 60 ∣ S) (h15 : 15 ∣ n) (hodd : Odd n) :
    S = 2 * n + 30 := by
  rcases h60 with ⟨ks, rfl⟩
  rcases h15 with ⟨kn, hkn⟩
  rcases hodd with ⟨ko, hko⟩
  omega

private lemma force_excess_eq_30 {e31 e47 p a q b r c : ℕ}
    (he31 : 1 ≤ e31) (he47 : 1 ≤ e47)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp_odd : Odd p) (hq_odd : Odd q) (hr_odd : Odd r)
    (hp861 : 861 ≤ p) (hqlt : p + 2 ≤ q) (hrlt : q + 2 ≤ r)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hlt : 85215 * 31 ^ e31 * 47 ^ e47 * p ^ a * q ^ b * r ^ c < 10 ^ 21)
    (hw : (85215 * 31 ^ e31 * 47 ^ e47 * p ^ a * q ^ b * r ^ c).Weird)
    (hdef : ∀ d ∈ (85215 * 31 ^ e31 * 47 ^ e47 * p ^ a * q ^ b * r ^ c).properDivisors, d.Deficient) :
    ∑ d ∈ (85215 * 31 ^ e31 * 47 ^ e47 * p ^ a * q ^ b * r ^ c).divisors, d =
      2 * (85215 * 31 ^ e31 * 47 ^ e47 * p ^ a * q ^ b * r ^ c) + 30 := by
  set n := 85215 * 31 ^ e31 * 47 ^ e47 * p ^ a * q ^ b * r ^ c
  have hp_pos : 0 < p := by omega
  have hq_pos : 0 < q := by omega
  have hr_pos : 0 < r := by omega
  have hn_pos : 0 < n := by positivity
  have hAb : 2 * n < ∑ d ∈ n.divisors, d := abundant_lt_sigma hw.1
  have hp31 : Nat.Prime 31 := by norm_num
  have hp47 : Nat.Prime 47 := by norm_num
  have h31_ge : 31 ≤ 31 ^ e31 := by
    calc 31 = 31 ^ 1 := by norm_num
      _ ≤ 31 ^ e31 := Nat.pow_le_pow_right (by norm_num) he31
  have h47_ge : 47 ≤ 47 ^ e47 := by
    calc 47 = 47 ^ 1 := by norm_num
      _ ≤ 47 ^ e47 := Nat.pow_le_pow_right (by norm_num) he47
  have hpa_ge : p ≤ p ^ a := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ a := Nat.pow_le_pow_right (by omega) ha
  have hqb_ge : q ≤ q ^ b := by
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ b := Nat.pow_le_pow_right (by omega) hb
  have hrc_ge : r ≤ r ^ c := by
    calc r = r ^ 1 := (pow_one r).symm
      _ ≤ r ^ c := Nat.pow_le_pow_right (by omega) hc
  have hM0_le : 124158255 ≤ 85215 * 31 ^ e31 * 47 ^ e47 := by
    have h1 : 85215 * 31 ≤ 85215 * 31 ^ e31 := Nat.mul_le_mul_left _ h31_ge
    have h2 : 85215 * 31 * 47 ≤ 85215 * 31 ^ e31 * 47 ^ e47 := Nat.mul_le_mul h1 h47_ge
    exact le_trans (by norm_num) h2
  have hp_lt_10e5 : p < 10 ^ 5 := by
    by_contra h
    have h1 : 124158255 * 10 ^ 5 ≤ 85215 * 31 ^ e31 * 47 ^ e47 * p ^ a :=
      Nat.mul_le_mul hM0_le (le_trans (by omega : 10 ^ 5 ≤ p) hpa_ge)
    have h2 : 124158255 * 10 ^ 5 * 10 ^ 5 ≤ 85215 * 31 ^ e31 * 47 ^ e47 * p ^ a * q ^ b :=
      Nat.mul_le_mul h1 (le_trans (by omega : 10 ^ 5 ≤ q) hqb_ge)
    have h3 : 124158255 * 10 ^ 5 * 10 ^ 5 * 10 ^ 5 ≤ n :=
      Nat.mul_le_mul h2 (le_trans (by omega : 10 ^ 5 ≤ r) hrc_ge)
    have hbig : 10 ^ 21 ≤ 124158255 * 10 ^ 5 * 10 ^ 5 * 10 ^ 5 := by norm_num
    exact absurd (le_trans hbig h3) (not_le_of_gt hlt)
  have hq_lt_10e6 : q < 10 ^ 6 := by
    by_contra h
    have h1 : 124158255 * 861 ≤ 85215 * 31 ^ e31 * 47 ^ e47 * p ^ a :=
      Nat.mul_le_mul hM0_le (le_trans hp861 hpa_ge)
    have h2 : 124158255 * 861 * 10 ^ 6 ≤ 85215 * 31 ^ e31 * 47 ^ e47 * p ^ a * q ^ b :=
      Nat.mul_le_mul h1 (le_trans (by omega : 10 ^ 6 ≤ q) hqb_ge)
    have h3 : 124158255 * 861 * 10 ^ 6 * 10 ^ 6 ≤ n :=
      Nat.mul_le_mul h2 (le_trans (by omega : 10 ^ 6 ≤ r) hrc_ge)
    have hbig : 10 ^ 21 ≤ 124158255 * 861 * 10 ^ 6 * 10 ^ 6 := by norm_num
    exact absurd (le_trans hbig h3) (not_le_of_gt hlt)
  have hr_lt_2e7 : r < 2 * 10 ^ 7 := by
    by_contra h
    have h1 : 124158255 * 861 ≤ 85215 * 31 ^ e31 * 47 ^ e47 * p ^ a :=
      Nat.mul_le_mul hM0_le (le_trans hp861 hpa_ge)
    have h2 : 124158255 * 861 * 863 ≤ 85215 * 31 ^ e31 * 47 ^ e47 * p ^ a * q ^ b :=
      Nat.mul_le_mul h1 (le_trans (by omega : 863 ≤ q) hqb_ge)
    have h3 : 124158255 * 861 * 863 * (2 * 10 ^ 7) ≤ n :=
      Nat.mul_le_mul h2 (le_trans (by omega : 2 * 10 ^ 7 ≤ r) hrc_ge)
    have hbig : 10 ^ 21 ≤ 124158255 * 861 * 863 * (2 * 10 ^ 7) := by norm_num
    exact absurd (le_trans hbig h3) (not_le_of_gt hlt)
  -- Lift GoodCov from 85215 through 31^e31, 47^e47, p^a, q^b, r^c
  have hnd31 : ¬ 31 ∣ 85215 := by norm_num
  have hcov1 : GoodCov (85215 * 31 ^ e31).divisors (68195 * 31 ^ e31) :=
    goodCov_mul_prime_pow (by norm_num) hp31 hnd31 base85215_goodCov (by norm_num) e31
  have hnd47 : ¬ 47 ∣ 85215 * 31 ^ e31 :=
    ndvd_mul2 hp47 (by norm_num) (ndvd_pow hp47 hp31 (by omega) e31)
  have hU1_ge : 68195 * 31 ≤ 68195 * 31 ^ e31 := Nat.mul_le_mul_left _ h31_ge
  have hcov2 : GoodCov (85215 * 31 ^ e31 * 47 ^ e47).divisors (68195 * 31 ^ e31 * 47 ^ e47) :=
    goodCov_mul_prime_pow (by positivity) hp47 hnd47 hcov1 (le_trans (by norm_num) hU1_ge) e47
  have hndp : ¬ p ∣ 85215 * 31 ^ e31 * 47 ^ e47 :=
    ndvd_mul2 hp (ndvd_mul2 hp (ndvd_85215 hp (by omega)) (ndvd_pow hp hp31 (by omega) e31))
      (ndvd_pow hp hp47 (by omega) e47)
  have hU2_ge : 68195 * 31 * 47 ≤ 68195 * 31 ^ e31 * 47 ^ e47 := Nat.mul_le_mul hU1_ge h47_ge
  have hstep_p : 51 * p + 49 ≤ 68195 * 31 ^ e31 * 47 ^ e47 :=
    le_trans (by omega : 51 * p + 49 ≤ 51 * 10 ^ 5 + 49) (le_trans (by norm_num) hU2_ge)
  have hcov3 : GoodCov (85215 * 31 ^ e31 * 47 ^ e47 * p ^ a).divisors
      (68195 * 31 ^ e31 * 47 ^ e47 * p ^ a) :=
    goodCov_mul_prime_pow (by positivity) hp hndp hcov2 hstep_p a
  have hndq : ¬ q ∣ 85215 * 31 ^ e31 * 47 ^ e47 * p ^ a :=
    ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_85215 hq (by omega))
      (ndvd_pow hq hp31 (by omega) e31)) (ndvd_pow hq hp47 (by omega) e47))
      (ndvd_pow hq hp (by omega) a)
  have hU3_ge : 68195 * 31 * 47 * 861 ≤ 68195 * 31 ^ e31 * 47 ^ e47 * p ^ a :=
    Nat.mul_le_mul hU2_ge (le_trans hp861 hpa_ge)
  have hstep_q : 51 * q + 49 ≤ 68195 * 31 ^ e31 * 47 ^ e47 * p ^ a :=
    le_trans (by omega : 51 * q + 49 ≤ 51 * 10 ^ 6 + 49) (le_trans (by norm_num) hU3_ge)
  have hcov4 : GoodCov (85215 * 31 ^ e31 * 47 ^ e47 * p ^ a * q ^ b).divisors
      (68195 * 31 ^ e31 * 47 ^ e47 * p ^ a * q ^ b) :=
    goodCov_mul_prime_pow (by positivity) hq hndq hcov3 hstep_q b
  have hndr : ¬ r ∣ 85215 * 31 ^ e31 * 47 ^ e47 * p ^ a * q ^ b :=
    ndvd_mul2 hr (ndvd_mul2 hr (ndvd_mul2 hr (ndvd_mul2 hr (ndvd_85215 hr (by omega))
      (ndvd_pow hr hp31 (by omega) e31)) (ndvd_pow hr hp47 (by omega) e47))
      (ndvd_pow hr hp (by omega) a)) (ndvd_pow hr hq (by omega) b)
  have hU4_ge : 68195 * 31 * 47 * 861 * 863 ≤ 68195 * 31 ^ e31 * 47 ^ e47 * p ^ a * q ^ b :=
    Nat.mul_le_mul hU3_ge (le_trans (by omega : 863 ≤ q) hqb_ge)
  have hstep_r : 51 * r + 49 ≤ 68195 * 31 ^ e31 * 47 ^ e47 * p ^ a * q ^ b :=
    le_trans (by omega : 51 * r + 49 ≤ 51 * (2 * 10 ^ 7) + 49) (le_trans (by norm_num) hU4_ge)
  set U := 68195 * 31 ^ e31 * 47 ^ e47 * p ^ a * q ^ b * r ^ c
  have hcovn : GoodCov n.divisors U :=
    goodCov_mul_prime_pow (by positivity) hr hndr hcov4 hstep_r c
  have hUn : 85215 * U = 68195 * n := by
    dsimp only [U, n]; ring
  -- Bound E = σ(n) - 2n using deficiency of m = n / r^c
  set m := 85215 * 31 ^ e31 * 47 ^ e47 * p ^ a * q ^ b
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
      _ = 2 * n * r := by dsimp only [n]; ring
  set E := (∑ d ∈ n.divisors, d) - 2 * n
  have hE_bound : E * (r - 1) < 2 * n := by
    have h1 : (2 * n + E) * (r - 1) < 2 * n * r := by
      have : 2 * n + E = ∑ d ∈ n.divisors, d := by omega
      rw [this]; exact hsig_ub
    have h2 : (2 * n + E) * (r - 1) + 2 * n = 2 * n * r + E * (r - 1) := by
      zify [show 1 ≤ r by omega]; ring
    linarith
  have hE_864 : E * 864 < 2 * n :=
    lt_of_le_of_lt (Nat.mul_le_mul_left E (by omega)) hE_bound
  have hE_lt_n : E < n := by linarith
  have hE_le_U : E ≤ U := by linarith
  have hE_lt_50 : E < 50 := by
    by_contra hge
    have h50 : 50 ≤ E := by omega
    rcases hcovn E h50 hE_le_U with ⟨T, hTdiv, hTsum⟩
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
  have hsig_eq := sig_n_formula (e31 := e31) (e47 := e47) (a := a) (b := b) (c := c) hp hq hr hp861 hqlt hrlt
  have h60_dvd_sig : 60 ∣ ∑ d ∈ n.divisors, d := by
    change 60 ∣ ∑ d ∈ (85215 * 31 ^ e31 * 47 ^ e47 * p ^ a * q ^ b * r ^ c).divisors, d
    rw [hsig_eq]
    have h1 : (60 : ℕ) ∣ 161280 := by norm_num
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _) _) _) _
  have h15_dvd_n : 15 ∣ n := by
    have h1 : (15 : ℕ) ∣ 85215 := by norm_num
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _) _) _) _
  have hn_odd : Odd n := by
    have h1 : Odd (85215 : ℕ) := by decide
    have h2 : Odd (31 ^ e31) := (by decide : Odd (31 : ℕ)).pow
    have h3 : Odd (47 ^ e47) := (by decide : Odd (47 : ℕ)).pow
    have h4 : Odd (p ^ a) := hp_odd.pow
    have h5 : Odd (q ^ b) := hq_odd.pow
    have h6 : Odd (r ^ c) := hr_odd.pow
    exact ((((h1.mul h2).mul h3).mul h4).mul h5).mul h6
  exact mod60_force_30 hAb hE_lt_50 h60_dvd_sig h15_dvd_n hn_odd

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

private def checkPrimeCover (lo : ℕ) (ps : List ℕ) : List ℕ → Bool
  | [] => true
  | w :: rest =>
    if w == 0 then
      match ps with
      | p :: ps' => (p == lo) && checkPrimeCover (lo + 2) ps' rest
      | [] => false
    else
      decide (2 ≤ w ∧ w < lo ∧ lo % w = 0) && checkPrimeCover (lo + 2) ps rest

private lemma checkPrimeCover_sound {lo : ℕ} {ps wits : List ℕ}
    (hchk : checkPrimeCover lo ps wits = true)
    {n : ℕ} (hn : n.Prime) (hodd : Odd n) (hlo_odd : lo % 2 = 1)
    (hlo : lo ≤ n) (hhi : n < lo + 2 * wits.length) :
    n ∈ ps := by
  induction wits generalizing lo ps with
  | nil => simp at hhi; omega
  | cons w rest ih =>
    simp only [checkPrimeCover] at hchk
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

private def goodP (x : ℕ) : Bool :=
  (x + 1) % 13 != 0 && (x + 1) % 19 != 0 && (x + 1) % 23 != 0 &&
    (x + 1) % 31 != 0 && (x + 1) % 47 != 0

private lemma goodP_of_reduced {Mp Sp p q r : ℕ}
    (h13 : 13 ∣ Mp) (h19 : 19 ∣ Mp) (h23 : 23 ∣ Mp) (h31 : 31 ∣ Mp) (h47 : 47 ∣ Mp)
    (heq : Sp * (p + 1) * (q + 1) * (r + 1) = Mp * p * q * r + 1) :
    goodP p = true ∧ goodP q = true := by
  have ndvd_fac : ∀ d, 2 ≤ d → d ∣ Mp → (p + 1) % d ≠ 0 ∧ (q + 1) % d ≠ 0 := by
    intro d hd2 hdM
    constructor <;> intro hmod
    · have hd1 : d ∣ p + 1 := Nat.dvd_of_mod_eq_zero hmod
      have hdL : d ∣ Sp * (p + 1) * (q + 1) * (r + 1) :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd1 Sp) _) _
      have hdR : d ∣ Mp * p * q * r :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdM _) _) _
      rw [heq] at hdL
      have hd1' : d ∣ 1 := (Nat.dvd_add_right hdR).mp hdL
      have := Nat.le_of_dvd (by norm_num) hd1'
      omega
    · have hd1 : d ∣ q + 1 := Nat.dvd_of_mod_eq_zero hmod
      have hdL : d ∣ Sp * (p + 1) * (q + 1) * (r + 1) :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd1 _) _
      have hdR : d ∣ Mp * p * q * r :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdM _) _) _
      rw [heq] at hdL
      have hd1' : d ∣ 1 := (Nat.dvd_add_right hdR).mp hdL
      have := Nat.le_of_dvd (by norm_num) hd1'
      omega
  have c13 := ndvd_fac 13 (by norm_num) h13
  have c19 := ndvd_fac 19 (by norm_num) h19
  have c23 := ndvd_fac 23 (by norm_num) h23
  have c31 := ndvd_fac 31 (by norm_num) h31
  have c47 := ndvd_fac 47 (by norm_num) h47
  constructor <;> simp only [goodP, Bool.and_eq_true, bne_iff_ne, ne_eq]
  · exact ⟨⟨⟨⟨c13.1, c19.1⟩, c23.1⟩, c31.1⟩, c47.1⟩
  · exact ⟨⟨⟨⟨c13.2, c19.2⟩, c23.2⟩, c31.2⟩, c47.2⟩

private def checkGoodPrimeCover (lo : ℕ) (ps : List ℕ) : List ℕ → Bool
  | [] => true
  | w :: rest =>
    if !goodP lo then checkGoodPrimeCover (lo + 2) ps rest
    else if w == 0 then
      match ps with
      | p :: ps' => (p == lo) && checkGoodPrimeCover (lo + 2) ps' rest
      | [] => false
    else
      decide (2 ≤ w ∧ w < lo ∧ lo % w = 0) && checkGoodPrimeCover (lo + 2) ps rest

private lemma checkGoodPrimeCover_sound {lo : ℕ} {ps wits : List ℕ}
    (hchk : checkGoodPrimeCover lo ps wits = true)
    {n : ℕ} (hn : n.Prime) (hodd : Odd n) (hgood : goodP n = true)
    (hlo_odd : lo % 2 = 1) (hlo : lo ≤ n) (hhi : n < lo + 2 * wits.length) :
    n ∈ ps := by
  induction wits generalizing lo ps with
  | nil => simp at hhi; omega
  | cons w rest ih =>
    simp only [checkGoodPrimeCover] at hchk
    by_cases hg : goodP lo = true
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
    · have hgf : goodP lo = false := Bool.eq_false_iff.mpr hg
      simp only [hgf, Bool.not_false, ↓reduceIte] at hchk
      have hne : n ≠ lo := by intro h; subst h; rw [hgood] at hgf; cases hgf
      have hlo2 : lo + 2 ≤ n := by rcases hodd with ⟨m, rfl⟩; omega
      have hhi2 : n < (lo + 2) + 2 * rest.length := by simp only [List.length_cons] at hhi; omega
      exact ih hchk (by omega) hlo2 hhi2

-- Sorted prime lists and composite witness arrays
private def allPrimes1641 : List ℕ := [
  863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009,
  1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129,
  1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289,
  1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447,
  1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579,
  1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637
]

private def witsAll1641 : List ℕ := [
  3, 0, 5, 3, 11, 13, 3, 5, 0, 3, 0, 0, 3, 0, 7, 3, 19, 5, 3, 29, 17, 3, 5, 0, 3, 0, 11, 3, 7, 0,
  3, 13, 5, 3, 0, 7, 3, 5, 0, 3, 0, 23, 3, 0, 13, 3, 0, 5, 3, 7, 31, 3, 5, 0, 3, 0, 7, 3, 0, 11,
  3, 0, 5, 3, 23, 0, 3, 5, 0, 3, 7, 17, 3, 19, 0, 3, 0, 5, 3, 0, 0, 3, 5, 13, 3, 0, 0, 3, 17, 0,
  3, 7, 5, 3, 0, 0, 3, 5, 7, 3, 0, 0, 3, 11, 0, 3, 29, 5, 3, 13, 23, 3, 5, 0, 3, 0, 0, 3, 0, 7,
  3, 0, 5, 3, 0, 11, 3, 5, 0, 3, 19, 0, 3, 7, 0, 3, 11, 5, 3, 17, 7, 3, 5, 31, 3, 0, 0, 3, 13, 19,
  3, 0, 5, 3, 7, 0, 3, 5, 11, 3, 0, 7, 3, 0, 29, 3, 0, 5, 3, 11, 0, 3, 5, 17, 3, 7, 0, 3, 0, 23,
  3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 17, 11, 3, 29, 0, 3, 7, 5, 3, 0, 13, 3, 5, 7, 3, 31, 19, 3, 0, 0,
  3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 0, 0, 3, 0, 7, 3, 13, 5, 3, 0, 0, 3, 5, 0, 3, 11, 31, 3, 7, 13,
  3, 17, 5, 3, 19, 7, 3, 5, 23, 3, 0, 29, 3, 0, 37, 3, 0, 5, 3, 7, 0, 3, 5, 19, 3, 13, 7, 3, 11, 0,
  3, 23, 5, 3, 0, 17, 3, 5, 13, 3, 7, 0, 3, 0, 0, 3, 0, 5, 3, 0, 11, 3, 5, 0, 3, 0, 0, 3, 31, 0,
  3, 7, 5, 3, 13, 0, 3, 5, 7, 3, 0, 0, 3, 0, 0, 3, 0, 5, 3, 0, 19, 3, 5, 11, 3, 0, 17, 3, 37, 7,
  3, 0, 5, 3, 11, 0, 3, 5, 29, 3, 23, 0, 3, 7, 0, 3, 0, 5, 3, 0, 7, 3, 5, 0, 3, 0, 11, 3, 19, 0,
  3, 0, 5, 3, 7, 37, 3, 5, 0, 3, 0, 7, 3, 0, 0, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 7, 23, 3, 0, 11,
  3
]

private def goodPrimes9421 : List ℕ := [
  863, 877, 881, 887, 907, 937, 941, 947, 953, 967, 971, 977, 983, 997, 1009, 1019, 1021, 1031, 1049, 1051,
  1061, 1069, 1087, 1093, 1097, 1109, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229,
  1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1297, 1303, 1307, 1319, 1321, 1327, 1361, 1373, 1381, 1399, 1423, 1427,
  1433, 1439, 1447, 1451, 1453, 1459, 1483, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1553, 1567, 1571, 1579, 1583, 1601,
  1607, 1613, 1619, 1621, 1627, 1657, 1667, 1669, 1693, 1697, 1699, 1721, 1723, 1733, 1753, 1759, 1777, 1783, 1787, 1789,
  1801, 1811, 1831, 1847, 1867, 1873, 1877, 1889, 1901, 1907, 1913, 1933, 1951, 1979, 1987, 1993, 1997, 1999, 2003, 2011,
  2017, 2029, 2039, 2063, 2081, 2083, 2087, 2099, 2111, 2113, 2129, 2137, 2141, 2143, 2153, 2179, 2213, 2221, 2237, 2239,
  2243, 2251, 2267, 2269, 2273, 2281, 2297, 2309, 2311, 2333, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2399,
  2411, 2423, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617,
  2633, 2647, 2657, 2663, 2671, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2719, 2731, 2741, 2749, 2753, 2767, 2777, 2791,
  2797, 2801, 2803, 2837, 2843, 2857, 2861, 2879, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2969, 2971, 2999, 3011, 3019,
  3023, 3049, 3061, 3079, 3083, 3089, 3109, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3203, 3209, 3217, 3221, 3251, 3253,
  3257, 3259, 3271, 3299, 3307, 3313, 3319, 3323, 3329, 3331, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3461,
  3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3539, 3547, 3557, 3559, 3581, 3583, 3593, 3607, 3617, 3623, 3631,
  3637, 3643, 3659, 3671, 3673, 3677, 3697, 3701, 3709, 3727, 3733, 3739, 3767, 3779, 3793, 3797, 3803, 3823, 3833, 3851,
  3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 4007, 4013, 4019, 4021, 4049, 4051, 4057, 4073, 4079,
  4099, 4111, 4127, 4129, 4157, 4177, 4201, 4219, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4297, 4327, 4337, 4349,
  4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4481, 4493, 4513, 4517, 4519, 4547, 4561, 4567,
  4583, 4591, 4603, 4621, 4637, 4639, 4643, 4651, 4657, 4663, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4789, 4799, 4801,
  4813, 4817, 4831, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4969, 4973, 4987, 4993, 4999,
  5003, 5009, 5011, 5023, 5039, 5051, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5153, 5171, 5179, 5189, 5209, 5227,
  5231, 5233, 5237, 5261, 5273, 5279, 5297, 5309, 5323, 5333, 5347, 5351, 5387, 5399, 5413, 5417, 5419, 5431, 5437, 5441,
  5443, 5449, 5477, 5479, 5483, 5501, 5503, 5507, 5521, 5527, 5531, 5557, 5569, 5573, 5581, 5591, 5647, 5651, 5653, 5659,
  5669, 5683, 5689, 5701, 5711, 5717, 5741, 5743, 5779, 5783, 5791, 5801, 5807, 5821, 5839, 5843, 5857, 5861, 5867, 5869,
  5879, 5881, 5897, 5903, 5923, 5939, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6089, 6091, 6101,
  6113, 6121, 6131, 6133, 6143, 6151, 6173, 6197, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6271, 6277, 6287, 6299, 6311,
  6329, 6337, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6427, 6449, 6451, 6469, 6481, 6491, 6521, 6529, 6547, 6553,
  6563, 6569, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6737, 6779, 6781,
  6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6869, 6871, 6883, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6971,
  6977, 6983, 6997, 7001, 7013, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7151, 7159, 7177, 7187, 7193,
  7207, 7211, 7213, 7229, 7243, 7247, 7283, 7297, 7307, 7309, 7321, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7457, 7459,
  7477, 7481, 7489, 7499, 7507, 7517, 7529, 7537, 7541, 7547, 7549, 7559, 7573, 7577, 7583, 7603, 7607, 7621, 7639, 7649,
  7673, 7691, 7699, 7703, 7717, 7723, 7741, 7753, 7757, 7759, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7879, 7883, 7901,
  7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8039, 8053, 8069, 8081, 8087, 8089, 8101, 8117, 8123,
  8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8297, 8311, 8317,
  8329, 8353, 8363, 8377, 8387, 8389, 8419, 8429, 8443, 8447, 8461, 8467, 8513, 8521, 8537, 8539, 8543, 8563, 8573, 8581,
  8597, 8599, 8609, 8623, 8627, 8629, 8641, 8669, 8677, 8681, 8689, 8699, 8707, 8713, 8719, 8731, 8737, 8747, 8753, 8779,
  8783, 8807, 8819, 8821, 8837, 8849, 8861, 8863, 8867, 8887, 8893, 8933, 8941, 8951, 8963, 8971, 8999, 9001, 9007, 9011,
  9013, 9029, 9041, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9161, 9173, 9181, 9187, 9209, 9221, 9227, 9239,
  9241, 9257, 9277, 9283, 9293, 9311, 9319, 9323, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421
]

private def witsGood9421 : List ℕ := [
  3, 0, 5, 1, 11, 13, 1, 5, 0, 3, 0, 1, 3, 0, 7, 3, 19, 5, 3, 29, 17, 3, 5, 0, 1, 1, 11, 3, 7, 1,
  3, 13, 5, 3, 1, 7, 3, 1, 0, 1, 0, 23, 3, 0, 1, 3, 0, 5, 3, 7, 1, 3, 1, 0, 3, 0, 7, 3, 0, 11,
  3, 0, 5, 1, 23, 1, 3, 5, 0, 3, 7, 17, 3, 19, 0, 1, 1, 5, 3, 0, 0, 3, 1, 13, 3, 0, 1, 3, 17, 1,
  3, 7, 5, 3, 0, 0, 1, 5, 1, 3, 0, 1, 1, 11, 0, 3, 29, 5, 3, 13, 23, 3, 5, 0, 3, 1, 0, 3, 0, 7,
  1, 1, 5, 3, 0, 11, 3, 1, 1, 3, 19, 0, 3, 1, 0, 3, 11, 5, 3, 1, 7, 1, 5, 31, 1, 0, 0, 3, 13, 19,
  3, 0, 5, 3, 1, 0, 3, 5, 1, 3, 0, 7, 3, 0, 29, 3, 0, 1, 3, 11, 0, 3, 5, 17, 3, 7, 0, 1, 0, 23,
  1, 0, 5, 3, 0, 0, 3, 5, 0, 1, 1, 11, 3, 1, 0, 3, 1, 5, 3, 0, 13, 3, 5, 7, 3, 31, 1, 3, 0, 0,
  3, 0, 5, 1, 0, 1, 3, 5, 0, 1, 1, 0, 3, 0, 7, 3, 13, 1, 3, 0, 0, 3, 1, 0, 1, 11, 1, 3, 7, 13,
  3, 17, 5, 3, 19, 1, 3, 5, 23, 3, 0, 1, 3, 1, 37, 3, 0, 5, 1, 1, 0, 3, 5, 19, 3, 13, 7, 3, 11, 0,
  3, 1, 1, 3, 1, 17, 3, 5, 13, 3, 7, 0, 1, 0, 1, 3, 0, 5, 3, 0, 11, 1, 5, 0, 3, 0, 0, 1, 31, 0,
  3, 7, 5, 3, 13, 1, 3, 5, 7, 3, 1, 0, 3, 1, 0, 3, 0, 5, 3, 0, 19, 1, 5, 1, 3, 0, 17, 3, 1, 1,
  3, 0, 5, 3, 11, 0, 1, 5, 29, 3, 23, 0, 3, 7, 1, 3, 0, 5, 1, 1, 7, 1, 5, 0, 3, 0, 11, 3, 19, 0,
  3, 0, 1, 3, 7, 37, 3, 1, 1, 3, 0, 7, 3, 0, 1, 1, 0, 5, 3, 0, 0, 3, 5, 0, 3, 7, 1, 3, 1, 11,
  3, 31, 5, 3, 17, 13, 3, 1, 0, 3, 11, 1, 3, 0, 0, 1, 1, 5, 3, 23, 41, 3, 5, 7, 1, 1, 0, 3, 0, 0,
  1, 13, 5, 3, 1, 29, 3, 1, 17, 3, 0, 0, 3, 11, 7, 3, 0, 1, 3, 37, 1, 3, 5, 1, 3, 17, 0, 3, 7, 0,
  3, 41, 5, 1, 29, 7, 3, 5, 0, 3, 13, 0, 1, 0, 0, 3, 1, 5, 1, 7, 0, 3, 5, 13, 3, 0, 7, 3, 23, 1,
  3, 1, 5, 3, 31, 0, 3, 5, 11, 1, 7, 19, 1, 0, 43, 3, 17, 5, 3, 1, 1, 3, 5, 0, 3, 1, 0, 3, 0, 1,
  3, 7, 1, 3, 0, 31, 3, 5, 1, 1, 0, 11, 3, 0, 23, 3, 0, 5, 3, 19, 1, 1, 5, 41, 3, 1, 0, 3, 1, 7,
  3, 29, 5, 3, 1, 0, 3, 5, 19, 3, 37, 13, 3, 7, 11, 3, 1, 1, 1, 0, 7, 1, 5, 0, 3, 11, 0, 3, 0, 0,
  1, 0, 5, 3, 7, 0, 1, 5, 0, 3, 43, 1, 3, 1, 0, 3, 19, 5, 3, 0, 13, 3, 1, 23, 3, 1, 1, 3, 11, 29,
  3, 0, 5, 1, 1, 19, 3, 5, 31, 1, 0, 0, 3, 0, 1, 3, 7, 5, 3, 0, 11, 3, 1, 1, 3, 0, 0, 1, 29, 13,
  3, 11, 5, 1, 0, 1, 3, 5, 0, 3, 0, 0, 3, 19, 7, 3, 0, 5, 1, 17, 1, 3, 1, 11, 1, 13, 41, 3, 7, 0,
  3, 1, 5, 3, 11, 7, 3, 5, 13, 3, 31, 1, 3, 1, 1, 3, 0, 5, 3, 7, 0, 3, 5, 17, 3, 1, 7, 1, 0, 0,
  1, 0, 5, 3, 13, 0, 1, 1, 37, 3, 1, 31, 3, 0, 0, 3, 0, 5, 3, 1, 0, 3, 5, 1, 3, 29, 1, 3, 0, 1,
  3, 7, 5, 3, 0, 0, 1, 5, 1, 3, 11, 23, 3, 13, 17, 3, 0, 5, 3, 1, 0, 3, 1, 0, 1, 0, 13, 1, 0, 7,
  3, 17, 1, 3, 23, 0, 3, 5, 0, 3, 0, 0, 3, 7, 0, 1, 1, 5, 3, 0, 7, 3, 5, 29, 3, 0, 19, 3, 1, 41,
  3, 0, 5, 3, 7, 1, 3, 5, 1, 3, 0, 1, 3, 0, 31, 3, 11, 5, 3, 0, 23, 3, 5, 0, 1, 7, 0, 3, 0, 1,
  3, 1, 5, 3, 19, 47, 3, 1, 11, 3, 41, 0, 3, 1, 13, 3, 7, 5, 3, 11, 1, 3, 5, 7, 1, 0, 17, 3, 1, 0,
  1, 0, 1, 1, 0, 0, 3, 5, 0, 3, 13, 11, 3, 17, 7, 3, 1, 1, 3, 0, 29, 1, 5, 13, 3, 0, 0, 3, 7, 1,
  3, 1, 5, 3, 0, 7, 3, 5, 0, 3, 1, 43, 1, 37, 11, 1, 0, 5, 3, 7, 19, 3, 5, 0, 3, 1, 7, 3, 0, 1,
  3, 0, 1, 1, 17, 0, 3, 5, 1, 3, 7, 0, 3, 0, 0, 3, 0, 5, 1, 0, 37, 1, 5, 0, 3, 0, 1, 3, 11, 0,
  3, 7, 1, 1, 1, 0, 3, 1, 7, 3, 0, 13, 3, 41, 0, 3, 0, 1, 3, 1, 11, 3, 5, 0, 3, 17, 1, 3, 0, 7,
  1, 11, 5, 3, 1, 0, 3, 5, 0, 3, 0, 0, 1, 1, 53, 1, 29, 5, 3, 1, 7, 3, 5, 11, 3, 19, 1, 3, 0, 17,
  3, 0, 5, 3, 1, 1, 3, 5, 0, 1, 0, 7, 3, 47, 19, 3, 13, 5, 3, 0, 43, 3, 1, 1, 3, 7, 11, 3, 1, 13,
  3, 0, 5, 3, 0, 1, 1, 5, 0, 3, 23, 37, 1, 0, 29, 3, 7, 5, 1, 0, 17, 1, 5, 7, 3, 13, 0, 3, 0, 11,
  3, 1, 5, 3, 0, 0, 3, 1, 13, 3, 11, 19, 3, 29, 1, 3, 41, 5, 3, 0, 1, 3, 5, 1, 3, 0, 23, 1, 7, 0,
  3, 0, 5, 3, 13, 7, 3, 1, 1, 1, 1, 17, 3, 11, 0, 3, 43, 5, 3, 7, 0, 3, 5, 1, 3, 37, 7, 3, 1, 0,
  1, 0, 5, 3, 0, 11, 1, 5, 19, 1, 1, 29, 3, 13, 0, 3, 11, 1, 3, 1, 0, 3, 5, 1, 3, 31, 13, 3, 0, 43,
  3, 7, 1, 3, 47, 23, 1, 5, 7, 3, 1, 0, 3, 0, 0, 1, 1, 5, 3, 11, 0, 3, 5, 0, 3, 1, 31, 1, 1, 7,
  3, 0, 5, 3, 0, 13, 3, 5, 0, 1, 0, 1, 3, 7, 1, 3, 53, 5, 3, 41, 7, 3, 5, 17, 1, 0, 0, 3, 0, 0,
  3, 13, 1, 1, 7, 0, 3, 1, 29, 3, 17, 7, 1, 19, 1, 3, 37, 5, 3, 0, 1, 3, 1, 0, 3, 1, 0, 3, 31, 0,
  3, 0, 5, 1, 0, 0, 3, 5, 47, 3, 13, 1, 3, 1, 17, 3, 1, 5, 1, 0, 0, 3, 5, 7, 3, 0, 0, 3, 11, 1,
  1, 1, 5, 3, 0, 0, 3, 5, 43, 3, 19, 1, 1, 0, 1, 3, 0, 5, 3, 1, 11, 3, 5, 23, 3, 1, 0, 3, 7, 19,
  3, 11, 5, 3, 1, 7, 3, 5, 1, 3, 0, 0, 3, 0, 0, 1, 23, 5, 1, 7, 59, 1, 5, 11, 3, 0, 7, 1, 13, 0,
  3, 31, 5, 3, 1, 0, 3, 5, 0, 3, 7, 13, 3, 0, 0, 3, 1, 1, 3, 0, 1, 3, 5, 0, 3, 53, 11, 3, 0, 0,
  1, 7, 5, 3, 43, 1, 3, 5, 7, 3, 0, 0, 3, 1, 37, 3, 0, 1, 3, 59, 13, 3, 5, 0, 1, 23, 1, 3, 0, 7,
  3, 0, 5, 3, 19, 0, 1, 5, 0, 1, 11, 0, 3, 1, 41, 3, 13, 5, 1, 0, 7, 3, 1, 19, 3, 0, 0, 3, 0, 1,
  3, 29, 1, 3, 7, 1, 3, 5, 0, 3, 0, 7, 3, 11, 0, 3, 47, 5, 1, 1, 61, 1, 1, 0, 3, 7, 0, 3, 37, 0,
  3, 1, 5, 3, 23, 11, 3, 5, 13, 1, 1, 53, 3, 0, 1, 1, 7, 5, 3, 0, 1, 3, 5, 7, 3, 17, 0, 1, 0, 1,
  3, 0, 5, 3, 13, 37, 3, 5, 1, 3, 1, 0, 3, 43, 7, 3, 0, 5, 1, 11, 23, 1, 5, 1, 3, 0, 1, 3, 7, 17,
  3, 1, 5, 3, 53, 7, 1, 1, 0, 3, 0, 11, 3, 13, 0, 3, 17, 5, 3, 1, 47, 3, 1, 0, 1, 0, 1, 3, 0, 0,
  3, 0, 1, 3, 0, 0, 3, 5, 31, 3, 7, 0, 3, 1, 11, 1, 59, 1, 3, 37, 17, 3, 5, 1, 3, 11, 29, 3, 1, 23,
  3, 7, 5, 3, 1, 13, 3, 5, 7, 3, 1, 1, 3, 0, 19, 3, 0, 5, 3, 0, 0, 3, 5, 1, 1, 29, 37, 3, 11, 7,
  1, 13, 5, 1, 0, 0, 3, 1, 0, 3, 31, 17, 1, 7, 13, 3, 0, 5, 3, 0, 1, 3, 5, 61, 3, 1, 1, 3, 17, 0,
  3, 1, 5, 1, 7, 0, 3, 5, 23, 3, 13, 7, 3, 0, 0, 3, 1, 1, 3, 1, 1, 3, 5, 11, 3, 7, 1, 3, 0, 1,
  3, 23, 5, 3, 11, 43, 3, 5, 0, 1, 37, 47, 1, 53, 59, 3, 7, 5, 3, 13, 0, 3, 5, 7, 3, 1, 11, 1, 1, 0,
  3, 41, 5, 3, 1, 1, 3, 5, 1, 3, 0, 0, 3, 31, 7, 3, 0, 1, 3, 0, 0, 1, 5, 17, 3, 0, 0, 3, 1, 11,
  3, 0, 5, 3, 1, 7, 1, 5, 0, 3, 11, 13, 3, 59, 31, 3, 19, 1, 3, 7, 29, 1, 5, 0, 3, 1, 7, 3, 0, 1,
  1, 43, 5, 3, 0, 19, 3, 5, 0, 3, 7, 0, 3, 1, 1, 3, 0, 5, 3, 29, 13, 3, 5, 41, 3, 0, 1, 3, 0, 53,
  1, 7, 5, 1, 0, 11, 3, 1, 1, 1, 0, 0, 3, 19, 43, 3, 11, 5, 3, 23, 0, 3, 1, 0, 3, 0, 61, 3, 0, 7,
  1, 1, 5, 3, 41, 1, 3, 5, 11, 3, 0, 1, 3, 7, 67, 3, 0, 5, 1, 11, 7, 3, 5, 1, 3, 1, 0, 3, 0, 0,
  1, 1, 1, 3, 7, 23, 3, 5, 13, 3, 19, 7, 3, 0, 1, 3, 1, 5, 3, 1, 0, 3, 5, 0, 3, 7, 17, 1, 23, 19,
  3, 0, 5, 1, 13, 0, 3, 5, 1, 1, 1, 0, 1, 17, 11, 3, 7, 5, 3, 31, 0, 3, 5, 1, 3, 11, 41, 1, 0, 0,
  3, 0, 1, 3, 1, 0, 1, 5, 0, 3, 59, 0, 3, 13, 7, 3, 1, 5, 3, 1, 31, 3, 5, 43, 3, 1, 13, 3, 7, 1,
  3, 0, 1, 3, 17, 1, 3, 5, 53, 3, 0, 0, 3, 29, 0, 1, 0, 5, 1, 7, 11, 3, 5, 47, 1, 0, 7, 3, 1, 0,
  3, 11, 5, 3, 19, 13, 1, 5, 17, 3, 7, 1, 3, 1, 0, 3, 1, 5, 3, 0, 0, 3, 5, 11, 1, 17, 0, 3, 0, 61,
  3, 7, 1, 3, 1, 0, 3, 1, 7, 3, 47, 29, 3, 37, 13, 3, 23, 5, 3, 43, 1, 1, 5, 31, 3, 0, 11, 1, 0, 7,
  3, 19, 5, 1, 0, 67, 3, 5, 1, 3, 1, 0, 3, 7, 0, 3, 1, 5, 3, 0, 1, 3, 5, 13, 3, 0, 0, 3, 0, 1,
  3, 0, 5, 3, 7, 0, 3, 5, 0, 1, 11, 7, 1, 1, 0, 3, 0, 5, 1, 13, 1, 3, 5, 0, 3, 1, 0, 3, 19, 0,
  3, 0, 5, 3, 0, 0, 1, 1, 1, 3, 1, 0, 3, 11, 47, 3, 7, 5, 3, 0, 71, 1, 5, 7, 3, 0, 1, 3, 13, 1,
  3, 61, 5, 3, 1, 11, 3, 1, 0, 3, 0, 1, 3, 0, 7, 1, 11, 1, 3, 0, 0, 3, 1, 0, 3, 19, 0, 3, 7, 0,
  1, 47, 5, 3, 1, 7, 3, 5, 11, 3, 53, 37, 1, 1, 19, 1, 0, 5, 3, 7, 13, 3, 5, 1, 1, 0, 1, 3, 31, 0,
  3, 71, 5, 3, 0, 29, 3, 5, 1, 1, 7, 11, 1, 1, 0, 3, 13, 5, 3, 17, 23, 3, 1, 0, 3, 0, 0, 3, 0, 13,
  3, 1, 5, 3, 29, 1, 3, 5, 7, 3, 0, 1, 3, 23, 1, 3, 0, 5, 1, 0, 1, 3, 5, 17, 1, 11, 67, 3, 0, 7,
  3, 1, 5, 3, 0, 47, 3, 5, 13, 1, 17, 0, 3, 7, 1, 1, 0, 1, 3, 19, 7, 3, 5, 0, 3, 0, 53, 1, 1, 23,
  3, 31, 5, 3, 7, 41, 3, 5, 19, 3, 1, 7, 3, 0, 17, 3, 1, 1, 3, 0, 11, 3, 5, 1, 3, 7, 0, 3, 0, 0,
  3, 11, 5, 1, 61, 0, 1, 5, 0, 3, 0, 0, 3, 13, 0, 1, 7, 1, 3, 1, 43, 3, 5, 7, 3, 1, 1, 3, 0, 0,
  3, 0, 1, 3, 11, 17, 3, 5, 23, 3, 0, 0, 3, 0, 1, 1, 37, 5, 1, 1, 0, 3, 5, 0, 3, 0, 11, 3, 1, 29,
  3, 23, 1, 1, 31, 7, 3, 5, 0, 3, 67, 1, 1, 19, 0, 3, 0, 5, 3, 1, 0, 3, 1, 37, 1, 0, 7, 3, 29, 11,
  3, 13, 5, 3, 71, 1, 3, 1, 41, 3, 7, 1, 3, 17, 13, 3, 43, 5, 3, 1, 1, 3, 5, 0, 3, 0, 0, 3, 1, 0,
  1, 7, 5, 1, 0, 53, 3, 5, 7, 3, 13, 0, 3, 11, 0, 3, 1, 5, 3, 1, 0, 1, 5, 13, 3, 0, 29, 3, 0, 1,
  3, 59, 5, 3, 17, 11, 1, 5, 1, 3, 0, 0, 1, 7, 1, 3, 11, 5, 3, 13, 7, 3, 1, 73, 3, 1, 23, 1, 53, 0,
  3, 0, 5, 3, 7, 0, 3, 1, 1, 3, 0, 7, 3, 0, 37, 3, 1, 5, 3, 11, 0, 1, 5, 1, 3, 7, 19, 3, 13, 0,
  1, 0, 5, 3, 1, 1, 3, 5, 0, 3, 0, 11, 3, 0, 0, 3, 7, 1, 3, 0, 0, 3, 5, 1, 1, 43, 71, 3, 0, 17,
  1, 0, 5, 3, 19, 23, 3, 5, 61, 3, 1, 0, 3, 1, 7, 3, 1, 5, 3, 0, 13, 3, 5, 19, 3, 1, 1, 3, 7, 59,
  3, 67, 1, 3, 47, 7, 3, 5, 43, 1, 0, 31, 3, 0, 53, 3, 13, 5, 3, 7, 17, 1, 1, 0, 3, 0, 1, 1, 11, 13,
  3, 19, 1, 3, 0, 1, 3, 5, 0, 3, 1, 0, 3, 0, 23, 3, 0, 5, 1, 73, 11, 3, 5, 0, 3, 1, 0, 1, 59, 1,
  3, 1, 5, 3, 0, 0, 3, 5, 7, 3, 0, 17, 3, 31, 1, 3, 0, 5, 1, 29, 0, 3, 5, 11, 3, 0, 0, 1, 1, 7,
  3, 0, 5, 3, 11, 0, 3, 1, 47, 3, 1, 1, 3, 7, 31, 3, 0, 5, 3, 37, 7, 3, 5, 1, 3, 41, 1, 3, 0, 1,
  3, 1, 5, 3, 1, 0, 1, 5, 0, 3, 0, 7, 3, 13, 0, 1, 23, 5, 3, 1, 79, 3, 5, 0, 3, 7, 13, 1, 0, 11,
  1, 0, 1, 3, 1, 0, 3, 5, 0, 3, 11, 61, 3, 0, 19, 1, 7, 5, 1, 0, 1, 3, 5, 1, 3, 0, 59, 3, 1, 71,
  3, 1, 5, 3, 0, 13, 3, 5, 0, 3, 17, 1, 1, 1, 7, 3, 0, 5, 3, 0, 0, 3, 5, 0, 1, 23, 0, 3, 7, 0,
  3, 1, 1, 3, 0, 1, 1, 1, 0, 3, 37, 19, 3, 43, 13, 3, 11, 5, 3, 7, 1, 3, 5, 0, 3, 59, 7, 3, 41, 1,
  3, 17, 5, 1, 0, 0, 3, 5, 11, 1, 7, 23, 3, 29, 0, 3, 1, 5, 3, 11, 0, 3, 1, 13, 3, 0, 43, 3, 1, 1,
  3, 7, 5, 3, 1, 17, 3, 5, 7, 3, 0, 11, 1, 61, 0, 1, 47, 1, 3, 13, 31, 3, 5, 0, 3, 1, 0, 3, 79, 7,
  3, 0, 5, 3, 0, 1, 1, 5, 1, 1, 0, 29, 3, 7, 11, 3, 19, 5, 3, 0, 7, 1, 5, 0, 3, 1, 17, 3, 13, 0,
  3, 1, 5, 3, 1, 19, 1, 5, 0, 3, 29, 7, 3, 17, 1, 3, 0, 1, 3, 0, 0, 3, 5, 59, 1, 7, 1, 3, 11, 0,
  1, 41, 5, 1, 0, 0, 3, 1, 37, 3, 0, 0, 3, 1, 0, 3, 7, 1, 3, 0, 11, 3, 1, 7, 3, 53, 1, 3, 0, 23,
  3, 11, 5, 3, 17, 43, 3, 5, 1, 1, 1, 1, 3, 1, 7, 3, 13, 5, 3, 0, 0, 3, 1, 11, 3, 0, 0, 3, 7, 13,
  1, 0, 5, 1, 11, 1, 3, 5, 17, 1, 19, 0, 3, 0, 0, 3, 0, 5, 1, 1, 0, 3, 5, 41, 3, 13, 1, 3, 0, 19,
  1, 1, 5, 3, 0, 0, 3, 5, 1, 3, 1, 0, 3, 71, 1, 3, 61, 5, 3, 1, 67, 3, 5, 0, 3, 0, 31, 1, 0, 11,
  3, 7, 5, 3, 13, 29, 3, 5, 7, 3, 1, 1, 1, 0, 0, 3, 1, 1, 3, 0, 0, 3, 5, 1, 3, 0, 19, 3, 0, 7,
  3, 0, 5, 3, 29, 1, 1, 5, 0, 3, 0, 47, 1, 7, 43, 3, 0, 5, 3, 1, 7, 3, 5, 0, 1, 79, 13, 3, 1, 0,
  3, 0, 1, 3, 1, 11, 3, 5, 0, 3, 23, 7, 3, 1, 0, 1, 11, 5, 3, 0, 73, 1, 5, 19, 3, 7, 41, 3, 1, 31,
  3, 0, 1, 3, 0, 13, 3, 5, 11, 3, 0, 1, 3, 0, 1, 3, 7, 5, 3, 11, 37, 1, 5, 7, 1, 0, 23, 3, 17, 0,
  3, 13, 5, 3, 67, 71, 3, 1, 0, 3, 1, 11, 3, 0, 7, 1, 0, 5, 3, 23, 1, 3, 5, 0, 3, 0, 0, 3, 7, 1,
  1, 31, 5, 1, 0, 7, 3, 5, 1, 3, 13, 0, 3, 0, 11, 3, 1, 5, 1, 7, 53, 3, 5, 1, 3, 11, 7, 3, 19, 1,
  3, 0, 5, 3, 37, 23, 3, 1, 0, 3, 7, 67, 1, 0, 0, 3, 1, 1, 3, 13, 0, 3, 5, 17, 3, 1, 1, 3, 11, 41,
  3, 7, 5, 3, 0, 0, 3, 5, 1, 1, 17, 37, 3, 53, 0, 1, 73, 5, 1, 47, 11, 1, 5, 83, 3, 19, 0, 3, 13, 7,
  3, 11, 1, 3, 1, 0, 3, 5, 0, 3, 41, 13, 1, 7, 17, 3, 0, 1, 3, 1, 7, 3, 5, 1, 3, 1, 29, 3, 0, 0,
  1, 17, 5, 3, 7, 31, 3, 5, 0, 3, 0, 7, 1, 1, 0, 3, 59, 5, 1, 0, 1, 3, 5, 0, 3, 7, 1, 3, 0, 1,
  3, 1, 5, 3, 0, 17, 3, 5, 0, 1, 0, 1, 3, 0, 0, 3, 7, 5, 3, 0, 1, 1, 1, 7, 3, 67, 0, 3, 0, 11,
  3, 0, 5, 3, 1, 1, 3, 5, 71, 1, 11, 0, 3, 0, 7, 3, 1, 5, 1, 19, 0, 3, 1, 29, 3, 13, 17, 1, 1, 0,
  3, 1, 5, 3, 0, 7, 3, 5, 13, 3, 47, 79, 3, 11, 1, 3, 0, 1, 3, 7, 1, 3, 5, 1, 3, 0, 7, 1, 43, 0,
  3, 0, 5, 1, 13, 11, 1, 5, 0, 3, 1, 0, 3, 1, 59, 3, 11, 5, 3, 71, 0, 3, 5, 1, 1, 1, 0, 3, 0, 0,
  3, 7, 5, 3, 17, 19, 1, 5, 7, 3, 31, 43, 3, 13, 1, 3, 0, 5, 3, 1, 1, 3, 5, 37, 3, 1, 13, 3, 0, 1,
  3, 0, 1, 1, 0, 41, 3, 5, 17, 3, 0, 11, 3, 7, 47, 1, 0, 5, 3, 29, 7, 3, 1, 0, 3, 17, 1, 3, 1, 0,
  3, 0, 5, 3, 7, 13, 3, 1, 53, 3, 0, 1, 3, 0, 11, 1, 41, 5, 3, 0, 89, 3, 5, 0, 1, 7, 0, 1, 0, 17,
  1, 13, 5, 3, 0, 0, 3, 1, 1, 3, 19, 0, 3, 31, 13, 3, 7, 5, 3, 1, 1, 3, 5, 7, 1, 61, 0, 3, 1, 19,
  3, 1, 5, 1, 0, 0, 3, 5, 1, 3, 13, 71, 3, 23, 7, 3, 1, 5, 3, 0, 11, 3, 5, 13, 1, 83, 0, 1, 7, 1,
  3, 11, 5, 3, 0, 7, 3, 5, 41, 3, 0, 1, 1, 0, 0, 3, 1, 1, 3, 7, 0, 3, 5, 11, 3, 1, 7, 3, 0, 23,
  1, 0, 5, 3, 11, 1, 3, 5, 1, 3, 1, 17, 3, 0, 29, 3, 31, 5, 3, 41, 0, 1, 5, 0, 1, 0, 11, 3, 1, 0,
  3, 1, 5, 1, 1, 0, 3, 5, 7, 3, 59, 13, 3, 1, 0, 3, 43, 1, 3, 0, 0, 3, 5, 19, 3, 0, 1, 3, 0, 7,
  1, 0, 1, 3, 73, 37, 3, 5, 23, 3, 11, 0, 3, 1, 0, 1, 0, 5, 3, 1, 7, 1, 5, 0, 3, 0, 1, 3, 0, 43,
  3, 19, 5, 1, 7, 0, 3, 5, 0, 1, 1, 7, 1, 11, 0, 3, 13, 5, 3, 31, 19, 3, 1, 17, 3, 7, 0, 3, 61, 1,
  3, 0, 1, 3, 1, 1, 3, 5, 0, 3, 17, 83, 3, 0, 0, 3, 7, 5, 1, 37, 31, 3, 5, 7, 3, 13, 47, 3, 1, 0,
  3, 1, 5, 3, 0, 1, 3, 1, 11, 3, 23, 0, 3, 0, 1, 3, 79, 5, 3, 1, 0, 1, 5, 0, 3, 43, 1, 1, 7, 61,
  3, 17, 5, 3, 13, 7, 1, 5, 29, 3, 1, 11, 3, 47, 1, 1, 0, 5, 3, 7, 0, 3, 5, 1, 3, 19, 7, 3, 0, 0,
  3, 0, 5, 3, 1, 17, 1, 1, 43, 3, 7, 0, 3, 13, 11, 3, 0, 5, 3, 1, 0, 3, 5, 1, 3, 11, 13, 3, 0, 0,
  1, 7, 1, 3, 0, 79, 3, 5, 1, 3, 37, 0, 1, 0, 0, 1, 89, 5, 3, 53, 0, 3, 5, 1, 3, 41, 17, 3, 1, 7,
  3, 1, 5, 3, 0, 13, 3, 5, 0, 1, 0, 1, 3, 7, 0, 3, 1, 5, 3, 0, 1, 3, 5, 0, 1, 31, 0, 3, 23, 0,
  3, 11, 5, 3, 7, 0, 3, 1, 0, 1, 1, 7, 3, 0, 13, 3, 0, 5, 3, 19, 1, 3, 5, 11, 3, 7, 31, 3, 1, 0,
  3, 0, 1, 1, 11, 59, 3, 5, 19, 3, 13, 1, 3, 0, 23, 3, 1, 1, 3, 0, 0, 3, 5, 7, 3, 1, 11, 1, 0, 1,
  3, 37, 5, 3, 0, 53, 1, 5, 17, 3, 0, 0, 1, 0, 7, 3, 19, 5, 1, 13, 83, 3, 5, 0, 3, 1, 0, 3, 7, 11,
  3, 29, 5, 3, 59, 7, 3, 5, 1, 3, 11, 1, 3, 1, 1, 3, 0, 5, 3, 7, 0, 1, 5, 23, 3, 0, 7, 3, 13, 17,
  3, 0, 5, 1, 1, 0, 3, 5, 47, 3, 7, 13, 3, 11, 1, 3, 17, 1, 3, 0, 0, 3, 1, 0, 3, 0, 0, 1, 71, 29,
  1, 1, 5, 3, 0, 11, 3, 5, 7, 3, 0, 1, 3, 1, 0, 1, 11, 5, 3, 0, 1, 3, 5, 0, 3, 47, 1, 3, 29, 7,
  1, 31, 5, 3, 61, 0, 3, 5, 11, 1, 19, 0, 3, 1, 0, 3, 1, 5, 1, 1, 7, 3, 1, 0, 3, 23, 0, 3, 0, 13,
  3, 41, 5, 3, 7, 1, 1, 5, 1, 3, 0, 7, 3, 89, 53, 3, 0, 1, 1, 67, 0, 3, 5, 0, 3, 7, 29, 1, 17, 1,
  3, 1, 5, 3, 0, 1, 3, 5, 13, 3, 0, 23, 3, 0, 1, 3, 1, 5, 1, 0, 0, 3, 1, 7, 3, 11, 19, 1, 0, 47,
  3, 59, 5, 3, 13, 1, 3, 5, 0, 3, 1, 0, 3, 37, 7, 1, 0, 5, 3, 1, 71, 3, 1, 1, 1, 0, 67, 3, 7, 0,
  3, 0, 5, 3, 19, 7, 1, 5, 1, 3, 0, 0, 3, 1, 0, 3, 47, 5, 3, 1, 1, 3, 5, 17, 3, 0, 7, 3, 0, 83,
  3, 1, 1, 3, 41, 0, 3, 5, 0, 1, 7, 0, 3, 23, 97, 1, 0, 5, 3, 0, 0
]

private lemma allPrimes1641_sorted : isSorted allPrimes1641 = true := by decide +kernel
private lemma allPrimes1641_cover : checkPrimeCover 861 allPrimes1641 witsAll1641 = true := by
  decide +kernel
private lemma witsAll1641_len : witsAll1641.length = 391 := by decide +kernel

private lemma goodPrimes9421_sorted : isSorted goodPrimes9421 = true := by decide +kernel
private lemma goodPrimes9421_cover : checkGoodPrimeCover 861 goodPrimes9421 witsGood9421 = true := by
  decide +kernel
private lemma witsGood9421_len : witsGood9421.length = 4281 := by decide +kernel

-- Early-exit checkers over sorted prime lists
private def checkQ111 (p d1 sp : ℕ) : List ℕ → Bool
  | [] => true
  | q :: rest =>
    if 2 * sp ≤ d1 * q then true
    else if d1 * q ≤ sp || q < p + 2 then checkQ111 p d1 sp rest
    else ((sp * (q + 1) - 1) % (d1 * q - sp) != 0) && checkQ111 p d1 sp rest

private lemma checkQ111_sound {p d1 sp q : ℕ} {qs : List ℕ}
    (hchk : checkQ111 p d1 sp qs = true) (hsort : isSorted qs = true)
    (hq_mem : q ∈ qs) (hqlt : p + 2 ≤ q) (hlo : sp < d1 * q) (hhi : d1 * q < 2 * sp) :
    (sp * (q + 1) - 1) % (d1 * q - sp) ≠ 0 := by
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
        · exact hchk.1
        · exact ih hchk.2 (isSorted_tail hsort) hq_rest

private def checkPShard111 (Mp Sp pLo pHi : ℕ) (ps qs : List ℕ) : Bool :=
  ps.all fun p =>
    if p < pLo || pHi < p then true
    else
      let sp := Sp * (p + 1)
      let d1 := Mp * p - sp
      checkQ111 p d1 sp qs

private lemma checkPShard111_sound {Mp Sp pLo pHi p q : ℕ} {ps qs : List ℕ}
    (hchk : checkPShard111 Mp Sp pLo pHi ps qs = true) (hsort : isSorted qs = true)
    (hp_mem : p ∈ ps) (hq_mem : q ∈ qs)
    (hplo : pLo ≤ p) (hphi : p ≤ pHi) (hqlt : p + 2 ≤ q)
    (hlo : Sp * (p + 1) < (Mp * p - Sp * (p + 1)) * q)
    (hhi : (Mp * p - Sp * (p + 1)) * q < 2 * (Sp * (p + 1))) :
    (Sp * (p + 1) * (q + 1) - 1) % ((Mp * p - Sp * (p + 1)) * q - Sp * (p + 1)) ≠ 0 := by
  have h1 := List.all_eq_true.mp hchk p hp_mem
  have hnot : (decide (p < pLo) || decide (pHi < p)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [hnot, Bool.false_eq_true, ↓reduceIte] at h1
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
      (D * (r0 * r0) + 1 != sm * r0 + sm) && checkQ112 p d1 sp rest

private lemma checkQ112_sound {p d1 sp q : ℕ} {qs : List ℕ}
    (hchk : checkQ112 p d1 sp qs = true) (hsort : isSorted qs = true)
    (hq_mem : q ∈ qs) (hqlt : p + 2 ≤ q) (hlo : sp < d1 * q) (hhi : d1 * q < 2 * sp) :
    let sm := sp * (q + 1)
    let D := d1 * q - sp
    let r0 := sm / D + 1
    D * (r0 * r0) + 1 ≠ sm * r0 + sm := by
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
        · exact hchk.1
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
    D * (r0 * r0) + 1 ≠ sm * r0 + sm := by
  have h1 := List.all_eq_true.mp hchk p hp_mem
  have hnot : ¬ (pHi < p) := by omega
  simp only [hnot, ↓reduceIte] at h1
  exact checkQ112_sound h1 hsort hq_mem hqlt hlo hhi

private def checkQ121 (Mp p d1 sp : ℕ) : List ℕ → Bool
  | [] => true
  | q :: rest =>
    if 1727 * sp ≤ 863 * d1 * q then true
    else if q < p + 2 then checkQ121 Mp p d1 sp rest
    else
      let sm := sp * (q * q + q + 1)
      let mv := Mp * p * (q * q)
      if mv ≤ sm then checkQ121 Mp p d1 sp rest
      else ((sm - 1) % (mv - sm) != 0) && checkQ121 Mp p d1 sp rest

private lemma checkQ121_sound {Mp p d1 sp q : ℕ} {qs : List ℕ}
    (hchk : checkQ121 Mp p d1 sp qs = true) (hsort : isSorted qs = true)
    (hq_mem : q ∈ qs) (hqlt : p + 2 ≤ q)
    (hdef : sp * (q * q + q + 1) < Mp * p * (q * q))
    (hhi : 863 * d1 * q < 1727 * sp) :
    (sp * (q * q + q + 1) - 1) % (Mp * p * (q * q) - sp * (q * q + q + 1)) ≠ 0 := by
  induction qs with
  | nil => simp at hq_mem
  | cons q0 rest ih =>
    simp only [checkQ121] at hchk
    by_cases hstop : 1727 * sp ≤ 863 * d1 * q0
    · rcases List.mem_cons.mp hq_mem with rfl | hq_rest
      · omega
      · have hlt : q0 < q := isSorted_head_lt hsort hq_rest
        have : 863 * d1 * q0 ≤ 863 * d1 * q := Nat.mul_le_mul_left (863 * d1) (le_of_lt hlt)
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
          · exact hchk.1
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
    (hhi : 863 * (Mp * p - Sp * (p + 1)) * q < 1727 * (Sp * (p + 1))) :
    (Sp * (p + 1) * (q * q + q + 1) - 1) % (Mp * p * (q * q) - Sp * (p + 1) * (q * q + q + 1)) ≠ 0 := by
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
      ((Mp * (p * p) - Sp * (p * p + p + 1)) * q - Sp * (p * p + p + 1)) ≠ 0 := by
  have h1 := List.all_eq_true.mp hchk p hp_mem
  have hnot : ¬ (pHi < p) := by omega
  simp only [hnot, ↓reduceIte] at h1
  exact checkQ111_sound h1 hsort hq_mem hqlt hlo hhi

-- Sharded decide +kernel certificates for the 3 surviving (e31, e47) bases:
-- (1,1): M' = 8277217, S' = 8257536
-- (1,2): M' = 389029199, S' = 388276224
-- (2,1): M' = 256593727, S' = 256241664

private lemma chk_11_111 :
    checkPShard111 8277217 8257536 861 1257 goodPrimes9421 goodPrimes9421 = true := by
  decide +kernel

private lemma chk_11_112 :
    checkP112 8277217 8257536 1257 allPrimes1641 allPrimes1641 = true := by
  decide +kernel

private lemma chk_11_121 :
    checkP121 8277217 8257536 1257 allPrimes1641 allPrimes1641 = true := by
  decide +kernel

private lemma chk_11_211 :
    checkP211 8277217 8257536 1257 allPrimes1641 allPrimes1641 = true := by
  decide +kernel

private lemma chk_12_111_s1 :
    checkPShard111 389029199 388276224 861 1061 goodPrimes9421 goodPrimes9421 = true := by
  decide +kernel

private lemma chk_12_111_s2 :
    checkPShard111 389029199 388276224 1062 1545 goodPrimes9421 goodPrimes9421 = true := by
  decide +kernel

private lemma chk_21_111_s1 :
    checkPShard111 256593727 256241664 861 953 goodPrimes9421 goodPrimes9421 = true := by
  decide +kernel

private lemma chk_21_111_s2 :
    checkPShard111 256593727 256241664 954 1069 goodPrimes9421 goodPrimes9421 = true := by
  decide +kernel

private lemma chk_21_111_s3 :
    checkPShard111 256593727 256241664 1070 1217 goodPrimes9421 goodPrimes9421 = true := by
  decide +kernel

private lemma chk_21_111_s4 :
    checkPShard111 256593727 256241664 1218 1381 goodPrimes9421 goodPrimes9421 = true := by
  decide +kernel

private lemma chk_21_111_s5 :
    checkPShard111 256593727 256241664 1382 1601 goodPrimes9421 goodPrimes9421 = true := by
  decide +kernel

private lemma chk_21_111_s6 :
    checkPShard111 256593727 256241664 1602 2181 goodPrimes9421 goodPrimes9421 = true := by
  decide +kernel

/- ### 5. Algebraic helper lemmas to close each `(M', S', a, b, c)` case -/

private lemma close_r1_div30 {mv sm r : ℕ}
    (hdef : sm < mv) (hsm1 : 1 ≤ sm)
    (heq : sm * (r + 1) = mv * r + 1)
    (hndiv : (sm - 1) % (mv - sm) ≠ 0) : False := by
  have hmul : (mv - sm) * r = sm - 1 := by
    zify [le_of_lt hdef, hsm1] at heq ⊢
    linarith
  exact hndiv (by rw [← hmul, Nat.mul_mod_right])

private lemma close_r2_div30 {mv sm r : ℕ}
    (hsm1 : 1 < sm) (hdef : sm < mv)
    (heq : sm * (r * r + r + 1) = mv * (r * r) + 1)
    (hneq :
      let D := mv - sm
      let r0 := sm / D + 1
      D * (r0 * r0) + 1 ≠ sm * r0 + sm) : False := by
  set D := mv - sm
  have hD_pos : 0 < D := by omega
  have hquad : D * (r * r) + 1 = sm * r + sm := by
    have h1 : (D + sm) * (r * r) + 1 = sm * (r * r + r + 1) := by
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
    have hprod_eq : r * (D * r - sm) = sm - 1 := by
      zify [le_of_lt hDr_gt, le_of_lt hsm1] at hquad ⊢
      nlinarith
    omega
  have hr_eq : r = r0 := by omega
  subst hr_eq
  exact hneq hquad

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

private lemma q_hi_from_b2_r1 {mv_p sp q : ℕ} (hsp_lt : sp < mv_p) (hq863 : 863 ≤ q)
    (hab : mv_p * (q * q) * (q + 2) < sp * (q * q + q + 1) * (q + 3)) :
    863 * (mv_p - sp) * q < 1727 * sp := by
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
  have h3 : (863 * d1 * q) * q < (1727 * sp) * q := by nlinarith
  exact Nat.lt_of_mul_lt_mul_right h3

/- ### 6. Modular helper lemmas for each surviving `(e31, e47, a, b, c)` case -/

private lemma div30_eq {A B : ℕ} (h : 30 * A = 30 * B + 30) : A = B + 1 := by omega
private lemma div30_lt {A B : ℕ} (h : 30 * A < 30 * B) : A < B := by omega

private lemma close_11_111 {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp_odd : Odd p) (hq_odd : Odd q)
    (hp861 : 861 ≤ p) (hqlt : p + 2 ≤ q) (hrlt : q + 2 ≤ r)
    (hm_def_gen : 247726080 * (p + 1) * (q + 1) < 2 * (124158255 * p * q))
    (heq_main : 247726080 * (p + 1) * (q + 1) * (r + 1) = 2 * (124158255 * p * q * r) + 30) : False := by
  have heq30 : 8257536 * (p + 1) * (q + 1) * (r + 1) = 8277217 * p * q * r + 1 :=
    div30_eq (by linarith [heq_main])
  have hdef30 : 8257536 * (p + 1) * (q + 1) < 8277217 * p * q :=
    div30_lt (by linarith [hm_def_gen])
  have hab_r : 8277217 * p * q * (q + 2) < 8257536 * (p + 1) * (q + 1) * (q + 3) :=
    ub_r1 hrlt (by omega) (by linarith [heq30])
  have hab_p : 8277217 * p * (p + 2) * (p + 4) < 8257536 * (p + 1) * (p + 3) * (p + 5) := by
    have h1 : (q + 1) * (p + 2) ≤ (p + 3) * q := frac_mono_1 hqlt
    have h2 : (q + 3) * (p + 4) ≤ (p + 5) * (q + 2) := frac_mono_1 (by omega)
    have hmul : 8277217 * p * (p + 2) * (p + 4) * (q * (q + 2)) <
        8257536 * (p + 1) * (p + 3) * (p + 5) * (q * (q + 2)) := by
      calc 8277217 * p * (p + 2) * (p + 4) * (q * (q + 2))
          = (8277217 * p * q * (q + 2)) * ((p + 2) * (p + 4)) := by ring
        _ < (8257536 * (p + 1) * (q + 1) * (q + 3)) * ((p + 2) * (p + 4)) :=
            Nat.mul_lt_mul_of_pos_right hab_r (by positivity)
        _ = 8257536 * (p + 1) * (((q + 1) * (p + 2)) * ((q + 3) * (p + 4))) := by ring
        _ ≤ 8257536 * (p + 1) * (((p + 3) * q) * ((p + 5) * (q + 2))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
        _ = 8257536 * (p + 1) * (p + 3) * (p + 5) * (q * (q + 2)) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hp_le : p ≤ 1257 := by
    by_contra h
    have hge : 1259 ≤ p := by rcases hp_odd with ⟨m, rfl⟩; omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
    have hid : 8277217 * (1259 + k) * (1259 + k + 2) * (1259 + k + 4) =
        8257536 * (1259 + k + 1) * (1259 + k + 3) * (1259 + k + 5) +
        (40454174049 + 31384145495 * k + 49680615 * k ^ 2 + 19681 * k ^ 3) := by ring
    have hle : 8257536 * (1259 + k + 1) * (1259 + k + 3) * (1259 + k + 5) ≤
        8277217 * (1259 + k) * (1259 + k + 2) * (1259 + k + 4) := by
      rw [hid]; exact Nat.le_add_right _ _
    exact absurd hle (not_le_of_gt hab_p)
  have hsp_lt : 8257536 * (p + 1) < 8277217 * p := by linarith [hp861]
  have hq_lo : 8257536 * (p + 1) < (8277217 * p - 8257536 * (p + 1)) * q := by
    zify [le_of_lt hsp_lt] at hdef30 ⊢; nlinarith
  have hq_hi : (8277217 * p - 8257536 * (p + 1)) * q < 2 * (8257536 * (p + 1)) :=
    q_hi_from_r1 hsp_lt hab_r
  have hq_le : q < 9423 := by
    by_contra h
    have h1639 : 1639 ≤ q := by omega
    have h1 : (8277217 * p - 8257536 * (p + 1)) * 1639 ≤
        (8277217 * p - 8257536 * (p + 1)) * q := Nat.mul_le_mul_left _ h1639
    omega
  have ⟨hgp, hgq⟩ := goodP_of_reduced (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) heq30
  have hp_mem : p ∈ goodPrimes9421 :=
    checkGoodPrimeCover_sound goodPrimes9421_cover hp hp_odd hgp rfl hp861
      (by rw [witsGood9421_len]; omega)
  have hq_mem : q ∈ goodPrimes9421 :=
    checkGoodPrimeCover_sound goodPrimes9421_cover hq hq_odd hgq rfl (by omega)
      (by rw [witsGood9421_len]; omega)
  have hndiv := checkPShard111_sound chk_11_111 goodPrimes9421_sorted hp_mem hq_mem hp861 hp_le hqlt hq_lo hq_hi
  have hD_eq : (8277217 * p - 8257536 * (p + 1)) * q - 8257536 * (p + 1) =
      8277217 * p * q - 8257536 * (p + 1) * (q + 1) := by
    zify [le_of_lt hsp_lt, le_of_lt hq_lo, le_of_lt hdef30]; ring
  rw [hD_eq] at hndiv
  exact close_r1_div30 (r := r) hdef30
    (Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)))
    heq30 hndiv

private lemma close_11_112 {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp_odd : Odd p) (hq_odd : Odd q)
    (hp861 : 861 ≤ p) (hqlt : p + 2 ≤ q) (hrlt : q + 2 ≤ r)
    (hm_def_gen : 247726080 * (p + 1) * (q + 1) < 2 * (124158255 * p * q))
    (heq_main : 247726080 * (p + 1) * (q + 1) * (r * r + r + 1) = 2 * (124158255 * p * q * (r * r)) + 30) : False := by
  have heq30 : 8257536 * (p + 1) * (q + 1) * (r * r + r + 1) = 8277217 * p * q * (r * r) + 1 :=
    div30_eq (by linarith [heq_main])
  have hdef30 : 8257536 * (p + 1) * (q + 1) < 8277217 * p * q :=
    div30_lt (by linarith [hm_def_gen])
  have hab_r : 8277217 * p * q * ((q + 2) * (q + 2)) <
      8257536 * (p + 1) * (q + 1) * ((q + 2) * (q + 2) + (q + 2) + 1) :=
    ub_r2 hrlt (by omega) (by linarith [heq30])
  have hab_p : 8277217 * p * (p + 2) * ((p + 4) * (p + 4)) <
      8257536 * (p + 1) * (p + 3) * ((p + 4) * (p + 4) + (p + 4) + 1) := by
    have h1 : (q + 1) * (p + 2) ≤ (p + 3) * q := frac_mono_1 hqlt
    have h2 : ((q + 2) * (q + 2) + (q + 2) + 1) * ((p + 4) * (p + 4)) ≤
        ((p + 4) * (p + 4) + (p + 4) + 1) * ((q + 2) * (q + 2)) := frac_mono_2 (by omega)
    have hmul : 8277217 * p * (p + 2) * ((p + 4) * (p + 4)) * (q * ((q + 2) * (q + 2))) <
        8257536 * (p + 1) * (p + 3) * ((p + 4) * (p + 4) + (p + 4) + 1) * (q * ((q + 2) * (q + 2))) := by
      calc 8277217 * p * (p + 2) * ((p + 4) * (p + 4)) * (q * ((q + 2) * (q + 2)))
          = (8277217 * p * q * ((q + 2) * (q + 2))) * ((p + 2) * ((p + 4) * (p + 4))) := by ring
        _ < (8257536 * (p + 1) * (q + 1) * ((q + 2) * (q + 2) + (q + 2) + 1)) *
              ((p + 2) * ((p + 4) * (p + 4))) :=
            Nat.mul_lt_mul_of_pos_right hab_r (by positivity)
        _ = 8257536 * (p + 1) * (((q + 1) * (p + 2)) *
              (((q + 2) * (q + 2) + (q + 2) + 1) * ((p + 4) * (p + 4)))) := by ring
        _ ≤ 8257536 * (p + 1) * (((p + 3) * q) *
              (((p + 4) * (p + 4) + (p + 4) + 1) * ((q + 2) * (q + 2)))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
        _ = 8257536 * (p + 1) * (p + 3) * ((p + 4) * (p + 4) + (p + 4) + 1) *
              (q * ((q + 2) * (q + 2))) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hp_le : p ≤ 1257 := by
    by_contra h
    have hge : 1259 ≤ p := by rcases hp_odd with ⟨m, rfl⟩; omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
    have hid : 8277217 * (1259 + k) * (1259 + k + 2) * ((1259 + k + 4) * (1259 + k + 4)) =
        8257536 * (1259 + k + 1) * (1259 + k + 3) * ((1259 + k + 4) * (1259 + k + 4) + (1259 + k + 4) + 1) +
        (37963148679567 + 39657804428442 * k + 94122504704 * k ^ 2 + 74537718 * k ^ 3 + 19681 * k ^ 4) := by ring
    have hle : 8257536 * (1259 + k + 1) * (1259 + k + 3) *
          ((1259 + k + 4) * (1259 + k + 4) + (1259 + k + 4) + 1) ≤
        8277217 * (1259 + k) * (1259 + k + 2) * ((1259 + k + 4) * (1259 + k + 4)) := by
      rw [hid]; exact Nat.le_add_right _ _
    exact absurd hle (not_le_of_gt hab_p)
  have hsp_lt : 8257536 * (p + 1) < 8277217 * p := by linarith [hp861]
  have hq_lo : 8257536 * (p + 1) < (8277217 * p - 8257536 * (p + 1)) * q := by
    zify [le_of_lt hsp_lt] at hdef30 ⊢; nlinarith
  have hq_hi : (8277217 * p - 8257536 * (p + 1)) * q < 2 * (8257536 * (p + 1)) :=
    q_hi_from_r2 hsp_lt hab_r
  have hq_le : q < 1643 := by
    by_contra h
    have h1639 : 1639 ≤ q := by omega
    have h1 : (8277217 * p - 8257536 * (p + 1)) * 1639 ≤
        (8277217 * p - 8257536 * (p + 1)) * q := Nat.mul_le_mul_left _ h1639
    omega
  have hp_mem : p ∈ allPrimes1641 :=
    checkPrimeCover_sound allPrimes1641_cover hp hp_odd rfl hp861
      (by rw [witsAll1641_len]; omega)
  have hq_mem : q ∈ allPrimes1641 :=
    checkPrimeCover_sound allPrimes1641_cover hq hq_odd rfl (by omega)
      (by rw [witsAll1641_len]; omega)
  have hneq := checkP112_sound chk_11_112 allPrimes1641_sorted hp_mem hq_mem hp_le hqlt hq_lo hq_hi
  have hD_eq : (8277217 * p - 8257536 * (p + 1)) * q - 8257536 * (p + 1) =
      8277217 * p * q - 8257536 * (p + 1) * (q + 1) := by
    zify [le_of_lt hsp_lt, le_of_lt hq_lo, le_of_lt hdef30]; ring
  dsimp only at hneq
  rw [hD_eq] at hneq
  have hsm_gt1 : 1 < 8257536 * (p + 1) * (q + 1) := by nlinarith
  exact close_r2_div30 (r := r) hsm_gt1 hdef30 heq30 hneq

private lemma close_11_121 {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp_odd : Odd p) (hq_odd : Odd q)
    (hp861 : 861 ≤ p) (hqlt : p + 2 ≤ q) (hrlt : q + 2 ≤ r)
    (hm_def_gen : 247726080 * (p + 1) * (q * q + q + 1) < 2 * (124158255 * p * (q * q)))
    (heq_main : 247726080 * (p + 1) * (q * q + q + 1) * (r + 1) = 2 * (124158255 * p * (q * q) * r) + 30) : False := by
  have heq30 : 8257536 * (p + 1) * (q * q + q + 1) * (r + 1) = 8277217 * p * (q * q) * r + 1 :=
    div30_eq (by linarith [heq_main])
  have hdef30 : 8257536 * (p + 1) * (q * q + q + 1) < 8277217 * p * (q * q) :=
    div30_lt (by linarith [hm_def_gen])
  have hab_r : 8277217 * p * (q * q) * (q + 2) <
      8257536 * (p + 1) * (q * q + q + 1) * (q + 3) :=
    ub_r1 hrlt (by omega) (by linarith [heq30])
  have hab_p : 8277217 * p * ((p + 2) * (p + 2)) * (p + 4) <
      8257536 * (p + 1) * ((p + 2) * (p + 2) + (p + 2) + 1) * (p + 5) := by
    have h1 : (q * q + q + 1) * ((p + 2) * (p + 2)) ≤
        ((p + 2) * (p + 2) + (p + 2) + 1) * (q * q) := frac_mono_2 hqlt
    have h2 : (q + 3) * (p + 4) ≤ (p + 5) * (q + 2) := frac_mono_1 (by omega)
    have hmul : 8277217 * p * ((p + 2) * (p + 2)) * (p + 4) * ((q * q) * (q + 2)) <
        8257536 * (p + 1) * ((p + 2) * (p + 2) + (p + 2) + 1) * (p + 5) * ((q * q) * (q + 2)) := by
      calc 8277217 * p * ((p + 2) * (p + 2)) * (p + 4) * ((q * q) * (q + 2))
          = (8277217 * p * (q * q) * (q + 2)) * (((p + 2) * (p + 2)) * (p + 4)) := by ring
        _ < (8257536 * (p + 1) * (q * q + q + 1) * (q + 3)) * (((p + 2) * (p + 2)) * (p + 4)) :=
            Nat.mul_lt_mul_of_pos_right hab_r (by positivity)
        _ = 8257536 * (p + 1) * (((q * q + q + 1) * ((p + 2) * (p + 2))) * ((q + 3) * (p + 4))) := by ring
        _ ≤ 8257536 * (p + 1) * ((((p + 2) * (p + 2) + (p + 2) + 1) * (q * q)) * ((p + 5) * (q + 2))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
        _ = 8257536 * (p + 1) * ((p + 2) * (p + 2) + (p + 2) + 1) * (p + 5) * ((q * q) * (q + 2)) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hp_le : p ≤ 1257 := by
    by_contra h
    have hge : 1259 ≤ p := by rcases hp_odd with ⟨m, rfl⟩; omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
    have hid : 8277217 * (1259 + k) * ((1259 + k + 2) * (1259 + k + 2)) * (1259 + k + 4) =
        8257536 * (1259 + k + 1) * ((1259 + k + 2) * (1259 + k + 2) + (1259 + k + 2) + 1) * (1259 + k + 5) +
        (37861431340749 + 39595019622380 * k + 94023143474 * k ^ 2 + 74498356 * k ^ 3 + 19681 * k ^ 4) := by ring
    have hle : 8257536 * (1259 + k + 1) *
          ((1259 + k + 2) * (1259 + k + 2) + (1259 + k + 2) + 1) * (1259 + k + 5) ≤
        8277217 * (1259 + k) * ((1259 + k + 2) * (1259 + k + 2)) * (1259 + k + 4) := by
      rw [hid]; exact Nat.le_add_right _ _
    exact absurd hle (not_le_of_gt hab_p)
  have hsp_lt : 8257536 * (p + 1) < 8277217 * p := by linarith [hp861]
  have hq_hi : 863 * (8277217 * p - 8257536 * (p + 1)) * q < 1727 * (8257536 * (p + 1)) :=
    q_hi_from_b2_r1 hsp_lt (by omega) hab_r
  have hq_le : q < 1643 := by
    by_contra h
    have h1640 : 1640 ≤ q := by omega
    have h1 : 863 * (8277217 * p - 8257536 * (p + 1)) * 1640 ≤
        863 * (8277217 * p - 8257536 * (p + 1)) * q := Nat.mul_le_mul_left _ h1640
    omega
  have hp_mem : p ∈ allPrimes1641 :=
    checkPrimeCover_sound allPrimes1641_cover hp hp_odd rfl hp861
      (by rw [witsAll1641_len]; omega)
  have hq_mem : q ∈ allPrimes1641 :=
    checkPrimeCover_sound allPrimes1641_cover hq hq_odd rfl (by omega)
      (by rw [witsAll1641_len]; omega)
  have hndiv := checkP121_sound chk_11_121 allPrimes1641_sorted hp_mem hq_mem hp_le hqlt hdef30 hq_hi
  exact close_r1_div30 (r := r) hdef30
    (Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)))
    heq30 hndiv

private lemma close_11_211 {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp_odd : Odd p) (hq_odd : Odd q)
    (hp861 : 861 ≤ p) (hqlt : p + 2 ≤ q) (hrlt : q + 2 ≤ r)
    (hm_def_gen : 247726080 * (p * p + p + 1) * (q + 1) < 2 * (124158255 * (p * p) * q))
    (heq_main : 247726080 * (p * p + p + 1) * (q + 1) * (r + 1) = 2 * (124158255 * (p * p) * q * r) + 30) : False := by
  have heq30 : 8257536 * (p * p + p + 1) * (q + 1) * (r + 1) = 8277217 * (p * p) * q * r + 1 :=
    div30_eq (by linarith [heq_main])
  have hdef30 : 8257536 * (p * p + p + 1) * (q + 1) < 8277217 * (p * p) * q :=
    div30_lt (by linarith [hm_def_gen])
  have hab_r : 8277217 * (p * p) * q * (q + 2) <
      8257536 * (p * p + p + 1) * (q + 1) * (q + 3) :=
    ub_r1 hrlt (by omega) (by linarith [heq30])
  have hab_p : 8277217 * (p * p) * (p + 2) * (p + 4) <
      8257536 * (p * p + p + 1) * (p + 3) * (p + 5) := by
    have h1 : (q + 1) * (p + 2) ≤ (p + 3) * q := frac_mono_1 hqlt
    have h2 : (q + 3) * (p + 4) ≤ (p + 5) * (q + 2) := frac_mono_1 (by omega)
    have hmul : 8277217 * (p * p) * (p + 2) * (p + 4) * (q * (q + 2)) <
        8257536 * (p * p + p + 1) * (p + 3) * (p + 5) * (q * (q + 2)) := by
      calc 8277217 * (p * p) * (p + 2) * (p + 4) * (q * (q + 2))
          = (8277217 * (p * p) * q * (q + 2)) * ((p + 2) * (p + 4)) := by ring
        _ < (8257536 * (p * p + p + 1) * (q + 1) * (q + 3)) * ((p + 2) * (p + 4)) :=
            Nat.mul_lt_mul_of_pos_right hab_r (by positivity)
        _ = 8257536 * (p * p + p + 1) * (((q + 1) * (p + 2)) * ((q + 3) * (p + 4))) := by ring
        _ ≤ 8257536 * (p * p + p + 1) * (((p + 3) * q) * ((p + 5) * (q + 2))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
        _ = 8257536 * (p * p + p + 1) * (p + 3) * (p + 5) * (q * (q + 2)) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hp_le : p ≤ 1257 := by
    by_contra h
    have hge : 1259 ≤ p := by rcases hp_odd with ⟨m, rfl⟩; omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
    have hid : 8277217 * ((1259 + k) * (1259 + k)) * (1259 + k + 2) * (1259 + k + 4) =
        8257536 * ((1259 + k) * (1259 + k) + (1259 + k) + 1) * (1259 + k + 3) * (1259 + k + 5) +
        (37759647941643 + 39532234816318 * k + 93923782244 * k ^ 2 + 74458994 * k ^ 3 + 19681 * k ^ 4) := by ring
    have hle : 8257536 * ((1259 + k) * (1259 + k) + (1259 + k) + 1) * (1259 + k + 3) * (1259 + k + 5) ≤
        8277217 * ((1259 + k) * (1259 + k)) * (1259 + k + 2) * (1259 + k + 4) := by
      rw [hid]; exact Nat.le_add_right _ _
    exact absurd hle (not_le_of_gt hab_p)
  have hsp_lt : 8257536 * (p * p + p + 1) < 8277217 * (p * p) := by nlinarith
  have hq_lo : 8257536 * (p * p + p + 1) < (8277217 * (p * p) - 8257536 * (p * p + p + 1)) * q := by
    zify [le_of_lt hsp_lt] at hdef30 ⊢; nlinarith
  have hq_hi : (8277217 * (p * p) - 8257536 * (p * p + p + 1)) * q < 2 * (8257536 * (p * p + p + 1)) :=
    q_hi_from_r1 hsp_lt hab_r
  have hq_le : q < 1643 := by
    by_contra h
    have h1641 : 1641 ≤ q := by omega
    have h1 : (8277217 * (p * p) - 8257536 * (p * p + p + 1)) * 1641 ≤
        (8277217 * (p * p) - 8257536 * (p * p + p + 1)) * q := Nat.mul_le_mul_left _ h1641
    have h2 : 1643 * (8257536 * (p * p + p + 1)) ≤ 1641 * (8277217 * (p * p)) := by nlinarith
    have h3 : 2 * (8257536 * (p * p + p + 1)) ≤
        (8277217 * (p * p) - 8257536 * (p * p + p + 1)) * 1641 := by
      have hsum_eq : (8277217 * (p * p) - 8257536 * (p * p + p + 1)) * 1641 +
          1641 * (8257536 * (p * p + p + 1)) = 1641 * (8277217 * (p * p)) := by
        zify [le_of_lt hsp_lt]; ring
      linarith [h2, hsum_eq]
    linarith [h1, h3, hq_hi]
  have hp_mem : p ∈ allPrimes1641 :=
    checkPrimeCover_sound allPrimes1641_cover hp hp_odd rfl hp861
      (by rw [witsAll1641_len]; omega)
  have hq_mem : q ∈ allPrimes1641 :=
    checkPrimeCover_sound allPrimes1641_cover hq hq_odd rfl (by omega)
      (by rw [witsAll1641_len]; omega)
  have hndiv := checkP211_sound chk_11_211 allPrimes1641_sorted hp_mem hq_mem hp_le hqlt hq_lo hq_hi
  have hD_eq : (8277217 * (p * p) - 8257536 * (p * p + p + 1)) * q - 8257536 * (p * p + p + 1) =
      8277217 * (p * p) * q - 8257536 * (p * p + p + 1) * (q + 1) := by
    zify [le_of_lt hsp_lt, le_of_lt hq_lo, le_of_lt hdef30]; ring
  rw [hD_eq] at hndiv
  exact close_r1_div30 (r := r) hdef30
    (Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)))
    heq30 hndiv

private lemma close_12_111 {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp_odd : Odd p) (hq_odd : Odd q)
    (hp861 : 861 ≤ p) (hqlt : p + 2 ≤ q) (hrlt : q + 2 ≤ r)
    (hm_def_gen : 11648286720 * (p + 1) * (q + 1) < 2 * (5835437985 * p * q))
    (heq_main : 11648286720 * (p + 1) * (q + 1) * (r + 1) = 2 * (5835437985 * p * q * r) + 30) : False := by
  have heq30 : 388276224 * (p + 1) * (q + 1) * (r + 1) = 389029199 * p * q * r + 1 :=
    div30_eq (by linarith [heq_main])
  have hdef30 : 388276224 * (p + 1) * (q + 1) < 389029199 * p * q :=
    div30_lt (by linarith [hm_def_gen])
  have hab_r : 389029199 * p * q * (q + 2) < 388276224 * (p + 1) * (q + 1) * (q + 3) :=
    ub_r1 hrlt (by omega) (by linarith [heq30])
  have hab_p : 389029199 * p * (p + 2) * (p + 4) < 388276224 * (p + 1) * (p + 3) * (p + 5) := by
    have h1 : (q + 1) * (p + 2) ≤ (p + 3) * q := frac_mono_1 hqlt
    have h2 : (q + 3) * (p + 4) ≤ (p + 5) * (q + 2) := frac_mono_1 (by omega)
    have hmul : 389029199 * p * (p + 2) * (p + 4) * (q * (q + 2)) <
        388276224 * (p + 1) * (p + 3) * (p + 5) * (q * (q + 2)) := by
      calc 389029199 * p * (p + 2) * (p + 4) * (q * (q + 2))
          = (389029199 * p * q * (q + 2)) * ((p + 2) * (p + 4)) := by ring
        _ < (388276224 * (p + 1) * (q + 1) * (q + 3)) * ((p + 2) * (p + 4)) :=
            Nat.mul_lt_mul_of_pos_right hab_r (by positivity)
        _ = 388276224 * (p + 1) * (((q + 1) * (p + 2)) * ((q + 3) * (p + 4))) := by ring
        _ ≤ 388276224 * (p + 1) * (((p + 3) * q) * ((p + 5) * (q + 2))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
        _ = 388276224 * (p + 1) * (p + 3) * (p + 5) * (q * (q + 2)) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hp_le : p ≤ 1545 := by
    by_contra h
    have hge : 1547 ≤ p := by rcases hp_odd with ⟨m, rfl⟩; omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
    have hid : 389029199 * (1547 + k) * (1547 + k + 2) * (1547 + k + 4) =
        388276224 * (1547 + k + 1) * (1547 + k + 3) * (1547 + k + 5) +
        (1862310750447 + 1810259837497 * k + 2334246153 * k ^ 2 + 752975 * k ^ 3) := by ring
    have hle : 388276224 * (1547 + k + 1) * (1547 + k + 3) * (1547 + k + 5) ≤
        389029199 * (1547 + k) * (1547 + k + 2) * (1547 + k + 4) := by
      rw [hid]; exact Nat.le_add_right _ _
    exact absurd hle (not_le_of_gt hab_p)
  have hsp_lt : 388276224 * (p + 1) < 389029199 * p := by linarith [hp861]
  have hq_lo : 388276224 * (p + 1) < (389029199 * p - 388276224 * (p + 1)) * q := by
    zify [le_of_lt hsp_lt] at hdef30 ⊢; nlinarith
  have hq_hi : (389029199 * p - 388276224 * (p + 1)) * q < 2 * (388276224 * (p + 1)) :=
    q_hi_from_r1 hsp_lt hab_r
  have hq_le : q < 9423 := by
    by_contra h
    have h2575 : 2575 ≤ q := by omega
    have h1 : (389029199 * p - 388276224 * (p + 1)) * 2575 ≤
        (389029199 * p - 388276224 * (p + 1)) * q := Nat.mul_le_mul_left _ h2575
    omega
  have ⟨hgp, hgq⟩ := goodP_of_reduced (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) heq30
  have hp_mem : p ∈ goodPrimes9421 :=
    checkGoodPrimeCover_sound goodPrimes9421_cover hp hp_odd hgp rfl hp861
      (by rw [witsGood9421_len]; omega)
  have hq_mem : q ∈ goodPrimes9421 :=
    checkGoodPrimeCover_sound goodPrimes9421_cover hq hq_odd hgq rfl (by omega)
      (by rw [witsGood9421_len]; omega)
  have hndiv : (388276224 * (p + 1) * (q + 1) - 1) %
      ((389029199 * p - 388276224 * (p + 1)) * q - 388276224 * (p + 1)) ≠ 0 := by
    by_cases h1 : p ≤ 1061
    · exact checkPShard111_sound chk_12_111_s1 goodPrimes9421_sorted hp_mem hq_mem hp861 h1 hqlt hq_lo hq_hi
    · exact checkPShard111_sound chk_12_111_s2 goodPrimes9421_sorted hp_mem hq_mem (by omega) hp_le hqlt hq_lo hq_hi
  have hD_eq : (389029199 * p - 388276224 * (p + 1)) * q - 388276224 * (p + 1) =
      389029199 * p * q - 388276224 * (p + 1) * (q + 1) := by
    zify [le_of_lt hsp_lt, le_of_lt hq_lo, le_of_lt hdef30]; ring
  rw [hD_eq] at hndiv
  exact close_r1_div30 (r := r) hdef30
    (Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)))
    heq30 hndiv

private lemma close_21_111 {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp_odd : Odd p) (hq_odd : Odd q)
    (hp861 : 861 ≤ p) (hqlt : p + 2 ≤ q) (hrlt : q + 2 ≤ r)
    (hm_def_gen : 7687249920 * (p + 1) * (q + 1) < 2 * (3848905905 * p * q))
    (heq_main : 7687249920 * (p + 1) * (q + 1) * (r + 1) = 2 * (3848905905 * p * q * r) + 30) : False := by
  have heq30 : 256241664 * (p + 1) * (q + 1) * (r + 1) = 256593727 * p * q * r + 1 :=
    div30_eq (by linarith [heq_main])
  have hdef30 : 256241664 * (p + 1) * (q + 1) < 256593727 * p * q :=
    div30_lt (by linarith [hm_def_gen])
  have hab_r : 256593727 * p * q * (q + 2) < 256241664 * (p + 1) * (q + 1) * (q + 3) :=
    ub_r1 hrlt (by omega) (by linarith [heq30])
  have hab_p : 256593727 * p * (p + 2) * (p + 4) < 256241664 * (p + 1) * (p + 3) * (p + 5) := by
    have h1 : (q + 1) * (p + 2) ≤ (p + 3) * q := frac_mono_1 hqlt
    have h2 : (q + 3) * (p + 4) ≤ (p + 5) * (q + 2) := frac_mono_1 (by omega)
    have hmul : 256593727 * p * (p + 2) * (p + 4) * (q * (q + 2)) <
        256241664 * (p + 1) * (p + 3) * (p + 5) * (q * (q + 2)) := by
      calc 256593727 * p * (p + 2) * (p + 4) * (q * (q + 2))
          = (256593727 * p * q * (q + 2)) * ((p + 2) * (p + 4)) := by ring
        _ < (256241664 * (p + 1) * (q + 1) * (q + 3)) * ((p + 2) * (p + 4)) :=
            Nat.mul_lt_mul_of_pos_right hab_r (by positivity)
        _ = 256241664 * (p + 1) * (((q + 1) * (p + 2)) * ((q + 3) * (p + 4))) := by ring
        _ ≤ 256241664 * (p + 1) * (((p + 3) * q) * ((p + 5) * (q + 2))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
        _ = 256241664 * (p + 1) * (p + 3) * (p + 5) * (q * (q + 2)) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hp_le : p ≤ 2181 := by
    by_contra h
    have hge : 2183 ≤ p := by rcases hp_odd with ⟨m, rfl⟩; omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
    have hid : 256593727 * (2183 + k) * (2183 + k + 2) * (2183 + k + 4) =
        256241664 * (2183 + k + 1) * (2183 + k + 3) * (2183 + k + 5) +
        (861080598027 + 1682385580241 * k + 1539047973 * k ^ 2 + 352063 * k ^ 3) := by ring
    have hle : 256241664 * (2183 + k + 1) * (2183 + k + 3) * (2183 + k + 5) ≤
        256593727 * (2183 + k) * (2183 + k + 2) * (2183 + k + 4) := by
      rw [hid]; exact Nat.le_add_right _ _
    exact absurd hle (not_le_of_gt hab_p)
  have hsp_lt : 256241664 * (p + 1) < 256593727 * p := by linarith [hp861]
  have hq_lo : 256241664 * (p + 1) < (256593727 * p - 256241664 * (p + 1)) * q := by
    zify [le_of_lt hsp_lt] at hdef30 ⊢; nlinarith
  have hq_hi : (256593727 * p - 256241664 * (p + 1)) * q < 2 * (256241664 * (p + 1)) :=
    q_hi_from_r1 hsp_lt hab_r
  have hq_le : q < 9423 := by
    by_contra h
    have h9423 : 9423 ≤ q := by omega
    have h1 : (256593727 * p - 256241664 * (p + 1)) * 9423 ≤
        (256593727 * p - 256241664 * (p + 1)) * q := Nat.mul_le_mul_left _ h9423
    omega
  have ⟨hgp, hgq⟩ := goodP_of_reduced (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) heq30
  have hp_mem : p ∈ goodPrimes9421 :=
    checkGoodPrimeCover_sound goodPrimes9421_cover hp hp_odd hgp rfl hp861
      (by rw [witsGood9421_len]; omega)
  have hq_mem : q ∈ goodPrimes9421 :=
    checkGoodPrimeCover_sound goodPrimes9421_cover hq hq_odd hgq rfl (by omega)
      (by rw [witsGood9421_len]; omega)
  have hndiv : (256241664 * (p + 1) * (q + 1) - 1) %
      ((256593727 * p - 256241664 * (p + 1)) * q - 256241664 * (p + 1)) ≠ 0 := by
    by_cases h1 : p ≤ 953
    · exact checkPShard111_sound chk_21_111_s1 goodPrimes9421_sorted hp_mem hq_mem hp861 h1 hqlt hq_lo hq_hi
    · by_cases h2 : p ≤ 1069
      · exact checkPShard111_sound chk_21_111_s2 goodPrimes9421_sorted hp_mem hq_mem (by omega) h2 hqlt hq_lo hq_hi
      · by_cases h3 : p ≤ 1217
        · exact checkPShard111_sound chk_21_111_s3 goodPrimes9421_sorted hp_mem hq_mem (by omega) h3 hqlt hq_lo hq_hi
        · by_cases h4 : p ≤ 1381
          · exact checkPShard111_sound chk_21_111_s4 goodPrimes9421_sorted hp_mem hq_mem (by omega) h4 hqlt hq_lo hq_hi
          · by_cases h5 : p ≤ 1601
            · exact checkPShard111_sound chk_21_111_s5 goodPrimes9421_sorted hp_mem hq_mem (by omega) h5 hqlt hq_lo hq_hi
            · exact checkPShard111_sound chk_21_111_s6 goodPrimes9421_sorted hp_mem hq_mem (by omega) hp_le hqlt hq_lo hq_hi
  have hD_eq : (256593727 * p - 256241664 * (p + 1)) * q - 256241664 * (p + 1) =
      256593727 * p * q - 256241664 * (p + 1) * (q + 1) := by
    zify [le_of_lt hsp_lt, le_of_lt hq_lo, le_of_lt hdef30]; ring
  rw [hD_eq] at hndiv
  exact close_r1_div30 (r := r) hdef30
    (Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)))
    heq30 hndiv

private lemma close_22_111 {p q r : ℕ}
    (hp861 : 861 ≤ p) (hqlt : p + 2 ≤ q) (hrlt : q + 2 ≤ r)
    (hlt : 180898577535 * p * q * r < 10 ^ 21)
    (hm_def_gen : 361460897280 * (p + 1) * (q + 1) < 2 * (180898577535 * p * q)) : False := by
  have h1 : 361460897280 * (p + q) < 336257790 * (p * q) := by nlinarith
  have h2 : (361460897280 * (p + q)) ^ 2 < (336257790 * (p * q)) ^ 2 :=
    Nat.pow_lt_pow_left h1 (by norm_num)
  have hamgm : 4 * (p * q) ≤ (p + q) ^ 2 := by
    have : (p + q : ℤ) ^ 2 - 4 * (p * q : ℤ) = ((p : ℤ) - q) ^ 2 := by ring
    have hnn : (0 : ℤ) ≤ ((p : ℤ) - q) ^ 2 := sq_nonneg _
    zify; linarith
  have hpq_ge : 4622085 ≤ p * q := by
    by_contra h
    have hle : p * q ≤ 4622084 := by omega
    have hsq : 4 * 361460897280 ^ 2 * (p * q) ≤ (361460897280 * (p + q)) ^ 2 := by
      have : (361460897280 * (p + q)) ^ 2 = 361460897280 ^ 2 * (p + q) ^ 2 := by ring
      rw [this]
      have := Nat.mul_le_mul_left (361460897280 ^ 2) hamgm
      linarith
    have hlt2 : 4 * 361460897280 ^ 2 * (p * q) < 336257790 ^ 2 * (p * q) * (p * q) := by
      have : (336257790 * (p * q)) ^ 2 = 336257790 ^ 2 * (p * q) * (p * q) := by ring
      omega
    have hpq_pos : 0 < p * q := by nlinarith [hp861, hqlt]
    have h3 : 4 * 361460897280 ^ 2 < 336257790 ^ 2 * (p * q) := by
      have : 4 * 361460897280 ^ 2 * (p * q) < (336257790 ^ 2 * (p * q)) * (p * q) := by linarith
      exact Nat.lt_of_mul_lt_mul_right this
    nlinarith
  have hr2_ge : 4622085 ≤ r * r := by
    have : p * q ≤ r * r := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hprod2 : 180898577535 ^ 2 * 4622085 ^ 3 ≤ (180898577535 * p * q * r) ^ 2 := by
    have hstep : 4622085 ^ 3 ≤ (p * q) ^ 2 * (r * r) := by
      have h1' : 4622085 ^ 2 ≤ (p * q) ^ 2 := Nat.pow_le_pow_left hpq_ge 2
      have h2' : 4622085 ^ 2 * 4622085 ≤ (p * q) ^ 2 * (r * r) := Nat.mul_le_mul h1' hr2_ge
      simpa [pow_succ] using h2'
    have h3' : 180898577535 ^ 2 * 4622085 ^ 3 ≤ 180898577535 ^ 2 * ((p * q) ^ 2 * (r * r)) :=
      Nat.mul_le_mul_left _ hstep
    have heq : 180898577535 ^ 2 * ((p * q) ^ 2 * (r * r)) = (180898577535 * p * q * r) ^ 2 := by ring
    omega
  have hlt_sq : (180898577535 * p * q * r) ^ 2 < (10 ^ 21) ^ 2 :=
    Nat.pow_lt_pow_left hlt (by norm_num)
  have hbig : (10 ^ 21) ^ 2 ≤ 180898577535 ^ 2 * 4622085 ^ 3 := by norm_num
  omega

/- ### 7. Main case dispatch on `(e31, e47, a, b, c)` for `E = 30` -/

private lemma sigmaPE_31_1 : sigmaPE 31 1 = 32 := by decide
private lemma sigmaPE_31_2 : sigmaPE 31 2 = 993 := by decide
private lemma sigmaPE_31_3 : sigmaPE 31 3 = 30784 := by decide
private lemma sigmaPE_47_1 : sigmaPE 47 1 = 48 := by decide
private lemma sigmaPE_47_2 : sigmaPE 47 2 = 2257 := by decide
private lemma sigmaPE_47_3 : sigmaPE 47 3 = 106080 := by decide

private lemma close_excess_30 {e31 e47 p a q b r c : ℕ}
    (he31 : 1 ≤ e31) (he47 : 1 ≤ e47)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp_odd : Odd p) (hq_odd : Odd q)
    (hp861 : 861 ≤ p) (hqlt : p + 2 ≤ q) (hrlt : q + 2 ≤ r)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hlt : 85215 * 31 ^ e31 * 47 ^ e47 * p ^ a * q ^ b * r ^ c < 10 ^ 21)
    (hdef : ∀ d ∈ (85215 * 31 ^ e31 * 47 ^ e47 * p ^ a * q ^ b * r ^ c).properDivisors, d.Deficient)
    (hsig30 : ∑ d ∈ (85215 * 31 ^ e31 * 47 ^ e47 * p ^ a * q ^ b * r ^ c).divisors, d =
      2 * (85215 * 31 ^ e31 * 47 ^ e47 * p ^ a * q ^ b * r ^ c) + 30) : False := by
  have hsig_form := sig_n_formula (e31 := e31) (e47 := e47) (a := a) (b := b) (c := c) hp hq hr hp861 hqlt hrlt
  have hpa_ge : 861 ≤ p ^ a := le_trans hp861 (by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ a := Nat.pow_le_pow_right (by omega) ha)
  have hqb_ge : 863 ≤ q ^ b := le_trans (by omega : 863 ≤ q) (by
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ b := Nat.pow_le_pow_right (by omega) hb)
  have hrc_ge : 865 ≤ r ^ c := le_trans (by omega : 865 ≤ r) (by
    calc r = r ^ 1 := (pow_one r).symm
      _ ≤ r ^ c := Nat.pow_le_pow_right (by omega) hc)
  have hM_lt : 85215 * 31 ^ e31 * 47 ^ e47 * 861 * 863 * 865 < 10 ^ 21 := by
    have h1 : 85215 * 31 ^ e31 * 47 ^ e47 * 861 ≤ 85215 * 31 ^ e31 * 47 ^ e47 * p ^ a :=
      Nat.mul_le_mul_left _ hpa_ge
    have h2 : 85215 * 31 ^ e31 * 47 ^ e47 * 861 * 863 ≤
        85215 * 31 ^ e31 * 47 ^ e47 * p ^ a * q ^ b := Nat.mul_le_mul h1 hqb_ge
    have h3 : 85215 * 31 ^ e31 * 47 ^ e47 * 861 * 863 * 865 ≤
        85215 * 31 ^ e31 * 47 ^ e47 * p ^ a * q ^ b * r ^ c := Nat.mul_le_mul h2 hrc_ge
    exact lt_of_le_of_lt h3 hlt
  have h31_ge : 31 ≤ 31 ^ e31 := by
    calc 31 = 31 ^ 1 := by norm_num
      _ ≤ 31 ^ e31 := Nat.pow_le_pow_right (by norm_num) he31
  have h47_ge : 47 ≤ 47 ^ e47 := by
    calc 47 = 47 ^ 1 := by norm_num
      _ ≤ 47 ^ e47 := Nat.pow_le_pow_right (by norm_num) he47
  have he31_le : e31 ≤ 3 := by
    by_contra h
    have hge : 31 ^ 4 ≤ 31 ^ e31 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : 85215 * 31 ^ 4 * 47 * 861 * 863 * 865 ≤
        85215 * 31 ^ e31 * 47 ^ e47 * 861 * 863 * 865 :=
      Nat.mul_le_mul_right 865 (Nat.mul_le_mul_right 863 (Nat.mul_le_mul_right 861
        (Nat.mul_le_mul (Nat.mul_le_mul_left 85215 hge) h47_ge)))
    omega
  have he47_le : e47 ≤ 3 := by
    by_contra h
    have hge : 47 ^ 4 ≤ 47 ^ e47 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : 85215 * 31 * 47 ^ 4 * 861 * 863 * 865 ≤
        85215 * 31 ^ e31 * 47 ^ e47 * 861 * 863 * 865 :=
      Nat.mul_le_mul_right 865 (Nat.mul_le_mul_right 863 (Nat.mul_le_mul_right 861
        (Nat.mul_le_mul (Nat.mul_le_mul_left 85215 h31_ge) hge)))
    omega
  have hm_def_gen :
      161280 * sigmaPE 31 e31 * sigmaPE 47 e47 * sigmaPE p a * sigmaPE q b <
        2 * (85215 * 31 ^ e31 * 47 ^ e47 * p ^ a * q ^ b) := by
    set m := 85215 * 31 ^ e31 * 47 ^ e47 * p ^ a * q ^ b
    have hp_pos : 0 < p := by omega
    have hq_pos : 0 < q := by omega
    have hm_pos : 0 < m := by positivity
    have hm_lt : m < m * r ^ c := by
      have : 1 < r ^ c := by omega
      nlinarith
    have hdef_m := def_lt_sigma hdef ⟨r ^ c, rfl⟩ hm_lt
    have hp31 : Nat.Prime 31 := by norm_num
    have hp47 : Nat.Prime 47 := by norm_num
    have hnd31 : ¬ 31 ∣ 85215 := by norm_num
    have hnd47 : ¬ 47 ∣ 85215 * 31 ^ e31 :=
      ndvd_mul2 hp47 (by norm_num) (ndvd_pow hp47 hp31 (by omega) e31)
    have hndp : ¬ p ∣ 85215 * 31 ^ e31 * 47 ^ e47 :=
      ndvd_mul2 hp (ndvd_mul2 hp (ndvd_85215 hp (by omega)) (ndvd_pow hp hp31 (by omega) e31))
        (ndvd_pow hp hp47 (by omega) e47)
    have hndq : ¬ q ∣ 85215 * 31 ^ e31 * 47 ^ e47 * p ^ a :=
      ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_85215 hq (by omega))
        (ndvd_pow hq hp31 (by omega) e31)) (ndvd_pow hq hp47 (by omega) e47))
        (ndvd_pow hq hp (by omega) a)
    have hsig_m : ∑ d ∈ m.divisors, d =
        161280 * sigmaPE 31 e31 * sigmaPE 47 e47 * sigmaPE p a * sigmaPE q b := by
      dsimp only [m]
      rw [sig_mul_pow hq hndq b, sig_mul_pow hp hndp a, sig_mul_pow hp47 hnd47 e47,
          sig_mul_pow hp31 hnd31 e31, sigma_85215]
    rw [hsig_m] at hdef_m
    exact hdef_m
  have heq_main :
      161280 * sigmaPE 31 e31 * sigmaPE 47 e47 * sigmaPE p a * sigmaPE q b * sigmaPE r c =
        2 * (85215 * 31 ^ e31 * 47 ^ e47 * p ^ a * q ^ b * r ^ c) + 30 := by
    rw [← hsig_form]; exact hsig30
  clear hdef hsig30 hsig_form
  interval_cases e31 <;> interval_cases e47
  -- 1. (1, 1)
  · norm_num [sigmaPE_31_1, sigmaPE_47_1] at heq_main hm_def_gen hlt
    have ha_le : a ≤ 2 := by
      by_contra h
      have hpa : 861 ^ 3 ≤ p ^ a := le_trans (Nat.pow_le_pow_left hp861 3)
        (Nat.pow_le_pow_right (by omega) (by omega))
      have : 124158255 * 861 ^ 3 * 863 * 865 ≤ 124158255 * p ^ a * q ^ b * r ^ c :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpa) hqb_ge) hrc_ge
      omega
    have hb_le : b ≤ 2 := by
      by_contra h
      have hqb : 863 ^ 3 ≤ q ^ b := le_trans (Nat.pow_le_pow_left (by omega : 863 ≤ q) 3)
        (Nat.pow_le_pow_right (by omega) (by omega))
      have : 124158255 * 861 * 863 ^ 3 * 865 ≤ 124158255 * p ^ a * q ^ b * r ^ c :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpa_ge) hqb) hrc_ge
      omega
    have hc_le : c ≤ 2 := by
      by_contra h
      have hrc : 865 ^ 3 ≤ r ^ c := le_trans (Nat.pow_le_pow_left (by omega : 865 ≤ r) 3)
        (Nat.pow_le_pow_right (by omega) (by omega))
      have : 124158255 * 861 * 863 * 865 ^ 3 ≤ 124158255 * p ^ a * q ^ b * r ^ c :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpa_ge) hqb_ge) hrc
      omega
    interval_cases a <;> interval_cases b <;> interval_cases c
    · rw [sigmaPE_one, sigmaPE_one, sigmaPE_one, pow_one, pow_one, pow_one] at heq_main
      rw [sigmaPE_one, sigmaPE_one, pow_one, pow_one] at hm_def_gen
      exact close_11_111 hp hq hp_odd hq_odd hp861 hqlt hrlt hm_def_gen heq_main
    · rw [sigmaPE_one, sigmaPE_one, sigmaPE_two, pow_one, pow_one, sq] at heq_main
      rw [sigmaPE_one, sigmaPE_one, pow_one, pow_one] at hm_def_gen
      exact close_11_112 hp hq hp_odd hq_odd hp861 hqlt hrlt hm_def_gen heq_main
    · rw [sigmaPE_one, sigmaPE_two, sigmaPE_one, pow_one, sq, pow_one] at heq_main
      rw [sigmaPE_one, sigmaPE_two, pow_one, sq] at hm_def_gen
      exact close_11_121 hp hq hp_odd hq_odd hp861 hqlt hrlt hm_def_gen heq_main
    · have hqb : 863 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega : 863 ≤ q) 2
      have hrc : 865 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (by omega : 865 ≤ r) 2
      have : 124158255 * 861 * 863 ^ 2 * 865 ^ 2 ≤ 124158255 * p ^ 1 * q ^ 2 * r ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpa_ge) hqb) hrc
      omega
    · rw [sigmaPE_two, sigmaPE_one, sigmaPE_one, sq, pow_one, pow_one] at heq_main
      rw [sigmaPE_two, sigmaPE_one, sq, pow_one] at hm_def_gen
      exact close_11_211 hp hq hp_odd hq_odd hp861 hqlt hrlt hm_def_gen heq_main
    · have hpa : 861 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp861 2
      have hrc : 865 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (by omega : 865 ≤ r) 2
      have : 124158255 * 861 ^ 2 * 863 * 865 ^ 2 ≤ 124158255 * p ^ 2 * q ^ 1 * r ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpa) hqb_ge) hrc
      omega
    · have hpa : 861 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp861 2
      have hqb : 863 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega : 863 ≤ q) 2
      have : 124158255 * 861 ^ 2 * 863 ^ 2 * 865 ≤ 124158255 * p ^ 2 * q ^ 2 * r ^ 1 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpa) hqb) hrc_ge
      omega
    · have hpa : 861 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp861 2
      have hqb : 863 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega : 863 ≤ q) 2
      have : 124158255 * 861 ^ 2 * 863 ^ 2 * 865 ≤ 124158255 * p ^ 2 * q ^ 2 * r ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpa) hqb) hrc_ge
      omega
  -- 2. (1, 2)
  · norm_num [sigmaPE_31_1, sigmaPE_47_2] at heq_main hm_def_gen hlt
    have ha1 : a = 1 := by
      by_contra h
      have hpa : 861 ^ 2 ≤ p ^ a := le_trans (Nat.pow_le_pow_left hp861 2)
        (Nat.pow_le_pow_right (by omega) (by omega))
      have : 5835437985 * 861 ^ 2 * 863 * 865 ≤ 5835437985 * p ^ a * q ^ b * r ^ c :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpa) hqb_ge) hrc_ge
      omega
    have hb1 : b = 1 := by
      by_contra h
      have hqb : 863 ^ 2 ≤ q ^ b := le_trans (Nat.pow_le_pow_left (by omega : 863 ≤ q) 2)
        (Nat.pow_le_pow_right (by omega) (by omega))
      have : 5835437985 * 861 * 863 ^ 2 * 865 ≤ 5835437985 * p ^ a * q ^ b * r ^ c :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpa_ge) hqb) hrc_ge
      omega
    have hc1 : c = 1 := by
      by_contra h
      have hrc : 865 ^ 2 ≤ r ^ c := le_trans (Nat.pow_le_pow_left (by omega : 865 ≤ r) 2)
        (Nat.pow_le_pow_right (by omega) (by omega))
      have : 5835437985 * 861 * 863 * 865 ^ 2 ≤ 5835437985 * p ^ a * q ^ b * r ^ c :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpa_ge) hqb_ge) hrc
      omega
    subst ha1; subst hb1; subst hc1
    rw [sigmaPE_one, sigmaPE_one, sigmaPE_one, pow_one, pow_one, pow_one] at heq_main
    rw [sigmaPE_one, sigmaPE_one, pow_one, pow_one] at hm_def_gen
    exact close_12_111 hp hq hp_odd hq_odd hp861 hqlt hrlt hm_def_gen heq_main
  -- 3. (1, 3): 13 ∣ σ(M) and 13 ∣ M forces 13 ∣ 30
  · norm_num [sigmaPE_31_1, sigmaPE_47_3] at heq_main
    have h1 : 547474636800 * sigmaPE p a * sigmaPE q b * sigmaPE r c =
        13 * (42113433600 * sigmaPE p a * sigmaPE q b * sigmaPE r c) := by ring
    have h2 : 2 * (274265585295 * p ^ a * q ^ b * r ^ c) =
        13 * (42194705430 * p ^ a * q ^ b * r ^ c) := by ring
    omega
  -- 4. (2, 1)
  · norm_num [sigmaPE_31_2, sigmaPE_47_1] at heq_main hm_def_gen hlt
    have ha1 : a = 1 := by
      by_contra h
      have hpa : 861 ^ 2 ≤ p ^ a := le_trans (Nat.pow_le_pow_left hp861 2)
        (Nat.pow_le_pow_right (by omega) (by omega))
      have : 3848905905 * 861 ^ 2 * 863 * 865 ≤ 3848905905 * p ^ a * q ^ b * r ^ c :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpa) hqb_ge) hrc_ge
      omega
    have hb1 : b = 1 := by
      by_contra h
      have hqb : 863 ^ 2 ≤ q ^ b := le_trans (Nat.pow_le_pow_left (by omega : 863 ≤ q) 2)
        (Nat.pow_le_pow_right (by omega) (by omega))
      have : 3848905905 * 861 * 863 ^ 2 * 865 ≤ 3848905905 * p ^ a * q ^ b * r ^ c :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpa_ge) hqb) hrc_ge
      omega
    have hc1 : c = 1 := by
      by_contra h
      have hrc : 865 ^ 2 ≤ r ^ c := le_trans (Nat.pow_le_pow_left (by omega : 865 ≤ r) 2)
        (Nat.pow_le_pow_right (by omega) (by omega))
      have : 3848905905 * 861 * 863 * 865 ^ 2 ≤ 3848905905 * p ^ a * q ^ b * r ^ c :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpa_ge) hqb_ge) hrc
      omega
    subst ha1; subst hb1; subst hc1
    rw [sigmaPE_one, sigmaPE_one, sigmaPE_one, pow_one, pow_one, pow_one] at heq_main
    rw [sigmaPE_one, sigmaPE_one, pow_one, pow_one] at hm_def_gen
    exact close_21_111 hp hq hp_odd hq_odd hp861 hqlt hrlt hm_def_gen heq_main
  -- 5. (2, 2): pure AM-GM contradiction
  · norm_num [sigmaPE_31_2, sigmaPE_47_2] at hm_def_gen hlt
    have ha1 : a = 1 := by
      by_contra h
      have hpa : 861 ^ 2 ≤ p ^ a := le_trans (Nat.pow_le_pow_left hp861 2)
        (Nat.pow_le_pow_right (by omega) (by omega))
      have : 180898577535 * 861 ^ 2 * 863 * 865 ≤ 180898577535 * p ^ a * q ^ b * r ^ c :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpa) hqb_ge) hrc_ge
      omega
    have hb1 : b = 1 := by
      by_contra h
      have hqb : 863 ^ 2 ≤ q ^ b := le_trans (Nat.pow_le_pow_left (by omega : 863 ≤ q) 2)
        (Nat.pow_le_pow_right (by omega) (by omega))
      have : 180898577535 * 861 * 863 ^ 2 * 865 ≤ 180898577535 * p ^ a * q ^ b * r ^ c :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpa_ge) hqb) hrc_ge
      omega
    have hc1 : c = 1 := by
      by_contra h
      have hrc : 865 ^ 2 ≤ r ^ c := le_trans (Nat.pow_le_pow_left (by omega : 865 ≤ r) 2)
        (Nat.pow_le_pow_right (by omega) (by omega))
      have : 180898577535 * 861 * 863 * 865 ^ 2 ≤ 180898577535 * p ^ a * q ^ b * r ^ c :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpa_ge) hqb_ge) hrc
      omega
    subst ha1; subst hb1; subst hc1
    rw [sigmaPE_one, sigmaPE_one, pow_one, pow_one] at hm_def_gen
    rw [pow_one, pow_one, pow_one] at hlt
    exact close_22_111 hp861 hqlt hrlt (by omega) hm_def_gen
  -- 6. (2, 3): size violation
  · norm_num at hM_lt
  -- 7. (3, 1): 13 ∣ σ(M) and 13 ∣ M forces 13 ∣ 30
  · norm_num [sigmaPE_31_3, sigmaPE_47_1] at heq_main
    have h1 : 238312488960 * sigmaPE p a * sigmaPE q b * sigmaPE r c =
        13 * (18331729920 * sigmaPE p a * sigmaPE q b * sigmaPE r c) := by ring
    have h2 : 2 * (119316083055 * p ^ a * q ^ b * r ^ c) =
        13 * (18356320470 * p ^ a * q ^ b * r ^ c) := by ring
    omega
  -- 8..9. (3, 2), (3, 3): size violations
  · norm_num at hM_lt
  · norm_num at hM_lt

/- ### 8. Unpack H3 specification and assemble final theorem -/

private lemma h3_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1.H3 := by
  intro xs ys hspec _hp n hlt hw hdef
  rcases hspec with ⟨hfor, hfold, hlen⟩
  rcases xs with _ | ⟨⟨r0, f0⟩, xs1⟩; · cases hfor
  rcases xs1 with _ | ⟨⟨r1, f1⟩, xs2⟩; · cases hfor with | cons _ h => cases h
  rcases xs2 with _ | ⟨⟨r2, f2⟩, xs3⟩
  · cases hfor with | cons _ h => cases h with | cons _ h => cases h
  rcases xs3 with _ | ⟨⟨r3, f3⟩, xs4⟩
  · cases hfor with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs4 with _ | ⟨⟨r4, f4⟩, xs5⟩
  · cases hfor with
    | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs5 with _ | ⟨⟨r5, e31⟩, xs6⟩
  · cases hfor with
    | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs6 with _ | ⟨⟨r6, e47⟩, xs7⟩
  · cases hfor with
    | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs7 with _ | ⟨_, _⟩
  swap
  · cases hfor with
    | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases List.forall₂_cons.mp hfor with ⟨⟨_, hr0, _, hf0⟩, hfor1⟩
  rcases List.forall₂_cons.mp hfor1 with ⟨⟨_, hr1, _, hf1⟩, hfor2⟩
  rcases List.forall₂_cons.mp hfor2 with ⟨⟨_, hr2, _, hf2⟩, hfor3⟩
  rcases List.forall₂_cons.mp hfor3 with ⟨⟨_, hr3, _, hf3⟩, hfor4⟩
  rcases List.forall₂_cons.mp hfor4 with ⟨⟨_, hr4, _, hf4⟩, hfor5⟩
  rcases List.forall₂_cons.mp hfor5 with ⟨⟨_, hr5, he31, _⟩, hfor6⟩
  rcases List.forall₂_cons.mp hfor6 with ⟨⟨_, hr6, he47, _⟩, _⟩
  dsimp only at hr0 hf0 hr1 hf1 hr2 hf2 hr3 hf3 hr4 hf4 hr5 he31 hr6 he47
  have hf0_eq : f0 = 1 := (hf0 rfl).symm
  have hf1_eq : f1 = 1 := (hf1 rfl).symm
  have hf2_eq : f2 = 1 := (hf2 rfl).symm
  have hf3_eq : f3 = 1 := (hf3 rfl).symm
  have hf4_eq : f4 = 1 := (hf4 rfl).symm
  subst hr0; subst hf0_eq; subst hr1; subst hf1_eq; subst hr2; subst hf2_eq
  subst hr3; subst hf3_eq; subst hr4; subst hf4_eq; subst hr5; subst hr6
  rcases ys with _ | ⟨⟨p, a⟩, ys1⟩; · simp at hlen
  rcases ys1 with _ | ⟨⟨q, b⟩, ys2⟩; · simp at hlen
  rcases ys2 with _ | ⟨⟨r, c⟩, ys3⟩; · simp at hlen
  rcases ys3 with _ | ⟨_, _⟩; swap; · simp at hlen
  dsimp only [List.foldr] at hfold
  rcases hfold with ⟨hp861, _, hp, hp_odd, ha, hqlt, _, hq, hq_odd, hb, hrlt, _, hr, hr_odd, hc, _⟩
  have hn_eq : n = 85215 * 31 ^ e31 * 47 ^ e47 * p ^ a * q ^ b * r ^ c := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [hn_eq] at hlt hw hdef
  have hsig30 := force_excess_eq_30 he31 he47 hp hq hr hp_odd hq_odd hr_odd hp861 hqlt hrlt ha hb hc hlt hw hdef
  exact close_excess_30 he31 he47 hp hq hr hp_odd hq_odd hp861 hqlt hrlt ha hb hc hlt hdef hsig30

end Erdos470Cutoff861H3

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1.H3 :=
  Erdos470Cutoff861H3.h3_proof
