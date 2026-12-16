import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1

/-!
# Cutoff-63 Closure for `[(3,1,true),(5,1,true),(13,1,false),(19,1,false),(41,1,false),(43,1,false),(59,1,false),(61,1,false)]` + 2 Primes (`n < 10^21`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2`:
`closes [(3,1,true),(5,1,true),(13,1,false),(19,1,false),(41,1,false),(43,1,false),(59,1,false),(61,1,false)] 63 2 (10 ^ 21)`.

## Proof structure
1. **Part A (`p1 ≤ 277` and `Δ = σ(n) - 2n = 30`, 100% symbolic):**
   - Multiplicative divisor-sum ratio bounds over all 8 variable prime powers give `p1 ≤ 277`.
   - `base3705_goodCov` certifies `GoodCov (3705).divisors 2965` (covering `[50, 2965]`).
   - Coprime lifts (`goodCov_mul_prime_pow`) over `41^e41, 43^e43, 59^e59, 61^e61` and already-dividing
     prime-power lifts (`goodCov_mul_div_prime_pow`) over `13^(e13-1)` (using `[113, 125]` on divisors of
     `3·5·19·41 = 11685`) and `19^(e19-1)` (using `[52, 70]` on divisors of `3·5·13·41 = 7995`),
     followed by coprime lifts over `p1^a1` and `p2^a2`, yield `GoodCov n.divisors U` with
     `3705 · U = 2965 · n`.
   - Deficiency of `n / p2^a2` with `p2 ≥ 65` forces `32 · Δ < n`, so `Δ ≤ U` and `Δ < n`.
     Hence `n.Weird` forces `Δ < 50`.
   - From `24 ∣ σ(3) · σ(5) ∣ σ(n)`, `3 ∣ n`, and `Odd n`, we get `Δ % 12 = 6`, so `Δ ∈ {6, 18, 30, 42}`.
     Explicit proper-divisor subsets `{1, 5}`, `{5, 13}`, `{3, 5, 15, 19}` rule out `6, 18, 42`,
     forcing `σ(n) = 2n + 30`.
2. **Part B (`σ(n) = 2n + 30` → `False`):**
   - Size under `10^21` caps `a1 ≤ 4`, `a2 ≤ 4`, and all prefix powers.
   - For `a2 = 1`, `σ(n) = 2n + 30` with `D = 2A - SA > 0` forces `D ∣ (SA - 30)`.
   - For every `a2 ≥ 2`, `SA < D · p2 < SA + D` uniquely forces `p2 = SA / D + 1`, giving an exact
     equality check `D · p2 ^ a2 = SA · sigmaPE p2 (a2 - 1) - 30`.
   - Seven compact `decide +kernel` shards over `checkPowFrom` / `checkP1` / `checkA1` / `checkA2`
     (total 12,653 steps, no primality tests needed) eliminate every remaining configuration.

## Attribution
- Erdős Problem #470 (`odd_weird_10_pow_21`), Wenjie Fang (2022), *Odd weird numbers*, `arXiv:2207.12906`.
- Defining reduction blob `ff9f4a21ff408db9ba3135f069a2f9aeb14514c6`.
- Adapts the pure-`ℕ` `sigmaPE` and `GoodCov` 3705 interval-lifting machinery from `@bdolan02`'s
  accepted Erdős #470 closures (including cutoff 711 H1 and cutoff 775 H1).
- Proof formalization of `H2`: `@bdolan02`.
-/

namespace Erdos470Cutoff63H2

private def LIMIT : ℕ := 10 ^ 21

/- ### Part 1: Pure-`ℕ` `sigmaPE`, multiplicative divisor sum, and pseudoperfect helper -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ k ih => simp only [sigmaPE]; omega

private lemma base_le_pow {p e : ℕ} (hp : 1 ≤ p) (he : 1 ≤ e) : p ≤ p ^ e := by
  calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ e := Nat.pow_le_pow_right hp he

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_one (p : ℕ) : sigmaPE p 1 = p + 1 := by
  simp [sigmaPE, add_comm]

private lemma sigmaPE_mul_pred_lt {p : ℕ} (hp : 1 < p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p ^ (e + 1) := by
  have h : sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
    induction e with
    | zero => simp [sigmaPE]; omega
    | succ k ih =>
      rw [sigmaPE, add_mul]
      have h1 : p ^ (k + 1) * (p - 1) + p ^ (k + 1) = p ^ (k + 2) := by
        rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p), ← pow_succ]
      have h2 : k + 1 + 1 = k + 2 := by omega
      rw [h2]; omega
  omega

private lemma sigmaPE_ratio_lt_of_ge {p c : ℕ} (hc : 1 < c) (hcp : c ≤ p) (a : ℕ) :
    sigmaPE p a * (c - 1) < c * p ^ a := by
  have hp1 : 1 < p := lt_of_lt_of_le hc hcp
  have h1 : sigmaPE p a * (p - 1) < p * p ^ a := by
    simpa [pow_succ'] using sigmaPE_mul_pred_lt hp1 a
  have h2 : sigmaPE p a * (p - 1) * (c - 1) < p * p ^ a * (c - 1) :=
    Nat.mul_lt_mul_of_pos_right h1 (by omega)
  have h3 : p * (c - 1) ≤ c * (p - 1) := by
    have hpc : p * (c - 1) + p = p * c := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ c)]
    have hcp' : c * (p - 1) + c = c * p := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p)]
    have hcomm : p * c = c * p := mul_comm p c
    omega
  have h4 : p * p ^ a * (c - 1) ≤ c * p ^ a * (p - 1) := by
    calc p * p ^ a * (c - 1) = p ^ a * (p * (c - 1)) := by ring
      _ ≤ p ^ a * (c * (p - 1)) := Nat.mul_le_mul_left _ h3
      _ = c * p ^ a * (p - 1) := by ring
  have h5 : sigmaPE p a * (c - 1) * (p - 1) < c * p ^ a * (p - 1) := by
    have heq : sigmaPE p a * (c - 1) * (p - 1) = sigmaPE p a * (p - 1) * (c - 1) := by ring
    rw [heq]; exact lt_of_lt_of_le h2 h4
  exact Nat.lt_of_mul_lt_mul_right h5

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma pseudoperfect_of_sub_eq {n : ℕ} (hn : 0 < n)
    (hab : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hprop : ∑ d ∈ n.properDivisors, d + n = ∑ d ∈ n.divisors, d :=
    (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)).symm
  have hsdiff : ∑ d ∈ n.properDivisors \ T, d + ∑ d ∈ T, d = ∑ d ∈ n.properDivisors, d :=
    Finset.sum_sdiff hT
  omega

private lemma subset_properDivisors_of_sum_lt {n : ℕ} {S : Finset ℕ}
    (hS : S ⊆ n.divisors) (hsum : ∑ d ∈ S, d < n) :
    S ⊆ n.properDivisors := by
  intro d hd
  have hmem := Nat.mem_divisors.mp (hS hd)
  rw [Nat.mem_properDivisors]
  refine ⟨hmem.1, ?_⟩
  have hle : d ≤ ∑ x ∈ S, x := Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hd
  omega

/- ### Part 2: `GoodCov` over `[50, U]` and coprime / dividing prime-power lifting -/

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
    unfold canMake at h
    split_ifs at h with hle
    · simp only [Bool.or_eq_true] at h
      rcases h with h1 | h2
      · rcases ih hds_nd h1 with ⟨S, hSsub, hSsum⟩
        have hd_notS : d ∉ S := fun hm => hd_not (List.mem_toFinset.mp (hSsub hm))
        refine ⟨insert d S, ?_, ?_⟩
        · rw [List.toFinset_cons]; exact Finset.insert_subset_insert d hSsub
        · rw [Finset.sum_insert hd_notS, hSsum]; omega
      · rcases ih hds_nd h2 with ⟨S, hSsub, hSsum⟩
        exact ⟨S, by rw [List.toFinset_cons]; exact Finset.Subset.trans hSsub (Finset.subset_insert d _), hSsum⟩
    · rcases ih hds_nd h with ⟨S, hSsub, hSsum⟩
      exact ⟨S, by rw [List.toFinset_cons]; exact Finset.Subset.trans hSsub (Finset.subset_insert d _), hSsum⟩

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
  · rcases hcov (s - d) (by omega) (by omega) with ⟨S, hSsub, hSsum⟩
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

private def win13List : List ℕ := [1, 3, 5, 15, 19, 41, 57, 95, 123]
private def win19List : List ℕ := [1, 3, 5, 13, 15, 39, 41, 65]

private lemma win13_cov : ∀ t, 113 ≤ t → t < 113 + 13 → HasSum (11685 : ℕ).divisors t := by
  have hchk : (List.range 126).all (fun s => decide (s < 113) || canMake win13List s) = true := by
    decide +kernel
  have hnd : win13List.Nodup := by decide
  have hsub : win13List.toFinset ⊆ (11685 : ℕ).divisors := by
    have hall : win13List.all (fun d => decide (11685 % d = 0 ∧ d ≠ 0)) = true := by decide
    intro d hd
    have h1 := List.all_eq_true.mp hall d (List.mem_toFinset.mp hd)
    simp only [decide_eq_true_eq] at h1
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, by norm_num⟩
  intro t hlo hhi
  have h1 := List.all_eq_true.mp hchk t (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with hlt | hmk
  · omega
  · rcases canMake_sound hnd hmk with ⟨S, hSsub, hSsum⟩
    exact ⟨S, Finset.Subset.trans hSsub hsub, hSsum⟩

private lemma win19_cov : ∀ t, 52 ≤ t → t < 52 + 19 → HasSum (7995 : ℕ).divisors t := by
  have hchk : (List.range 71).all (fun s => decide (s < 52) || canMake win19List s) = true := by
    decide +kernel
  have hnd : win19List.Nodup := by decide
  have hsub : win19List.toFinset ⊆ (7995 : ℕ).divisors := by
    have hall : win19List.all (fun d => decide (7995 % d = 0 ∧ d ≠ 0)) = true := by decide
    intro d hd
    have h1 := List.all_eq_true.mp hall d (List.mem_toFinset.mp hd)
    simp only [decide_eq_true_eq] at h1
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, by norm_num⟩
  intro t hlo hhi
  have h1 := List.all_eq_true.mp hchk t (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with hlt | hmk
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

private lemma goodCov_mul_div_prime_pow {m m_cop U p c : ℕ}
    (hm : 0 < m) (hp : p.Prime)
    (hsub : m_cop ∣ m) (hnd : ¬ p ∣ m_cop)
    (hcov : GoodCov m.divisors U)
    (hwin : ∀ t, c ≤ t → t < c + p → HasSum m_cop.divisors t)
    (hstep : 50 * p + c + p ≤ U + 1)
    (k : ℕ) :
    GoodCov (m * p ^ k).divisors (U * p ^ k) := by
  have hppos : 0 < p := hp.pos
  induction k with
  | zero => simpa using hcov
  | succ k ih =>
    have hpk_pos : 0 < p ^ k := Nat.pow_pos hppos
    have hUk_ge : U ≤ U * p ^ k := Nat.le_mul_of_pos_right U hpk_pos
    have hcop_sub : m_cop.divisors ⊆ (m * p ^ (k + 1)).divisors := by
      intro x hx
      have hxd := Nat.dvd_of_mem_divisors hx
      exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (dvd_trans hxd hsub) _, by positivity⟩
    have hprev_sub : (m * p ^ k).divisors ⊆ (m * p ^ (k + 1)).divisors := by
      intro x hx
      have hxd := Nat.dvd_of_mem_divisors hx
      refine Nat.mem_divisors.mpr ⟨?_, by positivity⟩
      rw [show m * p ^ (k + 1) = (m * p ^ k) * p by rw [pow_succ]; ring]
      exact dvd_mul_of_dvd_left hxd p
    have himg_sub : (m * p ^ k).divisors.image (p * ·) ⊆ (m * p ^ (k + 1)).divisors := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
      have hdvd := Nat.dvd_of_mem_divisors hd
      refine Nat.mem_divisors.mpr ⟨?_, by positivity⟩
      rw [show m * p ^ (k + 1) = p * (m * p ^ k) by rw [pow_succ]; ring]
      exact mul_dvd_mul_left p hdvd
    have hdisj : Disjoint m_cop.divisors ((m * p ^ k).divisors.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨d, _, rfl⟩
      exact hnd (dvd_trans (dvd_mul_right p d) (Nat.dvd_of_mem_divisors hx1))
    intro s hlo hhi
    by_cases hsU : s ≤ U * p ^ k
    · rcases ih s hlo hsU with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub hprev_sub, hSsum⟩
    · set r := (s - c) % p
      set q := (s - c) / p
      set t := c + r
      have hr_lt : r < p := Nat.mod_lt _ hppos
      have hdm : p * q + r = s - c := Nat.div_add_mod (s - c) p
      have hs_eq : t + p * q = s := by omega
      have hq_lo : 50 ≤ q := by
        have h1 : p * 50 ≤ p * q := by omega
        exact Nat.le_of_mul_le_mul_left h1 hppos
      have hq_hi : q ≤ U * p ^ k := by
        have h1 : p * q ≤ p * (U * p ^ k) := by
          have : p * (U * p ^ k) = U * p ^ (k + 1) := by rw [pow_succ]; ring
          omega
        exact Nat.le_of_mul_le_mul_left h1 hppos
      have h1 : HasSum m_cop.divisors t := hwin t (by omega) (by omega)
      have h2 : HasSum ((m * p ^ k).divisors.image (p * ·)) (p * q) :=
        hasSum_image_mul hppos (ih q hq_lo hq_hi)
      rcases hasSum_disjoint_union hdisj h1 h2 with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset hcop_sub himg_sub), by omega⟩

private lemma goodCov_mul_prime_pow {m U p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hnd : ¬ p ∣ m) (hcov : GoodCov m.divisors U) (hstep : 51 * p + 49 ≤ U) (e : ℕ) :
    GoodCov (m * p ^ e).divisors (U * p ^ e) :=
  goodCov_mul_div_prime_pow hm hp dvd_rfl hnd hcov (fun t ht1 ht2 => hcov t ht1 (by omega))
    (by omega) e

/- ### Part 3: Part A — Symbolic reduction to `p1 ≤ 277` and `σ(n) = 2n + 30` -/

private lemma p1_le_277
    {e13 e19 e41 e43 e59 e61 a1 a2 p1 p2 n : ℕ}
    (hp12 : p1 + 2 ≤ p2)
    (hn_eq : n = 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 * p1 ^ a1 * p2 ^ a2)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 *
      sigmaPE 59 e59 * sigmaPE 61 e61 * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hab : 2 * n < ∑ d ∈ n.divisors, d) :
    p1 ≤ 277 := by
  by_contra hgt
  have hp1_278 : 278 ≤ p1 := by omega
  have hr13 := sigmaPE_ratio_lt_of_ge (p := 13) (c := 13) (by omega) (le_refl 13) e13
  have hr19 := sigmaPE_ratio_lt_of_ge (p := 19) (c := 19) (by omega) (le_refl 19) e19
  have hr41 := sigmaPE_ratio_lt_of_ge (p := 41) (c := 41) (by omega) (le_refl 41) e41
  have hr43 := sigmaPE_ratio_lt_of_ge (p := 43) (c := 43) (by omega) (le_refl 43) e43
  have hr59 := sigmaPE_ratio_lt_of_ge (p := 59) (c := 59) (by omega) (le_refl 59) e59
  have hr61 := sigmaPE_ratio_lt_of_ge (p := 61) (c := 61) (by omega) (le_refl 61) e61
  have hrp1 := sigmaPE_ratio_lt_of_ge (p := p1) (c := 278) (by omega) hp1_278 a1
  have hrp2 := sigmaPE_ratio_lt_of_ge (p := p2) (c := 280) (by omega) (by omega) a2
  have hm1 := Nat.mul_lt_mul'' hr13 hr19
  have hm2 := Nat.mul_lt_mul'' hm1 hr41
  have hm3 := Nat.mul_lt_mul'' hm2 hr43
  have hm4 := Nat.mul_lt_mul'' hm3 hr59
  have hm5 := Nat.mul_lt_mul'' hm4 hr61
  have hm6 := Nat.mul_lt_mul'' hm5 hrp1
  have hm7 := Nat.mul_lt_mul'' hm6 hrp2
  have hconst : 24 * (13 * 19 * 41 * 43 * 59 * 61 * 278 * 280) ≤
      2 * 15 * (12 * 18 * 40 * 42 * 58 * 60 * 277 * 279) := by norm_num
  set Q := 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 * p1 ^ a1 * p2 ^ a2
  have hscale : (∑ d ∈ n.divisors, d) * (12 * 18 * 40 * 42 * 58 * 60 * 277 * 279) <
      2 * n * (12 * 18 * 40 * 42 * 58 * 60 * 277 * 279) := by
    have hlhs : (∑ d ∈ n.divisors, d) * (12 * 18 * 40 * 42 * 58 * 60 * 277 * 279) =
        24 * (sigmaPE 13 e13 * 12 * (sigmaPE 19 e19 * 18) * (sigmaPE 41 e41 * 40) *
          (sigmaPE 43 e43 * 42) * (sigmaPE 59 e59 * 58) * (sigmaPE 61 e61 * 60) *
          (sigmaPE p1 a1 * 277) * (sigmaPE p2 a2 * 279)) := by rw [hsig_eq]; ring
    have hmid : 24 * (13 * 13 ^ e13 * (19 * 19 ^ e19) * (41 * 41 ^ e41) * (43 * 43 ^ e43) *
          (59 * 59 ^ e59) * (61 * 61 ^ e61) * (278 * p1 ^ a1) * (280 * p2 ^ a2)) =
        24 * (13 * 19 * 41 * 43 * 59 * 61 * 278 * 280) * Q := by dsimp only [Q]; ring
    have hrhs : 2 * n * (12 * 18 * 40 * 42 * 58 * 60 * 277 * 279) =
        2 * 15 * (12 * 18 * 40 * 42 * 58 * 60 * 277 * 279) * Q := by rw [hn_eq]; dsimp only [Q]; ring
    calc (∑ d ∈ n.divisors, d) * (12 * 18 * 40 * 42 * 58 * 60 * 277 * 279)
        < 24 * (13 * 19 * 41 * 43 * 59 * 61 * 278 * 280) * Q := by
          rw [hlhs, ← hmid]; exact Nat.mul_lt_mul_of_pos_left hm7 (by norm_num)
      _ ≤ 2 * 15 * (12 * 18 * 40 * 42 * 58 * 60 * 277 * 279) * Q :=
          Nat.mul_le_mul_right Q hconst
      _ = 2 * n * (12 * 18 * 40 * 42 * 58 * 60 * 277 * 279) := hrhs.symm
  have hlt := Nat.lt_of_mul_lt_mul_right hscale
  omega

private lemma partA_goodCov
    {e13 e19 e41 e43 e59 e61 a1 a2 p1 p2 n : ℕ}
    (he13 : 1 ≤ e13) (he19 : 1 ≤ e19) (he41 : 1 ≤ e41)
    (he43 : 1 ≤ e43) (he59 : 1 ≤ e59) (he61 : 1 ≤ e61)
    (ha1 : 1 ≤ a1)
    (hp1_ge : 63 ≤ p1) (hp1_le : p1 ≤ 277) (hp12 : p1 + 2 ≤ p2) (hp2_le : p2 ≤ 700000000)
    (hp1 : p1.Prime) (hp2 : p2.Prime)
    (hn_eq : n = 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 * p1 ^ a1 * p2 ^ a2) :
    ∃ U_n, GoodCov n.divisors U_n ∧ 3705 * U_n = 2965 * n := by
  have h41_pow : 41 ≤ 41 ^ e41 := base_le_pow (by norm_num) he41
  have h43_pow : 43 ≤ 43 ^ e43 := base_le_pow (by norm_num) he43
  have h59_pow : 59 ≤ 59 ^ e59 := base_le_pow (by norm_num) he59
  have h61_pow : 61 ≤ 61 ^ e61 := base_le_pow (by norm_num) he61
  have hp1_pow : p1 ≤ p1 ^ a1 := base_le_pow (by omega) ha1
  have hndvd_prime_mul : ∀ {q a b : ℕ}, q.Prime → ¬ q ∣ a → ¬ q ∣ b → ¬ q ∣ a * b :=
    fun hq ha hb h => (hq.dvd_mul.mp h).elim ha hb
  have hndvd_prime_pow : ∀ {q r e : ℕ}, q.Prime → r.Prime → q ≠ r → ¬ q ∣ r ^ e := by
    intro q r e hq hr hne h
    have h1 := hq.dvd_of_dvd_pow h
    exact hne ((hr.eq_one_or_self_of_dvd q h1).resolve_left hq.ne_one)
  have hnd41 : ¬ 41 ∣ 3705 := by decide
  have hc1 := goodCov_mul_prime_pow (by norm_num : 0 < 3705) (by norm_num : Nat.Prime 41) hnd41
    base3705_goodCov (by norm_num) e41
  have hnd43 : ¬ 43 ∣ 3705 * 41 ^ e41 :=
    hndvd_prime_mul (by norm_num) (by decide) (hndvd_prime_pow (by norm_num) (by norm_num) (by omega))
  have hc2 := goodCov_mul_prime_pow (by positivity) (by norm_num : Nat.Prime 43) hnd43 hc1
    (by have := Nat.mul_le_mul_left 2965 h41_pow; omega) e43
  have hnd59 : ¬ 59 ∣ 3705 * 41 ^ e41 * 43 ^ e43 :=
    hndvd_prime_mul (by norm_num)
      (hndvd_prime_mul (by norm_num) (by decide) (hndvd_prime_pow (by norm_num) (by norm_num) (by omega)))
      (hndvd_prime_pow (by norm_num) (by norm_num) (by omega))
  have hc3 := goodCov_mul_prime_pow (by positivity) (by norm_num : Nat.Prime 59) hnd59 hc2
    (by have := Nat.mul_le_mul (Nat.mul_le_mul_left 2965 h41_pow) h43_pow; omega) e59
  have hnd61 : ¬ 61 ∣ 3705 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 :=
    hndvd_prime_mul (by norm_num)
      (hndvd_prime_mul (by norm_num)
        (hndvd_prime_mul (by norm_num) (by decide) (hndvd_prime_pow (by norm_num) (by norm_num) (by omega)))
        (hndvd_prime_pow (by norm_num) (by norm_num) (by omega)))
      (hndvd_prime_pow (by norm_num) (by norm_num) (by omega))
  have hc4 := goodCov_mul_prime_pow (by positivity) (by norm_num : Nat.Prime 61) hnd61 hc3
    (by
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 2965 h41_pow) h43_pow
      have h2 := Nat.mul_le_mul h1 h59_pow
      omega) e61
  have hU4_ge : 18813034705 ≤ 2965 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 := by
    have h1 := Nat.mul_le_mul_left 2965 h41_pow
    have h2 := Nat.mul_le_mul h1 h43_pow
    have h3 := Nat.mul_le_mul h2 h59_pow
    have h4 := Nat.mul_le_mul h3 h61_pow
    omega
  have hdvd11685 : 11685 ∣ 3705 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 := by
    have h41_d : 41 ∣ 41 ^ e41 := dvd_pow_self 41 (by omega)
    have h1 : 11685 ∣ 3705 * 41 ^ e41 := by
      obtain ⟨r, hr⟩ := h41_d
      refine ⟨13 * r, ?_⟩
      rw [hr]; ring
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _) _
  have hc5 := goodCov_mul_div_prime_pow (by positivity) (by norm_num : Nat.Prime 13)
    hdvd11685 (by decide) hc4 win13_cov (by omega) (e13 - 1)
  have hdvd7995 : 7995 ∣ 3705 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 * 13 ^ (e13 - 1) := by
    have h41_d : 41 ∣ 41 ^ e41 := dvd_pow_self 41 (by omega)
    have h1 : 7995 ∣ 3705 * 41 ^ e41 := by
      obtain ⟨r, hr⟩ := h41_d
      refine ⟨19 * r, ?_⟩
      rw [hr]; ring
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _) _) _
  have hU5_ge : 18813034705 ≤
      2965 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 * 13 ^ (e13 - 1) :=
    le_trans hU4_ge (Nat.le_mul_of_pos_right _ (by positivity))
  have hc6 := goodCov_mul_div_prime_pow (by positivity) (by norm_num : Nat.Prime 19)
    hdvd7995 (by decide) hc5 win19_cov (by omega) (e19 - 1)
  have hM_reord :
      3705 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 * 13 ^ (e13 - 1) * 19 ^ (e19 - 1) =
      15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 := by
    have h13 : 13 * 13 ^ (e13 - 1) = 13 ^ e13 := by
      conv_rhs => rw [show e13 = (e13 - 1) + 1 by omega, pow_succ']
    have h19 : 19 * 19 ^ (e19 - 1) = 19 ^ e19 := by
      conv_rhs => rw [show e19 = (e19 - 1) + 1 by omega, pow_succ']
    calc 3705 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 * 13 ^ (e13 - 1) * 19 ^ (e19 - 1)
        = 15 * (13 * 13 ^ (e13 - 1)) * (19 * 19 ^ (e19 - 1)) * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 := by ring
      _ = 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 := by rw [h13, h19]
  rw [hM_reord] at hc6
  have hU6_ge : 18813034705 ≤
      2965 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 * 13 ^ (e13 - 1) * 19 ^ (e19 - 1) :=
    le_trans hU5_ge (Nat.le_mul_of_pos_right _ (by positivity))
  have hnd_M_of_gt : ∀ {q : ℕ}, q.Prime → 61 < q →
      ¬ q ∣ 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 := by
    intro q hq hqgt
    have h15 : ¬ q ∣ 15 := by
      intro hd; have := Nat.le_of_dvd (by norm_num) hd; omega
    exact hndvd_prime_mul hq
      (hndvd_prime_mul hq
        (hndvd_prime_mul hq
          (hndvd_prime_mul hq
            (hndvd_prime_mul hq
              (hndvd_prime_mul hq h15 (hndvd_prime_pow hq (by norm_num) (by omega)))
              (hndvd_prime_pow hq (by norm_num) (by omega)))
            (hndvd_prime_pow hq (by norm_num) (by omega)))
          (hndvd_prime_pow hq (by norm_num) (by omega)))
        (hndvd_prime_pow hq (by norm_num) (by omega)))
      (hndvd_prime_pow hq (by norm_num) (by omega))
  have hc7 := goodCov_mul_prime_pow (by positivity) hp1 (hnd_M_of_gt hp1 (by omega)) hc6
    (by omega) a1
  have hnd_p2 : ¬ p2 ∣ 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 * p1 ^ a1 :=
    hndvd_prime_mul hp2 (hnd_M_of_gt hp2 (by omega)) (hndvd_prime_pow hp2 hp1 (by omega))
  have hU7_ge : 18813034705 * 63 ≤
      2965 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 * 13 ^ (e13 - 1) * 19 ^ (e19 - 1) * p1 ^ a1 :=
    Nat.mul_le_mul hU6_ge (le_trans hp1_ge hp1_pow)
  have hc8 := goodCov_mul_prime_pow (Nat.mul_pos (by positivity) (Nat.pow_pos hp1.pos)) hp2 hnd_p2 hc7 (by omega) a2
  rw [← hn_eq] at hc8
  refine ⟨_, hc8, ?_⟩
  rw [hn_eq]
  have h13 : 13 * 13 ^ (e13 - 1) = 13 ^ e13 := by
    conv_rhs => rw [show e13 = (e13 - 1) + 1 by omega, pow_succ']
  have h19 : 19 * 19 ^ (e19 - 1) = 19 ^ e19 := by
    conv_rhs => rw [show e19 = (e19 - 1) + 1 by omega, pow_succ']
  calc 3705 * (2965 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 * 13 ^ (e13 - 1) * 19 ^ (e19 - 1) *
          p1 ^ a1 * p2 ^ a2)
      = 2965 * (15 * (13 * 13 ^ (e13 - 1)) * (19 * 19 ^ (e19 - 1)) *
          41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 * p1 ^ a1 * p2 ^ a2) := by ring
    _ = 2965 * (15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 *
          p1 ^ a1 * p2 ^ a2) := by rw [h13, h19]

private lemma delta_mod12 {n s : ℕ} (hodd : Odd n) (h3 : 3 ∣ n) (h12 : 12 ∣ s) (hab : 2 * n < s) :
    (s - 2 * n) % 12 = 6 := by
  obtain ⟨k1, hk1⟩ := hodd
  obtain ⟨k2, hk2⟩ := h3
  obtain ⟨k3, hk3⟩ := h12
  omega

private lemma partA_eq_thirty
    {e13 e19 e41 e43 e59 e61 a1 a2 p1 p2 n : ℕ}
    (he13 : 1 ≤ e13) (he19 : 1 ≤ e19) (he41 : 1 ≤ e41)
    (he43 : 1 ≤ e43) (he59 : 1 ≤ e59) (he61 : 1 ≤ e61)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2)
    (hp1_ge : 63 ≤ p1) (hp12 : p1 + 2 ≤ p2)
    (hp1 : p1.Prime) (hp2 : p2.Prime)
    (hodd1 : Odd p1) (hodd2 : Odd p2)
    (hn_eq : n = 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 * p1 ^ a1 * p2 ^ a2)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 *
      sigmaPE 59 e59 * sigmaPE 61 e61 * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hA_def : 24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 *
      sigmaPE 59 e59 * sigmaPE 61 e61 * sigmaPE p1 a1 <
      2 * (15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 * p1 ^ a1))
    (hn_lt : n < LIMIT)
    (hweird : n.Weird) :
    p1 ≤ 277 ∧ ∑ d ∈ n.divisors, d = 2 * n + 30 := by
  have h13_pow : 13 ≤ 13 ^ e13 := base_le_pow (by norm_num) he13
  have h19_pow : 19 ≤ 19 ^ e19 := base_le_pow (by norm_num) he19
  have h41_pow : 41 ≤ 41 ^ e41 := base_le_pow (by norm_num) he41
  have h43_pow : 43 ≤ 43 ^ e43 := base_le_pow (by norm_num) he43
  have h59_pow : 59 ≤ 59 ^ e59 := base_le_pow (by norm_num) he59
  have h61_pow : 61 ≤ 61 ^ e61 := base_le_pow (by norm_num) he61
  have hp1_pow : p1 ≤ p1 ^ a1 := base_le_pow (by omega) ha1
  have hp2_pow : p2 ≤ p2 ^ a2 := base_le_pow (by omega) ha2
  have hM_ge : 23508362085 ≤ 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 := by
    have h1 := Nat.mul_le_mul_left 15 h13_pow
    have h2 := Nat.mul_le_mul h1 h19_pow
    have h3 := Nat.mul_le_mul h2 h41_pow
    have h4 := Nat.mul_le_mul h3 h43_pow
    have h5 := Nat.mul_le_mul h4 h59_pow
    have h6 := Nat.mul_le_mul h5 h61_pow
    omega
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 : 0 < 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 := by omega
    have h2 : 0 < p1 ^ a1 := by omega
    have h3 : 0 < p2 ^ a2 := by omega
    exact Nat.mul_pos (Nat.mul_pos h1 h2) h3
  have hab : 2 * n < ∑ d ∈ n.divisors, d := by
    have h := hweird.1
    rw [Nat.Abundant] at h
    have hprop := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    omega
  have hp1_le : p1 ≤ 277 := p1_le_277 hp12 hn_eq hsig_eq hab
  have hp2_le : p2 ≤ 700000000 := by
    by_contra hgt
    have hgt' : 700000001 ≤ p2 := by omega
    have h1 : 23508362085 * 63 ≤
        15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 * p1 ^ a1 :=
      Nat.mul_le_mul hM_ge (le_trans hp1_ge hp1_pow)
    have h2 : 23508362085 * 63 * 700000001 ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul h1 (le_trans hgt' hp2_pow)
    unfold LIMIT at hn_lt; omega
  obtain ⟨U_n, hc8, hU_rel⟩ := partA_goodCov he13 he19 he41 he43 he59 he61 ha1
    hp1_ge hp1_le hp12 hp2_le hp1 hp2 hn_eq
  -- Bound excess `Δ = σ(n) - 2n` via deficiency of `A = n / p2^a2`
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hΔ_lt : 32 * Δ < n := by
    have hrp2 := sigmaPE_ratio_lt_of_ge (p := p2) (c := 65) (by omega) (by omega) a2
    have hmul := Nat.mul_lt_mul'' hA_def hrp2
    have hlhs : (∑ d ∈ n.divisors, d) * 64 =
        24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 *
        sigmaPE 59 e59 * sigmaPE 61 e61 * sigmaPE p1 a1 * (sigmaPE p2 a2 * 64) := by
      rw [hsig_eq]; ring
    have hrhs : 130 * n =
        2 * (15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 * p1 ^ a1) *
        (65 * p2 ^ a2) := by rw [hn_eq]; ring
    have hsig_lt : (∑ d ∈ n.divisors, d) * 64 < 130 * n := by rwa [hlhs, hrhs]
    omega
  have hΔ_le_U : Δ ≤ U_n := by omega
  have hΔ_lt_50 : Δ < 50 := by
    by_contra hge
    rcases hc8 Δ (by omega) hΔ_le_U with ⟨S, hSsub, hSsum⟩
    have hSprop : S ⊆ n.properDivisors := subset_properDivisors_of_sum_lt hSsub (by omega)
    exact hweird.2 (pseudoperfect_of_sub_eq hn_pos hab hSprop hSsum)
  -- 5. Modular constraint `Δ % 12 = 6` + explicit exclusions for `6, 18, 42`
  have hodd_n : Odd n := by
    rw [hn_eq]
    have h15 : Odd (15 : ℕ) := ⟨7, by norm_num⟩
    have h13 : Odd (13 ^ e13) := Odd.pow ⟨6, by norm_num⟩
    have h19 : Odd (19 ^ e19) := Odd.pow ⟨9, by norm_num⟩
    have h41 : Odd (41 ^ e41) := Odd.pow ⟨20, by norm_num⟩
    have h43 : Odd (43 ^ e43) := Odd.pow ⟨21, by norm_num⟩
    have h59 : Odd (59 ^ e59) := Odd.pow ⟨29, by norm_num⟩
    have h61 : Odd (61 ^ e61) := Odd.pow ⟨30, by norm_num⟩
    exact (((((((h15.mul h13).mul h19).mul h41).mul h43).mul h59).mul h61).mul hodd1.pow).mul hodd2.pow
  have h3_dvd_n : 3 ∣ n := by
    rw [hn_eq]
    refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      ⟨5, by norm_num⟩ _) _) _) _) _) _) _) _
  have h12_dvd_sig : 12 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]
    refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      ⟨2, by norm_num⟩ _) _) _) _) _) _) _) _
  have hΔ_mod12 : Δ % 12 = 6 := delta_mod12 hodd_n h3_dvd_n h12_dvd_sig hab
  have h3705_dvd : 3705 ∣ n := by
    rw [hn_eq]
    have h13d : 13 ∣ 13 ^ e13 := dvd_pow_self 13 (by omega)
    have h19d : 19 ∣ 19 ^ e19 := dvd_pow_self 19 (by omega)
    have h1 : 3705 ∣ 15 * 13 ^ e13 * 19 ^ e19 := by
      obtain ⟨r1, hr1⟩ := h13d
      obtain ⟨r2, hr2⟩ := h19d
      refine ⟨r1 * r2, ?_⟩
      rw [hr1, hr2]; ring
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _) _) _) _) _
  have hn_ge : 23508362085 ≤ n := by
    rw [hn_eq]
    have h1 : 0 < p1 ^ a1 := by omega
    have h2 : 0 < p2 ^ a2 := by omega
    exact le_trans hM_ge (le_trans (Nat.le_mul_of_pos_right _ h1) (Nat.le_mul_of_pos_right _ h2))
  have hdvd_prop : ∀ d, d ∣ 3705 → d < 100 → d ∈ n.properDivisors := by
    intro d hd hlt
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans hd h3705_dvd, by omega⟩
  have hne6 : Δ ≠ 6 := by
    intro h6
    have hT : ({1, 5} : Finset ℕ) ⊆ n.properDivisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hdvd_prop 1 (by decide) (by norm_num)
      · exact hdvd_prop 5 (by decide) (by norm_num)
    exact hweird.2 (pseudoperfect_of_sub_eq hn_pos hab hT
      (by change ∑ d ∈ ({1, 5} : Finset ℕ), d = Δ; rw [h6]; decide))
  have hne18 : Δ ≠ 18 := by
    intro h18
    have hT : ({5, 13} : Finset ℕ) ⊆ n.properDivisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hdvd_prop 5 (by decide) (by norm_num)
      · exact hdvd_prop 13 (by decide) (by norm_num)
    exact hweird.2 (pseudoperfect_of_sub_eq hn_pos hab hT
      (by change ∑ d ∈ ({5, 13} : Finset ℕ), d = Δ; rw [h18]; decide))
  have hne42 : Δ ≠ 42 := by
    intro h42
    have hT : ({3, 5, 15, 19} : Finset ℕ) ⊆ n.properDivisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hdvd_prop 3 (by decide) (by norm_num)
      · exact hdvd_prop 5 (by decide) (by norm_num)
      · exact hdvd_prop 15 (by decide) (by norm_num)
      · exact hdvd_prop 19 (by decide) (by norm_num)
    exact hweird.2 (pseudoperfect_of_sub_eq hn_pos hab hT
      (by change ∑ d ∈ ({3, 5, 15, 19} : Finset ℕ), d = Δ; rw [h42]; decide))
  exact ⟨hp1_le, by omega⟩

/- ### Part 4: Part B — Sharded kernel verifier for `σ(n) = 2n + 30` -/

private lemma p2_eq_div_add_one {A SA p2 k : ℕ}
    (hp2 : 2 ≤ p2) (hSA30 : 30 < SA) (hdef : SA < 2 * A)
    (heq : SA * sigmaPE p2 (k + 2) = 2 * A * p2 ^ (k + 2) + 30) :
    p2 = SA / (2 * A - SA) + 1 ∧
    (2 * A - SA) * p2 ^ (k + 2) = SA * sigmaPE p2 (k + 1) - 30 := by
  set D := 2 * A - SA
  have hD_pos : 0 < D := by omega
  have hsig1 : sigmaPE p2 (k + 2) = sigmaPE p2 (k + 1) + p2 ^ (k + 2) := rfl
  have hsig2 : sigmaPE p2 (k + 1) = sigmaPE p2 k + p2 ^ (k + 1) := rfl
  have hD_eq : D * p2 ^ (k + 2) = SA * sigmaPE p2 (k + 1) - 30 := by
    have h1 : D * p2 ^ (k + 2) + SA * p2 ^ (k + 2) = 2 * A * p2 ^ (k + 2) := by
      rw [← add_mul, Nat.sub_add_cancel (le_of_lt hdef)]
    have h2 : SA * sigmaPE p2 (k + 2) = SA * sigmaPE p2 (k + 1) + SA * p2 ^ (k + 2) := by
      rw [hsig1, mul_add]
    omega
  have hp2_pow_pos : 0 < p2 ^ (k + 1) := Nat.pow_pos (by omega)
  have hDp2_gt : SA < D * p2 := by
    have h1 : SA * p2 ^ (k + 1) < D * p2 ^ (k + 2) := by
      have h2 : SA * sigmaPE p2 (k + 1) = SA * sigmaPE p2 k + SA * p2 ^ (k + 1) := by
        rw [hsig2, mul_add]
      have h3 : 1 ≤ sigmaPE p2 k := by
        cases k with
        | zero => simp [sigmaPE]
        | succ m =>
          have : 0 < p2 ^ (m + 1) := Nat.pow_pos (by omega)
          simp only [sigmaPE]; omega
      have h4 : SA ≤ SA * sigmaPE p2 k := Nat.le_mul_of_pos_right SA h3
      omega
    have h2 : SA * p2 ^ (k + 1) < (D * p2) * p2 ^ (k + 1) := by
      rwa [show (D * p2) * p2 ^ (k + 1) = D * p2 ^ (k + 2) by rw [pow_succ]; ring]
    exact Nat.lt_of_mul_lt_mul_right h2
  have hDp2_lt : D * p2 < SA + D := by
    by_contra hge
    have h1 : SA ≤ D * (p2 - 1) := by
      have : D * (p2 - 1) + D = D * p2 := by
        rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p2)]
      omega
    have hlt_sig : sigmaPE p2 k * (p2 - 1) < p2 ^ (k + 1) := sigmaPE_mul_pred_lt (by omega) k
    have hsub_eq : (D * p2 - SA) * p2 ^ (k + 1) = SA * sigmaPE p2 k - 30 := by
      have ha : (D * p2 - SA) * p2 ^ (k + 1) + SA * p2 ^ (k + 1) = D * p2 ^ (k + 2) := by
        rw [← add_mul, Nat.sub_add_cancel (le_of_lt hDp2_gt), pow_succ]; ring
      have hb : SA * sigmaPE p2 (k + 1) = SA * sigmaPE p2 k + SA * p2 ^ (k + 1) := by
        rw [hsig2, mul_add]
      omega
    have h2 : D * p2 ^ (k + 1) * (p2 - 1) ≤ (D * p2 - SA) * p2 ^ (k + 1) * (p2 - 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : D ≤ D * p2 - SA))
    have h3 : SA * p2 ^ (k + 1) ≤ D * p2 ^ (k + 1) * (p2 - 1) := by
      have : D * p2 ^ (k + 1) * (p2 - 1) = D * (p2 - 1) * p2 ^ (k + 1) := by ring
      rw [this]; exact Nat.mul_le_mul_right _ h1
    have h4 : (SA * sigmaPE p2 k - 30) * (p2 - 1) < SA * p2 ^ (k + 1) := by
      have ha : (SA * sigmaPE p2 k - 30) * (p2 - 1) ≤ SA * sigmaPE p2 k * (p2 - 1) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      have hb : SA * sigmaPE p2 k * (p2 - 1) < SA * p2 ^ (k + 1) := by
        rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hlt_sig (by omega)
      exact lt_of_le_of_lt ha hb
    rw [hsub_eq] at h2
    omega
  have hp2_eq : p2 = SA / D + 1 := by
    have hdm : D * (SA / D) + SA % D = SA := Nat.div_add_mod SA D
    have hmlt : SA % D < D := Nat.mod_lt SA hD_pos
    have hlo : D * (SA / D) < D * p2 := by omega
    have hhi : D * p2 < D * (SA / D + 2) := by
      have : D * (SA / D + 2) = D * (SA / D) + 2 * D := by ring
      omega
    have h1 : SA / D < p2 := Nat.lt_of_mul_lt_mul_left hlo
    have h2 : p2 < SA / D + 2 := Nat.lt_of_mul_lt_mul_left hhi
    omega
  exact ⟨hp2_eq, hD_eq⟩

private def checkA2 (A SA p1 : ℕ) : Bool :=
  if 2 * A ≤ SA then true
  else
    let D := 2 * A - SA
    let p2min := p1 + 2
    let ok1 :=
      if LIMIT ≤ A * p2min then true
      else if SA * (p2min + 1) ≤ 2 * A * p2min then true
      else (SA - 30) % D != 0
    let p2 := SA / D + 1
    let ok2 :=
      if LIMIT ≤ A * p2min ^ 2 then true
      else D * p2 ^ 2 != SA * sigmaPE p2 1 - 30
    let ok3 :=
      if LIMIT ≤ A * p2min ^ 3 then true
      else D * p2 ^ 3 != SA * sigmaPE p2 2 - 30
    let ok4 :=
      if LIMIT ≤ A * p2min ^ 4 then true
      else D * p2 ^ 4 != SA * sigmaPE p2 3 - 30
    ok1 && ok2 && ok3 && ok4

private lemma checkA2_sound {A SA p1 p2 a2 : ℕ}
    (hok : checkA2 A SA p1 = true)
    (hp1 : 63 ≤ p1) (hp12 : p1 + 2 ≤ p2) (ha2 : 1 ≤ a2) (ha2_le : a2 ≤ 4)
    (hSA30 : 30 < SA) (hdef : SA < 2 * A)
    (hlim : A * p2 ^ a2 < LIMIT)
    (heq : SA * sigmaPE p2 a2 = 2 * A * p2 ^ a2 + 30) :
    False := by
  unfold checkA2 at hok
  rw [if_neg (by omega : ¬ 2 * A ≤ SA)] at hok
  dsimp only at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hok1, hok2⟩, hok3⟩, hok4⟩ := hok
  set D := 2 * A - SA
  set p2min := p1 + 2
  have hp2_ge : p2min ≤ p2 := hp12
  have hp2_pow_ge : p2min ^ a2 ≤ p2 ^ a2 := Nat.pow_le_pow_left hp2_ge a2
  have hlim_min : A * p2min ^ a2 < LIMIT := lt_of_le_of_lt (Nat.mul_le_mul_left A hp2_pow_ge) hlim
  interval_cases a2
  · rw [pow_one] at hlim_min hlim heq
    rw [if_neg (by omega : ¬ LIMIT ≤ A * p2min)] at hok1
    have hab1 : 2 * A * p2min < SA * (p2min + 1) := by
      have h1 : SA * (p2 + 1) = SA * p2 + SA := by ring
      have h2 : D * p2 = SA - 30 := by
        have : D * p2 + SA * p2 = 2 * A * p2 := by
          rw [← add_mul, Nat.sub_add_cancel (le_of_lt hdef)]
        rw [sigmaPE_one] at heq; omega
      have h3 : D * p2min ≤ D * p2 := Nat.mul_le_mul_left D hp2_ge
      have h4 : D * p2min + SA * p2min = 2 * A * p2min := by
        rw [← add_mul, Nat.sub_add_cancel (le_of_lt hdef)]
      have h5 : SA * (p2min + 1) = SA * p2min + SA := by ring
      omega
    rw [if_neg (by omega : ¬ SA * (p2min + 1) ≤ 2 * A * p2min)] at hok1
    simp only [bne_iff_ne, ne_eq] at hok1
    have hmul : D * p2 = SA - 30 := by
      have h1 : SA * (p2 + 1) = SA * p2 + SA := by ring
      have h2 : D * p2 + SA * p2 = 2 * A * p2 := by
        rw [← add_mul, Nat.sub_add_cancel (le_of_lt hdef)]
      rw [sigmaPE_one] at heq; omega
    exact hok1 (by rw [← hmul, Nat.mul_mod_right])
  · rw [if_neg (by omega : ¬ LIMIT ≤ A * p2min ^ 2)] at hok2
    simp only [bne_iff_ne, ne_eq] at hok2
    obtain ⟨hp2_eq, hD_eq⟩ := p2_eq_div_add_one (k := 0) (by omega) hSA30 hdef heq
    rw [← hp2_eq] at hok2
    exact hok2 hD_eq
  · rw [if_neg (by omega : ¬ LIMIT ≤ A * p2min ^ 3)] at hok3
    simp only [bne_iff_ne, ne_eq] at hok3
    obtain ⟨hp2_eq, hD_eq⟩ := p2_eq_div_add_one (k := 1) (by omega) hSA30 hdef heq
    rw [← hp2_eq] at hok3
    exact hok3 hD_eq
  · rw [if_neg (by omega : ¬ LIMIT ≤ A * p2min ^ 4)] at hok4
    simp only [bne_iff_ne, ne_eq] at hok4
    obtain ⟨hp2_eq, hD_eq⟩ := p2_eq_div_add_one (k := 2) (by omega) hSA30 hdef heq
    rw [← hp2_eq] at hok4
    exact hok4 hD_eq

private def checkA1 (M SM p1 : ℕ) : Bool :=
  let p2min := p1 + 2
  let A1 := M * p1
  if LIMIT ≤ A1 * p2min then true
  else if !checkA2 A1 (SM * sigmaPE p1 1) p1 then false
  else
    let A2 := M * p1 ^ 2
    if LIMIT ≤ A2 * p2min then true
    else if !checkA2 A2 (SM * sigmaPE p1 2) p1 then false
    else
      let A3 := M * p1 ^ 3
      if LIMIT ≤ A3 * p2min then true
      else if !checkA2 A3 (SM * sigmaPE p1 3) p1 then false
      else
        let A4 := M * p1 ^ 4
        if LIMIT ≤ A4 * p2min then true
        else checkA2 A4 (SM * sigmaPE p1 4) p1

private lemma checkA1_sound {M SM p1 p2 a1 a2 : ℕ}
    (hok : checkA1 M SM p1 = true)
    (hp1 : 63 ≤ p1) (hp12 : p1 + 2 ≤ p2)
    (ha1 : 1 ≤ a1) (ha1_le : a1 ≤ 4) (ha2 : 1 ≤ a2) (ha2_le : a2 ≤ 4)
    (hSM30 : 30 < SM)
    (hdef : SM * sigmaPE p1 a1 < 2 * (M * p1 ^ a1))
    (hlim : M * p1 ^ a1 * p2 ^ a2 < LIMIT)
    (heq : SM * sigmaPE p1 a1 * sigmaPE p2 a2 = 2 * (M * p1 ^ a1) * p2 ^ a2 + 30) :
    False := by
  have hp2_pow : p1 + 2 ≤ p2 ^ a2 := le_trans hp12 (by
    calc p2 = p2 ^ 1 := (pow_one p2).symm
      _ ≤ p2 ^ a2 := Nat.pow_le_pow_right (by omega) ha2)
  have hSA30 : 30 < SM * sigmaPE p1 a1 := by
    have := Nat.le_mul_of_pos_right SM (sigmaPE_pos p1 a1)
    omega
  have hlim_k : ∀ k, k ≤ a1 → M * p1 ^ k * (p1 + 2) < LIMIT := by
    intro k hk
    have h1 : p1 ^ k ≤ p1 ^ a1 := Nat.pow_le_pow_right (by omega) hk
    have h2 : M * p1 ^ k * (p1 + 2) ≤ M * p1 ^ a1 * p2 ^ a2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left M h1) hp2_pow
    exact lt_of_le_of_lt h2 hlim
  unfold checkA1 at hok
  dsimp only at hok
  have h1 := hlim_k 1 ha1
  rw [pow_one] at h1
  rw [if_neg (by omega : ¬ LIMIT ≤ M * p1 * (p1 + 2))] at hok
  cases hc1 : checkA2 (M * p1) (SM * sigmaPE p1 1) p1
  · rw [hc1] at hok; simp at hok
  · rw [hc1] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    interval_cases a1
    · rw [pow_one] at hdef hlim heq
      exact checkA2_sound hc1 hp1 hp12 ha2 ha2_le hSA30 hdef hlim heq
    · have h2 := hlim_k 2 (by omega)
      rw [if_neg (by omega : ¬ LIMIT ≤ M * p1 ^ 2 * (p1 + 2))] at hok
      cases hc2 : checkA2 (M * p1 ^ 2) (SM * sigmaPE p1 2) p1
      · rw [hc2] at hok; simp at hok
      · exact checkA2_sound hc2 hp1 hp12 ha2 ha2_le hSA30 hdef hlim heq
    · have h2 := hlim_k 2 (by omega)
      rw [if_neg (by omega : ¬ LIMIT ≤ M * p1 ^ 2 * (p1 + 2))] at hok
      cases hc2 : checkA2 (M * p1 ^ 2) (SM * sigmaPE p1 2) p1
      · rw [hc2] at hok; simp at hok
      · rw [hc2] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        have h3 := hlim_k 3 (by omega)
        rw [if_neg (by omega : ¬ LIMIT ≤ M * p1 ^ 3 * (p1 + 2))] at hok
        cases hc3 : checkA2 (M * p1 ^ 3) (SM * sigmaPE p1 3) p1
        · rw [hc3] at hok; simp at hok
        · exact checkA2_sound hc3 hp1 hp12 ha2 ha2_le hSA30 hdef hlim heq
    · have h2 := hlim_k 2 (by omega)
      rw [if_neg (by omega : ¬ LIMIT ≤ M * p1 ^ 2 * (p1 + 2))] at hok
      cases hc2 : checkA2 (M * p1 ^ 2) (SM * sigmaPE p1 2) p1
      · rw [hc2] at hok; simp at hok
      · rw [hc2] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        have h3 := hlim_k 3 (by omega)
        rw [if_neg (by omega : ¬ LIMIT ≤ M * p1 ^ 3 * (p1 + 2))] at hok
        cases hc3 : checkA2 (M * p1 ^ 3) (SM * sigmaPE p1 3) p1
        · rw [hc3] at hok; simp at hok
        · rw [hc3] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
          have h4 := hlim_k 4 (by omega)
          rw [if_neg (by omega : ¬ LIMIT ≤ M * p1 ^ 4 * (p1 + 2))] at hok
          exact checkA2_sound hok hp1 hp12 ha2 ha2_le hSA30 hdef hlim heq

private def checkP1 (M SM : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | cnt + 1, p =>
    if SM * p * (p + 2) ≤ 2 * M * (p - 1) * (p + 1) then true
    else if checkA1 M SM p then checkP1 M SM cnt (p + 2)
    else false

private lemma checkP1_sound {M SM p1 p2 a1 a2 : ℕ} :
    ∀ (cnt p0 : ℕ),
      checkP1 M SM cnt p0 = true →
      63 ≤ p0 → p0 ≤ p1 → p1 < p0 + 2 * cnt → (p1 - p0) % 2 = 0 →
      p1 + 2 ≤ p2 →
      1 ≤ a1 → a1 ≤ 4 → 1 ≤ a2 → a2 ≤ 4 →
      30 < SM →
      SM * sigmaPE p1 a1 < 2 * (M * p1 ^ a1) →
      M * p1 ^ a1 * p2 ^ a2 < LIMIT →
      SM * sigmaPE p1 a1 * sigmaPE p2 a2 = 2 * (M * p1 ^ a1) * p2 ^ a2 + 30 →
      False
  | 0, _, _, _, _, hlt, _, _, _, _, _, _, _, _, _, _ => by omega
  | cnt + 1, p0, hok, hp0, hge, hlt, hpar, hp12, ha1, ha1_le, ha2, ha2_le, hSM30, hdef, hlim, heq => by
    unfold checkP1 at hok
    by_cases hstop : SM * p0 * (p0 + 2) ≤ 2 * M * (p0 - 1) * (p0 + 1)
    · have hr1 := sigmaPE_ratio_lt_of_ge (p := p1) (c := p0) (by omega) hge a1
      have hr2 := sigmaPE_ratio_lt_of_ge (p := p2) (c := p0 + 2) (by omega) (by omega) a2
      have hm := Nat.mul_lt_mul'' hr1 hr2
      have h1 : SM * sigmaPE p1 a1 * sigmaPE p2 a2 * ((p0 - 1) * (p0 + 1)) <
          SM * p0 * (p0 + 2) * (p1 ^ a1 * p2 ^ a2) := by
        have hlhs : SM * sigmaPE p1 a1 * sigmaPE p2 a2 * ((p0 - 1) * (p0 + 1)) =
            SM * (sigmaPE p1 a1 * (p0 - 1) * (sigmaPE p2 a2 * (p0 + 1))) := by ring
        have hrhs : SM * p0 * (p0 + 2) * (p1 ^ a1 * p2 ^ a2) =
            SM * (p0 * p1 ^ a1 * ((p0 + 2) * p2 ^ a2)) := by ring
        rw [hlhs, hrhs]
        exact Nat.mul_lt_mul_of_pos_left hm (by omega)
      have h2 : SM * p0 * (p0 + 2) * (p1 ^ a1 * p2 ^ a2) ≤
          2 * (M * p1 ^ a1) * p2 ^ a2 * ((p0 - 1) * (p0 + 1)) := by
        have hrhs : 2 * (M * p1 ^ a1) * p2 ^ a2 * ((p0 - 1) * (p0 + 1)) =
            2 * M * (p0 - 1) * (p0 + 1) * (p1 ^ a1 * p2 ^ a2) := by ring
        rw [hrhs]; exact Nat.mul_le_mul_right _ hstop
      have h3 := Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)
      omega
    · rw [if_neg hstop] at hok
      cases ha1_ok : checkA1 M SM p0
      · rw [ha1_ok] at hok; simp at hok
      · rw [ha1_ok] at hok; simp only [↓reduceIte] at hok
        by_cases heqp : p1 = p0
        · subst heqp
          exact checkA1_sound ha1_ok hp0 hp12 ha1 ha1_le ha2 ha2_le hSM30 hdef hlim heq
        · exact checkP1_sound cnt (p0 + 2) hok (by omega) (by omega) (by omega) (by omega)
            hp12 ha1 ha1_le ha2 ha2_le hSM30 hdef hlim heq

private def checkPowFrom (p rem : ℕ) (nxt : ℕ → ℕ → Bool) (M SM : ℕ) :
    ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, pe, se =>
    if LIMIT ≤ M * pe * rem * 4095 then true
    else if nxt (M * pe) (SM * se) then
      checkPowFrom p rem nxt M SM fuel (pe * p) (se + pe * p)
    else false

private lemma checkPowFrom_sound {p rem : ℕ} {nxt : ℕ → ℕ → Bool} {M SM e : ℕ}
    (hp : 1 ≤ p) (fuel e0 : ℕ)
    (hok : checkPowFrom p rem nxt M SM fuel (p ^ e0) (sigmaPE p e0) = true)
    (hle : e0 ≤ e)
    (hcap : LIMIT ≤ M * p ^ (e0 + fuel) * rem * 4095)
    (hlim : M * p ^ e * rem * 4095 < LIMIT) :
    nxt (M * p ^ e) (SM * sigmaPE p e) = true := by
  induction fuel generalizing e0 with
  | zero =>
    have hpow : p ^ e0 ≤ p ^ e := Nat.pow_le_pow_right hp hle
    have h1 : M * p ^ e0 * rem * 4095 ≤ M * p ^ e * rem * 4095 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow))
    simp only [Nat.add_zero] at hcap
    omega
  | succ fuel ih =>
    unfold checkPowFrom at hok
    have hpow : p ^ e0 ≤ p ^ e := Nat.pow_le_pow_right hp hle
    have hlt0 : M * p ^ e0 * rem * 4095 < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow))) hlim
    rw [if_neg (by omega : ¬ LIMIT ≤ M * p ^ e0 * rem * 4095)] at hok
    cases hnxt : nxt (M * p ^ e0) (SM * sigmaPE p e0)
    · rw [hnxt] at hok; simp at hok
    · rw [hnxt] at hok; simp only [↓reduceIte] at hok
      by_cases heq : e = e0
      · subst heq; exact hnxt
      · have hpow_succ : p ^ e0 * p = p ^ (e0 + 1) := by rw [pow_succ]
        have hsig_succ : sigmaPE p e0 + p ^ e0 * p = sigmaPE p (e0 + 1) := by
          rw [hpow_succ]; rfl
        rw [hsig_succ, hpow_succ] at hok
        have hcap' : LIMIT ≤ M * p ^ (e0 + 1 + fuel) * rem * 4095 := by
          rwa [show e0 + 1 + fuel = e0 + (fuel + 1) by omega]
        exact ih (e0 + 1) hok (by omega) hcap'

private def check61 (M SM : ℕ) : Bool :=
  checkPowFrom 61 1 (fun m s => checkP1 m s 108 63) M SM 4 61 62

private def check59 (M SM : ℕ) : Bool :=
  checkPowFrom 59 61 check61 M SM 4 59 60

private def check43 (M SM : ℕ) : Bool :=
  checkPowFrom 43 (59 * 61) check59 M SM 5 43 44

private def check41 (M SM : ℕ) : Bool :=
  checkPowFrom 41 (43 * 59 * 61) check43 M SM 5 41 42

private def check19All (M SM : ℕ) : Bool :=
  checkPowFrom 19 (41 * 43 * 59 * 61) check41 M SM 6 19 20

private lemma cert_1_1 : check41 (15 * 13 * 19) (24 * 14 * 20) = true := by
  decide +kernel

private lemma cert_1_2 : check41 (15 * 13 * 19 ^ 2) (24 * 14 * sigmaPE 19 2) = true := by
  decide +kernel

private lemma cert_1_3 :
    checkPowFrom 19 (41 * 43 * 59 * 61) check41 (15 * 13) (24 * 14) 4 (19 ^ 3) (sigmaPE 19 3) = true := by
  decide +kernel

private lemma cert_2_1 : check41 (15 * 13 ^ 2 * 19) (24 * sigmaPE 13 2 * 20) = true := by
  decide +kernel

private lemma cert_2_2 :
    checkPowFrom 19 (41 * 43 * 59 * 61) check41 (15 * 13 ^ 2) (24 * sigmaPE 13 2) 5 (19 ^ 2) (sigmaPE 19 2) = true := by
  decide +kernel

private lemma cert_3 : check19All (15 * 13 ^ 3) (24 * sigmaPE 13 3) = true := by
  decide +kernel

private lemma cert_4 :
    checkPowFrom 13 (19 * 41 * 43 * 59 * 61) check19All 15 24 4 (13 ^ 4) (sigmaPE 13 4) = true := by
  decide +kernel

private lemma check41_contra
    {M19 S19 e41 e43 e59 e61 a1 a2 p1 p2 : ℕ}
    (hok : check41 M19 S19 = true)
    (hM19_ge : 3705 ≤ M19) (hS19_ge : 31 ≤ S19)
    (he41 : 1 ≤ e41) (he43 : 1 ≤ e43) (he59 : 1 ≤ e59) (he61 : 1 ≤ e61)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2)
    (hp1_ge : 63 ≤ p1) (hp1_le : p1 ≤ 277) (hp12 : p1 + 2 ≤ p2) (hodd1 : Odd p1)
    (hA_def : S19 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE 59 e59 * sigmaPE 61 e61 * sigmaPE p1 a1 <
      2 * (M19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 * p1 ^ a1))
    (hn_lt : M19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 * p1 ^ a1 * p2 ^ a2 < LIMIT)
    (heq : S19 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE 59 e59 * sigmaPE 61 e61 *
      sigmaPE p1 a1 * sigmaPE p2 a2 =
      2 * (M19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 * p1 ^ a1) * p2 ^ a2 + 30) :
    False := by
  have h41_pow : 41 ≤ 41 ^ e41 := base_le_pow (by norm_num) he41
  have h43_pow : 43 ≤ 43 ^ e43 := base_le_pow (by norm_num) he43
  have h59_pow : 59 ≤ 59 ^ e59 := base_le_pow (by norm_num) he59
  have h61_pow : 61 ≤ 61 ^ e61 := base_le_pow (by norm_num) he61
  have hp1_pow : 63 ≤ p1 ^ a1 := le_trans hp1_ge (by
    calc p1 = p1 ^ 1 := (pow_one p1).symm
      _ ≤ p1 ^ a1 := Nat.pow_le_pow_right (by omega) ha1)
  have hp2_pow : 65 ≤ p2 ^ a2 := le_trans (by omega : 65 ≤ p2) (by
    calc p2 = p2 ^ 1 := (pow_one p2).symm
      _ ≤ p2 ^ a2 := Nat.pow_le_pow_right (by omega) ha2)
  have hp12_4095 : 4095 ≤ p1 ^ a1 * p2 ^ a2 := by
    have := Nat.mul_le_mul hp1_pow hp2_pow; omega
  have hlim41 : M19 * 41 ^ e41 * (43 * 59 * 61) * 4095 < LIMIT := by
    have h1 : 43 * 59 * 61 ≤ 43 ^ e43 * 59 ^ e59 * 61 ^ e61 :=
      Nat.mul_le_mul (Nat.mul_le_mul h43_pow h59_pow) h61_pow
    have h2 : M19 * 41 ^ e41 * (43 * 59 * 61) * 4095 ≤
        M19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 * p1 ^ a1 * p2 ^ a2 := by
      have : M19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 * p1 ^ a1 * p2 ^ a2 =
          (M19 * 41 ^ e41) * (43 ^ e43 * 59 ^ e59 * 61 ^ e61) * (p1 ^ a1 * p2 ^ a2) := by ring
      rw [this]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) hp12_4095
    exact lt_of_le_of_lt h2 hn_lt
  have hcap41 : LIMIT ≤ M19 * 41 ^ (1 + 5) * (43 * 59 * 61) * 4095 := by
    have := Nat.mul_le_mul_right (41 ^ (1 + 5) * (43 * 59 * 61) * 4095) hM19_ge
    unfold LIMIT; omega
  have hok43 : check43 (M19 * 41 ^ e41) (S19 * sigmaPE 41 e41) = true :=
    checkPowFrom_sound (p := 41) (by omega) 5 1 (by simpa [check41, sigmaPE_one] using hok)
      he41 hcap41 hlim41
  set M41 := M19 * 41 ^ e41
  set S41 := S19 * sigmaPE 41 e41
  have hM41_ge : 151905 ≤ M41 := by have := Nat.mul_le_mul hM19_ge h41_pow; omega
  have hlim43 : M41 * 43 ^ e43 * (59 * 61) * 4095 < LIMIT := by
    have h1 : 59 * 61 ≤ 59 ^ e59 * 61 ^ e61 := Nat.mul_le_mul h59_pow h61_pow
    have h2 : M41 * 43 ^ e43 * (59 * 61) * 4095 ≤
        M41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 * p1 ^ a1 * p2 ^ a2 := by
      have : M41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 * p1 ^ a1 * p2 ^ a2 =
          (M41 * 43 ^ e43) * (59 ^ e59 * 61 ^ e61) * (p1 ^ a1 * p2 ^ a2) := by ring
      rw [this]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) hp12_4095
    exact lt_of_le_of_lt h2 hn_lt
  have hcap43 : LIMIT ≤ M41 * 43 ^ (1 + 5) * (59 * 61) * 4095 := by
    have := Nat.mul_le_mul_right (43 ^ (1 + 5) * (59 * 61) * 4095) hM41_ge
    unfold LIMIT; omega
  have hok59 : check59 (M41 * 43 ^ e43) (S41 * sigmaPE 43 e43) = true :=
    checkPowFrom_sound (p := 43) (by omega) 5 1 (by simpa [check43, sigmaPE_one] using hok43)
      he43 hcap43 hlim43
  set M43 := M41 * 43 ^ e43
  set S43 := S41 * sigmaPE 43 e43
  have hM43_ge : 6531915 ≤ M43 := by have := Nat.mul_le_mul hM41_ge h43_pow; omega
  have hlim59 : M43 * 59 ^ e59 * 61 * 4095 < LIMIT := by
    have h2 : M43 * 59 ^ e59 * 61 * 4095 ≤
        M43 * 59 ^ e59 * 61 ^ e61 * p1 ^ a1 * p2 ^ a2 := by
      have : M43 * 59 ^ e59 * 61 ^ e61 * p1 ^ a1 * p2 ^ a2 =
          (M43 * 59 ^ e59) * 61 ^ e61 * (p1 ^ a1 * p2 ^ a2) := by ring
      rw [this]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h61_pow) hp12_4095
    exact lt_of_le_of_lt h2 hn_lt
  have hcap59 : LIMIT ≤ M43 * 59 ^ (1 + 4) * 61 * 4095 := by
    have := Nat.mul_le_mul_right (59 ^ (1 + 4) * 61 * 4095) hM43_ge
    unfold LIMIT; omega
  have hok61 : check61 (M43 * 59 ^ e59) (S43 * sigmaPE 59 e59) = true :=
    checkPowFrom_sound (p := 59) (by omega) 4 1 (by simpa [check59, sigmaPE_one] using hok59)
      he59 hcap59 hlim59
  set M59 := M43 * 59 ^ e59
  set S59 := S43 * sigmaPE 59 e59
  have hM59_ge : 385382985 ≤ M59 := by have := Nat.mul_le_mul hM43_ge h59_pow; omega
  have hlim61 : M59 * 61 ^ e61 * 1 * 4095 < LIMIT := by
    have h2 : M59 * 61 ^ e61 * 1 * 4095 ≤ M59 * 61 ^ e61 * p1 ^ a1 * p2 ^ a2 := by
      have : M59 * 61 ^ e61 * p1 ^ a1 * p2 ^ a2 = M59 * 61 ^ e61 * (p1 ^ a1 * p2 ^ a2) := by ring
      rw [this, mul_one]; exact Nat.mul_le_mul_left _ hp12_4095
    exact lt_of_le_of_lt h2 hn_lt
  have hcap61 : LIMIT ≤ M59 * 61 ^ (1 + 4) * 1 * 4095 := by
    have := Nat.mul_le_mul_right (61 ^ (1 + 4) * 1 * 4095) hM59_ge
    unfold LIMIT; omega
  have hokP1 : checkP1 (M59 * 61 ^ e61) (S59 * sigmaPE 61 e61) 108 63 = true :=
    checkPowFrom_sound (p := 61) (by omega) 4 1 (by simpa [check61, sigmaPE_one] using hok61)
      he61 hcap61 hlim61
  set M := M59 * 61 ^ e61
  set SM := S59 * sigmaPE 61 e61
  have hM_ge : 23508362085 ≤ M := by have := Nat.mul_le_mul hM59_ge h61_pow; omega
  have ha1_le : a1 ≤ 4 := by
    by_contra hgt
    have hge5 : 5 ≤ a1 := by omega
    have hpow5 : 63 ^ 5 ≤ p1 ^ a1 :=
      le_trans (Nat.pow_le_pow_right (by norm_num) hge5) (Nat.pow_le_pow_left hp1_ge a1)
    have h1 : 23508362085 * 63 ^ 5 * 65 ≤ M * p1 ^ a1 * p2 ^ a2 :=
      Nat.mul_le_mul (Nat.mul_le_mul hM_ge hpow5) hp2_pow
    unfold LIMIT at hn_lt; omega
  have ha2_le : a2 ≤ 4 := by
    by_contra hgt
    have hge5 : 5 ≤ a2 := by omega
    have hpow5 : 65 ^ 5 ≤ p2 ^ a2 :=
      le_trans (Nat.pow_le_pow_right (by norm_num) hge5) (Nat.pow_le_pow_left (by omega) a2)
    have h1 : 23508362085 * 63 * 65 ^ 5 ≤ M * p1 ^ a1 * p2 ^ a2 :=
      Nat.mul_le_mul (Nat.mul_le_mul hM_ge hp1_pow) hpow5
    unfold LIMIT at hn_lt; omega
  have hSM30 : 30 < SM := by
    have h1 : S19 ≤ S41 := Nat.le_mul_of_pos_right _ (sigmaPE_pos 41 e41)
    have h2 : S41 ≤ S43 := Nat.le_mul_of_pos_right _ (sigmaPE_pos 43 e43)
    have h3 : S43 ≤ S59 := Nat.le_mul_of_pos_right _ (sigmaPE_pos 59 e59)
    have h4 : S59 ≤ SM := Nat.le_mul_of_pos_right _ (sigmaPE_pos 61 e61)
    omega
  have hpar : (p1 - 63) % 2 = 0 := by obtain ⟨t, ht⟩ := hodd1; omega
  exact checkP1_sound 108 63 hokP1 (le_refl 63) hp1_ge (by omega) hpar hp12
    ha1 ha1_le ha2 ha2_le hSM30 hA_def hn_lt heq

private lemma partB_contra
    {e13 e19 e41 e43 e59 e61 a1 a2 p1 p2 n : ℕ}
    (he13 : 1 ≤ e13) (he19 : 1 ≤ e19) (he41 : 1 ≤ e41)
    (he43 : 1 ≤ e43) (he59 : 1 ≤ e59) (he61 : 1 ≤ e61)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2)
    (hp1_ge : 63 ≤ p1) (hp1_le : p1 ≤ 277) (hp12 : p1 + 2 ≤ p2) (hodd1 : Odd p1)
    (hn_eq : n = 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 * p1 ^ a1 * p2 ^ a2)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 *
      sigmaPE 59 e59 * sigmaPE 61 e61 * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hA_def : 24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 *
      sigmaPE 59 e59 * sigmaPE 61 e61 * sigmaPE p1 a1 <
      2 * (15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 * p1 ^ a1))
    (hn_lt : n < LIMIT)
    (heq30 : ∑ d ∈ n.divisors, d = 2 * n + 30) :
    False := by
  have h13_pow : 13 ≤ 13 ^ e13 := base_le_pow (by norm_num) he13
  have h19_pow : 19 ≤ 19 ^ e19 := base_le_pow (by norm_num) he19
  have h41_pow : 41 ≤ 41 ^ e41 := base_le_pow (by norm_num) he41
  have h43_pow : 43 ≤ 43 ^ e43 := base_le_pow (by norm_num) he43
  have h59_pow : 59 ≤ 59 ^ e59 := base_le_pow (by norm_num) he59
  have h61_pow : 61 ≤ 61 ^ e61 := base_le_pow (by norm_num) he61
  have hp1_pow : 63 ≤ p1 ^ a1 := le_trans hp1_ge (by
    calc p1 = p1 ^ 1 := (pow_one p1).symm
      _ ≤ p1 ^ a1 := Nat.pow_le_pow_right (by omega) ha1)
  have hp2_pow : 65 ≤ p2 ^ a2 := le_trans (by omega : 65 ≤ p2) (by
    calc p2 = p2 ^ 1 := (pow_one p2).symm
      _ ≤ p2 ^ a2 := Nat.pow_le_pow_right (by omega) ha2)
  have hp12_4095 : 4095 ≤ p1 ^ a1 * p2 ^ a2 := by
    have := Nat.mul_le_mul hp1_pow hp2_pow; omega
  have h4161_ge : 41 * 43 * 59 * 61 ≤ 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h41_pow h43_pow) h59_pow) h61_pow
  have hlim19 : 15 * 13 ^ e13 * 19 ^ e19 * (41 * 43 * 59 * 61) * 4095 < LIMIT := by
    have h1 : 15 * 13 ^ e13 * 19 ^ e19 * (41 * 43 * 59 * 61) * 4095 ≤ n := by
      rw [hn_eq]
      have : 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 * p1 ^ a1 * p2 ^ a2 =
          (15 * 13 ^ e13 * 19 ^ e19) * (41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61) * (p1 ^ a1 * p2 ^ a2) := by ring
      rw [this]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h4161_ge) hp12_4095
    exact lt_of_le_of_lt h1 hn_lt
  have hlim13 : 15 * 13 ^ e13 * (19 * 41 * 43 * 59 * 61) * 4095 < LIMIT := by
    have h1 : 19 * 41 * 43 * 59 * 61 ≤ 19 ^ e19 * (41 * 43 * 59 * 61) := by
      have := Nat.mul_le_mul_right (41 * 43 * 59 * 61) h19_pow; omega
    have h2 : 15 * 13 ^ e13 * (19 * 41 * 43 * 59 * 61) * 4095 ≤
        15 * 13 ^ e13 * 19 ^ e19 * (41 * 43 * 59 * 61) * 4095 := by
      have : 15 * 13 ^ e13 * 19 ^ e19 * (41 * 43 * 59 * 61) * 4095 =
          (15 * 13 ^ e13) * (19 ^ e19 * (41 * 43 * 59 * 61)) * 4095 := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
    exact lt_of_le_of_lt h2 hlim19
  have hM19_ge : 3705 ≤ 15 * 13 ^ e13 * 19 ^ e19 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 15 h13_pow) h19_pow; omega
  have hS19_ge : 31 ≤ 24 * sigmaPE 13 e13 * sigmaPE 19 e19 := by
    have hs13 : 14 ≤ sigmaPE 13 e13 := by
      cases e13 with
      | zero => omega
      | succ k =>
        have h1 : 13 ≤ 13 ^ (k + 1) := base_le_pow (by norm_num) (by omega)
        have h2 : 1 ≤ sigmaPE 13 k := sigmaPE_pos 13 k
        simp only [sigmaPE]; omega
    have h1 := Nat.mul_le_mul_left 24 hs13
    have h2 := Nat.le_mul_of_pos_right (24 * sigmaPE 13 e13) (sigmaPE_pos 19 e19)
    omega
  have heq_B : 24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 *
      sigmaPE 59 e59 * sigmaPE 61 e61 * sigmaPE p1 a1 * sigmaPE p2 a2 =
      2 * (15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 * p1 ^ a1) * p2 ^ a2 + 30 := by
    rw [← hsig_eq, heq30, hn_eq]; ring
  have hlt_B : 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 * p1 ^ a1 * p2 ^ a2 < LIMIT := by
    rwa [← hn_eq]
  have hok41 : check41 (15 * 13 ^ e13 * 19 ^ e19) (24 * sigmaPE 13 e13 * sigmaPE 19 e19) = true := by
    by_cases h13_1 : e13 = 1
    · subst h13_1
      rw [pow_one, sigmaPE_one]
      by_cases h19_1 : e19 = 1
      · subst h19_1; simpa [pow_one, sigmaPE_one] using cert_1_1
      · by_cases h19_2 : e19 = 2
        · subst h19_2; exact cert_1_2
        · exact checkPowFrom_sound (p := 19) (by omega) 4 3 cert_1_3 (by omega)
            (by unfold LIMIT; norm_num) (by simpa [pow_one] using hlim19)
    · by_cases h13_2 : e13 = 2
      · subst h13_2
        by_cases h19_1 : e19 = 1
        · subst h19_1; simpa [pow_one, sigmaPE_one] using cert_2_1
        · exact checkPowFrom_sound (p := 19) (by omega) 5 2 cert_2_2 (by omega)
            (by unfold LIMIT; norm_num) hlim19
      · by_cases h13_3 : e13 = 3
        · subst h13_3
          exact checkPowFrom_sound (p := 19) (by omega) 6 1
            (by simpa [check19All, sigmaPE_one] using cert_3) he19
            (by unfold LIMIT; norm_num) hlim19
        · have hok19 : check19All (15 * 13 ^ e13) (24 * sigmaPE 13 e13) = true :=
            checkPowFrom_sound (p := 13) (by omega) 4 4 cert_4 (by omega)
              (by unfold LIMIT; norm_num) hlim13
          have hcap19 : LIMIT ≤ 15 * 13 ^ e13 * 19 ^ (1 + 6) * (41 * 43 * 59 * 61) * 4095 := by
            have h1 : 15 * 13 ≤ 15 * 13 ^ e13 := Nat.mul_le_mul_left 15 h13_pow
            have := Nat.mul_le_mul_right (19 ^ (1 + 6) * (41 * 43 * 59 * 61) * 4095) h1
            unfold LIMIT; omega
          exact checkPowFrom_sound (p := 19) (by omega) 6 1
            (by simpa [check19All, sigmaPE_one] using hok19) he19 hcap19 hlim19
  exact check41_contra hok41 hM19_ge hS19_ge he41 he43 he59 he61 ha1 ha2
    hp1_ge hp1_le hp12 hodd1 hA_def hlt_B heq_B

/- ### Part 5: Multiplicative `σ` and main entry lemma -/

private lemma sigma_15 : ∑ d ∈ (15 : ℕ).divisors, d = 24 := by
  have heq : (15 : ℕ) = 3 ^ 1 * 5 ^ 1 := by norm_num
  rw [heq, sum_divisors_mul_coprime (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide) 1,
    sum_divisors_prime_pow_eq_sigmaPE (by decide) 1]
  decide

private lemma sigma_M_eq (e13 e19 e41 e43 e59 e61 : ℕ) :
    ∑ d ∈ (15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61).divisors, d =
      24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 *
      sigmaPE 59 e59 * sigmaPE 61 e61 := by
  have hc13 : Nat.Coprime 15 (13 ^ e13) := (by decide : Nat.Coprime 15 13).pow_right e13
  have hc19 : Nat.Coprime (15 * 13 ^ e13) (19 ^ e19) :=
    ((by decide : Nat.Coprime 15 19).mul_left ((by decide : Nat.Coprime 13 19).pow_left e13)).pow_right e19
  have hc41 : Nat.Coprime (15 * 13 ^ e13 * 19 ^ e19) (41 ^ e41) :=
    (((by decide : Nat.Coprime 15 41).mul_left ((by decide : Nat.Coprime 13 41).pow_left e13)).mul_left
      ((by decide : Nat.Coprime 19 41).pow_left e19)).pow_right e41
  have hc43 : Nat.Coprime (15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41) (43 ^ e43) :=
    ((((by decide : Nat.Coprime 15 43).mul_left ((by decide : Nat.Coprime 13 43).pow_left e13)).mul_left
      ((by decide : Nat.Coprime 19 43).pow_left e19)).mul_left
      ((by decide : Nat.Coprime 41 43).pow_left e41)).pow_right e43
  have hc59 : Nat.Coprime (15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43) (59 ^ e59) :=
    (((((by decide : Nat.Coprime 15 59).mul_left ((by decide : Nat.Coprime 13 59).pow_left e13)).mul_left
      ((by decide : Nat.Coprime 19 59).pow_left e19)).mul_left
      ((by decide : Nat.Coprime 41 59).pow_left e41)).mul_left
      ((by decide : Nat.Coprime 43 59).pow_left e43)).pow_right e59
  have hc61 : Nat.Coprime (15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59) (61 ^ e61) :=
    ((((((by decide : Nat.Coprime 15 61).mul_left ((by decide : Nat.Coprime 13 61).pow_left e13)).mul_left
      ((by decide : Nat.Coprime 19 61).pow_left e19)).mul_left
      ((by decide : Nat.Coprime 41 61).pow_left e41)).mul_left
      ((by decide : Nat.Coprime 43 61).pow_left e43)).mul_left
      ((by decide : Nat.Coprime 59 61).pow_left e59)).pow_right e61
  rw [sum_divisors_mul_coprime hc61, sum_divisors_mul_coprime hc59, sum_divisors_mul_coprime hc43,
    sum_divisors_mul_coprime hc41, sum_divisors_mul_coprime hc19, sum_divisors_mul_coprime hc13,
    sigma_15,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num) e13,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num) e19,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num) e41,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num) e43,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num) e59,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num) e61]

private lemma coprime_M_prime_pow {e13 e19 e41 e43 e59 e61 q a : ℕ}
    (hq : q.Prime) (hgt : 61 < q) :
    Nat.Coprime (15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61) (q ^ a) := by
  have hc3 : Nat.Coprime 3 q := (Nat.coprime_primes (by norm_num) hq).mpr (by omega)
  have hc5 : Nat.Coprime 5 q := (Nat.coprime_primes (by norm_num) hq).mpr (by omega)
  have hc13 : Nat.Coprime 13 q := (Nat.coprime_primes (by norm_num) hq).mpr (by omega)
  have hc19 : Nat.Coprime 19 q := (Nat.coprime_primes (by norm_num) hq).mpr (by omega)
  have hc41 : Nat.Coprime 41 q := (Nat.coprime_primes (by norm_num) hq).mpr (by omega)
  have hc43 : Nat.Coprime 43 q := (Nat.coprime_primes (by norm_num) hq).mpr (by omega)
  have hc59 : Nat.Coprime 59 q := (Nat.coprime_primes (by norm_num) hq).mpr (by omega)
  have hc61 : Nat.Coprime 61 q := (Nat.coprime_primes (by norm_num) hq).mpr (by omega)
  have hc15 : Nat.Coprime 15 q := by
    have : (15 : ℕ) = 3 * 5 := by norm_num
    rw [this]; exact hc3.mul_left hc5
  exact ((((((hc15.mul_left (hc13.pow_left e13)).mul_left (hc19.pow_left e19)).mul_left
    (hc41.pow_left e41)).mul_left (hc43.pow_left e43)).mul_left
    (hc59.pow_left e59)).mul_left (hc61.pow_left e61)).pow_right a

private lemma main_contra
    {e13 e19 e41 e43 e59 e61 p1 a1 p2 a2 : ℕ}
    (he13 : 1 ≤ e13) (he19 : 1 ≤ e19) (he41 : 1 ≤ e41)
    (he43 : 1 ≤ e43) (he59 : 1 ≤ e59) (he61 : 1 ≤ e61)
    (hp1_ge : 63 ≤ p1) (hp1_prime : p1.Prime) (hodd1 : Odd p1) (ha1_pos : 0 < a1)
    (hp12 : p1 + 2 ≤ p2) (hp2_prime : p2.Prime) (hodd2 : Odd p2) (ha2_pos : 0 < a2)
    (hn_lt : 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 * p1 ^ a1 * p2 ^ a2 < LIMIT)
    (hweird : (15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 * p1 ^ a1 * p2 ^ a2).Weird)
    (hprop : ∀ d ∈ (15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 * p1 ^ a1 * p2 ^ a2).properDivisors,
      d.Deficient) :
    False := by
  set M := 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61
  set A := M * p1 ^ a1
  set n := A * p2 ^ a2
  have hn_eq : n = 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 * p1 ^ a1 * p2 ^ a2 := rfl
  have hcMp1 : Nat.Coprime M (p1 ^ a1) := coprime_M_prime_pow hp1_prime (by omega)
  have hcMp2 : Nat.Coprime M (p2 ^ a2) := coprime_M_prime_pow hp2_prime (by omega)
  have hcp12 : Nat.Coprime (p1 ^ a1) (p2 ^ a2) :=
    ((Nat.coprime_primes hp1_prime hp2_prime).mpr (by omega)).pow a1 a2
  have hcAp2 : Nat.Coprime A (p2 ^ a2) := hcMp2.mul_left hcp12
  have hM_sig := sigma_M_eq e13 e19 e41 e43 e59 e61
  have hA_sig : ∑ d ∈ A.divisors, d =
      24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 *
      sigmaPE 59 e59 * sigmaPE 61 e61 * sigmaPE p1 a1 := by
    dsimp only [A]
    rw [sum_divisors_mul_coprime hcMp1, hM_sig, sum_divisors_prime_pow_eq_sigmaPE hp1_prime a1]
  have hsig_eq : ∑ d ∈ n.divisors, d =
      24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 *
      sigmaPE 59 e59 * sigmaPE 61 e61 * sigmaPE p1 a1 * sigmaPE p2 a2 := by
    dsimp only [n]
    rw [sum_divisors_mul_coprime hcAp2, hA_sig, sum_divisors_prime_pow_eq_sigmaPE hp2_prime a2]
  have hM_pos : 0 < M := by positivity
  have hp1_pow : 63 ≤ p1 ^ a1 := le_trans hp1_ge (by
    calc p1 = p1 ^ 1 := (pow_one p1).symm
      _ ≤ p1 ^ a1 := Nat.pow_le_pow_right (by omega) ha1_pos)
  have hp2_pow : 65 ≤ p2 ^ a2 := le_trans (by omega : 65 ≤ p2) (by
    calc p2 = p2 ^ 1 := (pow_one p2).symm
      _ ≤ p2 ^ a2 := Nat.pow_le_pow_right (by omega) ha2_pos)
  have hA_pos : 0 < A := Nat.mul_pos hM_pos (by omega)
  have hA_mem : A ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨p2 ^ a2, rfl⟩, ?_⟩
    have hlt : A * 1 < A * p2 ^ a2 := Nat.mul_lt_mul_of_pos_left (by omega) hA_pos
    omega
  have hA_def : 24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 *
      sigmaPE 59 e59 * sigmaPE 61 e61 * sigmaPE p1 a1 < 2 * A := by
    have hA_d : ∑ d ∈ A.properDivisors, d < A := hprop A hA_mem
    have hA_p := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := A)
    omega
  obtain ⟨hp1_le, heq30⟩ := partA_eq_thirty he13 he19 he41 he43 he59 he61 ha1_pos ha2_pos
    hp1_ge hp12 hp1_prime hp2_prime hodd1 hodd2 hn_eq hsig_eq hA_def hn_lt hweird
  exact partB_contra he13 he19 he41 he43 he59 he61 ha1_pos ha2_pos hp1_ge hp1_le hp12 hodd1
    hn_eq hsig_eq hA_def hn_lt heq30

end Erdos470Cutoff63H2

open Erdos470Cutoff63H2 in
theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro xs ys ⟨hslots, hys_fold, hys_len⟩ _ n hn_lt hweird hprop
  rcases xs with _ | ⟨⟨p3, e3⟩, xs⟩; · cases hslots
  rcases xs with _ | ⟨⟨p5, e5⟩, xs⟩; · cases hslots with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p13, e13⟩, xs⟩; · cases hslots with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p19, e19⟩, xs⟩
  · cases hslots with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p41, e41⟩, xs⟩
  · cases hslots with
    | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p43, e43⟩, xs⟩
  · cases hslots with
    | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with
      | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p59, e59⟩, xs⟩
  · cases hslots with
    | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with
      | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p61, e61⟩, xs⟩
  · cases hslots with
    | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with
      | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨_, _⟩
  swap
  · cases hslots with
    | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with
      | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with
        | cons _ h => cases h with | cons _ h => cases h
  cases hslots with | cons hx3 h1 =>
  cases h1 with | cons hx5 h2 =>
  cases h2 with | cons hx13 h3 =>
  cases h3 with | cons hx19 h4 =>
  cases h4 with | cons hx41 h5 =>
  cases h5 with | cons hx43 h6 =>
  cases h6 with | cons hx59 h7 =>
  cases h7 with | cons hx61 _ =>
  rcases hx3 with ⟨_, rfl, _, he3⟩; have he3' : e3 = 1 := (he3 rfl).symm; subst he3'
  rcases hx5 with ⟨_, rfl, _, he5⟩; have he5' : e5 = 1 := (he5 rfl).symm; subst he5'
  rcases hx13 with ⟨_, rfl, he13, _⟩
  rcases hx19 with ⟨_, rfl, he19, _⟩
  rcases hx41 with ⟨_, rfl, he41, _⟩
  rcases hx43 with ⟨_, rfl, he43, _⟩
  rcases hx59 with ⟨_, rfl, he59, _⟩
  rcases hx61 with ⟨_, rfl, he61, _⟩
  dsimp only at he13 he19 he41 he43 he59 he61
  rcases ys with _ | ⟨⟨p1, a1⟩, ys⟩; · simp at hys_len
  rcases ys with _ | ⟨⟨p2, a2⟩, ys⟩; · simp at hys_len
  rcases ys with _ | ⟨_, _⟩; swap; · simp at hys_len
  simp only [List.foldr] at hys_fold
  rcases hys_fold with ⟨hp1_ge, _, hp1_prime, hodd1, ha1_pos, hp12, _, hp2_prime, hodd2, ha2_pos, _⟩
  have hn_eq :
      (([((3 : ℕ), 1), (5, 1), (13, e13), (19, e19), (41, e41), (43, e43), (59, e59), (61, e61)] ++
        [(p1, a1), (p2, a2)]).map fun (p, e) => p ^ e).prod =
      15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * 61 ^ e61 * p1 ^ a1 * p2 ^ a2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, pow_one, mul_one]
    ring
  dsimp only [n] at hn_lt hweird hprop
  rw [hn_eq] at hn_lt hweird hprop
  exact main_contra he13 he19 he41 he43 he59 he61 hp1_ge hp1_prime hodd1 ha1_pos
    hp12 hp2_prime hodd2 ha2_pos hn_lt hweird hprop
