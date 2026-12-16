import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Odd-Weird Closure `< 10^21` for `3 · 5 · 13+ · 19+ · 41+ · 43+ · 53+ · 67+` (Cutoff `69`, 2 Tails)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3`:
`closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (41, 1, false), (43, 1, false), (53, 1, false), (67, 1, false)] 69 2 (10 ^ 21)`.

## Attribution
- Problem & background: Erdős Problem #470 on odd weird numbers; Wenjie Fang,
  "There is no odd weird number below `10^21`", arXiv:2207.12906.
- Defining reduction: `reductions/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.lean`
  (parent `480347a85e4e7bc1cb9b96d40c3416ecbc2ee2cd`).
- Method: Adapts our checked base-`3705` divisor-interval lifting, residue lifting (`coversDiv_mul_res`),
  and exact `Δ = 30` DFS / unique-`q2` elimination framework (credit `@bdolan02`, building on accepted
  siblings cutoff `741` H4 and cutoff `721` H2).

## Proof Outline
1. **Tail cutoff:** Since `69 = 3 · 23` is composite and `q1` is an odd prime with `69 ≤ q1`, we have
   `71 ≤ q1` and `73 ≤ q2`.
2. **Large excess (`Δ = σ(n) - 2n ≥ 50`):** Certifies `CoversDiv 3705 50 2965` on the 15 proper
   divisors of `3705 = 3 · 5 · 13 · 19` (`seed9` + 6 chain insertions via `decide +kernel`), lifts
   `13^(e13 - 1)` via `coversDiv_mul_res` (`R13 = [1, 3, 5, 15, 19]`, sum `43`), lifts `19^(e19 - 1)`
   via `coversDiv_mul_res` (`R19 = [1, 3, 5, 13, 15, 39]`, sum `76`), and lifts `41^e41`, `43^e43`,
   `53^e53`, `67^e67`, `q1^e1`, `q2^e2` symbolically via `coversDiv_mul_pow`, preserving
   `2965 · n ≤ 3705 · U_6`. Because `10 · σ(n) < 21 · n`, we get `10 · Δ < n`, hence `Δ < n` and
   `Δ ≤ U_6`, yielding a proper-divisor subset summing to `Δ` and proving `n.Pseudoperfect`.
3. **Small excess (`Δ < 50`):** Since `e3 = e5 = 1`, `24 ∣ σ(n)` and `3 ∣ n` with `Odd n` give
   `Δ % 12 = 6`, so `Δ ∈ {6, 18, 30, 42}`. Proper-divisor pairs `{1, 5}`, `{5, 13}`, `{1, 41}` close
   `Δ = 6, 18, 42`, leaving uniquely `Δ = 30` (`σ(n) = 2n + 30`).
4. **Exact `Δ = 30` DFS elimination:** A verified recursive checker (`checkExpFor`, `checkLeaf`,
   `checkQ1Loop`, `checkE1Loop`, `checkE2Loop`) traverses all 245 surviving `(e13, e19, e41, e43, e53, e67)`
   prefixes below `10^21`, using proper-divisor deficiency, abundance upper bounds (`q1_lt_of_ab`),
   divisibility `(2P1 - S1) ∣ (S1 - 30)` at `e2 = 1`, and unique `q2 = S1 / D1 + 1` (from proper-divisor
   deficiency of `P1 · q2`) plus exact `e2 ≥ 2` verification. Three sharded pure `decide +kernel`
   lemmas (`chk_e13_1`, `chk_e13_2`, `chk_e13_ge3`) refute every case.
-/

namespace Erdos470S69H3

private def BOUND : ℕ := 1000000000000000000000

/- ### Part 1: `sigmaPE` and divisor-sum utilities -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 1 ≤ sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => dsimp only [sigmaPE]; omega

private lemma pow_le_sigmaPE (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ e => dsimp only [sigmaPE]; omega

private lemma sigmaPE_ge_add_one {p e : ℕ} (he : 1 ≤ e) : p + 1 ≤ sigmaPE p e := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  induction k with
  | zero =>
    have h0 : sigmaPE p (0 + 1) = 1 + p := by simp [sigmaPE]
    omega
  | succ k ih =>
    have hstep : sigmaPE p (k + 1 + 1) = sigmaPE p (k + 1) + p ^ (k + 1 + 1) := rfl
    omega

private lemma sigmaPE_succ_eq (p e : ℕ) : sigmaPE p (e + 1) = p * sigmaPE p e + 1 := by
  induction e with
  | zero => simp [sigmaPE]; ring
  | succ e ih =>
    calc sigmaPE p (e + 2) = sigmaPE p (e + 1) + p ^ (e + 2) := rfl
      _ = (p * sigmaPE p e + 1) + p ^ (e + 2) := by rw [ih]
      _ = p * (sigmaPE p e + p ^ (e + 1)) + 1 := by ring
      _ = p * sigmaPE p (e + 1) + 1 := rfl

private lemma sigmaPE_mul_pred (p e : ℕ) (hp : 1 ≤ p) :
    sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    dsimp only [sigmaPE]
    rw [add_mul, add_assoc, add_comm (p ^ (e + 1) * (p - 1)) 1, ← add_assoc, ih]
    have h1 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h1, show 1 + (p - 1) = p by omega]; ring

private lemma sigmaPE_lt_mul (p e : ℕ) (hp : 2 ≤ p) :
    (p - 1) * sigmaPE p e < p * p ^ e := by
  have h := sigmaPE_mul_pred p e (by omega)
  have hpow : p ^ (e + 1) = p * p ^ e := by ring
  rw [hpow] at h
  have hcomm : (p - 1) * sigmaPE p e = sigmaPE p e * (p - 1) := mul_comm _ _
  omega

private lemma pred_mul_le {p q : ℕ} (hp : 1 ≤ p) (h : p ≤ q) :
    (p - 1) * q ≤ p * (q - 1) := by
  have h1 : (p - 1) * q + q = p * q := by
    calc (p - 1) * q + q = (p - 1 + 1) * q := by ring
      _ = p * q := by rw [Nat.sub_add_cancel hp]
  have h2 : p * (q - 1) + p = p * q := by
    calc p * (q - 1) + p = p * (q - 1 + 1) := by ring
      _ = p * q := by rw [Nat.sub_add_cancel (by omega)]
  omega

private lemma sigmaPE_lt_mul_of_le {q r e : ℕ} (hq : 2 ≤ q) (hle : q ≤ r) :
    (q - 1) * sigmaPE r e < q * r ^ e := by
  have hs := sigmaPE_lt_mul r e (by omega)
  have hm := pred_mul_le (by omega : 1 ≤ q) hle
  have h1 : (r - 1) * ((q - 1) * sigmaPE r e) < (r - 1) * (q * r ^ e) := by
    calc (r - 1) * ((q - 1) * sigmaPE r e)
        = (q - 1) * ((r - 1) * sigmaPE r e) := by ring
      _ < (q - 1) * (r * r ^ e) := Nat.mul_lt_mul_of_pos_left hs (by omega)
      _ = ((q - 1) * r) * r ^ e := by ring
      _ ≤ (q * (r - 1)) * r ^ e := Nat.mul_le_mul_right _ hm
      _ = (r - 1) * (q * r ^ e) := by ring
  exact Nat.lt_of_mul_lt_mul_left h1

private lemma sum_divisors_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    rw [Nat.divisors_prime_pow hp, Finset.sum_map, Function.Embedding.coeFn_mk]
    rw [Finset.sum_range_succ]
    have hprev : ∑ x ∈ Finset.range (e + 1), p ^ x = ∑ d ∈ (p ^ e).divisors, d := by
      rw [Nat.divisors_prime_pow hp, Finset.sum_map, Function.Embedding.coeFn_mk]
    rw [hprev, ih]; rfl

private lemma sum_divisors_mul_coprime {a b : ℕ} (hcop : a.Coprime b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * ∑ d ∈ b.divisors, d := by
  have h := ArithmeticFunction.isMultiplicative_sigma (k := 1)
  have hm := h.map_mul_of_coprime hcop
  simpa [ArithmeticFunction.sigma_apply] using hm

private lemma prime_coprime_of_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    p.Coprime q :=
  (Nat.coprime_primes hp hq).mpr (Nat.ne_of_lt hlt)

private lemma prime_mod_ne_zero {p q : ℕ} (hp : p.Prime) (hq_ge : 2 ≤ q) (hlt : q < p) :
    p % q ≠ 0 := by
  intro h0
  have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero h0
  rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | h2 <;> omega

private lemma pseudoperfect_of_excess_sum {n : ℕ} (hn_pos : 0 < n)
    (hab : 2 * n < ∑ d ∈ n.divisors, d)
    (T : Finset ℕ) (hT_sub : T ⊆ n.properDivisors)
    (hT_sum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hdiv_eq : ∑ d ∈ n.divisors, d = n + ∑ d ∈ n.properDivisors, d := by
    rw [← Nat.cons_self_properDivisors hn_pos.ne', Finset.sum_cons]
  have hprop_gt : n < ∑ d ∈ n.properDivisors, d := by omega
  refine ⟨hn_pos, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hs := Finset.sum_sdiff hT_sub (f := id)
  simp only [id_eq] at hs
  omega

private lemma deficient_mul_lt {d n : ℕ} (hd_dvd : d ∣ n) (hd_lt : d < n)
    (hdef : ∀ x ∈ n.properDivisors, x.Deficient) :
    ∑ x ∈ d.divisors, x < 2 * d := by
  have hmem : d ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩
  have h1 := hdef d hmem
  have hd_pos : 0 < d := by
    by_contra h0
    have : d = 0 := by omega
    subst this; rw [zero_dvd_iff] at hd_dvd; omega
  have hdiv : ∑ x ∈ d.divisors, x = d + ∑ x ∈ d.properDivisors, x := by
    rw [← Nat.cons_self_properDivisors hd_pos.ne', Finset.sum_cons]
  have hprop : ∑ x ∈ d.properDivisors, x < d := h1
  omega

private lemma def_of_mul_factor {d n S : ℕ} (k : ℕ) (hd : 0 < d) (hk : 1 < k)
    (hn : n = d * k) (hsig : ∑ x ∈ d.divisors, x = S)
    (hD : ∀ x ∈ n.properDivisors, x.Deficient) : S < 2 * d := by
  rw [← hsig]
  exact deficient_mul_lt ⟨k, hn⟩ (hn ▸ lt_mul_of_one_lt_right hd hk) hD

/- ### Part 2: Certified base-`3705` divisor interval, residue lifting, and multiplicative lifting -/

private def insertIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | x :: xs =>
    if iv.2 + 1 < x.1 then iv :: x :: xs
    else if x.2 + 1 < iv.1 then x :: insertIv iv xs
    else insertIv (min iv.1 x.1, max iv.2 x.2) xs

private def unionIvs (acc : List (ℕ × ℕ)) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => acc
  | iv :: rest => unionIvs (insertIv iv acc) rest

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | d :: ds =>
    let ivs := subsetSumIvs ds
    unionIvs ivs (ivs.map fun (a, b) => (a + d, b + d))

private def inIvs (ivs : List (ℕ × ℕ)) (t : ℕ) : Prop :=
  ∃ iv ∈ ivs, iv.1 ≤ t ∧ t ≤ iv.2

private lemma inIvs_insertIv {iv : ℕ × ℕ} {ivs : List (ℕ × ℕ)} {t : ℕ}
    (h : inIvs (insertIv iv ivs) t) :
    (iv.1 ≤ t ∧ t ≤ iv.2) ∨ inIvs ivs t := by
  induction ivs generalizing iv with
  | nil =>
    rcases h with ⟨x, hx, h1, h2⟩
    simp only [insertIv, List.mem_singleton] at hx
    subst hx; exact Or.inl ⟨h1, h2⟩
  | cons x xs ih =>
    unfold insertIv at h
    split_ifs at h with h1 h2
    · rcases h with ⟨y, hy, hy1, hy2⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inl ⟨hy1, hy2⟩
      · exact Or.inr ⟨y, hy', hy1, hy2⟩
    · rcases h with ⟨y, hy, hy1, hy2⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inr ⟨y, List.mem_cons_self, hy1, hy2⟩
      · rcases ih ⟨y, hy', hy1, hy2⟩ with hL | ⟨z, hz, hz1, hz2⟩
        · exact Or.inl hL
        · exact Or.inr ⟨z, List.mem_cons_of_mem x hz, hz1, hz2⟩
    · rcases ih h with ⟨hm1, hm2⟩ | ⟨z, hz, hz1, hz2⟩
      · by_cases ht : t ≤ iv.2
        · by_cases ht2 : iv.1 ≤ t
          · exact Or.inl ⟨ht2, ht⟩
          · exact Or.inr ⟨x, List.mem_cons_self, by omega, by omega⟩
        · exact Or.inr ⟨x, List.mem_cons_self, by omega, by omega⟩
      · exact Or.inr ⟨z, List.mem_cons_of_mem x hz, hz1, hz2⟩

private lemma inIvs_unionIvs {acc src : List (ℕ × ℕ)} {t : ℕ}
    (h : inIvs (unionIvs acc src) t) :
    inIvs src t ∨ inIvs acc t := by
  induction src generalizing acc with
  | nil => exact Or.inr h
  | cons iv rest ih =>
    rcases ih h with hR | hA
    · rcases hR with ⟨x, hx, h1, h2⟩
      exact Or.inl ⟨x, List.mem_cons_of_mem iv hx, h1, h2⟩
    · rcases inIvs_insertIv hA with ⟨h1, h2⟩ | hAcc
      · exact Or.inl ⟨iv, List.mem_cons_self, h1, h2⟩
      · exact Or.inr hAcc

private lemma subsetSumIvs_sound :
    ∀ (l : List ℕ), l.Nodup → ∀ t, inIvs (subsetSumIvs l) t →
      ∃ T ⊆ l.toFinset, ∑ x ∈ T, x = t
  | [], _, t, h => by
    rcases h with ⟨iv, hiv, hlo, hhi⟩
    simp only [subsetSumIvs, List.mem_singleton] at hiv
    subst hiv
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp only [Finset.sum_empty]; omega
  | d :: ds, hnd, t, h => by
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hd_nmem, hds_nd⟩
    unfold subsetSumIvs at h
    rcases inIvs_unionIvs h with hshift | hkeep
    · rcases hshift with ⟨iv, hiv, hlo, hhi⟩
      rcases List.mem_map.mp hiv with ⟨⟨a, b⟩, hab, rfl⟩
      dsimp only at hlo hhi
      have hge : d ≤ t := by omega
      obtain ⟨T, hT_sub, hT_sum⟩ :=
        subsetSumIvs_sound ds hds_nd (t - d) ⟨(a, b), hab, by omega, by omega⟩
      have hd_nmemT : d ∉ T := fun hdT =>
        hd_nmem (List.mem_toFinset.mp (hT_sub hdT))
      refine ⟨insert d T, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact List.mem_toFinset.mpr List.mem_cons_self
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hT_sub hxT)))
      · rw [Finset.sum_insert hd_nmemT, hT_sum]; omega
    · obtain ⟨T, hT_sub, hT_sum⟩ := subsetSumIvs_sound ds hds_nd t hkeep
      refine ⟨T, ?_, hT_sum⟩
      intro x hx
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hT_sub hx)))

private def CoversFinset (S : Finset ℕ) (L U : ℕ) : Prop :=
  ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ S, ∑ d ∈ T, d = t

private def CoversDiv (m L U : ℕ) : Prop :=
  CoversFinset m.divisors L U

private lemma coversFinset_insert {S : Finset ℕ} {x L U : ℕ}
    (hcov : CoversFinset S L U) (hx_nmem : x ∉ S) (hx_le : x + L ≤ U + 1) :
    CoversFinset (insert x S) L (U + x) := by
  intro t hlo hhi
  by_cases hle : t ≤ U
  · obtain ⟨T, hT_sub, hT_sum⟩ := hcov t hlo hle
    exact ⟨T, Finset.Subset.trans hT_sub (Finset.subset_insert x S), hT_sum⟩
  · have hlo' : L ≤ t - x := by omega
    have hhi' : t - x ≤ U := by omega
    obtain ⟨T, hT_sub, hT_sum⟩ := hcov (t - x) hlo' hhi'
    have hx_nmemT : x ∉ T := fun hxT => hx_nmem (hT_sub hxT)
    refine ⟨insert x T, Finset.insert_subset_insert x hT_sub, ?_⟩
    rw [Finset.sum_insert hx_nmemT, hT_sum]; omega

private def checkInsertChain (L : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | U, x :: xs => decide (x + L ≤ U + 1) && checkInsertChain L (U + x) xs

private lemma coversFinset_chain {L : ℕ} :
    ∀ (ds : List ℕ) (S : Finset ℕ) (U : ℕ),
      CoversFinset S L U →
      ds.Nodup →
      (∀ x ∈ ds, x ∉ S) →
      checkInsertChain L U ds = true →
      CoversFinset (ds.toFinset ∪ S) L (U + ds.sum)
  | [], S, U, hcov, _, _, _ => by simpa using hcov
  | x :: xs, S, U, hcov, hnd, hdisj, hchk => by
    rw [List.nodup_cons] at hnd
    simp only [checkInsertChain, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have h1 := coversFinset_insert hcov (hdisj x List.mem_cons_self) hchk.1
    have hdisj' : ∀ y ∈ xs, y ∉ insert x S := by
      intro y hy hmem
      rcases Finset.mem_insert.mp hmem with rfl | hyS
      · exact hnd.1 hy
      · exact hdisj y (List.mem_cons_of_mem x hy) hyS
    have h2 := coversFinset_chain xs (insert x S) (U + x) h1 hnd.2 hdisj' hchk.2
    have hset : xs.toFinset ∪ insert x S = (x :: xs).toFinset ∪ S := by
      ext z; simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]; tauto
    have hsum : U + x + xs.sum = U + (x :: xs).sum := by simp [add_assoc]
    rwa [hset, hsum] at h2

private def seed9 : List ℕ := [1, 3, 5, 13, 15, 19, 39, 57, 65]

private def rest6 : List ℕ := [95, 195, 247, 285, 741, 1235]

private lemma seed_3705_ok :
    seed9.Nodup ∧ (50, 167) ∈ subsetSumIvs seed9 ∧
    rest6.Nodup ∧ (∀ x ∈ rest6, x ∉ seed9) ∧
    checkInsertChain 50 167 rest6 = true ∧ 167 + rest6.sum = 2965 ∧
    (∀ d ∈ rest6 ++ seed9, d ∣ 3705) := by
  decide +kernel

private lemma coversDiv_3705 : CoversDiv 3705 50 2965 := by
  have hseed : CoversFinset seed9.toFinset 50 167 := by
    intro t hlo hhi
    exact subsetSumIvs_sound seed9 seed_3705_ok.1 t ⟨(50, 167), seed_3705_ok.2.1, hlo, hhi⟩
  have hdisj : ∀ x ∈ rest6, x ∉ seed9.toFinset := fun x hx hmem =>
    seed_3705_ok.2.2.2.1 x hx (List.mem_toFinset.mp hmem)
  have hchain := coversFinset_chain rest6 seed9.toFinset 167 hseed
    seed_3705_ok.2.2.1 hdisj seed_3705_ok.2.2.2.2.1
  rw [seed_3705_ok.2.2.2.2.2.1] at hchain
  have hsub : rest6.toFinset ∪ seed9.toFinset ⊆ (3705 : ℕ).divisors := by
    intro d hd
    rw [Nat.mem_divisors]
    have hmem : d ∈ rest6 ++ seed9 := by
      rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hd
      exact List.mem_append.mpr hd
    exact ⟨seed_3705_ok.2.2.2.2.2.2 d hmem, by decide⟩
  intro t hlo hhi
  obtain ⟨T, hT_sub, hT_sum⟩ := hchain t hlo hhi
  exact ⟨T, Finset.Subset.trans hT_sub hsub, hT_sum⟩

private def subsetSumsMod (q : ℕ) : List ℕ → List ℕ
  | [] => [0]
  | d :: ds =>
    let ss := subsetSumsMod q ds
    ss ++ ss.map (fun r => (r + d) % q)

private lemma subsetSumsMod_sound {q : ℕ} (hq : 0 < q) :
    ∀ (l : List ℕ), l.Nodup → ∀ rem ∈ subsetSumsMod q l,
      ∃ S ⊆ l.toFinset, (∑ d ∈ S, d) % q = rem
  | [], _, rem, hmem => by
    simp only [subsetSumsMod, List.mem_singleton] at hmem
    subst hmem
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | d :: ds, hnd, rem, hmem => by
    rw [List.nodup_cons] at hnd
    unfold subsetSumsMod at hmem
    rcases List.mem_append.mp hmem with hL | hR
    · obtain ⟨S, hS_sub, hS_mod⟩ := subsetSumsMod_sound hq ds hnd.2 rem hL
      refine ⟨S, ?_, hS_mod⟩
      intro x hx
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem d (List.mem_toFinset.mp (hS_sub hx)))
    · rcases List.mem_map.mp hR with ⟨r, hr, rfl⟩
      obtain ⟨S, hS_sub, hS_mod⟩ := subsetSumsMod_sound hq ds hnd.2 r hr
      have hd_nmem : d ∉ S := fun hdS => hnd.1 (List.mem_toFinset.mp (hS_sub hdS))
      refine ⟨insert d S, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact List.mem_toFinset.mpr List.mem_cons_self
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem d (List.mem_toFinset.mp (hS_sub hxS)))
      · rw [Finset.sum_insert hd_nmem, add_comm d, Nat.add_mod, hS_mod]; simp [Nat.add_mod]

private def R13List : List ℕ := [1, 3, 5, 15, 19]

private def R19List : List ℕ := [1, 3, 5, 13, 15, 39]

private lemma R13_ok :
    R13List.Nodup ∧ (∀ d ∈ R13List, d ∣ 3705 ∧ ¬ 13 ∣ d) ∧
    (∀ rem ∈ List.range 13, rem ∈ subsetSumsMod 13 R13List) ∧ R13List.sum = 43 := by
  decide +kernel

private lemma R19_ok :
    R19List.Nodup ∧ (∀ d ∈ R19List, d ∣ 3705 ∧ ¬ 19 ∣ d) ∧
    (∀ rem ∈ List.range 19, rem ∈ subsetSumsMod 19 R19List) ∧ R19List.sum = 76 := by
  decide +kernel

private lemma coversDiv_mul_res {m q L U : ℕ} {R : Finset ℕ} (r : ℕ)
    (hm : 0 < m) (hq : 2 ≤ q) (hcov : CoversDiv m L U)
    (hR_sub : ∀ d ∈ R, d ∣ m ∧ ¬ q ∣ d)
    (hR_res : ∀ rem < q, ∃ S ⊆ R, (∑ d ∈ S, d) % q = rem)
    (hstep : q * L + ∑ d ∈ R, d ≤ U + 1) :
    CoversDiv (m * q ^ r) L (q ^ r * U) := by
  induction r with
  | zero => simpa using hcov
  | succ r ih =>
    have hqpow_pos : 0 < q ^ r := Nat.pos_of_ne_zero (pow_ne_zero r (by omega))
    have hU_le : U ≤ q ^ r * U := Nat.le_mul_of_pos_left U hqpow_pos
    have hmul_eq : m * q ^ (r + 1) = m * q ^ r * q := by ring
    have hU_eq : q ^ (r + 1) * U = q * (q ^ r * U) := by ring
    rw [hmul_eq, hU_eq]
    intro t hlo hhi
    by_cases hle : t ≤ q ^ r * U
    · obtain ⟨T, hT_sub, hT_sum⟩ := ih t hlo hle
      refine ⟨T, ?_, hT_sum⟩
      intro x hx
      have hx' := Nat.mem_divisors.mp (hT_sub hx)
      exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left hx'.1 q, Nat.mul_ne_zero hx'.2 (by omega)⟩
    · obtain ⟨S, hS_sub, hS_mod⟩ := hR_res (t % q) (Nat.mod_lt t (by omega))
      have hS_le : ∑ d ∈ S, d ≤ ∑ d ∈ R, d := Finset.sum_le_sum_of_subset hS_sub
      have hdiff_ge : q * L ≤ t - ∑ d ∈ S, d := by omega
      have hdiff_le : t - ∑ d ∈ S, d ≤ q * (q ^ r * U) := by omega
      have hS_le_t : ∑ d ∈ S, d ≤ t := by omega
      have hdvd : q ∣ t - ∑ d ∈ S, d := by
        have ht_dm : q * (t / q) + t % q = t := Nat.div_add_mod t q
        have hS_dm : q * ((∑ d ∈ S, d) / q) + (∑ d ∈ S, d) % q = ∑ d ∈ S, d :=
          Nat.div_add_mod (∑ d ∈ S, d) q
        refine ⟨t / q - (∑ d ∈ S, d) / q, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        omega
      set k := (t - ∑ d ∈ S, d) / q
      have hqk : q * k = t - ∑ d ∈ S, d := Nat.mul_div_cancel' hdvd
      have hk_lo : L ≤ k := Nat.le_of_mul_le_mul_left (by omega : q * L ≤ q * k) (by omega)
      have hk_hi : k ≤ q ^ r * U :=
        Nat.le_of_mul_le_mul_left (by omega : q * k ≤ q * (q ^ r * U)) (by omega)
      obtain ⟨T, hT_sub, hT_sum⟩ := ih k hk_lo hk_hi
      have hdisj : Disjoint (T.image (q * ·)) S := by
        rw [Finset.disjoint_left]
        intro x hxT hxS
        rcases Finset.mem_image.mp hxT with ⟨d, _, rfl⟩
        exact (hR_sub (q * d) (hS_sub hxS)).2 (dvd_mul_right q d)
      have hne : m * q ^ r * q ≠ 0 :=
        Nat.mul_ne_zero (Nat.mul_ne_zero hm.ne' hqpow_pos.ne') (by omega)
      refine ⟨T.image (q * ·) ∪ S, ?_, ?_⟩
      · intro x hx
        rw [Nat.mem_divisors]
        refine ⟨?_, hne⟩
        rcases Finset.mem_union.mp hx with hxT | hxS
        · rcases Finset.mem_image.mp hxT with ⟨d, hdT, rfl⟩
          have hd_dvd := (Nat.mem_divisors.mp (hT_sub hdT)).1
          rw [mul_comm (m * q ^ r) q]
          exact Nat.mul_dvd_mul_left q hd_dvd
        · have hs := (hR_sub x (hS_sub hxS)).1
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hs (q ^ r)) q
      · rw [Finset.sum_union hdisj]
        have hinj : Function.Injective (fun d : ℕ => q * d) := fun a b h =>
          Nat.eq_of_mul_eq_mul_left (by omega) h
        rw [Finset.sum_image (fun a _ b _ h => hinj h), ← Finset.mul_sum, hT_sum]
        omega

private lemma coversFinset_mul_add {A B : Finset ℕ} {p L UA UB : ℕ}
    (hp : 2 ≤ p) (hL : 1 ≤ L) (hLA : L ≤ UA)
    (hA : CoversFinset A L UA) (hB : CoversFinset B L UB)
    (hdisj : Disjoint (A.image (p * ·)) B)
    (hstep : p * L + L ≤ UB + 1) :
    CoversFinset (A.image (p * ·) ∪ B) L (p * UA + UB) := by
  intro t hlo hhi
  by_cases hle : t ≤ UB
  · obtain ⟨TB, hTB_sub, hTB_sum⟩ := hB t hlo hle
    exact ⟨TB, Finset.Subset.trans hTB_sub Finset.subset_union_right, hTB_sum⟩
  · have hpl_le : p * L ≤ t - L := by omega
    set q := (t - L) / p
    set k := min UA q
    have hq_ge : L ≤ q := by
      have : p * L / p ≤ (t - L) / p := Nat.div_le_div_right hpl_le
      rwa [Nat.mul_div_cancel_left L (by omega : 0 < p)] at this
    have hk_lo : L ≤ k := le_min hLA hq_ge
    have hk_hi : k ≤ UA := min_le_left UA q
    have hpk_le : p * k ≤ t - L := by
      calc p * k ≤ p * q := Nat.mul_le_mul_left p (min_le_right UA q)
        _ ≤ t - L := Nat.mul_div_le (t - L) p
    have hr_lo : L ≤ t - p * k := by omega
    have hr_hi : t - p * k ≤ UB := by
      by_cases hmin : UA ≤ q
      · have hk_eq : k = UA := min_eq_left hmin
        rw [hk_eq]; omega
      · have hk_eq : k = q := min_eq_right (le_of_not_ge hmin)
        rw [hk_eq]
        have hdm : p * q + (t - L) % p = t - L := Nat.div_add_mod (t - L) p
        have hmod : (t - L) % p < p := Nat.mod_lt (t - L) (by omega)
        have hp_le : p ≤ p * L := Nat.le_mul_of_pos_right p hL
        omega
    obtain ⟨TA, hTA_sub, hTA_sum⟩ := hA k hk_lo hk_hi
    obtain ⟨TB, hTB_sub, hTB_sum⟩ := hB (t - p * k) hr_lo hr_hi
    have hdisjT : Disjoint (TA.image (p * ·)) TB :=
      Disjoint.mono (Finset.image_subset_image hTA_sub) hTB_sub hdisj
    refine ⟨TA.image (p * ·) ∪ TB,
      Finset.union_subset_union (Finset.image_subset_image hTA_sub) hTB_sub, ?_⟩
    rw [Finset.sum_union hdisjT]
    have hinj : Function.Injective (fun d : ℕ => p * d) := fun a b h =>
      Nat.eq_of_mul_eq_mul_left (by omega) h
    rw [Finset.sum_image (fun a _ b _ h => hinj h), ← Finset.mul_sum, hTA_sum, hTB_sum]
    omega

private lemma coversDiv_mul_pow {m p L U : ℕ} (e : ℕ)
    (hm : 0 < m) (hp : 2 ≤ p) (hcop : m.Coprime p)
    (hL : 1 ≤ L) (hLU : L ≤ U) (hcov : CoversDiv m L U)
    (hstep : p * L + L ≤ U + 1) :
    CoversDiv (m * p ^ e) L (U * sigmaPE p e) := by
  induction e with
  | zero => simpa [sigmaPE] using hcov
  | succ e ih =>
    have hLA : L ≤ U * sigmaPE p e :=
      le_trans hLU (Nat.le_mul_of_pos_right U (sigmaPE_pos p e))
    have hdisj : Disjoint ((m * p ^ e).divisors.image (p * ·)) m.divisors := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨d, _, rfl⟩
      have hdm : p * d ∣ m := (Nat.mem_divisors.mp hx2).1
      have hpm : p ∣ m := dvd_trans (dvd_mul_right p d) hdm
      have hp1 : p ∣ 1 := by
        rw [← hcop.gcd_eq_one]
        exact Nat.dvd_gcd hpm (dvd_refl p)
      have := Nat.le_of_dvd (by decide) hp1
      omega
    have hcomb := coversFinset_mul_add hp hL hLA ih hcov hdisj hstep
    have hsub : (m * p ^ e).divisors.image (p * ·) ∪ m.divisors ⊆ (m * p ^ (e + 1)).divisors := by
      intro x hx
      rw [Nat.mem_divisors]
      have hne : m * p ^ (e + 1) ≠ 0 :=
        Nat.mul_ne_zero hm.ne' (pow_ne_zero (e + 1) (by omega))
      refine ⟨?_, hne⟩
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · rcases Finset.mem_image.mp hx1 with ⟨d, hd, rfl⟩
        have hd_dvd : d ∣ m * p ^ e := (Nat.mem_divisors.mp hd).1
        have hmul : m * p ^ (e + 1) = p * (m * p ^ e) := by ring
        rw [hmul]
        exact Nat.mul_dvd_mul_left p hd_dvd
      · exact dvd_mul_of_dvd_left (Nat.mem_divisors.mp hx2).1 (p ^ (e + 1))
    have hU_eq : p * (U * sigmaPE p e) + U = U * sigmaPE p (e + 1) := by
      rw [sigmaPE_succ_eq]; ring
    intro t hlo hhi
    rw [← hU_eq] at hhi
    obtain ⟨T, hT_sub, hT_sum⟩ := hcomb t hlo hhi
    exact ⟨T, Finset.Subset.trans hT_sub hsub, hT_sum⟩

/- ### Part 3: Abundance upper bound and large-excess closure (`Δ ≥ 50`) -/

private lemma q1_abundance_bound {P S q1 q2 e1 e2 : ℕ}
    (hS : 0 < S) (hq1 : 2 ≤ q1) (hq2 : q1 + 2 ≤ q2)
    (hab : 2 * (P * q1 ^ e1 * q2 ^ e2) < S * sigmaPE q1 e1 * sigmaPE q2 e2) :
    2 * P * (q1 - 1) * (q1 + 1) < S * q1 * (q1 + 2) := by
  have h1 : (q1 - 1) * sigmaPE q1 e1 < q1 * q1 ^ e1 := sigmaPE_lt_mul q1 e1 hq1
  have h2 : (q1 + 1) * sigmaPE q2 e2 < (q1 + 2) * q2 ^ e2 := by
    have := sigmaPE_lt_mul_of_le (q := q1 + 2) (r := q2) (e := e2) (by omega) hq2
    simpa [show q1 + 2 - 1 = q1 + 1 by omega] using this
  have hmul : ((q1 - 1) * (q1 + 1)) * (2 * (P * q1 ^ e1 * q2 ^ e2)) <
      ((q1 - 1) * (q1 + 1)) * (S * sigmaPE q1 e1 * sigmaPE q2 e2) :=
    Nat.mul_lt_mul_of_pos_left hab (Nat.mul_pos (by omega) (by omega))
  have hprod : ((q1 - 1) * sigmaPE q1 e1) * ((q1 + 1) * sigmaPE q2 e2) <
      (q1 * q1 ^ e1) * ((q1 + 2) * q2 ^ e2) :=
    Nat.mul_lt_mul'' h1 h2
  have hstep : (2 * P * (q1 - 1) * (q1 + 1)) * (q1 ^ e1 * q2 ^ e2) <
      (S * q1 * (q1 + 2)) * (q1 ^ e1 * q2 ^ e2) := by
    calc (2 * P * (q1 - 1) * (q1 + 1)) * (q1 ^ e1 * q2 ^ e2)
        = ((q1 - 1) * (q1 + 1)) * (2 * (P * q1 ^ e1 * q2 ^ e2)) := by ring
      _ < ((q1 - 1) * (q1 + 1)) * (S * sigmaPE q1 e1 * sigmaPE q2 e2) := hmul
      _ = S * (((q1 - 1) * sigmaPE q1 e1) * ((q1 + 1) * sigmaPE q2 e2)) := by ring
      _ < S * ((q1 * q1 ^ e1) * ((q1 + 2) * q2 ^ e2)) := Nat.mul_lt_mul_of_pos_left hprod hS
      _ = (S * q1 * (q1 + 2)) * (q1 ^ e1 * q2 ^ e2) := by ring
  exact Nat.lt_of_mul_lt_mul_right hstep

private lemma q1_lt_of_ab {P S B q1 : ℕ}
    (hB : 2 ≤ B)
    (hquad : S * B * (B + 2) ≤ 2 * P * (B - 1) * (B + 1))
    (hqab : 2 * P * (q1 - 1) * (q1 + 1) < S * q1 * (q1 + 2)) : q1 < B := by
  have hmono : S * (B + 1) ≤ 2 * P * B := by
    have h1 : S * (B + 1) * B ≤ 2 * P * B * B := by
      have hl : S * (B + 1) * B ≤ S * B * (B + 2) := by
        have hbb : (B + 1) * B ≤ B * (B + 2) := by
          have : B * (B + 2) = (B + 1) * B + B := by ring
          omega
        calc S * (B + 1) * B = S * ((B + 1) * B) := by ring
          _ ≤ S * (B * (B + 2)) := Nat.mul_le_mul_left S hbb
          _ = S * B * (B + 2) := by ring
      have hr : 2 * P * (B - 1) * (B + 1) ≤ 2 * P * B * B := by
        have hsub : (B - 1) * (B + 1) ≤ B * B := by
          set u := B - 1
          have hBeq : B = u + 1 := by omega
          rw [hBeq]
          have : (u + 1) * (u + 1) = u * (u + 1 + 1) + 1 := by ring
          omega
        calc 2 * P * (B - 1) * (B + 1) = 2 * P * ((B - 1) * (B + 1)) := by ring
          _ ≤ 2 * P * (B * B) := Nat.mul_le_mul_left (2 * P) hsub
          _ = 2 * P * B * B := by ring
      omega
    exact Nat.le_of_mul_le_mul_right h1 (by omega)
  by_contra hge
  set d := q1 - B
  set u := B - 1
  have hB_eq : B = u + 1 := by omega
  have hq1_eq : q1 = u + 1 + d := by omega
  have hq1_m1 : q1 - 1 = u + d := by omega
  rw [hB_eq] at hmono hquad
  rw [hq1_m1, hq1_eq] at hqab
  have hS_le_2P : S ≤ 2 * P := by
    have h1 : S * (u + 1) ≤ 2 * P * (u + 1) := by
      calc S * (u + 1) ≤ S * (u + 1 + 1) := Nat.mul_le_mul_left S (by omega)
        _ ≤ 2 * P * (u + 1) := hmono
    exact Nat.le_of_mul_le_mul_right h1 (by omega)
  have hterm1 : d * (S * (2 * u + 4)) ≤ d * (2 * P * (2 * u + 2)) := by
    have h1 : S * (2 * u + 4) ≤ 2 * P * (2 * u + 2) := by
      have hl : S * (2 * u + 4) = 2 * (S * (u + 1 + 1)) := by ring
      have hr : 2 * P * (2 * u + 2) = 2 * (2 * P * (u + 1)) := by ring
      omega
    exact Nat.mul_le_mul_left d h1
  have hterm2 : S * (d * d) ≤ (2 * P) * (d * d) := Nat.mul_le_mul_right (d * d) hS_le_2P
  have hlhs : 2 * P * (u + d) * (u + 1 + d + 1) =
      2 * P * u * (u + 1 + 1) + d * (2 * P * (2 * u + 2)) + (2 * P) * (d * d) := by ring
  have hrhs : S * (u + 1 + d) * (u + 1 + d + 2) =
      S * (u + 1) * (u + 1 + 2) + d * (S * (2 * u + 4)) + S * (d * d) := by ring
  omega

private lemma close_large_excess {e13 e19 e41 e43 e53 e67 q1 e1 q2 e2 n SN : ℕ}
    (he13 : 1 ≤ e13) (he19 : 1 ≤ e19) (he41 : 1 ≤ e41) (he43 : 1 ≤ e43)
    (he53 : 1 ≤ e53) (he67 : 1 ≤ e67) (he1 : 1 ≤ e1) (he2 : 1 ≤ e2)
    (hq1_71 : 71 ≤ q1) (hq2_lo : q1 + 2 ≤ q2) (hq1P : q1.Prime) (hq2P : q2.Prime)
    (hn_eq : n = 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 53 ^ e53 * 67 ^ e67 *
      q1 ^ e1 * q2 ^ e2)
    (hSN_def : SN = ∑ d ∈ n.divisors, d)
    (hn_pos : 0 < n) (hn_lt : n < BOUND) (hab : 2 * n < SN)
    (h10_SN : 10 * SN < 21 * n) (hDelta50 : 50 ≤ SN - 2 * n)
    (hW : n.Weird) : False := by
  have hP3 : Nat.Prime 3 := by norm_num
  have hP5 : Nat.Prime 5 := by norm_num
  have hP13 : Nat.Prime 13 := by norm_num
  have hP19 : Nat.Prime 19 := by norm_num
  have hP41 : Nat.Prime 41 := by norm_num
  have hP43 : Nat.Prime 43 := by norm_num
  have hP53 : Nat.Prime 53 := by norm_num
  have hP67 : Nat.Prime 67 := by norm_num
  have hcop_15_p : ∀ {p : ℕ}, p.Prime → 5 < p → (15 : ℕ).Coprime p := fun hp hgt => by
    have h15 : (15 : ℕ) = 3 * 5 := by norm_num
    rw [h15]
    exact (prime_coprime_of_lt hP3 hp (by omega)).mul_left (prime_coprime_of_lt hP5 hp (by omega))
  -- Lower bound 23194830165 * q1 * q2 ≤ n
  have hn_ge_base : 23194830165 * q1 * q2 ≤ n := by
    have h13 : 13 ≤ 13 ^ e13 := by
      calc 13 = 13 ^ 1 := (pow_one 13).symm
        _ ≤ 13 ^ e13 := Nat.pow_le_pow_right (by decide) he13
    have h19 : 19 ≤ 19 ^ e19 := by
      calc 19 = 19 ^ 1 := (pow_one 19).symm
        _ ≤ 19 ^ e19 := Nat.pow_le_pow_right (by decide) he19
    have h41 : 41 ≤ 41 ^ e41 := by
      calc 41 = 41 ^ 1 := (pow_one 41).symm
        _ ≤ 41 ^ e41 := Nat.pow_le_pow_right (by decide) he41
    have h43 : 43 ≤ 43 ^ e43 := by
      calc 43 = 43 ^ 1 := (pow_one 43).symm
        _ ≤ 43 ^ e43 := Nat.pow_le_pow_right (by decide) he43
    have h53 : 53 ≤ 53 ^ e53 := by
      calc 53 = 53 ^ 1 := (pow_one 53).symm
        _ ≤ 53 ^ e53 := Nat.pow_le_pow_right (by decide) he53
    have h67 : 67 ≤ 67 ^ e67 := by
      calc 67 = 67 ^ 1 := (pow_one 67).symm
        _ ≤ 67 ^ e67 := Nat.pow_le_pow_right (by decide) he67
    have hq1g : q1 ≤ q1 ^ e1 := by
      calc q1 = q1 ^ 1 := (pow_one q1).symm
        _ ≤ q1 ^ e1 := Nat.pow_le_pow_right (by omega) he1
    have hq2g : q2 ≤ q2 ^ e2 := by
      calc q2 = q2 ^ 1 := (pow_one q2).symm
        _ ≤ q2 ^ e2 := Nat.pow_le_pow_right (by omega) he2
    have hm1 := Nat.mul_le_mul h13 h19
    have hm2 := Nat.mul_le_mul h41 h43
    have hm3 := Nat.mul_le_mul h53 h67
    have hm4 := Nat.mul_le_mul hq1g hq2g
    have hm12 := Nat.mul_le_mul hm1 hm2
    have hm34 := Nat.mul_le_mul hm3 hm4
    have hm1234 := Nat.mul_le_mul hm12 hm34
    rw [hn_eq]
    calc 23194830165 * q1 * q2
        = 15 * (((13 * 19) * (41 * 43)) * ((53 * 67) * (q1 * q2))) := by ring
      _ ≤ 15 * (((13 ^ e13 * 19 ^ e19) * (41 ^ e41 * 43 ^ e43)) *
            ((53 ^ e53 * 67 ^ e67) * (q1 ^ e1 * q2 ^ e2))) := Nat.mul_le_mul_left 15 hm1234
      _ = 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 53 ^ e53 * 67 ^ e67 *
            q1 ^ e1 * q2 ^ e2 := by ring
  have hq1_ub : q1 ≤ 207637 := by
    by_contra hgt
    have h1 : 207638 * 207638 ≤ q1 * q2 := Nat.mul_le_mul (by omega) (by omega)
    have h2 : 23194830165 * (207638 * 207638) ≤ 23194830165 * q1 * q2 := by
      have := Nat.mul_le_mul_left 23194830165 h1
      linarith
    have hbig : BOUND ≤ 23194830165 * (207638 * 207638) := by decide
    omega
  have hq2_ub : q2 ≤ 607226251 := by
    by_contra hgt
    have h1 : 71 * 607226252 ≤ q1 * q2 := Nat.mul_le_mul hq1_71 (by omega)
    have h2 : 23194830165 * (71 * 607226252) ≤ 23194830165 * q1 * q2 := by
      have := Nat.mul_le_mul_left 23194830165 h1
      linarith
    have hbig : BOUND ≤ 23194830165 * (71 * 607226252) := by decide
    omega
  -- Lift 13^(e13 - 1) and 19^(e19 - 1) via coversDiv_mul_res
  have hR13_sum : ∑ d ∈ R13List.toFinset, d = 43 := by
    rw [List.sum_toFinset _ R13_ok.1]; exact R13_ok.2.2.2
  have hR13_sub : ∀ d ∈ R13List.toFinset, d ∣ 3705 ∧ ¬ 13 ∣ d := fun d hd =>
    R13_ok.2.1 d (List.mem_toFinset.mp hd)
  have hR13_res : ∀ rem < 13, ∃ S ⊆ R13List.toFinset, (∑ d ∈ S, d) % 13 = rem := fun rem hlt =>
    subsetSumsMod_sound (by decide) R13List R13_ok.1 rem
      (R13_ok.2.2.1 rem (List.mem_range.mpr hlt))
  have hc13 := coversDiv_mul_res (e13 - 1) (by decide : 0 < 3705) (by decide : 2 ≤ 13)
    coversDiv_3705 hR13_sub hR13_res (by rw [hR13_sum]; decide)
  have h13pow_pos : 0 < 13 ^ (e13 - 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
  have hU13_ge : 2965 ≤ 13 ^ (e13 - 1) * 2965 := Nat.le_mul_of_pos_left 2965 h13pow_pos
  have hR19_sum : ∑ d ∈ R19List.toFinset, d = 76 := by
    rw [List.sum_toFinset _ R19_ok.1]; exact R19_ok.2.2.2
  have hR19_sub : ∀ d ∈ R19List.toFinset, d ∣ 3705 * 13 ^ (e13 - 1) ∧ ¬ 19 ∣ d := fun d hd =>
    let h := R19_ok.2.1 d (List.mem_toFinset.mp hd)
    ⟨dvd_mul_of_dvd_left h.1 _, h.2⟩
  have hR19_res : ∀ rem < 19, ∃ S ⊆ R19List.toFinset, (∑ d ∈ S, d) % 19 = rem := fun rem hlt =>
    subsetSumsMod_sound (by decide) R19List R19_ok.1 rem
      (R19_ok.2.2.1 rem (List.mem_range.mpr hlt))
  have hc19 := coversDiv_mul_res (e19 - 1)
    (Nat.mul_pos (by decide) h13pow_pos) (by decide : 2 ≤ 19)
    hc13 hR19_sub hR19_res (by rw [hR19_sum]; omega)
  have hm0_eq : 3705 * 13 ^ (e13 - 1) * 19 ^ (e19 - 1) = 15 * 13 ^ e13 * 19 ^ e19 := by
    have h13s : 13 ^ e13 = 13 * 13 ^ (e13 - 1) := by
      conv_lhs => rw [show e13 = 1 + (e13 - 1) by omega, pow_add, pow_one]
    have h19s : 19 ^ e19 = 19 * 19 ^ (e19 - 1) := by
      conv_lhs => rw [show e19 = 1 + (e19 - 1) by omega, pow_add, pow_one]
    rw [h13s, h19s]; ring
  rw [hm0_eq] at hc19
  set U0 := 19 ^ (e19 - 1) * (13 ^ (e13 - 1) * 2965)
  have h19pow_pos : 0 < 19 ^ (e19 - 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
  have hU0_ge : 2965 ≤ U0 := le_trans hU13_ge (Nat.le_mul_of_pos_left _ h19pow_pos)
  have hm0_pos : 0 < 15 * 13 ^ e13 * 19 ^ e19 :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))))
      (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))
  have hcop_m0 : ∀ {p : ℕ}, p.Prime → 19 < p → (15 * 13 ^ e13 * 19 ^ e19).Coprime p :=
    fun hp hgt =>
      ((hcop_15_p hp (by omega)).mul_left
        ((prime_coprime_of_lt hP13 hp (by omega)).pow_left e13)).mul_left
        ((prime_coprime_of_lt hP19 hp (by omega)).pow_left e19)
  -- Lift 41^e41, 43^e43, 53^e53, 67^e67, q1^e1, q2^e2 via coversDiv_mul_pow
  have hc41 := coversDiv_mul_pow e41 hm0_pos (by decide : 2 ≤ 41) (hcop_m0 hP41 (by decide))
    (by decide) (by omega) hc19 (by omega)
  have hU1_ge : 124530 ≤ U0 * sigmaPE 41 e41 := by
    calc 124530 = 2965 * 42 := by decide
      _ ≤ U0 * sigmaPE 41 e41 := Nat.mul_le_mul hU0_ge (sigmaPE_ge_add_one he41)
  have hm1_pos : 0 < 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 :=
    Nat.mul_pos hm0_pos (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))
  have hc43 := coversDiv_mul_pow e43 hm1_pos (by decide : 2 ≤ 43)
    ((hcop_m0 hP43 (by decide)).mul_left ((prime_coprime_of_lt hP41 hP43 (by decide)).pow_left e41))
    (by decide) (by omega) hc41 (by omega)
  have hU2_ge : 5479320 ≤ U0 * sigmaPE 41 e41 * sigmaPE 43 e43 := by
    calc 5479320 = 124530 * 44 := by decide
      _ ≤ (U0 * sigmaPE 41 e41) * sigmaPE 43 e43 :=
          Nat.mul_le_mul hU1_ge (sigmaPE_ge_add_one he43)
  have hm2_pos : 0 < 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 :=
    Nat.mul_pos hm1_pos (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))
  have hc53 := coversDiv_mul_pow e53 hm2_pos (by decide : 2 ≤ 53)
    (((hcop_m0 hP53 (by decide)).mul_left
      ((prime_coprime_of_lt hP41 hP53 (by decide)).pow_left e41)).mul_left
      ((prime_coprime_of_lt hP43 hP53 (by decide)).pow_left e43))
    (by decide) (by omega) hc43 (by omega)
  have hU3_ge : 295883280 ≤ U0 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE 53 e53 := by
    calc 295883280 = 5479320 * 54 := by decide
      _ ≤ (U0 * sigmaPE 41 e41 * sigmaPE 43 e43) * sigmaPE 53 e53 :=
          Nat.mul_le_mul hU2_ge (sigmaPE_ge_add_one he53)
  have hm3_pos : 0 < 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 53 ^ e53 :=
    Nat.mul_pos hm2_pos (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))
  have hc67 := coversDiv_mul_pow e67 hm3_pos (by decide : 2 ≤ 67)
    ((((hcop_m0 hP67 (by decide)).mul_left
      ((prime_coprime_of_lt hP41 hP67 (by decide)).pow_left e41)).mul_left
      ((prime_coprime_of_lt hP43 hP67 (by decide)).pow_left e43)).mul_left
      ((prime_coprime_of_lt hP53 hP67 (by decide)).pow_left e53))
    (by decide) (by omega) hc53 (by omega)
  have hU4_ge : 20120063040 ≤
      U0 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE 53 e53 * sigmaPE 67 e67 := by
    calc 20120063040 = 295883280 * 68 := by decide
      _ ≤ (U0 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE 53 e53) * sigmaPE 67 e67 :=
          Nat.mul_le_mul hU3_ge (sigmaPE_ge_add_one he67)
  have hm4_pos : 0 < 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 53 ^ e53 * 67 ^ e67 :=
    Nat.mul_pos hm3_pos (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))
  have hcop_m4_p : ∀ {p : ℕ}, p.Prime → 67 < p →
      (15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 53 ^ e53 * 67 ^ e67).Coprime p :=
    fun hp hgt =>
      ((((hcop_m0 hp (by omega)).mul_left
        ((prime_coprime_of_lt hP41 hp (by omega)).pow_left e41)).mul_left
        ((prime_coprime_of_lt hP43 hp (by omega)).pow_left e43)).mul_left
        ((prime_coprime_of_lt hP53 hp (by omega)).pow_left e53)).mul_left
        ((prime_coprime_of_lt hP67 hp (by omega)).pow_left e67)
  have hcq1 := coversDiv_mul_pow e1 hm4_pos (by omega : 2 ≤ q1) (hcop_m4_p hq1P (by omega))
    (by decide) (by omega) hc67 (by omega)
  have hU5_ge : 1448644538880 ≤
      U0 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE 53 e53 * sigmaPE 67 e67 * sigmaPE q1 e1 := by
    calc 1448644538880 = 20120063040 * 72 := by decide
      _ ≤ (U0 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE 53 e53 * sigmaPE 67 e67) *
            sigmaPE q1 e1 :=
          Nat.mul_le_mul hU4_ge (le_trans (by omega) (sigmaPE_ge_add_one he1))
  have hm5_pos :
      0 < 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 53 ^ e53 * 67 ^ e67 * q1 ^ e1 :=
    Nat.mul_pos hm4_pos (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
  have hcq2 := coversDiv_mul_pow e2 hm5_pos (by omega : 2 ≤ q2)
    ((hcop_m4_p hq2P (by omega)).mul_left ((prime_coprime_of_lt hq1P hq2P (by omega)).pow_left e1))
    (by decide) (by omega) hcq1 (by omega)
  rw [← hn_eq] at hcq2
  set U6 := U0 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE 53 e53 * sigmaPE 67 e67 *
    sigmaPE q1 e1 * sigmaPE q2 e2
  have h3705_U6 : 2965 * n ≤ 3705 * U6 := by
    have h0 : 3705 * U0 = 2965 * (15 * 13 ^ e13 * 19 ^ e19) := by
      dsimp only [U0]
      calc 3705 * (19 ^ (e19 - 1) * (13 ^ (e13 - 1) * 2965))
          = 2965 * (3705 * 13 ^ (e13 - 1) * 19 ^ (e19 - 1)) := by ring
        _ = 2965 * (15 * 13 ^ e13 * 19 ^ e19) := by rw [hm0_eq]
    have hs41 := pow_le_sigmaPE 41 e41
    have hs43 := pow_le_sigmaPE 43 e43
    have hs53 := pow_le_sigmaPE 53 e53
    have hs67 := pow_le_sigmaPE 67 e67
    have hsq1 := pow_le_sigmaPE q1 e1
    have hsq2 := pow_le_sigmaPE q2 e2
    have hp12 := Nat.mul_le_mul hs41 hs43
    have hp34 := Nat.mul_le_mul hs53 hs67
    have hp56 := Nat.mul_le_mul hsq1 hsq2
    have hp1234 := Nat.mul_le_mul hp12 hp34
    have hpAll := Nat.mul_le_mul hp1234 hp56
    calc 2965 * n
        = (2965 * (15 * 13 ^ e13 * 19 ^ e19)) *
            (((41 ^ e41 * 43 ^ e43) * (53 ^ e53 * 67 ^ e67)) * (q1 ^ e1 * q2 ^ e2)) := by
          rw [hn_eq]; ring
      _ = (3705 * U0) *
            (((41 ^ e41 * 43 ^ e43) * (53 ^ e53 * 67 ^ e67)) * (q1 ^ e1 * q2 ^ e2)) := by
          rw [h0]
      _ ≤ (3705 * U0) *
            (((sigmaPE 41 e41 * sigmaPE 43 e43) * (sigmaPE 53 e53 * sigmaPE 67 e67)) *
              (sigmaPE q1 e1 * sigmaPE q2 e2)) := Nat.mul_le_mul_left _ hpAll
      _ = 3705 * U6 := by dsimp only [U6]; ring
  have hDelta_le_U6 : SN - 2 * n ≤ U6 := by omega
  obtain ⟨T, hT_sub, hT_sum⟩ := hcq2 (SN - 2 * n) hDelta50 hDelta_le_U6
  have hT_prop : T ⊆ n.properDivisors := by
    intro x hx
    have hx_div := Nat.mem_divisors.mp (hT_sub hx)
    rw [Nat.mem_properDivisors]
    refine ⟨hx_div.1, ?_⟩
    have hx_le_sum : x ≤ ∑ d ∈ T, d := by
      simpa using Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
    omega
  subst hSN_def
  exact hW.2 (pseudoperfect_of_excess_sum hn_pos hab T hT_prop hT_sum)

/- ### Part 4: Exact `Δ = 30` recursive DFS certificate -/

private def checkE2Loop (P1 S1 q2 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, p2, s2 =>
    if BOUND ≤ P1 * p2 then true
    else decide (S1 * s2 ≠ 2 * (P1 * p2) + 30) &&
         checkE2Loop P1 S1 q2 fuel (p2 * q2) (s2 + p2 * q2)

private lemma checkE2Loop_sound {P1 S1 q2 e2 : ℕ}
    (hq2 : 2 ≤ q2) (hlt : P1 * q2 ^ e2 < BOUND)
    (hSN : S1 * sigmaPE q2 e2 = 2 * (P1 * q2 ^ e2) + 30) :
    ∀ (fuel e : ℕ), e ≤ e2 →
      checkE2Loop P1 S1 q2 fuel (q2 ^ e) (sigmaPE q2 e) = true → False
  | 0, _, _, hchk => by simp [checkE2Loop] at hchk
  | fuel + 1, e, he, hchk => by
    unfold checkE2Loop at hchk
    split_ifs at hchk with hbig
    · have hpow : q2 ^ e ≤ q2 ^ e2 := Nat.pow_le_pow_right (by omega) he
      have hle : P1 * q2 ^ e ≤ P1 * q2 ^ e2 := Nat.mul_le_mul_left P1 hpow
      omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      by_cases hEq : e = e2
      · subst hEq; exact hchk.1 hSN
      · have hnext := hchk.2
        have hpow : q2 ^ e * q2 = q2 ^ (e + 1) := by ring
        have hsig : sigmaPE q2 e + q2 ^ (e + 1) = sigmaPE q2 (e + 1) := rfl
        rw [hpow, hsig] at hnext
        exact checkE2Loop_sound hq2 hlt hSN fuel (e + 1) (by omega) hnext

private lemma unique_q2_of_delta30_ge2 {P1 S1 q2 e2 : ℕ}
    (hq2 : 2 ≤ q2) (he2 : 2 ≤ e2) (hdef1 : S1 < 2 * P1) (hS1_gt : 30 < S1)
    (hdef_q2 : S1 * (q2 + 1) < 2 * (P1 * q2))
    (hSN : S1 * sigmaPE q2 e2 = 2 * (P1 * q2 ^ e2) + 30) :
    q2 = S1 / (2 * P1 - S1) + 1 ∧ (S1 - 30) % q2 = 0 := by
  set D1 := 2 * P1 - S1
  have h2P1 : 2 * P1 = S1 + D1 := by omega
  have hD1_pos : 0 < D1 := by omega
  have hpred : sigmaPE q2 e2 * (q2 - 1) + 1 = q2 * q2 ^ e2 := by
    have h := sigmaPE_mul_pred q2 e2 (by omega)
    have hp : q2 ^ (e2 + 1) = q2 * q2 ^ e2 := by ring
    omega
  have hid : S1 * q2 ^ e2 = D1 * (q2 - 1) * q2 ^ e2 + 30 * (q2 - 1) + S1 := by
    have hmul : S1 * (q2 * q2 ^ e2) = (2 * (P1 * q2 ^ e2) + 30) * (q2 - 1) + S1 := by
      calc S1 * (q2 * q2 ^ e2)
          = S1 * (sigmaPE q2 e2 * (q2 - 1) + 1) := by rw [hpred]
        _ = (S1 * sigmaPE q2 e2) * (q2 - 1) + S1 := by ring
        _ = (2 * (P1 * q2 ^ e2) + 30) * (q2 - 1) + S1 := by rw [hSN]
    have hq2_split : q2 = (q2 - 1) + 1 := by omega
    have hS1q2 : S1 * q2 = S1 * ((q2 - 1) + 1) := by rw [← hq2_split]
    have hlhs : S1 * (q2 * q2 ^ e2) = S1 * (q2 - 1) * q2 ^ e2 + S1 * q2 ^ e2 := by
      calc S1 * (q2 * q2 ^ e2) = (S1 * q2) * q2 ^ e2 := by ring
        _ = (S1 * ((q2 - 1) + 1)) * q2 ^ e2 := by rw [hS1q2]
        _ = S1 * (q2 - 1) * q2 ^ e2 + S1 * q2 ^ e2 := by ring
    have hrhs : (2 * (P1 * q2 ^ e2) + 30) * (q2 - 1) + S1 =
        S1 * (q2 - 1) * q2 ^ e2 + D1 * (q2 - 1) * q2 ^ e2 + 30 * (q2 - 1) + S1 := by
      have h2p : 2 * (P1 * q2 ^ e2) = (S1 + D1) * q2 ^ e2 := by
        calc 2 * (P1 * q2 ^ e2) = (2 * P1) * q2 ^ e2 := by ring
          _ = (S1 + D1) * q2 ^ e2 := by rw [h2P1]
      rw [h2p]; ring
    omega
  have hlt1 : D1 * (q2 - 1) < S1 := by
    have h1 : D1 * (q2 - 1) * q2 ^ e2 < S1 * q2 ^ e2 := by omega
    exact Nat.lt_of_mul_lt_mul_right h1
  have hlt2 : S1 < D1 * q2 := by
    have h1 : S1 * q2 + S1 < S1 * q2 + D1 * q2 := by
      calc S1 * q2 + S1 = S1 * (q2 + 1) := by ring
        _ < 2 * (P1 * q2) := hdef_q2
        _ = (2 * P1) * q2 := by ring
        _ = (S1 + D1) * q2 := by rw [h2P1]
        _ = S1 * q2 + D1 * q2 := by ring
    omega
  have hq2_eq : q2 = S1 / D1 + 1 := by
    have hdm : D1 * (S1 / D1) + S1 % D1 = S1 := Nat.div_add_mod S1 D1
    have hmod_lt : S1 % D1 < D1 := Nat.mod_lt S1 hD1_pos
    have hle_div : q2 - 1 ≤ S1 / D1 := by
      by_contra hlt_d
      have hle_m : S1 / D1 + 1 ≤ q2 - 1 := by omega
      have hmul := Nat.mul_le_mul_left D1 hle_m
      have hexp : D1 * (S1 / D1 + 1) = D1 * (S1 / D1) + D1 := by ring
      omega
    have hlt_div : S1 / D1 < q2 := by
      by_contra hge_d
      have := Nat.mul_le_mul_left D1 (by omega : q2 ≤ S1 / D1)
      omega
    omega
  have hdvd : q2 ∣ S1 - 30 := by
    obtain ⟨k, rfl⟩ : ∃ k, e2 = k + 1 := ⟨e2 - 1, by omega⟩
    have hsig : sigmaPE q2 (k + 1) = q2 * sigmaPE q2 k + 1 := sigmaPE_succ_eq q2 k
    have hpow : q2 ^ (k + 1) = q2 * q2 ^ k := by ring
    rw [hsig, hpow] at hSN
    refine ⟨2 * P1 * q2 ^ k - S1 * sigmaPE q2 k, ?_⟩
    have hle_sub : S1 * sigmaPE q2 k ≤ 2 * P1 * q2 ^ k := by
      have h1 : q2 * (S1 * sigmaPE q2 k) ≤ q2 * (2 * P1 * q2 ^ k) := by
        have h2 : S1 * (q2 * sigmaPE q2 k + 1) = q2 * (S1 * sigmaPE q2 k) + S1 := by ring
        have h3 : 2 * (P1 * (q2 * q2 ^ k)) + 30 = q2 * (2 * P1 * q2 ^ k) + 30 := by ring
        omega
      exact Nat.le_of_mul_le_mul_left h1 (by omega)
    rw [Nat.mul_sub_left_distrib]
    have h2 : S1 * (q2 * sigmaPE q2 k + 1) = q2 * (S1 * sigmaPE q2 k) + S1 := by ring
    have h3 : 2 * (P1 * (q2 * q2 ^ k)) + 30 = q2 * (2 * P1 * q2 ^ k) + 30 := by ring
    omega
  exact ⟨hq2_eq, Nat.mod_eq_zero_of_dvd hdvd⟩

private def checkE1Loop (P S q1 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, p1, s1 =>
    let P1 := P * p1
    let S1 := S * s1
    if BOUND ≤ P1 * (q1 + 2) then true
    else if 2 * P1 ≤ S1 then true
    else
      let D1 := 2 * P1 - S1
      let ok1 :=
        if (S1 - 30) % D1 == 0 then
          let q2 := (S1 - 30) / D1
          decide (q2 < q1 + 2 ∨ BOUND ≤ P1 * q2)
        else true
      let ok2 :=
        if BOUND ≤ P1 * (q1 + 2) * (q1 + 2) then true
        else
          let q2 := S1 / D1 + 1
          if (S1 - 30) % q2 == 0 && decide (q1 + 2 ≤ q2) && decide (P1 * q2 * q2 < BOUND) then
            checkE2Loop P1 S1 q2 4 (q2 * q2) (1 + q2 + q2 * q2)
          else true
      decide (30 < S1) && ok1 && ok2 &&
      checkE1Loop P S q1 fuel (p1 * q1) (s1 + p1 * q1)

private lemma checkE1Loop_sound {P S q1 q2 e1 e2 : ℕ}
    (hq1 : 2 ≤ q1) (hq2_lo : q1 + 2 ≤ q2) (he2_pos : 1 ≤ e2)
    (hlt : P * q1 ^ e1 * q2 ^ e2 < BOUND)
    (hSN : S * sigmaPE q1 e1 * sigmaPE q2 e2 = 2 * (P * q1 ^ e1 * q2 ^ e2) + 30)
    (hdef_e : ∀ k ≤ e1, S * sigmaPE q1 k < 2 * (P * q1 ^ k))
    (hdef_q2 : 2 ≤ e2 → S * sigmaPE q1 e1 * (q2 + 1) < 2 * (P * q1 ^ e1 * q2)) :
    ∀ (fuel e : ℕ), e ≤ e1 →
      checkE1Loop P S q1 fuel (q1 ^ e) (sigmaPE q1 e) = true → False
  | 0, _, _, hchk => by simp [checkE1Loop] at hchk
  | fuel + 1, e, he, hchk => by
    unfold checkE1Loop at hchk
    dsimp only at hchk
    have hq2_pow_ge : q2 ≤ q2 ^ e2 := by
      calc q2 = q2 ^ 1 := (pow_one q2).symm
        _ ≤ q2 ^ e2 := Nat.pow_le_pow_right (by omega) he2_pos
    by_cases hbig : BOUND ≤ P * q1 ^ e * (q1 + 2)
    · have h1 : q1 ^ e * (q1 + 2) ≤ q1 ^ e1 * q2 ^ e2 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) he) (by omega)
      have h2 : P * q1 ^ e * (q1 + 2) ≤ P * q1 ^ e1 * q2 ^ e2 := by
        calc P * q1 ^ e * (q1 + 2) = P * (q1 ^ e * (q1 + 2)) := by ring
          _ ≤ P * (q1 ^ e1 * q2 ^ e2) := Nat.mul_le_mul_left P h1
          _ = P * q1 ^ e1 * q2 ^ e2 := by ring
      omega
    · rw [if_neg hbig] at hchk
      by_cases hab_p : 2 * (P * q1 ^ e) ≤ S * sigmaPE q1 e
      · have := hdef_e e he; omega
      · rw [if_neg hab_p] at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with ⟨⟨⟨hS1_gt, hok1⟩, hok2⟩, hnext⟩
        by_cases hEq : e = e1
        · subst hEq
          set P1 := P * q1 ^ e
          set S1 := S * sigmaPE q1 e
          set D1 := 2 * P1 - S1
          have hdef1 : S1 < 2 * P1 := hdef_e e (le_refl e)
          by_cases he2_1 : e2 = 1
          · subst he2_1
            have hsig2 : sigmaPE q2 1 = q2 + 1 := by simp [sigmaPE]; ring
            rw [hsig2, pow_one] at hSN
            rw [pow_one] at hlt
            have hmul : D1 * q2 = S1 - 30 := by
              have h1 : 2 * P1 = S1 + D1 := by omega
              have h2 : S1 * q2 + S1 = (S1 + D1) * q2 + 30 := by
                calc S1 * q2 + S1 = S1 * (q2 + 1) := by ring
                  _ = 2 * (P1 * q2) + 30 := hSN
                  _ = (2 * P1) * q2 + 30 := by ring
                  _ = (S1 + D1) * q2 + 30 := by rw [h1]
              have h3 : S1 * q2 + S1 = S1 * q2 + D1 * q2 + 30 := by
                calc S1 * q2 + S1 = (S1 + D1) * q2 + 30 := h2
                  _ = S1 * q2 + D1 * q2 + 30 := by ring
              omega
            have hmod0 : (S1 - 30) % D1 = 0 := Nat.mod_eq_zero_of_dvd ⟨q2, hmul.symm⟩
            have hdiv : (S1 - 30) / D1 = q2 := by
              rw [← hmul, Nat.mul_div_cancel_left q2 (by omega)]
            simp only [hmod0, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq, hdiv] at hok1
            omega
          · have he2_ge2 : 2 ≤ e2 := by omega
            have hq2_sq : q2 * q2 ≤ q2 ^ e2 := by
              calc q2 * q2 = q2 ^ 2 := by ring
                _ ≤ q2 ^ e2 := Nat.pow_le_pow_right (by omega) he2_ge2
            have hnotbig : ¬ BOUND ≤ P1 * (q1 + 2) * (q1 + 2) := by
              have h1 : (q1 + 2) * (q1 + 2) ≤ q2 * q2 := Nat.mul_le_mul hq2_lo hq2_lo
              have h2 : P1 * (q1 + 2) * (q1 + 2) ≤ P1 * q2 ^ e2 := by
                calc P1 * (q1 + 2) * (q1 + 2) = P1 * ((q1 + 2) * (q1 + 2)) := by ring
                  _ ≤ P1 * (q2 ^ e2) := Nat.mul_le_mul_left P1 (le_trans h1 hq2_sq)
              omega
            rw [if_neg hnotbig] at hok2
            obtain ⟨hq2_eq, hmod0⟩ :=
              unique_q2_of_delta30_ge2 (by omega) he2_ge2 hdef1 hS1_gt (hdef_q2 he2_ge2) hSN
            have hP1q2sq : P1 * q2 * q2 < BOUND := by
              have h1 : P1 * q2 * q2 ≤ P1 * q2 ^ e2 := by
                calc P1 * q2 * q2 = P1 * (q2 * q2) := by ring
                  _ ≤ P1 * q2 ^ e2 := Nat.mul_le_mul_left P1 hq2_sq
              omega
            have hcond : (((S1 - 30) % (S1 / D1 + 1) == 0) = true ∧ q1 + 2 ≤ S1 / D1 + 1) ∧
                P1 * (S1 / D1 + 1) * (S1 / D1 + 1) < BOUND := by
              rw [← hq2_eq]
              exact ⟨⟨by simp [hmod0], hq2_lo⟩, hP1q2sq⟩
            rw [if_pos hcond, ← hq2_eq] at hok2
            have hok2' : checkE2Loop P1 S1 q2 4 (q2 ^ 2) (sigmaPE q2 2) = true := by
              have h1 : q2 ^ 2 = q2 * q2 := by ring
              have h2 : sigmaPE q2 2 = 1 + q2 + q2 * q2 := by simp [sigmaPE]; ring
              simpa only [h1, h2] using hok2
            exact checkE2Loop_sound (by omega) hlt hSN 4 2 he2_ge2 hok2'
        · have hpow : q1 ^ e * q1 = q1 ^ (e + 1) := by ring
          have hsig : sigmaPE q1 e + q1 ^ (e + 1) = sigmaPE q1 (e + 1) := rfl
          rw [hpow, hsig] at hnext
          exact checkE1Loop_sound hq1 hq2_lo he2_pos hlt hSN hdef_e hdef_q2 fuel (e + 1)
            (by omega) hnext

private def checkQ1Loop (P S : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, q1 =>
    if BOUND ≤ P * q1 * (q1 + 2) then true
    else if S * q1 * (q1 + 2) ≤ 2 * P * (q1 - 1) * (q1 + 1) then true
    else
      let ok :=
        if q1 % 3 == 0 || q1 % 5 == 0 || 2 * (P * q1) ≤ S * (q1 + 1) then true
        else checkE1Loop P S q1 6 q1 (q1 + 1)
      ok && checkQ1Loop P S fuel (q1 + 2)

private lemma checkQ1Loop_sound {P S q1 q2 e1 e2 : ℕ}
    (hS_pos : 0 < S) (hq1P : q1.Prime) (hq1Odd : Odd q1)
    (hq2_lo : q1 + 2 ≤ q2) (he1_pos : 1 ≤ e1) (he2_pos : 1 ≤ e2)
    (hlt : P * q1 ^ e1 * q2 ^ e2 < BOUND)
    (hSN : S * sigmaPE q1 e1 * sigmaPE q2 e2 = 2 * (P * q1 ^ e1 * q2 ^ e2) + 30)
    (hdef_e : ∀ k ≤ e1, S * sigmaPE q1 k < 2 * (P * q1 ^ k))
    (hdef_q2 : 2 ≤ e2 → S * sigmaPE q1 e1 * (q2 + 1) < 2 * (P * q1 ^ e1 * q2)) :
    ∀ (fuel qlo : ℕ), Odd qlo → 71 ≤ qlo → qlo ≤ q1 →
      checkQ1Loop P S fuel qlo = true → False
  | 0, _, _, _, _, hchk => by simp [checkQ1Loop] at hchk
  | fuel + 1, qlo, hqlo_odd, hqlo_71, hqlo_le, hchk => by
    unfold checkQ1Loop at hchk
    dsimp only at hchk
    have hq1_pow_ge : q1 ≤ q1 ^ e1 := by
      calc q1 = q1 ^ 1 := (pow_one q1).symm
        _ ≤ q1 ^ e1 := Nat.pow_le_pow_right (by omega) he1_pos
    have hq2_pow_ge : q2 ≤ q2 ^ e2 := by
      calc q2 = q2 ^ 1 := (pow_one q2).symm
        _ ≤ q2 ^ e2 := Nat.pow_le_pow_right (by omega) he2_pos
    by_cases hbig : BOUND ≤ P * qlo * (qlo + 2)
    · have h1 : qlo * (qlo + 2) ≤ q1 ^ e1 * q2 ^ e2 := Nat.mul_le_mul (by omega) (by omega)
      have h2 : P * qlo * (qlo + 2) ≤ P * q1 ^ e1 * q2 ^ e2 := by
        calc P * qlo * (qlo + 2) = P * (qlo * (qlo + 2)) := by ring
          _ ≤ P * (q1 ^ e1 * q2 ^ e2) := Nat.mul_le_mul_left P h1
          _ = P * q1 ^ e1 * q2 ^ e2 := by ring
      omega
    · rw [if_neg hbig] at hchk
      by_cases hquad : S * qlo * (qlo + 2) ≤ 2 * P * (qlo - 1) * (qlo + 1)
      · have hab : 2 * (P * q1 ^ e1 * q2 ^ e2) < S * sigmaPE q1 e1 * sigmaPE q2 e2 := by omega
        have hqab := q1_abundance_bound hS_pos (by omega) hq2_lo hab
        have hlt_q := q1_lt_of_ab (by omega) hquad hqab
        omega
      · rw [if_neg hquad] at hchk
        simp only [Bool.and_eq_true] at hchk
        by_cases hEq : q1 = qlo
        · subst hEq
          have hm3 : q1 % 3 ≠ 0 := prime_mod_ne_zero hq1P (by decide) (by omega)
          have hm5 : q1 % 5 ≠ 0 := prime_mod_ne_zero hq1P (by decide) (by omega)
          have hdef1 := hdef_e 1 he1_pos
          have hsig1 : sigmaPE q1 1 = q1 + 1 := by simp [sigmaPE]; ring
          rw [hsig1, pow_one] at hdef1
          have hskip : ¬ (q1 % 3 == 0 || q1 % 5 == 0 || decide (2 * (P * q1) ≤ S * (q1 + 1))) = true := by
            simp [hm3, hm5, not_le.mpr hdef1]
          have hok := hchk.1
          rw [if_neg hskip] at hok
          have hok' : checkE1Loop P S q1 6 (q1 ^ 1) (sigmaPE q1 1) = true := by
            simpa only [pow_one, hsig1] using hok
          exact checkE1Loop_sound (by omega) hq2_lo he2_pos hlt hSN hdef_e hdef_q2 6 1 he1_pos hok'
        · have hqlo2_odd : Odd (qlo + 2) := by rcases hqlo_odd with ⟨m, rfl⟩; exact ⟨m + 1, by ring⟩
          have hqlo2_le : qlo + 2 ≤ q1 := by
            rcases hqlo_odd with ⟨a, rfl⟩
            rcases hq1Odd with ⟨b, rfl⟩
            omega
          exact checkQ1Loop_sound hS_pos hq1P hq1Odd hq2_lo he1_pos he2_pos hlt hSN hdef_e hdef_q2
            fuel (qlo + 2) hqlo2_odd (by omega) hqlo2_le hchk.2

private def checkLeaf (P S : ℕ) : Bool :=
  if BOUND ≤ P * 71 * 73 then true
  else if 2 * P ≤ S then true
  else if S * 71 * 73 ≤ 2 * P * 70 * 72 then true
  else checkQ1Loop P S 100 71

private lemma checkLeaf_sound {P S q1 q2 e1 e2 : ℕ}
    (hS_pos : 0 < S) (hq1P : q1.Prime) (hq1Odd : Odd q1)
    (hq1_71 : 71 ≤ q1) (hq2_lo : q1 + 2 ≤ q2) (he1_pos : 1 ≤ e1) (he2_pos : 1 ≤ e2)
    (hlt : P * q1 ^ e1 * q2 ^ e2 < BOUND)
    (hSN : S * sigmaPE q1 e1 * sigmaPE q2 e2 = 2 * (P * q1 ^ e1 * q2 ^ e2) + 30)
    (hdef_P : S < 2 * P)
    (hdef_e : ∀ k ≤ e1, S * sigmaPE q1 k < 2 * (P * q1 ^ k))
    (hdef_q2 : 2 ≤ e2 → S * sigmaPE q1 e1 * (q2 + 1) < 2 * (P * q1 ^ e1 * q2))
    (hchk : checkLeaf P S = true) : False := by
  unfold checkLeaf at hchk
  have hq1_pow_ge : q1 ≤ q1 ^ e1 := by
    calc q1 = q1 ^ 1 := (pow_one q1).symm
      _ ≤ q1 ^ e1 := Nat.pow_le_pow_right (by omega) he1_pos
  have hq2_pow_ge : q2 ≤ q2 ^ e2 := by
    calc q2 = q2 ^ 1 := (pow_one q2).symm
      _ ≤ q2 ^ e2 := Nat.pow_le_pow_right (by omega) he2_pos
  split_ifs at hchk with hbig hab_P hceil
  · have h1 : 71 * 73 ≤ q1 ^ e1 * q2 ^ e2 := Nat.mul_le_mul (by omega) (by omega)
    have h2 : P * 71 * 73 ≤ P * q1 ^ e1 * q2 ^ e2 := by
      calc P * 71 * 73 = P * (71 * 73) := by ring
        _ ≤ P * (q1 ^ e1 * q2 ^ e2) := Nat.mul_le_mul_left P h1
        _ = P * q1 ^ e1 * q2 ^ e2 := by ring
    omega
  · omega
  · have hab : 2 * (P * q1 ^ e1 * q2 ^ e2) < S * sigmaPE q1 e1 * sigmaPE q2 e2 := by omega
    have hqab := q1_abundance_bound hS_pos (by omega) hq2_lo hab
    have hceil' : S * 71 * (71 + 2) ≤ 2 * P * (71 - 1) * (71 + 1) := by simpa using hceil
    have hlt_q := q1_lt_of_ab (B := 71) (by decide) hceil' hqab
    omega
  · exact checkQ1Loop_sound hS_pos hq1P hq1Odd hq2_lo he1_pos he2_pos hlt hSN hdef_e hdef_q2
      100 71 (by decide) (le_refl 71) hq1_71 hchk

private def checkExpFor (p remMin : ℕ) (cont : ℕ → ℕ → Bool) (P S : ℕ) :
    ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pp, sp =>
    if BOUND ≤ P * pp * remMin then true
    else cont (P * pp) (S * sp) && checkExpFor p remMin cont P S fuel (pp * p) (sp + pp * p)

private lemma checkExpFor_sound {p remMin : ℕ} {cont : ℕ → ℕ → Bool} {P S remProd e_target : ℕ}
    (hp : 2 ≤ p) (hrem : remMin ≤ remProd) (hlt : P * p ^ e_target * remProd < BOUND) :
    ∀ (fuel e : ℕ), e ≤ e_target →
      checkExpFor p remMin cont P S fuel (p ^ e) (sigmaPE p e) = true →
      cont (P * p ^ e_target) (S * sigmaPE p e_target) = true
  | 0, _, _, hchk => by simp [checkExpFor] at hchk
  | fuel + 1, e, he, hchk => by
    unfold checkExpFor at hchk
    split_ifs at hchk with hbig
    · have h1 : p ^ e * remMin ≤ p ^ e_target * remProd :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) he) hrem
      have h2 : P * p ^ e * remMin ≤ P * p ^ e_target * remProd := by
        calc P * p ^ e * remMin = P * (p ^ e * remMin) := by ring
          _ ≤ P * (p ^ e_target * remProd) := Nat.mul_le_mul_left P h1
          _ = P * p ^ e_target * remProd := by ring
      omega
    · simp only [Bool.and_eq_true] at hchk
      by_cases hEq : e = e_target
      · subst hEq; exact hchk.1
      · have hnext := hchk.2
        have hpow : p ^ e * p = p ^ (e + 1) := by ring
        have hsig : sigmaPE p e + p ^ (e + 1) = sigmaPE p (e + 1) := rfl
        rw [hpow, hsig] at hnext
        exact checkExpFor_sound hp hrem hlt fuel (e + 1) (by omega) hnext

private def check67 (P S : ℕ) : Bool := checkExpFor 67 (71 * 73) checkLeaf P S 6 67 68
private def check53 (P S : ℕ) : Bool := checkExpFor 53 (67 * 71 * 73) check67 P S 7 53 54
private def check43 (P S : ℕ) : Bool := checkExpFor 43 (53 * 67 * 71 * 73) check53 P S 7 43 44
private def check41 (P S : ℕ) : Bool := checkExpFor 41 (43 * 53 * 67 * 71 * 73) check43 P S 7 41 42
private def check19 (P S : ℕ) : Bool := checkExpFor 19 (41 * 43 * 53 * 67 * 71 * 73) check41 P S 8 19 20

private lemma chk_e13_1 : check19 (15 * 13) (24 * 14) = true := by
  decide +kernel

private lemma chk_e13_2 : check19 (15 * 169) (24 * 183) = true := by
  decide +kernel

private lemma chk_e13_ge3 :
    checkExpFor 13 (19 * 41 * 43 * 53 * 67 * 71 * 73) check19 15 24 7 (13 ^ 3) (sigmaPE 13 3) =
      true := by
  decide +kernel

private lemma checkLeaf_of_exps {e13 e19 e41 e43 e53 e67 q1 e1 q2 e2 : ℕ}
    (he13 : 1 ≤ e13) (he19 : 1 ≤ e19) (he41 : 1 ≤ e41) (he43 : 1 ≤ e43)
    (he53 : 1 ≤ e53) (he67 : 1 ≤ e67) (he1 : 1 ≤ e1) (he2 : 1 ≤ e2)
    (hq1_71 : 71 ≤ q1) (hq2_lo : q1 + 2 ≤ q2)
    (hlt : 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 53 ^ e53 * 67 ^ e67 *
      q1 ^ e1 * q2 ^ e2 < BOUND) :
    checkLeaf (15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 53 ^ e53 * 67 ^ e67)
      (24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 *
        sigmaPE 53 e53 * sigmaPE 67 e67) = true := by
  have h19g : 19 ≤ 19 ^ e19 := by
    calc 19 = 19 ^ 1 := (pow_one 19).symm
      _ ≤ 19 ^ e19 := Nat.pow_le_pow_right (by decide) he19
  have h41g : 41 ≤ 41 ^ e41 := by
    calc 41 = 41 ^ 1 := (pow_one 41).symm
      _ ≤ 41 ^ e41 := Nat.pow_le_pow_right (by decide) he41
  have h43g : 43 ≤ 43 ^ e43 := by
    calc 43 = 43 ^ 1 := (pow_one 43).symm
      _ ≤ 43 ^ e43 := Nat.pow_le_pow_right (by decide) he43
  have h53g : 53 ≤ 53 ^ e53 := by
    calc 53 = 53 ^ 1 := (pow_one 53).symm
      _ ≤ 53 ^ e53 := Nat.pow_le_pow_right (by decide) he53
  have h67g : 67 ≤ 67 ^ e67 := by
    calc 67 = 67 ^ 1 := (pow_one 67).symm
      _ ≤ 67 ^ e67 := Nat.pow_le_pow_right (by decide) he67
  have hq1g : 71 ≤ q1 ^ e1 := by
    calc 71 ≤ q1 := hq1_71
      _ = q1 ^ 1 := (pow_one q1).symm
      _ ≤ q1 ^ e1 := Nat.pow_le_pow_right (by omega) he1
  have hq2g : 73 ≤ q2 ^ e2 := by
    calc 73 ≤ q2 := by omega
      _ = q2 ^ 1 := (pow_one q2).symm
      _ ≤ q2 ^ e2 := Nat.pow_le_pow_right (by omega) he2
  have hrem67 : 71 * 73 ≤ q1 ^ e1 * q2 ^ e2 := Nat.mul_le_mul hq1g hq2g
  have hrem53 : 67 * 71 * 73 ≤ 67 ^ e67 * (q1 ^ e1 * q2 ^ e2) := by
    calc 67 * 71 * 73 = 67 * (71 * 73) := by ring
      _ ≤ 67 ^ e67 * (q1 ^ e1 * q2 ^ e2) := Nat.mul_le_mul h67g hrem67
  have hrem43 : 53 * 67 * 71 * 73 ≤ 53 ^ e53 * (67 ^ e67 * (q1 ^ e1 * q2 ^ e2)) := by
    calc 53 * 67 * 71 * 73 = 53 * (67 * 71 * 73) := by ring
      _ ≤ 53 ^ e53 * (67 ^ e67 * (q1 ^ e1 * q2 ^ e2)) := Nat.mul_le_mul h53g hrem53
  have hrem41 : 43 * 53 * 67 * 71 * 73 ≤
      43 ^ e43 * (53 ^ e53 * (67 ^ e67 * (q1 ^ e1 * q2 ^ e2))) := by
    calc 43 * 53 * 67 * 71 * 73 = 43 * (53 * 67 * 71 * 73) := by ring
      _ ≤ 43 ^ e43 * (53 ^ e53 * (67 ^ e67 * (q1 ^ e1 * q2 ^ e2))) := Nat.mul_le_mul h43g hrem43
  have hrem19 : 41 * 43 * 53 * 67 * 71 * 73 ≤
      41 ^ e41 * (43 ^ e43 * (53 ^ e53 * (67 ^ e67 * (q1 ^ e1 * q2 ^ e2)))) := by
    calc 41 * 43 * 53 * 67 * 71 * 73 = 41 * (43 * 53 * 67 * 71 * 73) := by ring
      _ ≤ 41 ^ e41 * (43 ^ e43 * (53 ^ e53 * (67 ^ e67 * (q1 ^ e1 * q2 ^ e2)))) :=
          Nat.mul_le_mul h41g hrem41
  have hrem13 : 19 * 41 * 43 * 53 * 67 * 71 * 73 ≤
      19 ^ e19 * (41 ^ e41 * (43 ^ e43 * (53 ^ e53 * (67 ^ e67 * (q1 ^ e1 * q2 ^ e2))))) := by
    calc 19 * 41 * 43 * 53 * 67 * 71 * 73 = 19 * (41 * 43 * 53 * 67 * 71 * 73) := by ring
      _ ≤ 19 ^ e19 * (41 ^ e41 * (43 ^ e43 * (53 ^ e53 * (67 ^ e67 * (q1 ^ e1 * q2 ^ e2))))) :=
          Nat.mul_le_mul h19g hrem19
  have hc19 : check19 (15 * 13 ^ e13) (24 * sigmaPE 13 e13) = true := by
    by_cases h1 : e13 = 1
    · subst h1; simpa [sigmaPE] using chk_e13_1
    · by_cases h2 : e13 = 2
      · subst h2
        have h169 : 13 ^ 2 = 169 := by decide
        have h183 : sigmaPE 13 2 = 183 := by decide
        rw [h169, h183]; exact chk_e13_2
      · have hlt13 : 15 * 13 ^ e13 *
            (19 ^ e19 * (41 ^ e41 * (43 ^ e43 * (53 ^ e53 * (67 ^ e67 * (q1 ^ e1 * q2 ^ e2)))))) <
            BOUND := by
          convert hlt using 1; ring
        exact checkExpFor_sound (by decide) hrem13 hlt13 7 3 (by omega) chk_e13_ge3
  have hlt19 : (15 * 13 ^ e13) * 19 ^ e19 *
      (41 ^ e41 * (43 ^ e43 * (53 ^ e53 * (67 ^ e67 * (q1 ^ e1 * q2 ^ e2))))) < BOUND := by
    convert hlt using 1; ring
  have hc41 : check41 (15 * 13 ^ e13 * 19 ^ e19) (24 * sigmaPE 13 e13 * sigmaPE 19 e19) = true :=
    checkExpFor_sound (by decide) hrem19 hlt19 8 1 he19 (by simpa [check19, sigmaPE] using hc19)
  have hlt41 : (15 * 13 ^ e13 * 19 ^ e19) * 41 ^ e41 *
      (43 ^ e43 * (53 ^ e53 * (67 ^ e67 * (q1 ^ e1 * q2 ^ e2)))) < BOUND := by
    convert hlt using 1; ring
  have hc43 : check43 (15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41)
      (24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41) = true :=
    checkExpFor_sound (by decide) hrem41 hlt41 7 1 he41 (by simpa [check41, sigmaPE] using hc41)
  have hlt43 : (15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41) * 43 ^ e43 *
      (53 ^ e53 * (67 ^ e67 * (q1 ^ e1 * q2 ^ e2))) < BOUND := by
    convert hlt using 1; ring
  have hc53 : check53 (15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43)
      (24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43) = true :=
    checkExpFor_sound (by decide) hrem43 hlt43 7 1 he43 (by simpa [check43, sigmaPE] using hc43)
  have hlt53 : (15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43) * 53 ^ e53 *
      (67 ^ e67 * (q1 ^ e1 * q2 ^ e2)) < BOUND := by
    convert hlt using 1; ring
  have hc67 : check67 (15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 53 ^ e53)
      (24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 *
        sigmaPE 53 e53) = true :=
    checkExpFor_sound (by decide) hrem53 hlt53 7 1 he53 (by simpa [check53, sigmaPE] using hc53)
  have hlt67 : (15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 53 ^ e53) * 67 ^ e67 *
      (q1 ^ e1 * q2 ^ e2) < BOUND := by
    convert hlt using 1; ring
  exact checkExpFor_sound (by decide) hrem67 hlt67 6 1 he67 (by simpa [check67, sigmaPE] using hc67)

/- ### Part 5: Main assembly -/

private lemma pair_close_weird {n u v : ℕ} (hn_pos : 0 < n) (hW : n.Weird)
    (hab : 2 * n < ∑ d ∈ n.divisors, d)
    (hne : u ≠ v) (hu : u ∣ n) (hv : v ∣ n) (hu_lt : u < n) (hv_lt : v < n)
    (hsum : (∑ d ∈ n.divisors, d) - 2 * n = u + v) : False := by
  have hsub : ({u, v} : Finset ℕ) ⊆ n.properDivisors := by
    intro x hx
    rw [Nat.mem_properDivisors]
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ⟨hu, hu_lt⟩
    · rw [Finset.mem_singleton] at hx'; subst hx'
      exact ⟨hv, hv_lt⟩
  have hT_sum : ∑ x ∈ ({u, v} : Finset ℕ), x = (∑ d ∈ n.divisors, d) - 2 * n := by
    rw [Finset.sum_pair hne, hsum]
  exact hW.2 (pseudoperfect_of_excess_sum hn_pos hab {u, v} hsub hT_sum)

private lemma close_delta30 {e13 e19 e41 e43 e53 e67 q1 e1 q2 e2 n SN : ℕ}
    (he13_ge : 1 ≤ e13) (he19_ge : 1 ≤ e19) (he41_ge : 1 ≤ e41)
    (he43_ge : 1 ≤ e43) (he53_ge : 1 ≤ e53) (he67_ge : 1 ≤ e67)
    (he1_pos : 1 ≤ e1) (he2_pos : 1 ≤ e2)
    (hq1_71 : 71 ≤ q1) (hq2_lo : q1 + 2 ≤ q2)
    (hq1P : q1.Prime) (hq2P : q2.Prime) (hq1Odd : Odd q1)
    (hP_pos : 0 < 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 53 ^ e53 * 67 ^ e67)
    (hS_pos : 0 < 24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 *
      sigmaPE 53 e53 * sigmaPE 67 e67)
    (hn_eq : n = 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 53 ^ e53 * 67 ^ e67 *
      q1 ^ e1 * q2 ^ e2)
    (hSN_eq : SN = 24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 *
      sigmaPE 53 e53 * sigmaPE 67 e67 * sigmaPE q1 e1 * sigmaPE q2 e2)
    (hsig_P : ∑ d ∈ (15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 53 ^ e53 * 67 ^ e67).divisors, d =
      24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 *
      sigmaPE 53 e53 * sigmaPE 67 e67)
    (hcop_P_q : ∀ {q : ℕ}, q.Prime → 67 < q →
      (15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 53 ^ e53 * 67 ^ e67).Coprime q)
    (hn_lt : n < BOUND) (hab : 2 * n < SN) (h30 : SN - 2 * n = 30)
    (hD : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  set P := 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 53 ^ e53 * 67 ^ e67
  set S := 24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 *
    sigmaPE 53 e53 * sigmaPE 67 e67
  have hSN_30 : S * sigmaPE q1 e1 * sigmaPE q2 e2 = 2 * (P * q1 ^ e1 * q2 ^ e2) + 30 := by
    have h1 : SN = 30 + 2 * n := (Nat.sub_eq_iff_eq_add (le_of_lt hab)).mp h30
    calc S * sigmaPE q1 e1 * sigmaPE q2 e2 = SN := hSN_eq.symm
      _ = 30 + 2 * n := h1
      _ = 2 * n + 30 := Nat.add_comm 30 (2 * n)
      _ = 2 * (P * q1 ^ e1 * q2 ^ e2) + 30 := by rw [hn_eq]
  have hq1_pow_ge : 71 ≤ q1 ^ e1 := by
    calc 71 ≤ q1 := hq1_71
      _ = q1 ^ 1 := (pow_one q1).symm
      _ ≤ q1 ^ e1 := Nat.pow_le_pow_right (by omega) he1_pos
  have hq2_pow_ge : 73 ≤ q2 ^ e2 := by
    calc 73 ≤ q2 := by omega
      _ = q2 ^ 1 := (pow_one q2).symm
      _ ≤ q2 ^ e2 := Nat.pow_le_pow_right (by omega) he2_pos
  have hdef_P : S < 2 * P := by
    have hsplit : n = P * (q1 ^ e1 * q2 ^ e2) := by rw [hn_eq]; ring
    have hk_gt1 : 1 < q1 ^ e1 * q2 ^ e2 := by
      have := Nat.mul_le_mul hq1_pow_ge hq2_pow_ge; omega
    exact def_of_mul_factor _ hP_pos hk_gt1 hsplit hsig_P hD
  have hdef_e : ∀ k ≤ e1, S * sigmaPE q1 k < 2 * (P * q1 ^ k) := by
    intro k hk
    have hsplit : n = (P * q1 ^ k) * (q1 ^ (e1 - k) * q2 ^ e2) := by
      rw [hn_eq]
      have hq1s : q1 ^ e1 = q1 ^ k * q1 ^ (e1 - k) := by
        rw [← pow_add, Nat.add_sub_of_le hk]
      rw [hq1s]; ring
    have hd_pos : 0 < P * q1 ^ k :=
      Nat.mul_pos hP_pos (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
    have hk_gt1 : 1 < q1 ^ (e1 - k) * q2 ^ e2 := by
      have h1 : 1 ≤ q1 ^ (e1 - k) := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
      have := Nat.mul_le_mul h1 hq2_pow_ge; omega
    have hsig_k : ∑ x ∈ (P * q1 ^ k).divisors, x = S * sigmaPE q1 k := by
      rw [sum_divisors_mul_coprime ((hcop_P_q hq1P (by omega)).pow_right k), hsig_P,
        sum_divisors_prime_pow hq1P]
    exact def_of_mul_factor _ hd_pos hk_gt1 hsplit hsig_k hD
  have hdef_q2 : 2 ≤ e2 → S * sigmaPE q1 e1 * (q2 + 1) < 2 * (P * q1 ^ e1 * q2) := by
    intro he2_ge2
    have hsplit : n = (P * q1 ^ e1 * q2) * q2 ^ (e2 - 1) := by
      rw [hn_eq]
      have hq2s : q2 ^ e2 = q2 * q2 ^ (e2 - 1) := by
        conv_lhs => rw [show e2 = 1 + (e2 - 1) by omega, pow_add, pow_one]
      rw [hq2s]; ring
    have hd_pos : 0 < P * q1 ^ e1 * q2 :=
      Nat.mul_pos (Nat.mul_pos hP_pos (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))))
        (by omega)
    have hk_gt1 : 1 < q2 ^ (e2 - 1) := by
      have : q2 ≤ q2 ^ (e2 - 1) := by
        calc q2 = q2 ^ 1 := (pow_one q2).symm
          _ ≤ q2 ^ (e2 - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hsig_q2 : ∑ x ∈ (P * q1 ^ e1 * q2).divisors, x = S * sigmaPE q1 e1 * (q2 + 1) := by
      have hc1 : P.Coprime (q1 ^ e1) := (hcop_P_q hq1P (by omega)).pow_right e1
      have hc2 : (P * q1 ^ e1).Coprime q2 :=
        (hcop_P_q hq2P (by omega)).mul_left
          ((prime_coprime_of_lt hq1P hq2P (by omega)).pow_left e1)
      rw [sum_divisors_mul_coprime hc2, sum_divisors_mul_coprime hc1, hsig_P,
        sum_divisors_prime_pow hq1P]
      have hsq2 : ∑ d ∈ q2.divisors, d = q2 + 1 := by
        have h := sum_divisors_prime_pow hq2P 1; simp [sigmaPE] at h; omega
      rw [hsq2]
    exact def_of_mul_factor _ hd_pos hk_gt1 hsplit hsig_q2 hD
  have hleaf := checkLeaf_of_exps he13_ge he19_ge he41_ge he43_ge he53_ge he67_ge
    he1_pos he2_pos hq1_71 hq2_lo (hn_eq ▸ hn_lt)
  exact checkLeaf_sound hS_pos hq1P hq1Odd hq1_71 hq2_lo he1_pos he2_pos
    (hn_eq ▸ hn_lt) hSN_30 hdef_P hdef_e hdef_q2 hleaf

private lemma h3_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ _
  -- Unpack xs (8 elements)
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3, e3⟩, xs1, h3s, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5, e5⟩, xs2, h5s, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p13, e13⟩, xs3, h13s, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p19, e19⟩, xs4, h19s, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨p41, e41⟩, xs5, h41s, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨p43, e43⟩, xs6, h43s, hxs6, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs6 with ⟨⟨p53, e53⟩, xs7, h53s, hxs7, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs7 with ⟨⟨p67, e67⟩, xs8, h67s, hxs8, rfl⟩
  have hxs8_nil : xs8 = [] := List.forall₂_nil_left_iff.mp hxs8
  subst hxs8_nil
  dsimp only at h3s h5s h13s h19s h41s h43s h53s h67s
  rcases h3s with ⟨_, hp3, _, he3_eq⟩
  rcases h5s with ⟨_, hp5, _, he5_eq⟩
  rcases h13s with ⟨_, hp13, he13_ge, _⟩
  rcases h19s with ⟨_, hp19, he19_ge, _⟩
  rcases h41s with ⟨_, hp41, he41_ge, _⟩
  rcases h43s with ⟨_, hp43, he43_ge, _⟩
  rcases h53s with ⟨_, hp53, he53_ge, _⟩
  rcases h67s with ⟨_, hp67, he67_ge, _⟩
  have he3v : e3 = 1 := (he3_eq rfl).symm
  have he5v : e5 = 1 := (he5_eq rfl).symm
  subst hp3; subst hp5; subst hp13; subst hp19; subst hp41; subst hp43; subst hp53; subst hp67
  subst he3v; subst he5v
  -- Unpack ys (2 elements)
  rcases ys with _ | ⟨⟨q1, e1⟩, ys1⟩; · simp at hys_len
  rcases ys1 with _ | ⟨⟨q2, e2⟩, ys2⟩; · simp at hys_len
  rcases ys2 with _ | ⟨_, _⟩
  swap; · simp at hys_len
  dsimp only [List.foldr] at hys_fold
  rcases hys_fold with ⟨hq1_69, _, hq1P, hq1Odd, he1_pos,
    hq2_lo, _, hq2P, hq2Odd, he2_pos, _⟩
  dsimp only
  intro hn_lt_pow hW hD
  -- Exclude 69 (composite) so 71 ≤ q1 and 73 ≤ q2
  have hq1_71 : 71 ≤ q1 := by
    have hne69 : q1 ≠ 69 := by
      intro h69; subst h69; exact (by norm_num : ¬ Nat.Prime 69) hq1P
    rcases hq1Odd with ⟨m, rfl⟩
    omega
  set n := (List.map (fun x : ℕ × ℕ => x.1 ^ x.2)
    ([(3, 1), (5, 1), (13, e13), (19, e19), (41, e41), (43, e43), (53, e53), (67, e67)] ++
      [(q1, e1), (q2, e2)])).prod
  have hn_lt : n < BOUND := by
    have hB : (10 : ℕ) ^ 21 = BOUND := by decide
    rw [← hB]; exact hn_lt_pow
  have hn_eq : n = 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 53 ^ e53 * 67 ^ e67 *
      q1 ^ e1 * q2 ^ e2 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map, List.prod_cons, List.prod_nil]
    ring
  have hP3 : Nat.Prime 3 := by norm_num
  have hP5 : Nat.Prime 5 := by norm_num
  have hP13 : Nat.Prime 13 := by norm_num
  have hP19 : Nat.Prime 19 := by norm_num
  have hP41 : Nat.Prime 41 := by norm_num
  have hP43 : Nat.Prime 43 := by norm_num
  have hP53 : Nat.Prime 53 := by norm_num
  have hP67 : Nat.Prime 67 := by norm_num
  have hsig_15 : ∑ d ∈ (15 : ℕ).divisors, d = 24 := by decide
  have hcop_15_p : ∀ {p : ℕ}, p.Prime → 5 < p → (15 : ℕ).Coprime p := fun hp hgt => by
    have h15 : (15 : ℕ) = 3 * 5 := by norm_num
    rw [h15]
    exact (prime_coprime_of_lt hP3 hp (by omega)).mul_left (prime_coprime_of_lt hP5 hp (by omega))
  set P := 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 53 ^ e53 * 67 ^ e67
  set S := 24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 *
    sigmaPE 53 e53 * sigmaPE 67 e67
  have hsig_P : ∑ d ∈ P.divisors, d = S := by
    dsimp only [P, S]
    have hc13 : (15 : ℕ).Coprime (13 ^ e13) := (hcop_15_p hP13 (by decide)).pow_right e13
    have hc19 : (15 * 13 ^ e13).Coprime (19 ^ e19) :=
      ((hcop_15_p hP19 (by decide)).mul_left
        ((prime_coprime_of_lt hP13 hP19 (by decide)).pow_left e13)).pow_right e19
    have hc41 : (15 * 13 ^ e13 * 19 ^ e19).Coprime (41 ^ e41) :=
      (((hcop_15_p hP41 (by decide)).mul_left
        ((prime_coprime_of_lt hP13 hP41 (by decide)).pow_left e13)).mul_left
        ((prime_coprime_of_lt hP19 hP41 (by decide)).pow_left e19)).pow_right e41
    have hc43 : (15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41).Coprime (43 ^ e43) :=
      ((((hcop_15_p hP43 (by decide)).mul_left
        ((prime_coprime_of_lt hP13 hP43 (by decide)).pow_left e13)).mul_left
        ((prime_coprime_of_lt hP19 hP43 (by decide)).pow_left e19)).mul_left
        ((prime_coprime_of_lt hP41 hP43 (by decide)).pow_left e41)).pow_right e43
    have hc53 : (15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43).Coprime (53 ^ e53) :=
      (((((hcop_15_p hP53 (by decide)).mul_left
        ((prime_coprime_of_lt hP13 hP53 (by decide)).pow_left e13)).mul_left
        ((prime_coprime_of_lt hP19 hP53 (by decide)).pow_left e19)).mul_left
        ((prime_coprime_of_lt hP41 hP53 (by decide)).pow_left e41)).mul_left
        ((prime_coprime_of_lt hP43 hP53 (by decide)).pow_left e43)).pow_right e53
    have hc67 : (15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 53 ^ e53).Coprime (67 ^ e67) :=
      ((((((hcop_15_p hP67 (by decide)).mul_left
        ((prime_coprime_of_lt hP13 hP67 (by decide)).pow_left e13)).mul_left
        ((prime_coprime_of_lt hP19 hP67 (by decide)).pow_left e19)).mul_left
        ((prime_coprime_of_lt hP41 hP67 (by decide)).pow_left e41)).mul_left
        ((prime_coprime_of_lt hP43 hP67 (by decide)).pow_left e43)).mul_left
        ((prime_coprime_of_lt hP53 hP67 (by decide)).pow_left e53)).pow_right e67
    rw [sum_divisors_mul_coprime hc67, sum_divisors_mul_coprime hc53,
      sum_divisors_mul_coprime hc43, sum_divisors_mul_coprime hc41,
      sum_divisors_mul_coprime hc19, sum_divisors_mul_coprime hc13,
      hsig_15, sum_divisors_prime_pow hP13, sum_divisors_prime_pow hP19,
      sum_divisors_prime_pow hP41, sum_divisors_prime_pow hP43,
      sum_divisors_prime_pow hP53, sum_divisors_prime_pow hP67]
  have hcop_P_q : ∀ {q : ℕ}, q.Prime → 67 < q → P.Coprime q := fun hq hgt => by
    dsimp only [P]
    exact ((((((hcop_15_p hq (by omega)).mul_left
      ((prime_coprime_of_lt hP13 hq (by omega)).pow_left e13)).mul_left
      ((prime_coprime_of_lt hP19 hq (by omega)).pow_left e19)).mul_left
      ((prime_coprime_of_lt hP41 hq (by omega)).pow_left e41)).mul_left
      ((prime_coprime_of_lt hP43 hq (by omega)).pow_left e43)).mul_left
      ((prime_coprime_of_lt hP53 hq (by omega)).pow_left e53)).mul_left
      ((prime_coprime_of_lt hP67 hq (by omega)).pow_left e67)
  set SN := ∑ d ∈ n.divisors, d
  have hn_P : n = P * q1 ^ e1 * q2 ^ e2 := hn_eq
  have hSN_P : SN = S * sigmaPE q1 e1 * sigmaPE q2 e2 := by
    dsimp only [SN]
    rw [hn_P]
    have hc1 : P.Coprime (q1 ^ e1) := (hcop_P_q hq1P (by omega)).pow_right e1
    have hc2 : (P * q1 ^ e1).Coprime (q2 ^ e2) :=
      ((hcop_P_q hq2P (by omega)).mul_left
        ((prime_coprime_of_lt hq1P hq2P (by omega)).pow_left e1)).pow_right e2
    rw [sum_divisors_mul_coprime hc2, sum_divisors_mul_coprime hc1, hsig_P,
      sum_divisors_prime_pow hq1P, sum_divisors_prime_pow hq2P]
  have hP_pos : 0 < P :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide)
      (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))))
      (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))))
      (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))))
      (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))))
      (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))))
      (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))
  have hS_pos : 0 < S :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide)
      (sigmaPE_pos _ _)) (sigmaPE_pos _ _)) (sigmaPE_pos _ _)) (sigmaPE_pos _ _))
      (sigmaPE_pos _ _)) (sigmaPE_pos _ _)
  have hn_pos : 0 < n := by
    rw [hn_P]
    exact Nat.mul_pos (Nat.mul_pos hP_pos
      (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))))
      (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
  have hab : 2 * n < SN := by
    have h1 := hW.1
    have hdiv_eq : SN = n + ∑ x ∈ n.properDivisors, x := by
      dsimp only [SN]
      rw [← Nat.cons_self_properDivisors hn_pos.ne', Finset.sum_cons]
    have hprop : n < ∑ x ∈ n.properDivisors, x := h1
    omega
  -- Uniform abundancy ceiling: 10 * SN < 21 * n
  have h10_SN : 10 * SN < 21 * n := by
    have hs13 : 12 * sigmaPE 13 e13 < 13 * 13 ^ e13 := sigmaPE_lt_mul 13 e13 (by decide)
    have hs19 : 18 * sigmaPE 19 e19 < 19 * 19 ^ e19 := sigmaPE_lt_mul 19 e19 (by decide)
    have hs41 : 40 * sigmaPE 41 e41 < 41 * 41 ^ e41 := sigmaPE_lt_mul 41 e41 (by decide)
    have hs43 : 42 * sigmaPE 43 e43 < 43 * 43 ^ e43 := sigmaPE_lt_mul 43 e43 (by decide)
    have hs53 : 52 * sigmaPE 53 e53 < 53 * 53 ^ e53 := sigmaPE_lt_mul 53 e53 (by decide)
    have hs67 : 66 * sigmaPE 67 e67 < 67 * 67 ^ e67 := sigmaPE_lt_mul 67 e67 (by decide)
    have hsq1 : 70 * sigmaPE q1 e1 < 71 * q1 ^ e1 :=
      sigmaPE_lt_mul_of_le (q := 71) (by decide) hq1_71
    have hsq2 : 72 * sigmaPE q2 e2 < 73 * q2 ^ e2 :=
      sigmaPE_lt_mul_of_le (q := 73) (by decide) (by omega)
    have hp12 := Nat.mul_lt_mul'' hs13 hs19
    have hp34 := Nat.mul_lt_mul'' hs41 hs43
    have hp56 := Nat.mul_lt_mul'' hs53 hs67
    have hp78 := Nat.mul_lt_mul'' hsq1 hsq2
    have hp14 := Nat.mul_lt_mul'' hp12 hp34
    have hp58 := Nat.mul_lt_mul'' hp56 hp78
    have hpAll := Nat.mul_lt_mul'' hp14 hp58
    have hconst : 10 * 24 * 13 * 19 * 41 * 43 * 53 * 67 * 71 * 73 ≤
        21 * 15 * 12 * 18 * 40 * 42 * 52 * 66 * 70 * 72 := by decide
    have hmul : (12 * 18 * 40 * 42 * 52 * 66 * 70 * 72) * (10 * SN) <
        (12 * 18 * 40 * 42 * 52 * 66 * 70 * 72) * (21 * n) := by
      calc (12 * 18 * 40 * 42 * 52 * 66 * 70 * 72) * (10 * SN)
          = (10 * 24) * ((((12 * sigmaPE 13 e13) * (18 * sigmaPE 19 e19)) *
              ((40 * sigmaPE 41 e41) * (42 * sigmaPE 43 e43))) *
              (((52 * sigmaPE 53 e53) * (66 * sigmaPE 67 e67)) *
              ((70 * sigmaPE q1 e1) * (72 * sigmaPE q2 e2)))) := by
            rw [hSN_P]; dsimp only [S]; ring
        _ < (10 * 24) * ((((13 * 13 ^ e13) * (19 * 19 ^ e19)) *
              ((41 * 41 ^ e41) * (43 * 43 ^ e43))) *
              (((53 * 53 ^ e53) * (67 * 67 ^ e67)) *
              ((71 * q1 ^ e1) * (73 * q2 ^ e2)))) :=
            Nat.mul_lt_mul_of_pos_left hpAll (by decide)
        _ = (10 * 24 * 13 * 19 * 41 * 43 * 53 * 67 * 71 * 73) *
              (13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 53 ^ e53 * 67 ^ e67 *
                q1 ^ e1 * q2 ^ e2) := by ring
        _ ≤ (21 * 15 * 12 * 18 * 40 * 42 * 52 * 66 * 70 * 72) *
              (13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 53 ^ e53 * 67 ^ e67 *
                q1 ^ e1 * q2 ^ e2) := Nat.mul_le_mul_right _ hconst
        _ = (12 * 18 * 40 * 42 * 52 * 66 * 70 * 72) * (21 * n) := by rw [hn_eq]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- Case split: Δ ≥ 50 vs Δ < 50
  by_cases hDelta50 : 50 ≤ SN - 2 * n
  · exact close_large_excess he13_ge he19_ge he41_ge he43_ge he53_ge he67_ge he1_pos he2_pos
      hq1_71 hq2_lo hq1P hq2P hn_eq rfl hn_pos hn_lt hab h10_SN hDelta50 hW
  · -- Small excess: 24 ∣ SN, 3 ∣ n, Odd n -> Δ % 12 = 6 -> Δ ∈ {6, 18, 30, 42}
    have h12_SN : 12 ∣ SN := by
      rw [hSN_P]; dsimp only [S]
      exact ⟨2 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 *
        sigmaPE 53 e53 * sigmaPE 67 e67 * sigmaPE q1 e1 * sigmaPE q2 e2, by ring⟩
    have h3_n : 3 ∣ n := by
      rw [hn_eq]
      exact ⟨5 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 53 ^ e53 * 67 ^ e67 *
        q1 ^ e1 * q2 ^ e2, by ring⟩
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact ((((((((by decide : Odd 15).mul (Odd.pow (by decide : Odd 13))).mul
        (Odd.pow (by decide : Odd 19))).mul (Odd.pow (by decide : Odd 41))).mul
        (Odd.pow (by decide : Odd 43))).mul (Odd.pow (by decide : Odd 53))).mul
        (Odd.pow (by decide : Odd 67))).mul (Odd.pow hq1Odd)).mul (Odd.pow hq2Odd)
    have hDelta_cases : SN - 2 * n = 6 ∨ SN - 2 * n = 18 ∨ SN - 2 * n = 30 ∨ SN - 2 * n = 42 := by
      rcases h12_SN with ⟨a, ha⟩
      rcases h3_n with ⟨b, hb⟩
      rcases hn_odd with ⟨c, hc⟩
      omega
    have h1_dvd : (1 : ℕ) ∣ n := one_dvd n
    have h5_dvd : (5 : ℕ) ∣ n := by
      rw [hn_eq]; dsimp only [P]
      exact ⟨3 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 53 ^ e53 * 67 ^ e67 *
        q1 ^ e1 * q2 ^ e2, by ring⟩
    have h13_dvd : (13 : ℕ) ∣ n := by
      rw [hn_eq]; dsimp only [P]
      have h13s : 13 ^ e13 = 13 * 13 ^ (e13 - 1) := by
        conv_lhs => rw [show e13 = 1 + (e13 - 1) by omega, pow_add, pow_one]
      rw [h13s]
      exact ⟨15 * 13 ^ (e13 - 1) * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 53 ^ e53 * 67 ^ e67 *
        q1 ^ e1 * q2 ^ e2, by ring⟩
    have h41_dvd : (41 : ℕ) ∣ n := by
      rw [hn_eq]; dsimp only [P]
      have h41s : 41 ^ e41 = 41 * 41 ^ (e41 - 1) := by
        conv_lhs => rw [show e41 = 1 + (e41 - 1) by omega, pow_add, pow_one]
      rw [h41s]
      exact ⟨15 * 13 ^ e13 * 19 ^ e19 * 41 ^ (e41 - 1) * 43 ^ e43 * 53 ^ e53 * 67 ^ e67 *
        q1 ^ e1 * q2 ^ e2, by ring⟩
    have hn_gt41 : 41 < n := by
      have hq1_ge : 71 ≤ q1 ^ e1 := by
        calc 71 ≤ q1 := hq1_71
          _ = q1 ^ 1 := (pow_one q1).symm
          _ ≤ q1 ^ e1 := Nat.pow_le_pow_right (by omega) he1_pos
      have hq2_ge : 73 ≤ q2 ^ e2 := by
        calc 73 ≤ q2 := by omega
          _ = q2 ^ 1 := (pow_one q2).symm
          _ ≤ q2 ^ e2 := Nat.pow_le_pow_right (by omega) he2_pos
      have h1 : 1 * 71 ≤ P * q1 ^ e1 := Nat.mul_le_mul hP_pos hq1_ge
      have h2 : 1 * 71 * 73 ≤ P * q1 ^ e1 * q2 ^ e2 := Nat.mul_le_mul h1 hq2_ge
      calc 41 < 1 * 71 * 73 := by decide
        _ ≤ P * q1 ^ e1 * q2 ^ e2 := h2
        _ = n := hn_eq.symm
    rcases hDelta_cases with h6 | h18 | h30 | h42
    · exact pair_close_weird hn_pos hW hab (by decide) h1_dvd h5_dvd
        (lt_trans (by decide : 1 < 41) hn_gt41) (lt_trans (by decide : 5 < 41) hn_gt41) h6
    · exact pair_close_weird hn_pos hW hab (by decide) h5_dvd h13_dvd
        (lt_trans (by decide : 5 < 41) hn_gt41) (lt_trans (by decide : 13 < 41) hn_gt41) h18
    · exact close_delta30 he13_ge he19_ge he41_ge he43_ge he53_ge he67_ge he1_pos he2_pos
        hq1_71 hq2_lo hq1P hq2P hq1Odd hP_pos hS_pos hn_P hSN_P hsig_P hcop_P_q hn_lt hab h30 hD
    · exact pair_close_weird hn_pos hW hab (by decide) h1_dvd h41_dvd
        (lt_trans (by decide : 1 < 41) hn_gt41) hn_gt41 h42

end Erdos470S69H3

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 :=
  Erdos470S69H3.h3_proof
