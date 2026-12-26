import OMAReductions.R_oeis_a374916_R1_H2_R1_H1_R1

/-!
# Proof of `oeis-a374916.R1.H2.R1.H1.R1.H2`

We prove the generic periodic-divisibility sieve lemma directly:
1. Using the finite Euler product `∑_{n=1}^{2^k} 1/n ≤ ∏_{p ≤ 2^k} p/(p-1)` and the
   dyadic harmonic lower bound `1 + k/2 ≤ ∑_{n=1}^{2^k} 1/n`, obtain a finite set `S`
   of primes with `K * d * ∏_{p ∈ S} (p - 1) < ∏_{p ∈ S} p`.
2. Let `N` exceed the stabilization threshold `N_p` for all `p ∈ S`, set `M = ∏_{p ∈ S} p`,
   `Q = K * N + 1`, and `m = M * Q`.
3. Every residue hit by `i < N` gives at most `N` classes; for `i ≥ N`, each residue class
   `i % d` freezes `p ∣ v i` for all `p ∈ S`, contributing at most `Q * ∏_{p ∈ S} (p - 1)`
   residues mod `m`. Summing over the `d` classes yields `K * card < m`.
-/

namespace OMA.P_oeis_a374916_R1_H2_R1_H1_R1_H2

open Finset

/-- Dyadic lower bound for the harmonic sum over `Icc 1 (2^k)` in `ℚ`. -/
private lemma harmonic_dyadic_lb (k : ℕ) :
    1 + (k : ℚ) / 2 ≤ ∑ n ∈ Icc (1 : ℕ) (2 ^ k), (1 : ℚ) / (n : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Icc 1 (2 ^ (k + 1)) = Icc 1 (2 ^ k) ∪ Ioc (2 ^ k) (2 ^ (k + 1)) := by
      ext x
      simp only [mem_Icc, mem_union, mem_Ioc]
      have hle : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
      omega
    have hdisj : Disjoint (Icc 1 (2 ^ k)) (Ioc (2 ^ k) (2 ^ (k + 1))) := by
      rw [disjoint_left]
      intro x hx1 hx2
      rw [mem_Icc] at hx1; rw [mem_Ioc] at hx2
      omega
    rw [hsplit, sum_union hdisj]
    have hblock :
        (1 : ℚ) / 2 ≤ ∑ n ∈ Ioc (2 ^ k : ℕ) (2 ^ (k + 1)), (1 : ℚ) / (n : ℚ) := by
      have hcard : (Ioc (2 ^ k : ℕ) (2 ^ (k + 1))).card = 2 ^ k := by
        rw [Nat.card_Ioc, pow_succ]
        omega
      calc
        (1 : ℚ) / 2 = ((2 ^ k : ℕ) : ℚ) * ((1 : ℚ) / ((2 ^ (k + 1) : ℕ) : ℚ)) := by
          push_cast
          rw [pow_succ]
          have hp : (2 : ℚ) ^ k ≠ 0 := by positivity
          field_simp [hp]
        _ = ∑ _n ∈ Ioc (2 ^ k : ℕ) (2 ^ (k + 1)), (1 : ℚ) / ((2 ^ (k + 1) : ℕ) : ℚ) := by
          rw [sum_const, hcard, nsmul_eq_mul]
        _ ≤ ∑ n ∈ Ioc (2 ^ k : ℕ) (2 ^ (k + 1)), (1 : ℚ) / (n : ℚ) := by
          refine sum_le_sum fun n hn => ?_
          rw [mem_Ioc] at hn
          have hn_pos : (0 : ℚ) < (n : ℚ) := by
            have : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hn.1
            exact_mod_cast this
          have hn_le : (n : ℚ) ≤ ((2 ^ (k + 1) : ℕ) : ℚ) := by exact_mod_cast hn.2
          exact one_div_le_one_div_of_le hn_pos hn_le
    push_cast
    linarith

/-- Finite Euler product upper bound: `∑_{n=1}^N 1/n ≤ ∏_{p ≤ N prime} p / (p - 1)`. -/
private lemma harmonic_le_euler (N : ℕ) :
    let S := (Icc 1 N).filter Nat.Prime
    (∑ n ∈ Icc 1 N, (1 : ℚ) / (n : ℚ)) ≤
      ∏ p ∈ S, ((p : ℚ) / ((p - 1 : ℕ) : ℚ)) := by
  intro S
  let G (p : ℕ) : ℚ := ∑ e ∈ range (N + 1), ((1 : ℚ) / (p : ℚ)) ^ e
  have hG_le : ∀ p ∈ S, G p ≤ (p : ℚ) / ((p - 1 : ℕ) : ℚ) := by
    intro p hp
    have hpr : p.Prime := (mem_filter.mp hp).2
    have hp2 : 2 ≤ p := hpr.two_le
    have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hpr.pos
    have hpm1_pos : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := by
      have : 0 < p - 1 := by omega
      exact_mod_cast this
    have h1sub : (1 : ℚ) - (1 : ℚ) / (p : ℚ) = ((p - 1 : ℕ) : ℚ) / (p : ℚ) := by
      have hcast : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p)]; simp
      rw [hcast]
      field_simp [hp_pos.ne']
    have hgeom : G p * ((1 : ℚ) - (1 : ℚ) / (p : ℚ)) = 1 - ((1 : ℚ) / (p : ℚ)) ^ (N + 1) := by
      dsimp only [G]
      have h := mul_neg_geom_sum ((1 : ℚ) / (p : ℚ)) (N + 1)
      linarith
    have hpow_nn : (0 : ℚ) ≤ ((1 : ℚ) / (p : ℚ)) ^ (N + 1) := by positivity
    have hmul : G p * (((p - 1 : ℕ) : ℚ) / (p : ℚ)) ≤ 1 := by
      rw [← h1sub, hgeom]; linarith
    have hfac_pos : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) / (p : ℚ) := div_pos hpm1_pos hp_pos
    rw [le_div_iff₀ hpm1_pos]
    have hmul2 : G p * ((p - 1 : ℕ) : ℚ) / (p : ℚ) ≤ 1 := by
      simpa [mul_div_assoc] using hmul
    exact (div_le_one hp_pos).mp hmul2
  have hprod_G : (∏ p ∈ S, G p) ≤ ∏ p ∈ S, ((p : ℚ) / ((p - 1 : ℕ) : ℚ)) := by
    refine prod_le_prod (fun p _ => ?_) hG_le
    exact sum_nonneg fun e _ => by positivity
  -- Expand `∏ p ∈ S, G p` via `Finset.prod_sum`
  have hexpand :
      (∏ p ∈ S, G p) =
      ∑ f ∈ S.pi (fun _ => range (N + 1)),
        ∏ p ∈ S.attach, ((1 : ℚ) / (p.1 : ℚ)) ^ (f p.1 p.2) := by
    dsimp only [G]
    exact prod_sum S (fun _ => range (N + 1)) (fun p e => ((1 : ℚ) / (p : ℚ)) ^ e)
  -- Embed `Icc 1 N` into `S.pi (fun _ => range (N + 1))` via `Nat.factorization`
  let φ : ℕ → ∀ p ∈ S, ℕ := fun n p _ => n.factorization p
  have hφ_mem : ∀ n ∈ Icc 1 N, φ n ∈ S.pi (fun _ => range (N + 1)) := by
    intro n hn
    rw [mem_pi]
    intro p hp
    rw [mem_range]
    have hpr : p.Prime := (mem_filter.mp hp).2
    have hn_pos : 0 < n := (mem_Icc.mp hn).1
    have hn_le : n ≤ N := (mem_Icc.mp hn).2
    have hpow_dvd : p ^ (n.factorization p) ∣ n := Nat.ordProj_dvd n p
    have hpow_le : p ^ (n.factorization p) ≤ n := Nat.le_of_dvd hn_pos hpow_dvd
    have h2pow : 2 ^ (n.factorization p) ≤ p ^ (n.factorization p) :=
      Nat.pow_le_pow_left hpr.two_le _
    have hlt : n.factorization p < 2 ^ (n.factorization p) := Nat.lt_two_pow_self
    dsimp only [φ]
    omega
  have hφ_prod : ∀ n ∈ Icc 1 N, (∏ p ∈ S, p ^ (n.factorization p)) = n := by
    intro n hn
    have hn_ne : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    have hn_le : n ≤ N := (mem_Icc.mp hn).2
    have hsub : n.primeFactors ⊆ S := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      have hple : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn_ne) hdvd
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos, hple.trans hn_le⟩, hpr⟩
    have hfac := Nat.prod_factorization_pow_eq_self hn_ne
    rw [Finsupp.prod] at hfac
    have hsupp : n.factorization.support = n.primeFactors := Nat.support_factorization n
    rw [hsupp] at hfac
    calc
      (∏ p ∈ S, p ^ (n.factorization p))
        = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
          symm
          refine prod_subset hsub fun p _ hnp => ?_
          rw [← hsupp, Finsupp.notMem_support_iff] at hnp
          simp [hnp]
      _ = n := hfac
  have hφ_val : ∀ n ∈ Icc 1 N,
      (∏ p ∈ S.attach, ((1 : ℚ) / (p.1 : ℚ)) ^ (φ n p.1 p.2)) = (1 : ℚ) / (n : ℚ) := by
    intro n hn
    have h1 :
        (∏ p ∈ S.attach, ((1 : ℚ) / (p.1 : ℚ)) ^ (φ n p.1 p.2)) =
        ∏ p ∈ S, ((1 : ℚ) / (p : ℚ)) ^ (n.factorization p) := by
      simpa [φ] using prod_attach S (fun p => ((1 : ℚ) / (p : ℚ)) ^ (n.factorization p))
    rw [h1]
    simp_rw [one_div, inv_pow]
    rw [prod_inv_distrib]
    have hcast : (∏ p ∈ S, (p : ℚ) ^ (n.factorization p)) = (n : ℚ) := by
      exact_mod_cast hφ_prod n hn
    rw [hcast]
  have hφ_inj : Set.InjOn φ (Icc 1 N) := by
    intro a ha b hb heq
    have h1 := hφ_prod a ha
    have h2 := hφ_prod b hb
    rw [← h1, ← h2]
    refine prod_congr rfl fun p hp => ?_
    have hpeq : φ a p hp = φ b p hp := by
      have := congrFun (congrFun heq p) hp
      exact this
    exact congrArg (p ^ ·) hpeq
  have hsum_le :
      (∑ n ∈ Icc 1 N, (1 : ℚ) / (n : ℚ)) ≤
      ∑ f ∈ S.pi (fun _ => range (N + 1)),
        ∏ p ∈ S.attach, ((1 : ℚ) / (p.1 : ℚ)) ^ (f p.1 p.2) := by
    calc
      (∑ n ∈ Icc 1 N, (1 : ℚ) / (n : ℚ))
        = ∑ n ∈ Icc 1 N, ∏ p ∈ S.attach, ((1 : ℚ) / (p.1 : ℚ)) ^ (φ n p.1 p.2) :=
          sum_congr rfl fun n hn => (hφ_val n hn).symm
      _ = ∑ f ∈ (Icc 1 N).image φ,
            ∏ p ∈ S.attach, ((1 : ℚ) / (p.1 : ℚ)) ^ (f p.1 p.2) := by
          symm
          exact sum_image (fun x hx y hy h => hφ_inj hx hy h)
      _ ≤ ∑ f ∈ S.pi (fun _ => range (N + 1)),
            ∏ p ∈ S.attach, ((1 : ℚ) / (p.1 : ℚ)) ^ (f p.1 p.2) := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun f _ _ => prod_nonneg fun p _ => by positivity)
          intro f hf
          obtain ⟨n, hn, rfl⟩ := mem_image.mp hf
          exact hφ_mem n hn
  linarith [hprod_G, hexpand, hsum_le]

/-- For any `C : ℕ`, there is a finite set `S` of primes with `C * ∏(p - 1) < ∏ p`. -/
private lemma exists_prime_finset_euler (C : ℕ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧ C * (∏ p ∈ S, (p - 1)) < ∏ p ∈ S, p := by
  let k := 2 * C + 2
  let N := 2 ^ k
  let S := (Icc 1 N).filter Nat.Prime
  refine ⟨S, fun p hp => (mem_filter.mp hp).2, ?_⟩
  have h1 : 1 + (k : ℚ) / 2 ≤ ∑ n ∈ Icc 1 N, (1 : ℚ) / (n : ℚ) := harmonic_dyadic_lb k
  have h2 : (∑ n ∈ Icc 1 N, (1 : ℚ) / (n : ℚ)) ≤
      ∏ p ∈ S, ((p : ℚ) / ((p - 1 : ℕ) : ℚ)) := harmonic_le_euler N
  have h3 : (C : ℚ) < ∏ p ∈ S, ((p : ℚ) / ((p - 1 : ℕ) : ℚ)) := by
    have hk : (C : ℚ) < 1 + (k : ℚ) / 2 := by
      dsimp only [k]; push_cast; linarith
    linarith
  rw [prod_div_distrib] at h3
  have hden_pos : (0 : ℚ) < ∏ p ∈ S, ((p - 1 : ℕ) : ℚ) := by
    refine prod_pos fun p hp => ?_
    have hpr : p.Prime := (mem_filter.mp hp).2
    have : 0 < p - 1 := by have := hpr.two_le; omega
    exact_mod_cast this
  have h4 : (C : ℚ) * (∏ p ∈ S, ((p - 1 : ℕ) : ℚ)) < ∏ p ∈ S, (p : ℚ) :=
    (lt_div_iff₀ hden_pos).mp h3
  have h5 : ((C * ∏ p ∈ S, (p - 1) : ℕ) : ℚ) < ((∏ p ∈ S, p : ℕ) : ℚ) := by
    push_cast; exact h4
  exact_mod_cast h5

/-- Counting residues mod `∏ p ∈ S, p` with prescribed divisibility at every prime `p ∈ S`. -/
private lemma card_pattern_unit (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (b : ℕ → Prop)
    [DecidablePred b] :
    ((range (∏ p ∈ S, p)).filter fun r => ∀ p ∈ S, p ∣ r ↔ b p).card ≤
      ∏ p ∈ S, (p - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    let M := ∏ q ∈ S, q
    have hM_pos : 0 < M := prod_pos fun q hq => (hS' q hq).pos
    have hcop : Nat.Coprime p M := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqpr : q.Prime := hS' q hq
      have hne : p ≠ q := fun he => hpS (he ▸ hq)
      exact (Nat.coprime_primes hp hqpr).mpr hne
    rw [prod_insert hpS, prod_insert hpS]
    let A := (range (p * M)).filter (fun r => ∀ q ∈ insert p S, q ∣ r ↔ b q)
    let Bp := (range p).filter (fun x => p ∣ x ↔ b p)
    let BM := (range M).filter (fun y => ∀ q ∈ S, q ∣ y ↔ b q)
    have hBp_card : Bp.card ≤ p - 1 := by
      by_cases hbp : b p
      · have hsub : Bp ⊆ {0} := by
          intro x hx
          obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
          rw [mem_range] at hx1
          have hdvd : p ∣ x := hx2.mpr hbp
          have hx0 : x = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hx1
          exact mem_singleton.mpr hx0
        have hle := card_le_card hsub
        rw [card_singleton] at hle
        have := hp.two_le; omega
      · have hsub : Bp ⊆ (range p).erase 0 := by
          intro x hx
          obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
          refine mem_erase.mpr ⟨?_, hx1⟩
          intro hx0
          subst hx0
          exact hbp (hx2.mp (dvd_zero p))
        have hle := card_le_card hsub
        rw [card_erase_of_mem (mem_range.mpr hp.pos), card_range] at hle
        exact hle
    have hmaps : ∀ r ∈ A, (r % p, r % M) ∈ Bp ×ˢ BM := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := mem_filter.mp hr
      rw [mem_product]
      refine ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt r hp.pos), ?_⟩,
        mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt r hM_pos), ?_⟩⟩
      · have hd : p ∣ r % p ↔ p ∣ r := by
          rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod]
        exact hd.trans (hr2 p (mem_insert_self p S))
      · intro q hq
        have hqM : q ∣ M := dvd_prod_of_mem _ hq
        have hd : q ∣ r % M ↔ q ∣ r := by
          have hdiv := Nat.div_add_mod r M
          constructor
          · intro h
            rw [← hdiv]
            exact dvd_add (dvd_mul_of_dvd_left hqM _) h
          · intro h
            have hmul : q ∣ M * (r / M) := dvd_mul_of_dvd_left hqM _
            exact (Nat.dvd_add_right hmul).mp (hdiv.symm ▸ h)
        exact hd.trans (hr2 q (mem_insert_of_mem hq))
    have hinj : Set.InjOn (fun r => (r % p, r % M)) A := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1lt : r₁ < p * M := mem_range.mp (mem_filter.mp hr₁).1
      have h2lt : r₂ < p * M := mem_range.mp (mem_filter.mp hr₂).1
      have hp_mod : r₁ % p = r₂ % p := congrArg Prod.fst heq
      have hM_mod : r₁ % M = r₂ % M := congrArg Prod.snd heq
      have hmod : r₁ ≡ r₂ [MOD p * M] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hp_mod, hM_mod⟩
      change r₁ % (p * M) = r₂ % (p * M) at hmod
      rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hmod
      exact hmod
    have hcard_le : A.card ≤ (Bp ×ˢ BM).card :=
      card_le_card_of_injOn (fun r => (r % p, r % M)) hmaps hinj
    rw [card_product] at hcard_le
    exact le_trans hcard_le (Nat.mul_le_mul hBp_card (ih hS'))

/-- Scaling `card_pattern_unit` by an arbitrary positive factor `Q`. -/
private lemma card_pattern_mul (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (Q : ℕ) (b : ℕ → Prop) [DecidablePred b] :
    ((range ((∏ p ∈ S, p) * Q)).filter fun r => ∀ p ∈ S, p ∣ r ↔ b p).card ≤
      Q * ∏ p ∈ S, (p - 1) := by
  let M := ∏ p ∈ S, p
  have hM_pos : 0 < M := prod_pos fun p hp => (hS p hp).pos
  let A := (range (M * Q)).filter fun r => ∀ p ∈ S, p ∣ r ↔ b p
  let AM := (range M).filter fun r => ∀ p ∈ S, p ∣ r ↔ b p
  have hmaps : ∀ r ∈ A, (r % M, r / M) ∈ AM ×ˢ range Q := by
    intro r hr
    obtain ⟨hr1, hr2⟩ := mem_filter.mp hr
    rw [mem_range] at hr1
    rw [mem_product]
    refine ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt r hM_pos), ?_⟩,
      mem_range.mpr ((Nat.div_lt_iff_lt_mul hM_pos).mpr (by rwa [mul_comm]))⟩
    intro p hp
    have hpM : p ∣ M := dvd_prod_of_mem _ hp
    have hdiv := Nat.div_add_mod r M
    have hd : p ∣ r % M ↔ p ∣ r := by
      constructor
      · intro h
        rw [← hdiv]
        exact dvd_add (dvd_mul_of_dvd_left hpM _) h
      · intro h
        exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hpM _)).mp (hdiv.symm ▸ h)
    exact hd.trans (hr2 p hp)
  have hinj : Set.InjOn (fun r => (r % M, r / M)) A := by
    intro r₁ _ r₂ _ heq
    have h1 : r₁ % M = r₂ % M := congrArg Prod.fst heq
    have h2 : r₁ / M = r₂ / M := congrArg Prod.snd heq
    rw [← Nat.div_add_mod r₁ M, ← Nat.div_add_mod r₂ M, h1, h2]
  have hle : A.card ≤ (AM ×ˢ range Q).card :=
    card_le_card_of_injOn (fun r => (r % M, r / M)) hmaps hinj
  rw [card_product, card_range, mul_comm] at hle
  exact le_trans hle (Nat.mul_le_mul_left Q (card_pattern_unit S hS b))

/-- Main sieve theorem proving `H2`. -/
lemma solve_H2 : OMA.R_oeis_a374916_R1_H2_R1_H1_R1.H2 := by
  classical
  intro v d hd _hv hper K
  by_cases hK : K = 0
  · exact ⟨1, Nat.one_pos, by simp [hK]⟩
  obtain ⟨S, hS, hprod⟩ := exists_prime_finset_euler (K * d)
  let M := ∏ p ∈ S, p
  let φS := ∏ p ∈ S, (p - 1)
  have hM_pos : 0 < M := prod_pos fun p hp => (hS p hp).pos
  let thresh : ℕ → ℕ := fun p => if hp : p.Prime then Classical.choose (hper p hp) else 0
  let N := S.sup thresh
  have hN : ∀ p ∈ S, ∀ i j : ℕ, N ≤ i → N ≤ j → i % d = j % d → (p ∣ v i ↔ p ∣ v j) := by
    intro p hp i j hi hj hmod
    have hpr : p.Prime := hS p hp
    have hle_N : thresh p ≤ N := le_sup hp
    have hspec := Classical.choose_spec (hper p hpr)
    have htp : thresh p = Classical.choose (hper p hpr) := dif_pos hpr
    exact hspec i j (le_trans (htp ▸ hle_N) hi) (le_trans (htp ▸ hle_N) hj) hmod
  let Q := K * N + 1
  have hQ_pos : 0 < Q := Nat.succ_pos _
  let m := M * Q
  refine ⟨m, Nat.mul_pos hM_pos hQ_pos, ?_⟩
  let R := (range m).filter fun r => ∃ i : ℕ, v i % m = r
  let Rpre := (range N).image fun i => v i % m
  let rep (c : ℕ) : ℕ := N * d + c
  let pat (c : ℕ) (p : ℕ) : Prop := p ∣ v (rep c)
  let Ac (c : ℕ) : Finset ℕ := (range m).filter fun r => ∀ p ∈ S, p ∣ r ↔ pat c p
  have hcover : R ⊆ Rpre ∪ (range d).biUnion Ac := by
    intro r hr
    obtain ⟨hr_lt, i, hi_eq⟩ := mem_filter.mp hr
    by_cases hiN : i < N
    · exact mem_union_left _ (mem_image.mpr ⟨i, mem_range.mpr hiN, hi_eq⟩)
    · refine mem_union_right _ (mem_biUnion.mpr ⟨i % d, mem_range.mpr (Nat.mod_lt i hd), ?_⟩)
      refine mem_filter.mpr ⟨hr_lt, fun p hp => ?_⟩
      have hpM : p ∣ M := dvd_prod_of_mem _ hp
      have hpm : p ∣ m := dvd_mul_of_dvd_left hpM Q
      have hdiv := Nat.div_add_mod (v i) m
      have hmod_dvd : p ∣ r ↔ p ∣ v i := by
        rw [← hi_eq]
        constructor
        · intro h
          rw [← hdiv]
          exact dvd_add (dvd_mul_of_dvd_left hpm _) h
        · intro h
          exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hpm _)).mp (hdiv.symm ▸ h)
      have hrep_ge : N ≤ rep (i % d) := by
        dsimp only [rep]
        have : N * 1 ≤ N * d := Nat.mul_le_mul_left N hd
        omega
      have hrep_mod : (rep (i % d)) % d = i % d := by
        dsimp only [rep]
        rw [Nat.mul_add_mod_self_right, Nat.mod_mod]
      exact hmod_dvd.trans (hN p hp i (rep (i % d)) (Nat.le_of_not_lt hiN) hrep_ge hrep_mod.symm)
  have hR_card : R.card ≤ N + d * (Q * φS) := by
    calc
      R.card ≤ (Rpre ∪ (range d).biUnion Ac).card := card_le_card hcover
      _ ≤ Rpre.card + ((range d).biUnion Ac).card := card_union_le _ _
      _ ≤ N + ∑ c ∈ range d, (Ac c).card := by
        have h1 : Rpre.card ≤ N := by
          simpa [card_range] using (card_image_le (s := range N) (f := fun i => v i % m))
        exact Nat.add_le_add h1 card_biUnion_le
      _ ≤ N + ∑ _c ∈ range d, (Q * φS) :=
        Nat.add_le_add_left (sum_le_sum fun c _ => card_pattern_mul S hS Q (pat c)) N
      _ = N + d * (Q * φS) := by simp
  have hprod_le : K * d * φS + 1 ≤ M := hprod
  calc
    K * R.card ≤ K * (N + d * (Q * φS)) := Nat.mul_le_mul_left K hR_card
    _ = K * N + Q * (K * d * φS) := by ring
    _ < Q + Q * (K * d * φS) := by
      have : K * N < Q := Nat.lt_succ_self (K * N)
      omega
    _ = Q * (K * d * φS + 1) := by ring
    _ ≤ Q * M := Nat.mul_le_mul_left Q hprod_le
    _ = m := by ring

end OMA.P_oeis_a374916_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_oeis_a374916_R1_H2_R1_H1_R1.H2 :=
  OMA.P_oeis_a374916_R1_H2_R1_H1_R1_H2.solve_H2
