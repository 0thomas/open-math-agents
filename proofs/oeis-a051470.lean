import OMAStatements.S_oeis_a051470
import Mathlib

namespace OMA_H_S
open OMA.S_oeis_a051470 ArithmeticFunction
open scoped ArithmeticFunction.zeta

lemma len_mul (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a*b).primeFactorsList.length = a.primeFactorsList.length + b.primeFactorsList.length := by
  rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append]

def f : ArithmeticFunction ℤ := ⟨OMA.S_oeis_a051470.liouville, by simp [OMA.S_oeis_a051470.liouville]⟩

lemma f_mult : f.IsMultiplicative := by
  refine ⟨by simp [f, OMA.S_oeis_a051470.liouville], ?_⟩
  intro a b _
  change OMA.S_oeis_a051470.liouville (a*b) = OMA.S_oeis_a051470.liouville a * OMA.S_oeis_a051470.liouville b
  unfold OMA.S_oeis_a051470.liouville
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  rw [if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb), len_mul a b ha hb, pow_add]

lemma alt (a : ℕ) : ∑ i ∈ Finset.range (a+1), (-1:ℤ)^i = if Even a then 1 else 0 := by
  rw [neg_one_geom_sum]
  simp [Nat.even_add_one, ← Nat.not_even_iff_odd, ite_not]

lemma pp (p a : ℕ) (hp : p.Prime) : (f * (ζ : ArithmeticFunction ℤ)) (p^a) = if Even a then 1 else 0 := by
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp, ← alt]
  apply Finset.sum_congr rfl
  intro i _
  change OMA.S_oeis_a051470.liouville (p^i) = _
  unfold OMA.S_oeis_a051470.liouville
  rw [if_neg (pow_ne_zero _ hp.ne_zero), hp.primeFactorsList_pow, List.length_replicate]

lemma div_sum (n : ℕ) (hn : n ≠ 0) :
    (f * (ζ : ArithmeticFunction ℤ)) n = if IsSquare n then 1 else 0 := by
  have hm : (f * (ζ : ArithmeticFunction ℤ)).IsMultiplicative := f_mult.mul isMultiplicative_zeta.natCast
  rw [hm.multiplicative_factorization _ hn]
  have e : (n.factorization.prod fun p k => (f * (ζ : ArithmeticFunction ℤ)) (p^k))
      = ∏ p ∈ n.factorization.support, if Even (n.factorization p) then (1:ℤ) else 0 := by
    apply Finset.prod_congr rfl
    intro p hp
    exact pp p _ (Nat.prime_of_mem_primeFactors (by simpa using hp))
  rw [e]
  split_ifs with h
  · obtain ⟨r, hr⟩ := h
    have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact hn hr
    apply Finset.prod_eq_one
    intro p _
    rw [if_pos]
    rw [hr, Nat.factorization_mul hr0 hr0]
    exact ⟨_, Finsupp.add_apply _ _ _⟩
  · rw [Finset.prod_eq_zero_iff]
    by_contra hc
    push Not at hc
    apply h
    have he : ∀ p, Even (n.factorization p) := by
      intro p
      by_cases hp : p ∈ n.factorization.support
      · have := hc p hp
        by_contra hh
        exact this (if_neg hh)
      · rw [Finsupp.notMem_support_iff] at hp
        simp [hp]
    refine ⟨∏ p ∈ n.factorization.support, p^(n.factorization p / 2), ?_⟩
    rw [← Finset.prod_mul_distrib]
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    apply Finset.prod_congr rfl
    intro p _
    rw [← pow_add]
    congr 1
    obtain ⟨t, ht⟩ := he p
    omega

lemma hyper (m : ℕ) : ∑ d ∈ Finset.Icc 1 m, liouvilleSum (m / d) = (Nat.sqrt m : ℤ) := by
  have hI : ∀ N, Finset.Icc 1 N = Finset.Ioc 0 N := by
    intro N; ext x; simp; omega
  have h1 : ∑ n ∈ Finset.Ioc 0 m, ((ζ : ArithmeticFunction ℤ) * f) n
      = ∑ d ∈ Finset.Icc 1 m, liouvilleSum (m / d) := by
    rw [sum_Ioc_mul_eq_sum_sum, hI]
    apply Finset.sum_congr rfl
    intro d hd
    have hd0 : d ≠ 0 := by simp at hd; omega
    rw [natCoe_apply, zeta_apply_ne hd0, Nat.cast_one, one_mul, liouvilleSum, hI]
    rfl
  rw [← h1, mul_comm]
  have h2 : ∑ n ∈ Finset.Ioc 0 m, (f * (ζ : ArithmeticFunction ℤ)) n
      = ∑ n ∈ Finset.Ioc 0 m, if IsSquare n then (1:ℤ) else 0 := by
    apply Finset.sum_congr rfl
    intro n hn
    simp at hn
    exact div_sum n (by omega)
  rw [h2, Finset.sum_boole]
  have h3 : (Finset.Ioc 0 m).filter IsSquare = (Finset.Ioc 0 (Nat.sqrt m)).image (fun x => x*x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h0, hm⟩, r, rfl⟩
      refine ⟨r, ⟨?_, Nat.le_sqrt.2 hm⟩, rfl⟩
      exact Nat.pos_of_ne_zero (by rintro rfl; simp at h0)
    · rintro ⟨r, ⟨h0, hr⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos h0 h0, Nat.le_sqrt.1 hr⟩, r, rfl⟩
  rw [h3, Finset.card_image_of_injective]
  · simp
  · intro a b h
    exact Nat.mul_self_inj.1 h

lemma step (k : ℕ) : liouvilleSum (k+1) = liouvilleSum k + OMA.S_oeis_a051470.liouville (k+1) := by
  unfold liouvilleSum
  rw [Finset.sum_Icc_succ_top (by omega)]

lemma pm (k : ℕ) : OMA.S_oeis_a051470.liouville (k+1) = 1 ∨ OMA.S_oeis_a051470.liouville (k+1) = -1 := by
  unfold OMA.S_oeis_a051470.liouville
  rw [if_neg (by omega)]
  exact neg_one_pow_eq_or ℤ _

lemma zero : liouvilleSum 0 = 0 := by simp [liouvilleSum]

lemma ivt (r : ℤ) (hr : 1 ≤ r) : ∀ m, r ≤ liouvilleSum m → ∃ k, 1 ≤ k ∧ k ≤ m ∧ liouvilleSum k = r := by
  intro m
  induction m with
  | zero => intro h; rw [zero] at h; omega
  | succ m ih =>
    intro h
    by_cases h' : r ≤ liouvilleSum m
    · obtain ⟨k, a, b, c⟩ := ih h'
      exact ⟨k, a, by omega, c⟩
    · refine ⟨m+1, by omega, le_rfl, ?_⟩
      have := step m
      rcases pm m with e | e <;> omega

lemma first (r : ℤ) (m : ℕ) (h1 : 1 ≤ m) (h : liouvilleSum m = r) : ∃ k, k ≤ m ∧ IsFirstHit r k := by
  classical
  have ex : ∃ k, 1 ≤ k ∧ liouvilleSum k = r := ⟨m, h1, h⟩
  refine ⟨Nat.find ex, Nat.find_min' ex ⟨h1, h⟩, (Nat.find_spec ex).1, (Nat.find_spec ex).2, ?_⟩
  intro k hk hlt e
  exact Nat.find_min ex hlt ⟨hk, e⟩

def g : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, n => match (List.range' 2 (n-2)).find? (fun d => n % d == 0) with
    | some d => g t d + g t (n/d)
    | none => 1

lemma g_eq : ∀ t n, 2 ≤ n → n < 2^t → g t n = n.primeFactorsList.length := by
  intro t
  induction t with
  | zero => intro n h h'; simp at h'; omega
  | succ t ih =>
    intro n h h'
    unfold g
    split
    · rename_i d hd
      have h1 := List.mem_of_find?_eq_some hd
      have h2 := List.find?_some hd
      simp at h1 h2
      have hdn : d ∣ n := Nat.dvd_of_mod_eq_zero h2
      have e : d * (n/d) = n := Nat.mul_div_cancel' hdn
      have hq : 2 ≤ n/d := by
        rcases Nat.lt_or_ge (n/d) 2 with c | c
        · have : d * (n/d) ≤ d * 1 := Nat.mul_le_mul_left d (by omega)
          omega
        · exact c
      have hq' : n/d < 2^t := by
        have : 2 * (n/d) ≤ d * (n/d) := Nat.mul_le_mul_right _ h1.1
        rw [pow_succ] at h'; omega
      have hd' : d < 2^t := by
        have : d * 2 ≤ d * (n/d) := Nat.mul_le_mul_left _ hq
        rw [pow_succ] at h'; omega
      rw [ih d h1.1 hd', ih _ hq hq', ← len_mul d (n/d) (by omega) (by omega), e]
    · rename_i hd
      have hp : n.Prime := by
        rw [Nat.prime_def_lt']
        refine ⟨h, fun d hd2 hdn hdv => ?_⟩
        have := List.find?_eq_none.1 hd d (by simp; omega)
        simp at this
        exact this (Nat.mod_eq_zero_of_dvd hdv)
      rw [Nat.primeFactorsList_prime hp]
      rfl

def v (n : ℕ) : ℤ := (-1)^(g 7 n)

def go : ℕ → ℕ → ℤ → Bool
  | 0, _, _ => true
  | t+1, k, s => match s + v k with
    | Int.ofNat 0 => go t (k+1) 0
    | Int.ofNat (_+1) => false
    | Int.negSucc a => go t (k+1) (Int.negSucc a)

lemma go_ok : ∀ t k, 2 ≤ k → k + t ≤ 101 → go t k (liouvilleSum (k-1)) = true →
    ∀ m, k ≤ m → m < k + t → liouvilleSum m ≤ 0 := by
  intro t
  induction t with
  | zero => intros; omega
  | succ t ih =>
    intro k hk ht h m hm hm'
    have hv : liouvilleSum (k-1) + v k = liouvilleSum k := by
      have := step (k-1)
      rw [show k-1+1 = k by omega] at this
      rw [this, v, g_eq 7 k hk (by omega), OMA.S_oeis_a051470.liouville, if_neg (by omega)]
    have key : liouvilleSum k ≤ 0 ∧ go t (k+1) (liouvilleSum k) = true := by
      unfold go at h
      rw [hv] at h
      split at h
      · rename_i e
        rw [e]; exact ⟨le_rfl, h⟩
      · simp at h
      · rename_i a e
        rw [e]; exact ⟨(Int.negSucc_lt_zero a).le, h⟩
    rcases Nat.eq_or_lt_of_le hm with rfl | hlt
    · exact key.1
    · exact ih (k+1) (by omega) (by omega) (by simpa using key.2) m hlt (by omega)

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_oeis_a051470.main := by
  open OMA_H_S OMA.S_oeis_a051470 in
  have one : liouvilleSum 1 = 1 := by simp [liouvilleSum, OMA.S_oeis_a051470.liouville]
  refine ⟨OMA_H_S.hyper, ⟨le_rfl, one, fun k h1 h2 => by omega⟩, ?_, ?_, ?_, ?_⟩
  · intro m r _ hr h
    obtain ⟨k, h1, h2, h3⟩ := OMA_H_S.ivt r hr m h
    obtain ⟨j, hj, hf⟩ := OMA_H_S.first r k h1 h3
    refine ⟨j, ⟨by omega, hf⟩, ?_⟩
    rintro y ⟨_, hy⟩
    rcases lt_trichotomy y j with c | c | c
    · exact absurd hy.2.1 (hf.2.2 y hy.1 c)
    · exact c
    · exact absurd hf.2.1 (hy.2.2 j hf.1 c)
  · intro n1 n2 m1 m2 h1 h12 f1 f2
    obtain ⟨k, a, b, c⟩ := OMA_H_S.ivt n1 h1 m2 (by rw [f2.2.1]; omega)
    have hk : k ≠ m2 := by
      rintro rfl
      rw [f2.2.1] at c; omega
    by_contra hc
    exact f1.2.2 k a (by omega) c
  · intro n m hn hf
    obtain ⟨j, rfl⟩ : ∃ j, m = j+1 := ⟨m-1, by have := hf.1; omega⟩
    have hs := OMA_H_S.step j
    have hL := hf.2.1
    have hl : OMA.S_oeis_a051470.liouville (j+1) = 1 := by
      rcases OMA_H_S.pm j with e | e
      · exact e
      · obtain ⟨k, a, b, c⟩ := OMA_H_S.ivt n (by omega) j (by omega)
        exact absurd c (hf.2.2 k a (by omega))
    refine ⟨by rw [Nat.add_sub_cancel]; omega, ?_⟩
    unfold OMA.S_oeis_a051470.liouville at hl
    rw [if_neg (by omega)] at hl
    exact (neg_one_pow_eq_one_iff_even (by decide)).1 hl
  · intro m h2 h100
    have e1 : OMA.S_oeis_a051470.liouvilleSum (2-1) = 1 := one
    have hg : OMA_H_S.go 99 2 1 = true := by decide
    exact OMA_H_S.go_ok 99 2 le_rfl (by omega) (by rw [e1]; exact hg) m h2 (by omega)
