import OMAReductions.R_Erdos687_erdos_687_parts_iii_R2_H2_R1_H2_R1
import Mathlib.NumberTheory.Bertrand

open Nat Finset

-- Retain the large primes in the factorization used for Bertrand's postulate.
private theorem binom_bound (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤ (2*n) ^ (Nat.sqrt (2*n) +
      ((Ioc n (2*n)).filter Nat.Prime).card) * 4 ^ (2*n/3) := by
  let S := (range (2*n/3+1)).filter Nat.Prime
  let T := (Ioc n (2*n)).filter Nat.Prime
  let f (p : ℕ) := p ^ n.centralBinom.factorization p
  have he : n.centralBinom = ∏ p ∈ S ∪ T, f p := by
    rw [← n.prod_pow_factorization_centralBinom]
    symm
    apply prod_subset
    · intro p hp
      simp [S, T] at hp
      rw [mem_range]
      omega
    intro p hp h
    rw [mem_range] at hp
    by_cases pr : p.Prime
    · simp [S, T, pr] at h
      unfold f
      rw [factorization_centralBinom_of_two_mul_self_lt_three_mul hn
        (show p ≤ n by omega) (by omega), pow_zero]
    · simp [f, factorization_eq_zero_of_not_prime _ pr]
  let P := fun p : ℕ => p ≤ Nat.sqrt (2*n) ∨ n < p
  rw [he, ← prod_filter_mul_prod_filter_not (S ∪ T) P]
  apply Nat.mul_le_mul
  · refine (prod_le_prod' fun p _ => (?_ : f p ≤ 2*n)).trans ?_
    · exact pow_factorization_choose_le (by omega)
    rw [prod_const]
    apply Nat.pow_le_pow_right (by omega)
    have sub : ((S ∪ T).filter P) ⊆ Icc 1 (Nat.sqrt (2*n)) ∪ T := by
      intro p hp
      obtain ⟨hm, hP⟩ := mem_filter.mp hp
      rcases mem_union.mp hm with hs | ht
      · obtain ⟨hr, pr⟩ := mem_filter.mp hs
        rw [mem_range] at hr
        exact mem_union_left _ (mem_Icc.mpr ⟨pr.pos, by unfold P at hP; omega⟩)
      · exact mem_union_right _ ht
    exact (card_le_card sub).trans ((card_union_le _ _).trans (by simp [T]))
  · refine le_trans ?_ (primorial_le_four_pow (2*n/3))
    refine (prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨hm, hP⟩ := mem_filter.mp hp
      have pr : p.Prime := (mem_union.mp hm).elim
        (fun h => (mem_filter.mp h).2) (fun h => (mem_filter.mp h).2)
      refine (Nat.pow_le_pow_right pr.pos ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp
        (lt_of_not_ge fun h => hP (Or.inl h)))
    have sub : ((S ∪ T).filter fun p => ¬ P p) ⊆ S := by
      intro p hp
      obtain ⟨hm, hP⟩ := mem_filter.mp hp
      exact (mem_union.mp hm).resolve_right fun ht =>
        hP (Or.inr (mem_Ioc.mp (mem_filter.mp ht).1).1)
    exact prod_le_prod_of_subset_of_one_le' sub fun p hp _ => (mem_filter.mp hp).2.pos

theorem OMA.solution : OMA.R_Erdos687_erdos_687_parts_iii_R2_H2_R1_H2_R1.H1 := by
  refine ⟨5, ?_⟩
  intro j hj
  let m := 2 ^ (2*j)
  let n := 2 ^ (4*j)
  have big : 6 * (4*j+1) ≤ m := by
    unfold m
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [Nat.mul_succ 2 j, pow_add]
      omega
  have sq : n = m*m := by
    unfold n m
    rw [← pow_add, show 2*j+2*j = 4*j by omega]
  have hn : 2 < n := by rw [sq]; nlinarith
  have hs : Nat.sqrt (2*n) ≤ 2*m := by
    nlinarith [Nat.sqrt_le (2*n)]
  let c := ((Ioc n (2*n)).filter Nat.Prime).card
  change m ≤ c
  by_contra! hc
  have hex : 4*j + (4*j+1)*(Nat.sqrt (2*n)+c) + 2*(2*n/3) ≤ 2*n := by
    have h := Nat.mul_le_mul big (show Nat.sqrt (2*n)+c+1 ≤ 3*m by omega)
    nlinarith [Nat.mul_le_mul_right m big, Nat.div_mul_le_self (2*n) 3]
  apply (Nat.four_pow_lt_mul_centralBinom n (by omega)).not_ge
  refine (Nat.mul_le_mul_left n (binom_bound n hn)).trans ?_
  change n * ((2*n) ^ (Nat.sqrt (2*n)+c) * 4 ^ (2*n/3)) ≤ 4 ^ n
  nth_rw 1 [show 2*n = 2^(4*j+1) by unfold n; rw [pow_succ, mul_comm]]
  rw [show 4 = (2 : ℕ)^2 by decide, ← pow_mul, ← pow_mul, ← pow_mul,
    ← pow_add]
  change 2^(4*j) * _ ≤ _
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by rw [← add_assoc]; exact hex)
