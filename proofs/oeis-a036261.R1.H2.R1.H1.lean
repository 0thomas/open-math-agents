import OMAReductions.R_oeis_a036261_R1_H2_R1
import Mathlib

open OMA.S_oeis_a036261

private lemma odd_dist_of_even_odd {a b : ℕ} (ha : Even a) (hb : Odd b) :
    Odd (Nat.dist a b) := by
  rcases ha with ⟨k, rfl⟩
  rcases hb with ⟨l, rfl⟩
  by_cases h : k + k ≤ 2 * l + 1
  · rw [Nat.dist_eq_sub_of_le h]
    exact ⟨l - k, by omega⟩
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (by omega : 2 * l + 1 ≤ k + k)]
    exact ⟨k - l - 1, by omega⟩

private lemma even_dist_of_odd_odd {a b : ℕ} (ha : Odd a) (hb : Odd b) :
    Even (Nat.dist a b) := by
  rcases ha with ⟨k, rfl⟩
  rcases hb with ⟨l, rfl⟩
  by_cases h : 2 * k + 1 ≤ 2 * l + 1
  · rw [Nat.dist_eq_sub_of_le h]
    exact ⟨l - k, by omega⟩
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (by omega : 2 * l + 1 ≤ 2 * k + 1)]
    exact ⟨k - l, by omega⟩

private lemma even_dist_of_even_even {a b : ℕ} (ha : Even a) (hb : Even b) :
    Even (Nat.dist a b) := by
  rcases ha with ⟨k, rfl⟩
  rcases hb with ⟨l, rfl⟩
  by_cases h : k + k ≤ l + l
  · rw [Nat.dist_eq_sub_of_le h]
    exact ⟨l - k, by omega⟩
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (by omega : l + l ≤ k + k)]
    exact ⟨k - l, by omega⟩

private lemma nth_prime_zero : Nat.nth Nat.Prime 0 = 2 := by
  have hp0 : (Nat.nth Nat.Prime 0).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 0
  have hle : Nat.nth Nat.Prime 0 ≤ 2 := by
    have hcount := Nat.nth_count (p := Nat.Prime) Nat.prime_two
    exact (Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.zero_le _)).trans_eq hcount
  have hge : 2 ≤ Nat.nth Nat.Prime 0 := hp0.two_le
  omega

private lemma odd_nth_prime_of_pos {j : ℕ} (hj : 1 ≤ j) : Odd (Nat.nth Nat.Prime j) := by
  have hp : (Nat.nth Nat.Prime j).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
  have hgt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime j :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega : 0 < j)
  rw [nth_prime_zero] at hgt
  exact hp.odd_of_ne_two (by omega)

private lemma gilbreath_parity :
    ∀ n : ℕ, Odd (gilbreath (n + 1) 0) ∧ (∀ j : ℕ, 1 ≤ j → Even (gilbreath (n + 1) j))
  | 0 => by
      refine ⟨?_, ?_⟩
      · simp only [gilbreath, nth_prime_zero]
        rw [Nat.dist_comm]
        exact odd_dist_of_even_odd ⟨1, rfl⟩ (odd_nth_prime_of_pos (by omega))
      · intro j hj
        simp only [gilbreath]
        exact even_dist_of_odd_odd (odd_nth_prime_of_pos (by omega)) (odd_nth_prime_of_pos hj)
  | n + 1 => by
      obtain ⟨h0, hrest⟩ := gilbreath_parity n
      refine ⟨?_, ?_⟩
      · change Odd (Nat.dist (gilbreath (n + 1) 1) (gilbreath (n + 1) 0))
        exact odd_dist_of_even_odd (hrest 1 le_rfl) h0
      · intro j hj
        change Even (Nat.dist (gilbreath (n + 1) (j + 1)) (gilbreath (n + 1) j))
        exact even_dist_of_even_even (hrest (j + 1) (by omega)) (hrest j hj)

theorem OMA.solution : OMA.R_oeis_a036261_R1_H2_R1.H1 := by
  intro n
  have hodd := (gilbreath_parity n).1
  refine ⟨hodd, fun hle => ?_⟩
  rcases hodd with ⟨k, hk⟩
  omega
