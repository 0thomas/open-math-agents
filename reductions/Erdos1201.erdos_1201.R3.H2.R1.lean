import OMAReductions.R_Erdos1201_erdos_1201_R3

/-! A second moment reduction for large prime factors in short intervals. -/
namespace OMA.R_Erdos1201_erdos_1201_R3_H2_R1

open Finset
open scoped Classical

/-- First moment. The mean number of hits grows without bound with window
length. This only requires single-shift lower bounds. -/
def H1 : Prop :=
  let hits (ε : ℝ) (k n : ℕ) : ℕ :=
    ((range (k + 1)).filter fun i => 0 < n ∧
      ∃ p : ℕ, p.Prime ∧ p ∣ n + i ∧ (n : ℝ) ^ (1 - ε) < p).card
  ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∃ N : ℕ, ∀ x : ℕ, N ≤ x → M * x ≤ ∑ n ∈ range x, hits ε k n

/-- Averaged upper bound for ordered pairs of distinct successful shifts,
at arbitrarily large window lengths. The diagonal is omitted. -/
def H2 : Prop :=
  let hits (ε : ℝ) (k n : ℕ) : ℕ :=
    ((range (k + 1)).filter fun i => 0 < n ∧
      ∃ p : ℕ, p.Prime ∧ p ∣ n + i ∧ (n : ℝ) ^ (1 - ε) < p).card
  ∀ ε : ℝ, 0 < ε → ∀ r : ℕ, 0 < r → ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
    ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
      r * x * (∑ n ∈ range x, hits ε k n * (hits ε k n - 1)) ≤
        (r + 1) * (∑ n ∈ range x, hits ε k n) ^ 2

lemma good (ε : ℝ) (k n : ℕ) :
  let hits (ε : ℝ) (k n : ℕ) : ℕ :=
    ((range (k + 1)).filter fun i => 0 < n ∧
      ∃ p : ℕ, p.Prime ∧ p ∣ n + i ∧ (n : ℝ) ^ (1 - ε) < p).card
  hits ε k n ≠ 0 →
    n ∈ Erdos1201.Erdos1201Set ε k := by
  intro hits h
  obtain ⟨i, hi⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨hi, hn, p, hp, hd, hl⟩ := mem_filter.mp hi
  have hprod : 0 < ∏ a ∈ range (k + 1), (n + a) :=
    prod_pos fun a _ => by omega
  have hb : BddAbove {q : ℕ | q.Prime ∧ q ∣ ∏ a ∈ range (k + 1), (n + a)} :=
    ⟨_, fun _ hq => Nat.le_of_dvd hprod hq.2⟩
  apply lt_of_lt_of_le hl
  exact Nat.cast_le.mpr (le_csSup hb ⟨hp, dvd_trans hd
    (dvd_prod_of_mem (fun a => n + a) hi)⟩)

theorem main : H1 → H2 → OMA.R_Erdos1201_erdos_1201_R3.H2 := by
  let hits (ε : ℝ) (k n : ℕ) : ℕ :=
    ((range (k + 1)).filter fun i => 0 < n ∧
      ∃ p : ℕ, p.Prime ∧ p ∣ n + i ∧ (n : ℝ) ^ (1 - ε) < p).card
  intro h₁ h₂ ε he j hj
  obtain ⟨K, hK⟩ := h₁ ε he (2 * j)
  obtain ⟨k, hk, N, hN⟩ := h₂ ε he (2 * j) (by omega) K
  obtain ⟨L, hL⟩ := hK k hk
  refine ⟨k, max 1 (max N L), fun x hx => ?_⟩
  let w := hits ε k
  let S := ∑ n ∈ range x, w n
  let Q := ∑ n ∈ range x, w n ^ 2
  let P := ∑ n ∈ range x, w n * (w n - 1)
  have hs : 2 * j * x ≤ S := hL x (by omega)
  have hp : 2 * j * x * P ≤ (2 * j + 1) * S ^ 2 := hN x (by omega)
  have hq : Q = P + S := by
    unfold Q P S
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    cases w n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; ring
  have hm : (j - 1) * x * Q ≤ j * S ^ 2 := by
    have hd := Nat.mul_le_mul_right S hs
    have hu : 2 * j * x * Q ≤ (2 * j + 2) * S ^ 2 := by
      rw [hq, mul_add]
      exact (add_le_add hp hd).trans_eq (by ring)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * j by omega)
    calc
      _ = (j - 1) * (2 * j * x * Q) := by ring
      _ ≤ (j - 1) * ((2 * j + 2) * S ^ 2) := Nat.mul_le_mul_left _ hu
      _ ≤ _ := by
        rw [← mul_assoc, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (by
          have ht : j - 1 + 1 = j := by omega
          linarith only [congrArg (fun a : ℕ => a * (2 * j + 2)) ht])
  let A := (range x).filter (· ∈ Erdos1201.Erdos1201Set ε k)
  have ha : (∑ n ∈ A, w n) = S := by
    exact sum_subset (filter_subset _ _) fun n hn hna => by
      by_contra h
      exact hna (mem_filter.mpr ⟨hn, good ε k n h⟩)
  have hc : S ^ 2 ≤ A.card * Q := by
    have ht := sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℕ)) w
    simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, ha] at ht
    exact ht.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _)))
  have hxpos : 0 < x := by omega
  have hpos : 0 < S := lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by decide) hj) hxpos) hs
  have hQ : 0 < Q := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hc
    exact (not_lt_of_ge hc) (pow_pos hpos 2)
  rw [Nat.count_eq_card_filter_range]
  apply Nat.le_of_mul_le_mul_right _ hQ
  exact hm.trans ((Nat.mul_le_mul_left j hc).trans_eq (mul_assoc j A.card Q).symm)

end OMA.R_Erdos1201_erdos_1201_R3_H2_R1
