import OMAReductions.R_Erdos1201_erdos_1201_R2

/-!
Count shifts divisible by a prime above a common cutoff. For fixed window length
and exponent d ≤ 1/3, the cutoff exceeds the square root of x+k eventually.
Thus the first moment is a single prime sum with expected rate -log(1-d).
The second moment asks for an averaged upper bound on pairs of shifts.
Normalizing by the expected count makes the cost of an empty window one.
-/

namespace OMA.R_Erdos1201_erdos_1201_R2_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  let score := fun (d : ℝ) (k x n : ℕ) =>
    ((range k).filter (fun i => 0 < n ∧ ∃ p : ℕ, p.Prime ∧ p ∣ n + i ∧
    (x : ℝ) ^ (1 - d) < p)).card / ((k : ℝ) * (-Real.log (1 - d)))
  ∀ d : ℝ, 0 < d → d ≤ 1/3 → ∀ t : ℝ, 0 < t → ∀ k : ℕ, 0 < k →
    ∃ X : ℕ, ∀ x ≥ X, (1 - t) * x ≤ ∑ n ∈ range x, score d k x n

def H2 : Prop :=
  let score := fun (d : ℝ) (k x n : ℕ) =>
    ((range k).filter (fun i => 0 < n ∧ ∃ p : ℕ, p.Prime ∧ p ∣ n + i ∧
    (x : ℝ) ^ (1 - d) < p)).card / ((k : ℝ) * (-Real.log (1 - d)))
  ∀ d : ℝ, 0 < d → d ≤ 1/3 → ∀ t : ℝ, 0 < t →
    ∃ k X : ℕ, 0 < k ∧ ∀ x ≥ X, (∑ n ∈ range x, (score d k x n)^2) ≤ (1 + t) * x

lemma hit (ε d : ℝ) (hd : d ≤ ε) (hd' : d ≤ 1/3) (k x n : ℕ)
    (hn : n < x) (hs : ((range k).filter (fun i => 0 < n ∧ ∃ p : ℕ, p.Prime ∧ p ∣ n + i ∧
    (x : ℝ) ^ (1 - d) < p)).card / ((k : ℝ) * (-Real.log (1 - d))) ≠ 0) :
    n ∈ Erdos1201.Erdos1201Set ε k := by
  have hc := (div_ne_zero_iff.mp hs).1
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hc))
  obtain ⟨hi, hn0, p, hp, hdiv, hlarge⟩ := mem_filter.mp hi
  have hprod : 0 < ∏ j ∈ range (k+1), (n+j) :=
    Finset.prod_pos fun j _ => by omega
  have hmem : p ∈ {q : ℕ | q.Prime ∧ q ∣ ∏ j ∈ range (k+1), (n+j)} :=
    ⟨hp, dvd_trans hdiv (Finset.dvd_prod_of_mem (fun j => n+j)
      (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi))))⟩
  have hb : BddAbove {q : ℕ | q.Prime ∧ q ∣ ∏ j ∈ range (k+1), (n+j)} :=
    ⟨_, fun q hq => Nat.le_of_dvd hprod hq.2⟩
  change (n : ℝ) ^ (1 - ε) < _
  exact lt_of_lt_of_le (lt_of_le_of_lt
    ((Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ n by exact_mod_cast hn0)
      (sub_le_sub_left hd 1)).trans
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hn.le) (by linarith))) hlarge)
    (Nat.cast_le.mpr (le_csSup hb hmem))

theorem main : H1 → H2 → OMA.R_Erdos1201_erdos_1201_R2.H2 := by
  intro h₁ h₂ ε he m hm
  let d := min ε (1/3 : ℝ)
  have hd : 0 < d := lt_min he (by norm_num)
  have hu : d ≤ 1/3 := min_le_right _ _
  let t : ℝ := 1 / (3 * m)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨k, Y, hk, hY⟩ := h₂ d hd hu t ht
  obtain ⟨X, hX⟩ := h₁ d hd hu t ht k hk
  refine ⟨k, max X Y, ?_⟩
  intro x hx
  let score := fun (d : ℝ) (k x n : ℕ) =>
    ((range k).filter (fun i => 0 < n ∧ ∃ p : ℕ, p.Prime ∧ p ∣ n + i ∧
    (x : ℝ) ^ (1 - d) < p)).card / ((k : ℝ) * (-Real.log (1 - d)))
  let S := Erdos1201.Erdos1201Set ε k
  have hsum : (∑ n ∈ range x, 2 * score d k x n) ≤
      ∑ n ∈ range x, ((score d k x n)^2 + if n ∈ S then (1 : ℝ) else 0) := by
    apply sum_le_sum
    intro n hn
    split
    · nlinarith [sq_nonneg (score d k x n - 1)]
    · next h =>
        have hz : score d k x n = 0 := by
          by_contra hne
          exact h (hit ε d (min_le_left _ _) hu k x n (mem_range.mp hn) hne)
        simp [hz]
  rw [← mul_sum, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at hsum
  have hlow : (1 - 3*t) * x ≤ (Nat.count (· ∈ S) x : ℝ) := by
    rw [Nat.count_eq_card_filter_range]
    linarith [hX x (le_max_left X Y |>.trans hx), hY x (le_max_right X Y |>.trans hx)]
  have hm0 : (0 : ℝ) < m := by positivity
  have hid : (m : ℝ) * (1 - 3*t) = m - 1 := by
    unfold t
    field_simp
    <;> ring
  have hf := mul_le_mul_of_nonneg_left hlow hm0.le
  rw [← mul_assoc, hid, ← Nat.cast_one (R := ℝ), ← Nat.cast_sub hm] at hf
  exact_mod_cast hf

end OMA.R_Erdos1201_erdos_1201_R2_H2_R1
