import OMAReductions.R_Erdos340_erdos_340_R1

/-!
A weak gap estimate suffices. Each threshold controls only the number of gaps
reaching that size. Summing dyadic layers costs O(log k), absorbed by the
second factor of 2^m when k is of order 2^(jm).
-/

namespace OMA.R_Erdos340_erdos_340_R1_H2_R2

open Finset



/-- Elementary prefix facts. The sum telescopes to the first excluded term
minus one. Each skipped candidate is blocked by a triple of earlier terms,
so even counting all ordered triples gives the indicated crude cutoff. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → 1 ≤ (Set.range greedySidon ∩ Set.Icc 1 n).ncard ∧ n ≤ ∑ i ∈ range ((Set.range greedySidon ∩ Set.Icc 1 n).ncard), (greedySidon (i+1) - greedySidon i)) ∧
  (∀ k : ℕ, 1 ≤ k → ∀ i ∈ range k, (greedySidon (i+1) - greedySidon i) < 8 * k^3)

/-- Weak L¹ estimate on the gap distribution at dyadic thresholds. -/
def H2 : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∃ C : ℕ, ∀ m k : ℕ, 1 ≤ k → k ≤ (2^m)^j →
    ∀ r : ℕ, 2^r * ((range k).filter (fun i => 2^r ≤ (greedySidon (i+1) - greedySidon i))).card ≤ C * k^2 * 2^m

lemma layers (x d : ℕ) (h : x < 2^d) :
    x ≤ ∑ r ∈ range d, if 2^r ≤ x then 2^r else 0 := by
  induction d with
  | zero => simp at h ⊢; omega
  | succ d ih =>
    rw [sum_range_succ]
    by_cases hx : 2^d ≤ x
    · rw [if_pos hx]
      have he : (∑ r ∈ range d, if 2^r ≤ x then 2^r else 0) =
          ∑ r ∈ range d, (2:ℕ)^r := by
        apply sum_congr rfl
        intro r hr
        exact if_pos ((Nat.pow_le_pow_right (by decide : 0 < 2)
          (mem_range.mp hr).le).trans hx)
      rw [he]
      rw [pow_succ] at h
      have hg := geom_sum_mul_add (1:ℕ) d
      norm_num at hg
      omega
    · rw [if_neg hx, add_zero]
      exact ih (by omega)

theorem main : H1 → H2 → OMA.R_Erdos340_erdos_340_R1.H2 := by
  intro h₁ h₂ j
  by_cases hj : j = 0
  · subst j
    refine ⟨1, 1, le_rfl, fun n hn => ?_⟩
    rw [pow_zero, one_mul]
    exact Nat.one_le_pow _ _ (h₁.1 n hn).1
  obtain ⟨C,hC⟩ := h₂ j (by omega)
  refine ⟨(12*j*C+1)^j, 1, Nat.one_le_pow _ _ (by omega), fun n hn => ?_⟩
  let k := (Set.range greedySidon ∩ Set.Icc 1 n).ncard
  obtain ⟨hk,hs⟩ := h₁.1 n hn
  change 1 ≤ k at hk
  change n ≤ ∑ i ∈ range k, (greedySidon (i+1) - greedySidon i) at hs
  change n^j ≤ _ * k^(2*j+2)
  have hex : ∃ m : ℕ, k ≤ (2^m)^j :=
    ⟨k, k.lt_two_pow_self.le.trans (by simpa using
      (Nat.pow_le_pow_right (by positivity : 0 < (2:ℕ)^k) (show 1 ≤ j by omega)))⟩
  let m := Nat.find hex
  have hm : k ≤ (2^m)^j := Nat.find_spec hex
  have hu : (2^m)^j ≤ 2^j * k := by
    cases e : m with
    | zero => simpa using hk.trans (Nat.le_mul_of_pos_left k (by positivity))
    | succ a =>
      have ha : (2^a)^j < k := Nat.lt_of_not_ge (Nat.find_min hex (show a < m by omega))
      rw [pow_succ, mul_pow, mul_comm]
      exact Nat.mul_le_mul_left _ ha.le
  let d := 3 + m*j*3
  have hd : 8*k^3 ≤ 2^d := by
    unfold d
    rw [pow_add, pow_mul, pow_mul]
    exact Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hm 3)
  have hb : n ≤ d * (C*k^2*2^m) := by
    calc
      n ≤ ∑ i ∈ range k, ∑ r ∈ range d, if 2^r ≤ (greedySidon (i+1) - greedySidon i) then 2^r else 0 :=
        hs.trans (sum_le_sum fun i hi => layers _ _ ((h₁.2 k hk i hi).trans_le hd))
      _ ≤ ∑ _r ∈ range d, C*k^2*2^m := by
        rw [sum_comm]
        apply sum_le_sum
        intro r _
        rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
        exact hC m k hk hm r
      _ = _ := by simp
  have hd' : d ≤ 3*j*2^m := by
    have ht := Nat.mul_le_mul_left (3*j) (show m+1 ≤ 2^m from m.lt_two_pow_self)
    unfold d
    exact le_trans (by nlinarith only [show 1 ≤ j by omega]) ht
  calc
    n^j ≤ (3*j*2^m * (C*k^2*2^m))^j :=
      Nat.pow_le_pow_left (hb.trans (Nat.mul_le_mul_right _ hd')) _
    _ = (3*j*C)^j * k^(2*j) * ((2^m)^j)^2 := by ring
    _ ≤ (3*j*C)^j * k^(2*j) * (2^j*k)^2 := by gcongr
    _ = (12*j*C)^j * k^(2*j+2) := by
      rw [show 12*j*C = 3*j*C*2^2 by ring]
      rw [mul_pow (2^j) k, ← pow_mul 2 j 2, mul_comm j 2, pow_mul 2 2 j, mul_pow (3*j*C) (2^2), pow_add]
      ring
    _ ≤ _ := by gcongr; omega

end OMA.R_Erdos340_erdos_340_R1_H2_R2
