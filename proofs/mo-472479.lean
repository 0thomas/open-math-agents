import OMAStatements.S_mo_472479
import Mathlib
namespace OMA_H_O
open OMA.S_mo_472479

lemma pos_step (n : ℕ) (h : 1 ≤ n) : 1 ≤ collatz n := by
  unfold collatz; split_ifs <;> omega

lemma pos_iter (k : ℕ) : ∀ n : ℕ, 1 ≤ n → 1 ≤ collatz^[k] n := by
  induction k with
  | zero => intro n h; simpa using h
  | succ k ih => intro n h; rw [Function.iterate_succ_apply]; exact ih _ (pos_step n h)

lemma key (k : ℕ) : ∀ a b : ℕ,
    (∀ i < k, (shortcutCollatz^[i] a) % 2 = (shortcutCollatz^[i] b) % 2) → a ≡ b [MOD 2 ^ k] := by
  induction k with
  | zero => intro a b _; simpa using Nat.modEq_one
  | succ k ih =>
    intro a b h
    have h0 : a % 2 = b % 2 := by simpa using h 0 (Nat.succ_pos k)
    have h1 : shortcutCollatz a ≡ shortcutCollatz b [MOD 2 ^ k] := by
      apply ih
      intro i hi
      have := h (i+1) (by omega)
      simpa only [Function.iterate_succ_apply] using this
    have ea := Nat.div_add_mod a 2
    have eb := Nat.div_add_mod b 2
    have h2 : a / 2 ≡ b / 2 [MOD 2 ^ k] := by
      unfold shortcutCollatz at h1
      by_cases p : a % 2 = 0
      · have q : b % 2 = 0 := by omega
        simpa only [p, q, if_true] using h1
      · have q : ¬ b % 2 = 0 := by omega
        rw [if_neg p, if_neg q] at h1
        have e1 : (3 * a + 1) / 2 = 3 * (a / 2) + 2 := by omega
        have e2 : (3 * b + 1) / 2 = 3 * (b / 2) + 2 := by omega
        rw [e1, e2] at h1
        have h3 := Nat.ModEq.add_right_cancel' 2 h1
        have hc : Nat.gcd (2 ^ k) 3 = 1 := Nat.Coprime.pow_left k (by norm_num)
        exact Nat.ModEq.cancel_left_of_coprime hc h3
    have h4 : 2 * (a / 2) ≡ 2 * (b / 2) [MOD 2 * 2 ^ k] := Nat.ModEq.mul_left' 2 h2
    have h5 := Nat.ModEq.add_right (a % 2) h4
    rw [ea, h0, eb] at h5
    rw [pow_succ, mul_comm]
    exact h5

end OMA_H_O
open OMA.S_mo_472479 in
theorem OMA.solution : type_of% @OMA.S_mo_472479.main := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h n hn
    obtain ⟨k, hk⟩ := h n (by omega)
    exact ⟨k, by omega⟩
  · intro h n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases h1 : n = 1
      · exact ⟨0, by simpa using h1⟩
      · obtain ⟨k, hk⟩ := h n (by omega)
        obtain ⟨j, hj⟩ := ih _ hk (OMA_H_O.pos_iter k n hn)
        exact ⟨j + k, by rw [Function.iterate_add_apply]; exact hj⟩
  · intro k
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp⟩
    intro a b hab
    have h := OMA_H_O.key k a.1 b.1 (by
      intro i hi
      have h := congrFun hab ⟨i, hi⟩
      simp only [parityVec, decide_eq_decide] at h
      omega)
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt h a.2 b.2)
