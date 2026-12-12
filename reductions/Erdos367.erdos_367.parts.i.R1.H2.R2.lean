import OMAReductions.R_Erdos367_erdos_367_parts_i_R1

/-!
For positive m, the inner product in H2 is m divided by its radical. Bounding the product
of these defects by n^(1+o(1)) is a radical growth problem for consecutive
integers. This sufficient condition charges a prime of multiplicity a ≥ 3
more heavily than the original question does after squaring.
-/

namespace OMA.R_Erdos367_erdos_367_parts_i_R1_H2_R2

open Asymptotics Filter Erdos367 Finset

/-- Local comparison between the full part and the repeated prime factors. -/
def H1 : Prop := ∀ m : ℕ, B 2 m ≤ (∏ p ∈ m.factorization.support, p ^ (m.factorization p - 1)) ^ 2

/-- The open radical estimate, with one copy of each distinct prime removed
from each member of the window. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    ∃ e : ℕ → ℝ, e =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n in atTop,
        ((∏ m ∈ Ico n (n + k), (∏ p ∈ m.factorization.support, p ^ (m.factorization p - 1)) : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 + e n)

theorem local_bound : H1 := by
  intro m
  unfold B
  rw [prod_filter, ← prod_pow]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p hp
  split
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero (by
      intro h
      subst p
      simp at hp)) (by omega)
  · have h : p ≠ 0 := by
      intro h
      subst p
      simp at hp
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)

theorem main : H1 → H2 → OMA.R_Erdos367_erdos_367_parts_i_R1.H2 := by
  intro h₁ h₂ k hk
  obtain ⟨e, he, hb⟩ := h₂ k hk
  refine ⟨fun n => e n + e n, he.add he, ?_⟩
  filter_upwards [hb] with n hn
  have h : (∏ m ∈ Ico n (n + k), B 2 m) ≤ (∏ m ∈ Ico n (n + k), (∏ p ∈ m.factorization.support, p ^ (m.factorization p - 1))) ^ 2 := by
    rw [← prod_pow]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun m _ => h₁ m
  calc
    _ ≤ ((∏ m ∈ Ico n (n + k), (∏ p ∈ m.factorization.support, p ^ (m.factorization p - 1)) : ℕ) : ℝ) ^ 2 := by exact_mod_cast h
    _ ≤ ((n : ℝ) ^ (1 + e n)) ^ 2 := by gcongr
    _ = _ := by
      rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ n)]
      congr 1
      push_cast
      ring

end OMA.R_Erdos367_erdos_367_parts_i_R1_H2_R2
