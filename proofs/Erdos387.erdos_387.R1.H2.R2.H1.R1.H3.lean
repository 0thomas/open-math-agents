import OMAReductions.R_Erdos387_erdos_387_R1_H2_R2_H1_R1

open Finset

theorem OMA.solution : OMA.R_Erdos387_erdos_387_R1_H2_R2_H1_R1.H3 := by
  intro k t _ hkt
  let f := fun p : ℕ => 1 - (k : ℝ) / p
  have tel : (t.choose k : ℝ) * (∏ p ∈ Ioc k t, f p) = 1 := by
    induction t, hkt using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have sets : Ioc k (n + 1) = insert (n + 1) (Ioc k n) := by
        ext p
        simp only [mem_Ioc, mem_insert]
        omega
      have step : ((n + 1).choose k : ℝ) * f (n + 1) = n.choose k := by
        have hc := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq n k)
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ n + 1)] at hc
        unfold f
        have hp : (0 : ℝ) < ↑(n + 1 : ℕ) := by positivity
        rw [← mul_div_cancel_right₀ (n.choose k : ℝ) hp.ne', hc, mul_div_assoc,
          sub_div, div_self hp.ne']
      rw [sets, prod_insert (by simp), ← mul_assoc, step, ih]
  have pos : ∀ p ∈ Ioc k t, 0 ≤ f p := by
    intro p hp
    have h := (mem_Ioc.mp hp).1
    have hp' : (0 : ℝ) < p := by exact_mod_cast (Nat.zero_le k).trans_lt h
    exact sub_nonneg.mpr ((div_le_one hp').mpr (by exact_mod_cast h.le))
  have sub : (Ioo k t).filter Nat.Prime ⊆ Ioc k t := by
    intro p hp
    obtain ⟨a,b⟩ := mem_Ioo.mp (mem_filter.mp hp).1
    exact mem_Ioc.mpr ⟨a,b.le⟩
  calc
    1 = _ := tel.symm
    _ ≤ (t : ℝ) ^ k * (∏ p ∈ Ioc k t, f p) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow t k) (prod_nonneg pos)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (prod_le_prod_of_subset_of_le_one sub pos fun p _ _ =>
        sub_le_self _ (by positivity)) (by positivity)
