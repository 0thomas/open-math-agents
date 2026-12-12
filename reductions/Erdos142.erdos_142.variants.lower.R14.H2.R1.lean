import OMAReductions.R_Erdos142_erdos_142_variants_lower_R14

namespace OMA.R_Erdos142_erdos_142_variants_lower_R14_H2_R1

open Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R14

/-- Cutting the cycle at zero gives a progression-free interval set. -/
def H1 : Prop :=
  ∀ k p : ℕ, 4 ≤ k → p.Prime → ∀ E : Finset (ZMod p),
    (∀ a d : ZMod p, d ≠ 0 → ∃ j : Fin k, a + (j.val : ZMod p) * d ∉ E) →
    E.card ≤ r k p

/-- Dyadic summability criterion for the interval extremal function. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → Summable (fun i : ℕ => (r k (2^i) : ℝ) / ↑(2^i : ℕ))

theorem cut_cycle : H1 := by
  intro k p hk hp E hE
  letI : NeZero p := ⟨hp.ne_zero⟩
  let f : ZMod p → ℕ := fun x => x.val + 1
  have inj : Function.Injective f := by
    intro x y h
    have he : x.val = y.val := Nat.add_right_cancel h
    simpa using congrArg (fun n : ℕ => (n : ZMod p)) he
  have sub : E.image f ⊆ Finset.Icc 1 p := by
    intro n hn
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, ZMod.val_lt x⟩
  rw [← Finset.card_image_of_injective E inj]
  apply card_le_r sub
  rw [apFree_iff (by omega : 1 < k)]
  rintro ⟨a, d, hd, ht⟩
  have ha := (Finset.mem_Icc.mp (sub (ht 0 (by omega)))).1
  have hb := (Finset.mem_Icc.mp (sub (ht 1 (by omega)))).2
  simp only [zero_mul, add_zero, one_mul] at ha hb
  have hne : (d : ZMod p) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd hd ((ZMod.natCast_eq_zero_iff d p).mp h)
    omega
  obtain ⟨j, hj⟩ := hE (a - 1) d hne
  obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (ht j.val j.isLt)
  change x.val + 1 = a + j.val * d at he
  have eq := congrArg (fun n : ℕ => (n : ZMod p)) he
  simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, Nat.cast_mul] at eq
  apply hj
  rw [show (a : ZMod p) - 1 + j.val * (d : ZMod p) = x by linear_combination -eq]
  exact hx

/-- Every scale from the start of a small series tail up to log₂ p
controls the density at p by the block estimate. -/
theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R14.H2 := by
  intro cut series k hk ε hε
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp (series k hk) (ε / 4) (by positivity)
  let L := s.sup id + 1
  refine ⟨2^(2*L), ?_⟩
  intro p hp hlarge E hfree
  let n := Nat.log 2 p
  let t := Finset.Ico L (n+1)
  have hn : 2 * L ≤ n := Nat.le_log_of_pow_le (by decide) hlarge
  have dis : Disjoint t s := by
    apply Finset.disjoint_left.mpr
    intro i hi his
    have hlo := (Finset.mem_Ico.mp hi).1
    have hhi : i ≤ s.sup id := Finset.le_sup (f := id) his
    unfold L at hlo
    omega
  have tail := lt_of_le_of_lt (Real.le_norm_self _) (hs t dis)
  let D := (E.card : ℝ) / p
  have hd : 0 ≤ D := by unfold D; positivity
  have sum := Finset.sum_le_sum (s := t) (fun i hi => show
      D / 2 ≤ (r k (2^i) : ℝ) / ↑(2^i : ℕ) from by
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
    have hpow : 2^i ≤ p := (Nat.pow_le_pow_right (by decide : 0 < 2) hi').trans
      (Nat.pow_log_le_self 2 hp.ne_zero)
    have hD : D ≤ (r k p : ℝ) / p :=
      div_le_div_of_nonneg_right (by exact_mod_cast cut k p hk hp E hfree) (by positivity)
    have b := hD.trans (r_block_density_bound (by omega : 1 < k)
      (by exact Nat.one_le_pow _ _ (by decide)) hpow)
    rw [mul_div_assoc] at b
    linarith)
  have small := sum.trans_lt tail
  rw [Finset.sum_const, nsmul_eq_mul] at small
  have pc : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have pl := Real.log_pos pc
  have logbound : Real.log p ≤ 2 * (t.card : ℝ) := by
    have hpow : (p : ℝ) ≤ (2 : ℝ)^(n+1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le
    have h := Real.log_le_log (by linarith : (0 : ℝ) < p) hpow
    rw [Real.log_pow] at h
    have hc : n+1 ≤ 2 * t.card := by
      simp only [t, Nat.card_Ico]
      omega
    exact h.trans ((mul_le_of_le_one_right (by positivity)
      (show Real.log 2 ≤ 1 by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])).trans
      (by exact_mod_cast hc))
  have finish : D * Real.log p ≤ ε := by
    linarith [mul_le_mul_of_nonneg_left logbound hd]
  rw [← mul_div_assoc, le_div_iff₀ pl]
  unfold D at finish
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0 : ℝ) < p)] at finish
  exact finish

end OMA.R_Erdos142_erdos_142_variants_lower_R14_H2_R1
