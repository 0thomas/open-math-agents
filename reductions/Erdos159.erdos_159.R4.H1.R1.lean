import OMAReductions.R_Erdos159_erdos_159_R4

namespace OMA.R_Erdos159_erdos_159_R4_H1_R1

open SimpleGraph

/-- Greedy extraction. If every remaining induced graph has a vertex whose
closed neighbourhood has size less than m/n, selecting it and deleting that
neighbourhood n times gives n independent vertices. Relabel the remainder
at the first failed selection by a finite ordinal. -/
def H1 : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n → ∀ (G : SimpleGraph (Fin m)),
    ¬ (completeGraph (Fin n)).IsContained Gᶜ →
    ∃ (k : ℕ) (F : SimpleGraph (Fin k)), 0 < k ∧
      F.IsContained G ∧ ¬ (completeGraph (Fin n)).IsContained Fᶜ ∧
      ∀ v : Fin k, m ≤ n * ({w : Fin k | w = v ∨ F.Adj v w} : Set (Fin k)).ncard

/-- Open degree problem. In a nonempty square-free graph with independence
number below n, find a single vertex with sublinear closed neighbourhood.
There is no order parameter in the bound. -/
def H2 : Prop :=
  ∃ (c A : ℝ), 0 < c ∧ c < 1 ∧ 0 < A ∧
    ∀ (n k : ℕ), 4 ≤ n → 0 < k → ∀ (F : SimpleGraph (Fin k)),
      ¬ (cycleGraph 4).IsContained F →
      ¬ (completeGraph (Fin n)).IsContained Fᶜ →
      ∃ v : Fin k, (({w : Fin k | w = v ∨ F.Adj v w} : Set (Fin k)).ncard : ℝ)
        ≤ A * (n : ℝ) ^ (1 - c)

theorem main : H1 → H2 → OMA.R_Erdos159_erdos_159_R4.H1 := by
  intro greedy degreeBound
  obtain ⟨c, A, hc, hc', hA, bound⟩ := degreeBound
  refine ⟨c, hc, hc', A + 1, by positivity, ?_⟩
  intro n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  let x : ℝ := A * (n : ℝ) ^ (2 - c)
  let m : ℕ := ⌊x⌋₊ + 1
  have hxm : x < (m : ℝ) := by
    unfold m
    push_cast
    exact Nat.lt_floor_add_one x
  have hr : graphRamsey (cycleGraph 4) (completeGraph (Fin n)) ≤ m := by
    unfold graphRamsey
    apply Nat.sInf_le
    intro G
    by_contra hneg
    have h := not_or.mp hneg
    obtain ⟨k, F, hk, hFG, hind, hd⟩ :=
      greedy m n (Nat.succ_pos _) (by omega) G h.2
    have hfree : ¬ (cycleGraph 4).IsContained F :=
      fun e => h.1 (e.trans hFG)
    obtain ⟨v, hv⟩ := bound n k hn hk F hfree hind
    apply (not_le.mpr hxm)
    calc
      (m : ℝ) ≤ (n : ℝ) * (({w : Fin k | w = v ∨ F.Adj v w} : Set (Fin k)).ncard : ℝ) := by
        exact_mod_cast hd v
      _ ≤ (n : ℝ) * (A * (n : ℝ) ^ (1 - c)) :=
        mul_le_mul_of_nonneg_left hv (by positivity)
      _ = x := by
        unfold x
        rw [show (2 : ℝ) - c = (1 - c) + 1 by ring, Real.rpow_add_one (by positivity : (n : ℝ) ≠ 0)]
        ring
  refine le_trans (Nat.cast_le.mpr hr) ?_
  have hp := Real.one_le_rpow hn' (show 0 ≤ (2 : ℝ) - c by linarith)
  have hf := Nat.floor_le (show 0 ≤ x by unfold x; positivity)
  unfold m x at *
  push_cast
  linarith

end OMA.R_Erdos159_erdos_159_R4_H1_R1
