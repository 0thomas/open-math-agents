import OMAReductions.R_oeis_a010048_R1_H2_R1
import Mathlib

open OMA.S_oeis_a010048 Polynomial Finset

private lemma fibonomial_self (n : ℕ) : fibonomial n n = 1 := by
  unfold fibonomial
  have hprod_eq : ∏ i ∈ range n, Nat.fib (n - i) = ∏ i ∈ range n, Nat.fib (i + 1) := by
    have hrev := Finset.prod_range_reflect (fun j => Nat.fib (j + 1)) n
    refine Eq.trans ?_ hrev
    refine Finset.prod_congr rfl fun i hi => ?_
    have hil : i < n := Finset.mem_range.mp hi
    congr 1
    omega
  have hpos : 0 < ∏ i ∈ range n, Nat.fib (i + 1) :=
    Finset.prod_pos fun i _ => Nat.fib_pos.mpr (by omega)
  rw [hprod_eq]
  exact Nat.div_self hpos

private lemma coeff_fibPoly (n k : ℕ) :
    (fibPoly n).coeff k = if k ≤ n then ((fibonomial n k : ℕ) : ℚ) else 0 := by
  unfold fibPoly
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hkn
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      exact if_neg hbk.symm
    · intro hkmem
      exfalso
      exact hkmem (Finset.mem_range.mpr (by omega))
  · refine Finset.sum_eq_zero fun b hb => ?_
    have hblt : b < n + 1 := Finset.mem_range.mp hb
    exact if_neg (by omega)

theorem OMA.solution : OMA.R_oeis_a010048_R1_H2_R1.H1 := by
  intro n _
  have hcn : (fibPoly n).coeff n = 1 := by
    rw [coeff_fibPoly, if_pos le_rfl, fibonomial_self]
    norm_num
  have hdeg_le : (fibPoly n).natDegree ≤ n := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [coeff_fibPoly, if_neg (by omega)]
  have hdeg_ge : n ≤ (fibPoly n).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hcn]; exact one_ne_zero)
  have hdeg : (fibPoly n).natDegree = n := le_antisymm hdeg_le hdeg_ge
  have hmon : (fibPoly n).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcn]
  have hc0 : (fibPoly n).coeff 0 = 1 := by
    rw [coeff_fibPoly, if_pos (Nat.zero_le n)]
    unfold fibonomial
    norm_num
  exact ⟨hmon, hdeg, hc0⟩
