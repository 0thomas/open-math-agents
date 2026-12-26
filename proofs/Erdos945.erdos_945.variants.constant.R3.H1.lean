import OMAReductions.R_Erdos945_erdos_945_variants_constant_R3
import Mathlib

/-
Certifies `OMA.R_Erdos945_erdos_945_variants_constant_R3.H1`:
every positive integer `q ≤ 2 ^ m` whose prime factors are at most `d + 1` is uniquely
determined by its exponent vector `e : P → Fin (m + 1)` on the set
`P = (Icc 2 (d + 1)).filter Nat.Prime` (which has cardinality `≤ d`), giving a finite set
`V` of cardinality `≤ (m + 1) ^ d` containing all such `q`.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos945_erdos_945_variants_constant_R3.H1 := by
  intro d m
  let P : Finset ℕ := (Icc 2 (d + 1)).filter Nat.Prime
  let f : (P → Fin (m + 1)) → ℕ := fun e => ∏ p : P, (p.val : ℕ) ^ (e p).val
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · calc (Finset.univ.image f).card
        ≤ (Finset.univ : Finset (P → Fin (m + 1))).card := card_image_le
      _ = (m + 1) ^ P.card := by
          simp only [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      _ ≤ (m + 1) ^ d := by
          refine Nat.pow_le_pow_right (Nat.succ_pos m) ?_
          calc P.card ≤ (Icc 2 (d + 1)).card := card_filter_le _ _
            _ = d := by rw [Nat.card_Icc]; omega
  · intro q hq0 hqm hsm
    have hsub : q.primeFactors ⊆ P := by
      intro p hp
      rw [mem_filter, mem_Icc]
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
      exact ⟨⟨hpr.two_le, hsm p hp⟩, hpr⟩
    have hexp : ∀ p : P, q.factorization p.val < m + 1 := by
      intro p
      by_cases hp : p.val ∈ q.primeFactors
      · have hpr : p.val.Prime := (mem_filter.mp p.property).2
        have hle1 : 2 ^ q.factorization p.val ≤ p.val ^ q.factorization p.val :=
          Nat.pow_le_pow_left hpr.two_le _
        have hle2 : p.val ^ q.factorization p.val ≤ q :=
          Nat.le_of_dvd hq0 (Nat.ordProj_dvd q p.val)
        have hle3 : 2 ^ q.factorization p.val ≤ 2 ^ m := le_trans (le_trans hle1 hle2) hqm
        have hle4 : q.factorization p.val ≤ m :=
          (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle3
        omega
      · have h0 : q.factorization p.val = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
          exact hp
        omega
    let e : P → Fin (m + 1) := fun p => ⟨q.factorization p.val, hexp p⟩
    refine mem_image.mpr ⟨e, mem_univ e, ?_⟩
    show ∏ p : P, p.val ^ q.factorization p.val = q
    rw [Finset.prod_coe_sort P (fun p => p ^ q.factorization p)]
    have hprod_eq : ∏ p ∈ P, p ^ q.factorization p =
        ∏ p ∈ q.primeFactors, p ^ q.factorization p := by
      refine (Finset.prod_subset hsub ?_).symm
      intro p _ hpnot
      have h0 : q.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
        exact hpnot
      rw [h0, pow_zero]
    rw [hprod_eq, ← Nat.support_factorization]
    exact Nat.factorization_prod_pow_eq_self hq0.ne'
