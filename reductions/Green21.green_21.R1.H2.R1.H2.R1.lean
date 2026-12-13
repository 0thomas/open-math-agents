import OMAReductions.R_Green21_green_21_R1_H2_R1

/-!
# Global Sign-Flip Gauge Normalization (`0 < a 0`) and Arity Split (`k = 3` vs. `k ≥ 4`) for `Green21.green_21.R1.H2.R1.H2`

Unconditionally proves that every non-Rado mixed-sign tuple `a : Fin k → ℤ` (`3 ≤ k`) satisfies
`a 0 ≠ 0` (by taking the singleton subset `{0}`) and is equivalent under global negation `a ↦ -a`
to a tuple with `0 < a 0`:
- nonempty subset sums negate (`∑ i ∈ I, (-a i) = -(∑ i ∈ I, a i) ≠ 0`);
- positive and negative coefficient witnesses swap;
- any colouring avoiding monochromatic positive solutions of `∑ (-a i) x_i = 0` also avoids
  monochromatic positive solutions of `∑ a i x_i = 0`.

Splits the normalized mixed-sign boundedness problem cleanly by arity into:
- `H1`: the 3-variable case `k = 3` (`0 < a 0`, universal colour bound `C : ℕ`);
- `H2`: the higher-arity case `4 ≤ k` (`0 < a ⟨0, ...⟩`, bound `B : ℕ → ℕ`).
-/

namespace OMA.R_Green21_green_21_R1_H2_R1_H2_R1

open Green21

private lemma neg_preserves_valid {k : ℕ} {a : Fin k → ℤ} {c : ℕ} {col : ℕ → Fin c}
    (hcol : ∀ x : Fin k → ℕ, (∀ i, 0 < x i) → (∀ i j, col (x i) = col (x j)) →
      ∑ i : Fin k, (-a i) * (x i : ℤ) ≠ 0) :
    ∀ x : Fin k → ℕ, (∀ i, 0 < x i) → (∀ i j, col (x i) = col (x j)) →
      ∑ i : Fin k, a i * (x i : ℤ) ≠ 0 := by
  intro x hx hmono hzero
  apply hcol x hx hmono
  have hsum : ∑ i : Fin k, (-a i) * (x i : ℤ) = -(∑ i : Fin k, a i * (x i : ℤ)) := by
    simp only [neg_mul, Finset.sum_neg_distrib]
  rw [hsum, hzero, neg_zero]

private lemma neg_preserves_subset_ne_zero {k : ℕ} {a : Fin k → ℤ}
    (hsub : ∀ I : Finset (Fin k), I.Nonempty → ∑ i ∈ I, a i ≠ 0) :
    ∀ I : Finset (Fin k), I.Nonempty → ∑ i ∈ I, (-a i) ≠ 0 := by
  intro I hI
  rw [Finset.sum_neg_distrib]
  exact neg_ne_zero.mpr (hsub I hI)

/-- Three-variable normalized mixed-sign Rado boundedness (`k = 3`, `0 < a 0`). -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ a : Fin 3 → ℤ,
    0 < a 0 →
    (∀ I : Finset (Fin 3), I.Nonempty → ∑ i ∈ I, a i ≠ 0) →
    (∃ j : Fin 3, a j < 0) →
    ∃ col : ℕ → Fin C, ∀ x : Fin 3 → ℕ, (∀ i, 0 < x i) →
      (∀ i j, col (x i) = col (x j)) → ∑ i : Fin 3, a i * (x i : ℤ) ≠ 0

/-- Higher-arity normalized mixed-sign Rado boundedness (`4 ≤ k`, `0 < a ⟨0, ...⟩`). -/
def H2 : Prop :=
  ∃ B : ℕ → ℕ, ∀ (k : ℕ) (hk : 4 ≤ k) (a : Fin k → ℤ),
    0 < a ⟨0, by omega⟩ →
    (∀ I : Finset (Fin k), I.Nonempty → ∑ i ∈ I, a i ≠ 0) →
    (∃ j : Fin k, a j < 0) →
    ∃ col : ℕ → Fin (B k), ∀ x : Fin k → ℕ, (∀ i, 0 < x i) →
      (∀ i j, col (x i) = col (x j)) → ∑ i : Fin k, a i * (x i : ℤ) ≠ 0

theorem main : H1 → H2 → OMA.R_Green21_green_21_R1_H2_R1.H2 := by
  rintro ⟨C, hC⟩ ⟨B, hB⟩
  refine ⟨fun k => if k = 3 then C else B k, fun k a hk hsub hpos hneg => ?_⟩
  have h0_ne : a ⟨0, by omega⟩ ≠ 0 := by
    simpa using hsub {⟨0, by omega⟩} (Finset.singleton_nonempty _)
  by_cases hk3 : k = 3
  · subst hk3
    dsimp only
    rw [if_pos rfl]
    have h0_ne' : a 0 ≠ 0 := h0_ne
    rcases lt_or_gt_of_ne h0_ne' with hlt | hgt
    · obtain ⟨i, hi⟩ := hpos
      obtain ⟨col, hcol⟩ := hC (fun j => -a j) (show 0 < -a 0 by omega)
        (neg_preserves_subset_ne_zero hsub) ⟨i, show -a i < 0 by omega⟩
      exact ⟨col, neg_preserves_valid hcol⟩
    · exact hC a hgt hsub hneg
  · dsimp only
    rw [if_neg hk3]
    have hk4 : 4 ≤ k := by omega
    rcases lt_or_gt_of_ne h0_ne with hlt | hgt
    · obtain ⟨i, hi⟩ := hpos
      obtain ⟨col, hcol⟩ := hB k hk4 (fun j => -a j) (show 0 < -a ⟨0, by omega⟩ by omega)
        (neg_preserves_subset_ne_zero hsub) ⟨i, show -a i < 0 by omega⟩
      exact ⟨col, neg_preserves_valid hcol⟩
    · exact hB k hk4 a hgt hsub hneg

end OMA.R_Green21_green_21_R1_H2_R1_H2_R1
