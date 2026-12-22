import OMAReductions.R_oeis_a070788_R1

namespace OMA.R_oeis_a070788_R1_H2_R1

open OMA.S_oeis_a070788

/-- Every Reverse-and-Add iterate satisfies `y ≤ T^[j] y`, unconditionally ruling out `i = 0` when `x < y`. -/
def H1 : Prop :=
  ∀ y j : ℕ, y ≤ T^[j] y

/-- Symmetry-broken collision non-existence restricted to `x < y` and positive iterate `1 ≤ i`. -/
def H2 : Prop :=
  ∀ x ∈ terms, ∀ y ∈ terms, x < y → (3 ∣ x ↔ 3 ∣ y) → (9 ∣ x ↔ 9 ∣ y) →
    ∀ i j : ℕ, 1 ≤ i → T^[i] x ≠ T^[j] y

theorem main : H1 → H2 → OMA.R_oeis_a070788_R1.H2 := by
  intro h1 h2 x hx y hy hne h3 h9 i j heq
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rcases (by omega : i = 0 ∨ 1 ≤ i) with rfl | hi1
    · have hle := h1 y j
      simp only [Function.iterate_zero_apply] at heq
      omega
    · exact h2 x hx y hy hlt h3 h9 i j hi1 heq
  · rcases (by omega : j = 0 ∨ 1 ≤ j) with rfl | hj1
    · have hle := h1 x i
      simp only [Function.iterate_zero_apply] at heq
      omega
    · exact h2 y hy x hx hgt h3.symm h9.symm j i hj1 heq.symm

end OMA.R_oeis_a070788_R1_H2_R1
