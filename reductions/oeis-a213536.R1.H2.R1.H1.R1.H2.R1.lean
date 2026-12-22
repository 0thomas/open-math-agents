import OMAReductions.R_oeis_a213536_R1_H2_R1_H1_R1

namespace OMA.R_oeis_a213536_R1_H2_R1_H1_R1_H2_R1

/-- Rules out `f(T) = x + 2 * T` for all odd starting residues `x : Fin T` at periods `T = 30` and `T = 60`. -/
def H1 : Prop :=
  ∀ T : ℕ, 0 < T → 30 ∣ T → T ≤ 60 → ∀ x : Fin T, x.val % 2 = 1 →
    let f := fun k : ℕ => (List.range k).foldl (fun v i =>
      v + Nat.gcd (Nat.gcd (i + (if (i + 1) % 2 = 0 then 6 else 2)) T) v) x.val
    (∃ i < T, 1 < f (i + 1) - f i ∧ ¬(f (i + 1) - f i).Prime) → f T ≠ x.val + 2 * T

/-- Remaining multiples of `30` with `60 < T`. -/
def H2 : Prop :=
  ∀ T : ℕ, 60 < T → 30 ∣ T → ∀ x : Fin T, x.val % 2 = 1 →
    let f := fun k : ℕ => (List.range k).foldl (fun v i =>
      v + Nat.gcd (Nat.gcd (i + (if (i + 1) % 2 = 0 then 6 else 2)) T) v) x.val
    (∃ i < T, 1 < f (i + 1) - f i ∧ ¬(f (i + 1) - f i).Prime) → f T ≠ x.val + 2 * T

theorem main : H1 → H2 → OMA.R_oeis_a213536_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 T hpos h30
  by_cases hle : T ≤ 60
  · exact h1 T hpos h30 hle
  · exact h2 T (by omega) h30

end OMA.R_oeis_a213536_R1_H2_R1_H1_R1_H2_R1
