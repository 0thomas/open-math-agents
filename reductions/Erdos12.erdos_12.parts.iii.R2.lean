import FormalConjectures.ErdosProblems.«12»

/-!
# Even/Odd Indicator Summability Decomposition for Erdős Problem 12 Part (iii) (`R2`)

Splits `Summable (fun n : A ↦ (1 / n : ℝ))` for any `IsGood A` into:
- `H1`: Even elements `Even (n : ℕ)`.
- `H2`: Odd elements `Odd (n : ℕ)`.

Recombines unconditionally via `Summable.add`.
-/

namespace OMA.R_Erdos12_erdos_12_parts_iii_R2

open Erdos12

/-- Summability of reciprocals of even elements in a good set `A`. -/
def H1 : Prop :=
  ∀ A : Set ℕ, IsGood A →
    Summable (fun n : A => if (n : ℕ) % 2 = 0 then (1 / (n : ℕ) : ℝ) else 0)

/-- Summability of reciprocals of odd elements in a good set `A`. -/
def H2 : Prop :=
  ∀ A : Set ℕ, IsGood A →
    Summable (fun n : A => if (n : ℕ) % 2 ≠ 0 then (1 / (n : ℕ) : ℝ) else 0)

theorem main : H1 → H2 → type_of% @Erdos12.erdos_12.parts.iii := by
  intro h1 h2 A hA
  have hsum := (h1 A hA).add (h2 A hA)
  refine hsum.congr (fun n => ?_)
  by_cases hev : (n : ℕ) % 2 = 0
  · simp [hev]
  · simp [hev]

end OMA.R_Erdos12_erdos_12_parts_iii_R2
