import OMAReductions.R_oeis_a016742_R1

namespace OMA.R_oeis_a016742_R1_H2_R1

/-- Base case `m = 1`: a regular Hadamard matrix of order `4` exists. -/
def H1 : Prop :=
  ∃ H : Matrix (Fin 4) (Fin 4) ℤ, OMA.S_oeis_a016742.IsRegularHadamard H

/-- Regular Hadamard matrices in even-square orders `(2m)^2` for `m ≥ 2`. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    ∃ H : Matrix (Fin ((2 * m) ^ 2)) (Fin ((2 * m) ^ 2)) ℤ,
      OMA.S_oeis_a016742.IsRegularHadamard H

theorem main : H1 → H2 → OMA.R_oeis_a016742_R1.H2 := by
  rintro h1 h2 n hn ⟨m, rfl⟩
  rcases m with _ | _ | m'
  · omega
  · exact h1
  · exact h2 (m' + 2) (by omega)

end OMA.R_oeis_a016742_R1_H2_R1
