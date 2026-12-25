import OMAReductions.R_SternPrime_stern_primes_finite_R1_H1_R1_H1_R1

-- Step SternPrime.stern_primes_finite.R1.H1.R1.H1.R1.H1
-- Credit: @TurtlesMaster1

private def witnessB (q : ℕ) : ℕ :=
  match q with
  | 5 => 1
  | 7 => 1
  | 11 => 2
  | 13 => 1
  | 19 => 1
  | 23 => 3
  | 29 => 3
  | 31 => 1
  | 37 => 2
  | 41 => 3
  | 43 => 1
  | 47 => 3
  | 53 => 5
  | 59 => 3
  | 61 => 1
  | 67 => 2
  | 71 => 3
  | 73 => 1
  | 79 => 2
  | 83 => 6
  | 89 => 3
  | 97 => 2
  | 101 => 3
  | 103 => 1
  | 107 => 3
  | 109 => 1
  | 113 => 6
  | 127 => 3
  | 131 => 3
  | 139 => 1
  | 149 => 3
  | 151 => 1
  | 157 => 2
  | 163 => 4
  | 167 => 3
  | 173 => 6
  | 179 => 6
  | 181 => 1
  | 191 => 3
  | 193 => 1
  | 197 => 3
  | 199 => 1
  | 211 => 3
  | 223 => 4
  | 229 => 1
  | 233 => 9
  | 239 => 6
  | 241 => 1
  | 251 => 3
  | 257 => 3
  | 263 => 6
  | 269 => 3
  | 271 => 1
  | 277 => 2
  | 281 => 3
  | 283 => 1
  | 293 => 9
  | _ => 0

private lemma check_le_300 :
    ∀ q < 301,
      q.Prime →
        (q = 2 ∨ q = 3 ∨ q = 17 ∨ q = 137 ∨ q = 227) ∨
        (1 ≤ witnessB q ∧ 2 * witnessB q ^ 2 < q ∧ (q - 2 * witnessB q ^ 2).Prime) := by
  decide

theorem OMA.solution : OMA.R_SternPrime_stern_primes_finite_R1_H1_R1_H1_R1.H1 := by
  intro q hle hstern
  have h := check_le_300 q (by omega) hstern.1
  rcases h with (rfl | rfl | rfl | rfl | rfl) | ⟨hb, hlt, hp⟩
  · simp
  · simp
  · simp
  · simp
  · simp
  · exfalso
    exact hstern.2 ⟨q - 2 * witnessB q ^ 2, witnessB q, hp, hb, by omega⟩
