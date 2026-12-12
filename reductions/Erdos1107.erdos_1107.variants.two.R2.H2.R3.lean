import OMAReductions.R_Erdos1107_erdos_1107_variants_two_R2

namespace OMA.R_Erdos1107_erdos_1107_variants_two_R2_H2_R3

open Filter

-- Moroz, Astérisque 209 (1992), proof of Theorem 2, specialized to q = 5.
-- For the three forms of determinant 5, 25, 125 only arguments coprime
-- to 10 are needed. The residue is the value at (1,1,1) modulo 8.
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop, ¬ 5 ∣ m → ∀ c : ℕ, c = 5 ∨ c = 25 ∨ c = 125 →
    m % 8 = (2 + c) % 8 → ∃ x y z : ℕ, x ^ 2 + y ^ 2 + c * z ^ 2 = m

-- The 3 mod 8 case of Legendre's three-square theorem.
def H2 : Prop :=
  ∀ m : ℕ, m % 8 = 3 → ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m

-- Multiplication by 1 + 2i on the binary part.
lemma lift_five {c m : ℕ} (h : ∃ x y z : ℕ, x ^ 2 + y ^ 2 + c * z ^ 2 = m) :
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + (5 * c) * z ^ 2 = 5 * m := by
  obtain ⟨x, y, z, rfl⟩ := h
  rcases le_total (2 * y) x with hle | hle
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd]
    exact ⟨d, 2 * (2 * y + d) + y, z, by ring⟩
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    exact ⟨d, 2 * x + y, z, by rw [show d ^ 2 + (2 * x + y) ^ 2 + 5 * c * z ^ 2 =
      5 * (x ^ 2 + y ^ 2 + c * z ^ 2) + 0 by
        nlinarith [congrArg (fun t : ℕ => t ^ 2) hd,
          congrArg (fun t : ℕ => x * t) hd]]; simp⟩

theorem main : H1 → H2 → OMA.R_Erdos1107_erdos_1107_variants_two_R2.H2 := by
  intro forms three
  obtain ⟨N, hN⟩ := eventually_atTop.1 forms
  filter_upwards [eventually_ge_atTop (125 * N)] with n hn
  intro hr
  have rep : ∃ x y z : ℕ, x ^ 2 + y ^ 2 + 125 * z ^ 2 = n := by
    by_cases h : 5 ∣ n
    · obtain ⟨m, rfl⟩ := h
      apply lift_five (c := 25)
      by_cases h : 5 ∣ m
      · obtain ⟨k, rfl⟩ := h
        apply lift_five (c := 5)
        by_cases h : 5 ∣ k
        · obtain ⟨l, rfl⟩ := h
          apply lift_five (c := 1)
          simpa only [one_mul] using three l (by omega)
        · exact hN k (by omega) h 5 (by decide) (by omega)
      · exact hN m (by omega) h 25 (by decide) (by omega)
    · exact hN n (by omega) h 125 (by decide) (by omega)
  obtain ⟨x, y, z, he⟩ := rep
  open OMA.R_Erdos1107_erdos_1107_variants_two_R2 in
    exact ⟨x ^ 2, y ^ 2, 5 ^ 3 * z ^ 2, full_sq x, full_sq y, full_cube_mul_sq 5 z, he⟩

end OMA.R_Erdos1107_erdos_1107_variants_two_R2_H2_R3
