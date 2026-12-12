import OMAReductions.R_Erdos373_erdos_373_variants_suranyi_R1

namespace OMA.R_Erdos373_erdos_373_variants_suranyi_R1_H3_R1

/-- The first three terms of Legendre's formula give a uniform divisor. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ^ (d / 2 + d / 4 + d / 8) ∣ d.factorial

/-- Exclude binomial coefficients only in the range surviving the
binary carry bound and the size bound together. -/
def H2 : Prop :=
  ∀ b k n : ℕ, 32 < b → 4 ≤ k → k + 2 ≤ b → b + k ≤ n →
    let d := b - k
    let L := 2 ^ (d / 2 + d / 4 + d / 8)
    L ≤ n → (L + 1 - k) ^ k ≤ b.factorial →
    n.choose k ≠ (k + 1).ascFactorial d

theorem main : H1 → H2 → OMA.R_Erdos373_erdos_373_variants_suranyi_R1.H3 := by
  intro divisor exclude a b k hb hba hk hkb hsize he
  let d := b - k
  let e := d / 2 + d / 4 + d / 8
  have hc : (a + k).choose k = (k + 1).ascFactorial d := by
    apply Nat.mul_left_cancel (Nat.factorial_pos k)
    rw [← Nat.ascFactorial_eq_factorial_mul_choose, he, Nat.factorial_mul_ascFactorial,
      show k + d = b by unfold d; omega]
  have hd : 2 ^ e ∣ (a + k).choose k := by
    rw [hc]
    exact dvd_trans (divisor d) (Nat.factorial_dvd_ascFactorial _ _)
  have hn : (a + k).choose k ≠ 0 := (Nat.choose_pos (by omega : k ≤ a + k)).ne'
  have hl : e ≤ Nat.log 2 (a + k) :=
    ((Nat.prime_two.pow_dvd_iff_le_factorization hn).mp hd).trans
      Nat.factorization_choose_le_log
  have lower : 2 ^ e ≤ a + k :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hl).trans
      (Nat.pow_log_le_self 2 (by omega))
  apply exclude b k (a + k) hb hk hkb (by omega) lower _ hc
  exact (Nat.pow_le_pow_left (by omega : 2 ^ e + 1 - k ≤ a + 1) k).trans hsize

end OMA.R_Erdos373_erdos_373_variants_suranyi_R1_H3_R1
