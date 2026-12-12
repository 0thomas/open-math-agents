import OMAReductions.R_Erdos385_erdos_385_variants_lb_R2

/-!
A gap criterion for products of two nearby primes. Prime squares seed the
sequence. At the last product below n, the imbalance q - p, the gap
to the next product, and the rounding unit in q + 1 each cost at most
p/(3j). The gap is positive, so its bound also controls the rounding unit.
-/

namespace OMA.R_Erdos385_erdos_385_variants_lb_R2_H2_R1

/-- A semiprime contributes its smaller prime factor as a bonus. -/
def H1 : Prop :=
  ∀ p q n : ℕ, p.Prime → q.Prime → p ≤ q → p * q < n →
    p * q + p ≤ Erdos385.F n

/-- Every sufficiently large product of primes with relative imbalance
at most 1/k has a larger such product within p/k. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ B : ℕ, ∀ p q : ℕ, p.Prime → q.Prime →
    B ≤ p * q → p ≤ q → k * (q - p) ≤ p →
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≤ s ∧ k * (s - r) ≤ r ∧
      p * q < r * s ∧ k * (r * s - p * q) ≤ p

theorem main : H1 → H2 → OMA.R_Erdos385_erdos_385_variants_lb_R2.H2 := by
  classical
  intro bonus gaps j hj
  obtain ⟨B, hB⟩ := gaps (3 * j) (by omega)
  obtain ⟨a, ha, pa⟩ := Nat.exists_infinite_primes B
  have aa : B ≤ a * a := ha.trans (Nat.le_mul_of_pos_right a pa.pos)
  refine ⟨a * a + 1, ?_⟩
  intro n hn
  let P : ℕ → Prop := fun m => B ≤ m ∧ m < n ∧
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ 3 * j * (q - p) ≤ p ∧ p * q = m
  have seed : P (a * a) :=
    ⟨aa, hn, a, a, pa, pa, le_rfl, by simp, rfl⟩
  obtain ⟨bm, mn, p, q, pp, pq, hpq, bal, eq⟩ :=
    Nat.findGreatest_spec (P := P) (show a * a ≤ n by omega) seed
  rw [← eq] at bm mn
  obtain ⟨r, s, pr, ps, hrs, br, inc, gap⟩ := hB p q pp pq bm hpq bal
  have upper : n ≤ r * s := by
    by_contra! h
    rw [eq] at inc
    exact Nat.findGreatest_is_greatest (P := P) inc h.le
      ⟨bm.trans (by rw [eq]; exact inc.le), h, r, s, pr, ps, hrs, br, rfl⟩
  have small : r * s - p * q ≤ p :=
    (Nat.le_mul_of_pos_left _ (show 0 < 3 * j by omega)).trans gap
  have bound := bonus p q n pp pq hpq mn
  refine ⟨by omega, ?_⟩
  have nq : n ≤ (q + 1) ^ 2 := by
    calc
      n ≤ p * q + p := by omega
      _ = p * (q + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ (q + 1) ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_right _ (by omega)
  have lin : (j - 1) * (q + 1) ≤ j * (Erdos385.F n - n) := by
    rw [Nat.mul_assoc] at bal gap
    have unit : j ≤ j * (r * s - p * q) :=
      Nat.le_mul_of_pos_right j (by omega)
    have diff : j * p + j * (q - p) = j * q := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hpq]
    have scaled : j * n + j * p ≤ j * (Erdos385.F n) + j * (r * s - p * q) := by
      rw [← Nat.mul_add, ← Nat.mul_add]
      exact Nat.mul_le_mul_left j (by omega)
    rw [Nat.sub_mul, one_mul, Nat.mul_add, Nat.mul_one, Nat.mul_sub]
    omega
  calc
    _ ≤ (j - 1) ^ 2 * (q + 1) ^ 2 := Nat.mul_le_mul_left _ nq
    _ ≤ _ := by rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left lin 2

end OMA.R_Erdos385_erdos_385_variants_lb_R2_H2_R1
