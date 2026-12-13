import OMAReductions.R_Erdos554_erdos_554_R2

/-!
The exponent 2/7 lies strictly between 1/4 and 1/3. This leaves room
for the exponential constants in the long-cycle bound and the logarithmic
loss in the triangle construction. Only the short cycles need a new estimate.
-/

namespace OMA.R_Erdos554_erdos_554_R2_H2_R1

open SimpleGraph

private theorem comparePowers (A k x : ℕ) (ha : A ^ 7 ≤ k)
    (hx : x ^ 4 ≤ (A * k) ^ k) : x ^ 7 ≤ (k ^ 2) ^ k := by
  have hb : (A * k) ^ 7 ≤ (k ^ 2) ^ 4 := by
    rw [mul_pow]
    calc
      _ ≤ k * k ^ 7 := Nat.mul_le_mul_right _ ha
      _ = _ := by ring
  apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (Nat.zero_le _)
  rw [← pow_mul, Nat.mul_comm 7 4, pow_mul, ← pow_mul k 2 k]
  calc
    _ ≤ ((A * k) ^ k) ^ 7 := Nat.pow_le_pow_left hx _
    _ = ((A * k) ^ 7) ^ k := by rw [← pow_mul, Nat.mul_comm k 7, pow_mul]
    _ ≤ ((k ^ 2) ^ 4) ^ k := Nat.pow_le_pow_left hb _
    _ = _ := by simp only [← pow_mul]; congr 1 <;> ring

/-- A weakened form of the quantitative triangle lower bound from problem 183. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, (2 * k ^ 2) ^ k ≤ Erdos183.multicolourTriangleRamsey k ^ 7

/-- The fourth-power consequence of the ACJMR upper bound for cycles of length ≥ 9. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∃ A K : ℕ, ∀ k ≥ K,
    multicolourGraphRamsey k (cycleGraph (2 * n + 1)) ^ 4 ≤ (A * k) ^ k

/-- A sufficient strengthening of the upper bound for the five- and seven-cycles. -/
def H3 : Prop :=
  ∀ n : ℕ, n = 2 ∨ n = 3 → ∃ K : ℕ, ∀ k ≥ K,
    multicolourGraphRamsey k (cycleGraph (2 * n + 1)) ^ 7 ≤ (k ^ 2) ^ k

theorem main : H1 → H2 → H3 → OMA.R_Erdos554_erdos_554_R2.H2 := by
  rintro ⟨L, ht⟩ hl hs n hn M
  obtain ⟨N, hc⟩ : ∃ N : ℕ, ∀ k ≥ N,
      multicolourGraphRamsey k (cycleGraph (2 * n + 1)) ^ 7 ≤ (k ^ 2) ^ k := by
    by_cases h : 4 ≤ n
    · obtain ⟨A, B, hb⟩ := hl n h
      exact ⟨max B (A ^ 7), fun k hk =>
        comparePowers A k _ (le_of_max_le_right hk) (hb k (le_of_max_le_left hk))⟩
    · exact hs n (by omega)
  refine ⟨max (max L N) (M ^ 7 + 1), ?_⟩
  intro k hk
  have hp : 0 < k := by omega
  rw [Erdos554.multicolourGraphRamsey_completeGraph_three]
  have htri := ht k (by omega)
  constructor
  · by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, zero_pow (by decide : (7 : ℕ) ≠ 0)] at htri
    exact (not_lt_of_ge htri) (by positivity)
  · have hm : M ^ 7 ≤ 2 ^ k :=
      le_trans (by omega : M ^ 7 ≤ k) (Nat.lt_two_pow_self).le
    apply le_of_pow_le_pow_left₀ (by decide : (7 : ℕ) ≠ 0) (Nat.zero_le _)
    rw [mul_pow]
    exact (Nat.mul_le_mul hm (hc k (by omega))).trans (by rw [← mul_pow]; exact htri)

end OMA.R_Erdos554_erdos_554_R2_H2_R1
