import OMAReductions.R_Erdos711_erdos_711_parts_i_R3

/-!
A reduction to counting common differences of long arithmetic progressions.
Only sets of size polynomial in the progression length matter. The starting
points may be arbitrary, so the counting assertion is stronger than what is
needed for progressions of consecutive multiples.
-/

namespace OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R1

/-- Integer scale selection. Take the least k with n ≤ k^(2j).
For large k we have k+1 ≤ (k-1)^2. -/
def H1 : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ K : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ k ≥ K,
    n ≤ k ^ (2 * j) ∧ (k + 1) ^ j ≤ n

/-- A polynomial-size set supports at most its cardinality many positive
common differences of length-k progressions, once k is sufficiently large. -/
def H2 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ K : ℕ, ∀ k ≥ K, ∀ A D : Finset ℕ,
    A.card ≤ k ^ r →
    (∀ d ∈ D, 0 < d ∧ ∃ b : ℕ, ∀ t < k, b + t * d ∈ A) →
    D.card ≤ A.card

theorem main : H1 → H2 → OMA.R_Erdos711_erdos_711_parts_i_R3.H2 := by
  intro scale count j hj
  obtain ⟨K, hK⟩ := count (2 * j) (by omega)
  obtain ⟨N, hN⟩ := scale j hj K
  refine ⟨N, fun n hn m => ?_⟩
  obtain ⟨k, hk, hsize, hpow⟩ := hN n hn
  let d : Fin n → ℕ := fun i => i.val + 1
  let b : Fin n → ℕ := fun i => (m / d i + 1) * d i
  let F : Fin n → Finset ℕ := fun i =>
    (Finset.range k).image (fun t => b i + t * d i)
  have hall : ∀ s : Finset (Fin n), s.card ≤ (s.biUnion F).card := by
    intro s
    by_cases h : (s.biUnion F).card ≤ k ^ (2 * j)
    · have hd : Function.Injective d := by
        intro i l he
        exact Fin.ext (Nat.succ.inj he)
      rw [← Finset.card_image_of_injective s hd]
      apply hK k hk _ _ h
      intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      refine ⟨Nat.succ_pos _, b i, fun t ht => ?_⟩
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr
        ⟨t, Finset.mem_range.mpr ht, rfl⟩⟩
    · have hs : s.card ≤ n := by simpa using Finset.card_le_univ s
      omega
  obtain ⟨a, ha, hf⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective F).mp hall
  refine ⟨(k + 1) * n, ⟨a, ha, ?_⟩, ?_⟩
  · intro i
    obtain ⟨t, ht, he⟩ := Finset.mem_image.mp (hf i)
    rw [← he]
    change m < b i + t * d i ∧ b i + t * d i < m + (k + 1) * n ∧
      d i ∣ b i + t * d i
    have hp : 0 < d i := Nat.succ_pos _
    have hu : d i ≤ n := i.isLt
    have hb : m < b i := Nat.lt_mul_div_succ m hp |>.trans_eq (Nat.mul_comm _ _)
    have hb' : b i ≤ m + d i := by
      unfold b
      rw [Nat.add_mul, one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    have ht' := Finset.mem_range.mp ht
    refine ⟨by omega, ?_, dvd_add (dvd_mul_left _ _) (dvd_mul_left _ _)⟩
    calc
      _ ≤ m + d i + t * d i := Nat.add_le_add_right hb' _
      _ < m + d i + k * d i := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right ht' hp) _
      _ = m + (k + 1) * d i := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ hu) _
  · rw [mul_pow, pow_succ n, Nat.mul_comm (n ^ j) n]
    exact Nat.mul_le_mul_right _ hpow

end OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R1
