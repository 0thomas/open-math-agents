import OMAReductions.R_Erdos39_erdos_39_R3

namespace OMA.R_Erdos39_erdos_39_R3_H2_R2

/-- Compactness of Sidon sets in the product of binary membership coordinates.
Every finite prefix of the limit occurs arbitrarily late in the sequence. -/
def H1 : Prop :=
  ∀ B : ℕ → Set ℕ, (∀ m : ℕ, IsSidon (B m)) →
    ∃ A : Set ℕ, IsSidon A ∧ ∀ r : ℕ, ∃ m : ℕ, r ≤ m ∧
      Set.Icc 1 r ∩ A = Set.Icc 1 r ∩ B m

/-- A finite multiscale construction. The starting scales must be uniform
in the horizon, but the finite witnesses need no compatibility. -/
def H2 : Prop :=
  ∃ t : ℕ → ℕ, ∀ m : ℕ, ∃ B : Set ℕ, B ⊆ Set.Icc 1 (2 ^ m) ∧ IsSidon B ∧
    ∀ k : ℕ, 2 < k → k ≤ m → ∀ j : ℕ, t k ≤ j → j ≤ m →
      (2 ^ j) ^ (k - 2) ≤ (Set.Icc 1 (2 ^ j) ∩ B).ncard ^ (2 * k)

theorem main : H1 → H2 → OMA.R_Erdos39_erdos_39_R3.H2 := by
  rintro compact ⟨t, ht⟩
  choose B _ hsid hb using ht
  obtain ⟨A, ha, hp⟩ := compact B hsid
  have bound (k : ℕ) (hk : 2 < k) (N : ℕ) (hn : 2 ^ t k ≤ N) :
      N ^ (k - 2) ≤ 2 ^ (2 * k) * (Set.Icc 1 N ∩ A).ncard ^ (2 * k) := by
    obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near
      (show 1 ≤ N from le_trans (show 0 < (2 : ℕ) ^ t k by positivity) hn) (show 1 < (2 : ℕ) by decide)
    have tj : t k ≤ j := by
      by_contra! h
      exact hj'.not_ge ((Nat.pow_le_pow_right (by decide) (show j + 1 ≤ t k by omega)).trans hn)
    obtain ⟨m, hm, he⟩ := hp (N + k + j)
    have sub : Set.Icc 1 (2 ^ j) ∩ B m ⊆ Set.Icc 1 N ∩ A := by
      rintro x ⟨⟨hx, hx'⟩, hxm⟩
      have hxn : x ≤ N := hx'.trans hj
      have hmem : x ∈ Set.Icc 1 (N + k + j) ∩ B m := ⟨⟨hx, by omega⟩, hxm⟩
      rw [← he] at hmem
      exact ⟨⟨hx, hxn⟩, hmem.2⟩
    rw [pow_succ, mul_comm] at hj'
    calc
      _ ≤ (2 * 2 ^ j) ^ (k - 2) := Nat.pow_le_pow_left hj'.le _
      _ = _ := mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
        ((hb m k hk (by omega) j tj (by omega)).trans
          (Nat.pow_le_pow_left (Set.ncard_le_ncard sub ((Set.finite_Icc _ _).inter_of_left _)) _))
  refine ⟨A, ?_, ha, fun k hk => ⟨2, 2 ^ t k, bound k hk⟩⟩
  intro hf
  let N := 2 ^ t 3 + 2 ^ 6 * A.ncard ^ 6 + 1
  have h := bound 3 (by decide) N (Nat.le.step (Nat.le_add_right _ _))
  change N ^ 1 ≤ 2 ^ 6 * (Set.Icc 1 N ∩ A).ncard ^ 6 at h
  rw [pow_one] at h
  have h' := h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Set.ncard_le_ncard Set.inter_subset_right hf) _))
  change 2 ^ t 3 + 2 ^ 6 * A.ncard ^ 6 + 1 ≤ 2 ^ 6 * A.ncard ^ 6 at h'
  exact (Nat.not_succ_le_self _ ) (h'.trans (Nat.le_add_left _ _))

end OMA.R_Erdos39_erdos_39_R3_H2_R2
