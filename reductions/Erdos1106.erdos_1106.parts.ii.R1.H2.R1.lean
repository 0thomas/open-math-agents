import OMAReductions.R_Erdos1106_erdos_1106_parts_ii_R1

namespace OMA.R_Erdos1106_erdos_1106_parts_ii_R1_H2_R1

open Finset

/-- Two-term inclusion-exclusion, counting each pair once. -/
def H1 : Prop :=
  ∀ (A : ℕ → Finset ℕ) (m : ℕ),
    (∑ i ∈ range m, (A i).card) ≤ ((range m).biUnion A).card +
      ∑ i ∈ range m, ∑ j ∈ range i, (A i ∩ A j).card

/-- An average of at least two distinct large prime factors per term. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    2 * n ≤ ∑ i ∈ range n, (((Nat.partitionNumber (i + 1)).primeFactors.filter (n < ·))).card

/-- Fewer than n pairwise coincidences of large prime divisors.
The cutoff excludes frequent coincidences from fixed small primes. -/
def H3 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (∑ i ∈ range n, ∑ j ∈ range i, (((Nat.partitionNumber (i + 1)).primeFactors.filter (n < ·)) ∩ ((Nat.partitionNumber (j + 1)).primeFactors.filter (n < ·))).card) < n

theorem bonferroni : H1 := by
  intro A m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ, range_add_one, biUnion_insert]
    have h : (A m ∩ (range m).biUnion A).card ≤
        ∑ j ∈ range m, (A m ∩ A j).card := by
      apply le_trans _ (card_biUnion_le (s := range m) (t := fun j => A m ∩ A j))
      apply card_le_card
      intro p hp
      obtain ⟨ha, hb⟩ := mem_inter.mp hp
      obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp hb
      exact mem_biUnion.mpr ⟨j, hj, mem_inter.mpr ⟨ha, hpj⟩⟩
    have he := card_union_add_card_inter (A m) ((range m).biUnion A)
    omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1106_erdos_1106_parts_ii_R1.H2 := by
  rintro h ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨max a b, fun n hn => ⟨(range n).biUnion (fun i => (Nat.partitionNumber (i + 1)).primeFactors.filter (n < ·)), ?_, ?_⟩⟩
  · have hi := ha n (le_of_max_le_left hn)
    have hc := hb n (le_of_max_le_right hn)
    have hu := h (fun i => (Nat.partitionNumber (i + 1)).primeFactors.filter (n < ·)) n
    omega
  · intro p hp
    obtain ⟨i, hi, hpi⟩ := mem_biUnion.mp hp
    have ht := mem_range.mp hi
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hpi).1
    exact ⟨hprime, i + 1, by omega, ht, hdvd⟩

end OMA.R_Erdos1106_erdos_1106_parts_ii_R1_H2_R1
