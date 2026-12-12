import OMAReductions.R_Erdos342_erdos_342_parts_iii_R1

namespace OMA.R_Erdos342_erdos_342_parts_iii_R1_H2_R2

open Filter Finset
open scoped Classical

/-- Finite collision inequality. Sum L*r ≤ L² + r*(r-1) over the fibers. -/
def H1 : Prop :=
  ∀ (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) (N L : ℕ),
    (∀ p ∈ s, f p < N) →
    L * s.card ≤ N * (L * L) +
      ∑ m ∈ range N, let r := (s.filter fun p => f p = m).card
                     r * (r - 1)

/-- For arbitrarily large square blocks of initial shifts, bound the ordered
collisions of their translates of a tail prefix at omitted integers.
The budget is linear in the number of shifts, versus quadratically many pairs.
The threshold in n may depend on the block. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, Erdos342.IsUlamSequence a →
    ∀ B : ℕ, ∃ L : ℕ, B ≤ L ∧ ∀ᶠ n : ℕ in atTop,
      let k := L * L
      let s := range k ×ˢ Ico k n
      let N := 2 * a n + 1
      (∑ m ∈ (range N).filter (fun m => m ∉ Set.range a),
        let r := (s.filter fun p => a p.1 + a p.2 = m).card
        r * (r - 1)) ≤ N * k

theorem main : H1 → H2 → OMA.R_Erdos342_erdos_342_parts_iii_R1.H2 := by
  intro count collisions a ha M
  have inc := OMA.R_Erdos342_erdos_342_parts_iii_R1.ulam_strictMono ha
  obtain ⟨L, hL, h⟩ := collisions a ha (8 * M + 4)
  let k := L * L
  have hk : 0 < k := Nat.mul_pos (by omega) (by omega)
  filter_upwards [h, eventually_ge_atTop (2 * k)] with n hn hnlarge
  let s := range k ×ˢ Ico k n
  let f := fun p : ℕ × ℕ => a p.1 + a p.2
  let N := 2 * a n + 1
  let r := fun m => (s.filter fun p => f p = m).card
  have bounds (p : ℕ × ℕ) (hp : p ∈ s) : p.1 < p.2 ∧ p.2 < n := by
    simp only [s, mem_product, mem_range, mem_Ico] at hp
    omega
  have hc := count s f N L (by
    intro p hp
    obtain ⟨hi, hj⟩ := bounds p hp
    have := inc hj
    have := inc (hi.trans hj)
    unfold f N
    omega)
  have zero (t : ℕ) : r (a t) * (r (a t) - 1) = 0 := by
    have rep (p : ℕ × ℕ) (hp : p ∈ s.filter fun p => f p = a t) :
        p.1 < p.2 ∧ p.2 < t ∧ a t = a p.1 + a p.2 := by
      obtain ⟨hs, he⟩ := mem_filter.mp hp
      have pos := inc.monotone (Nat.zero_le p.1)
      rw [ha.1] at pos
      unfold f at he
      exact ⟨(bounds p hs).1, inc.lt_iff_lt.mp (by omega), he.symm⟩
    have small : r (a t) ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro p hp q hq
      obtain ⟨hi, hj, he⟩ := rep p hp
      exact (ha.2.2 t (by omega)).2.1.unique ⟨hi, hj, he⟩ (rep q hq)
    rw [Nat.sub_eq_zero_of_le small, mul_zero]
  have energy : (∑ m ∈ range N, r m * (r m - 1)) ≤ N * k := by
    refine le_trans (le_of_eq ?_) (show (∑ m ∈ (range N).filter
      (fun m => m ∉ Set.range a), r m * (r m - 1)) ≤ N * k from hn)
    symm
    apply sum_subset (filter_subset _ _)
    intro m hm hout
    by_cases hm' : m ∈ Set.range a
    · obtain ⟨t, rfl⟩ := hm'
      exact zero t
    · exact (hout (mem_filter.mpr ⟨hm, hm'⟩)).elim
  have total : L * s.card ≤ N * k + N * k := hc.trans (Nat.add_le_add_left energy _)
  have size : s.card = k * (n - k) := by simp [s]
  rw [size, mul_left_comm L k, ← add_mul, mul_comm (N + N)] at total
  have upper := Nat.le_of_mul_le_mul_left total hk
  have lower := Nat.mul_le_mul hL (show n ≤ 2 * (n - k) by omega)
  unfold N at upper
  nlinarith

end OMA.R_Erdos342_erdos_342_parts_iii_R1_H2_R2
