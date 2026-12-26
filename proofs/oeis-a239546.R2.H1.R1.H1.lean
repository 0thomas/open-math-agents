import OMAReductions.R_oeis_a239546_R2_H1_R1

-- Credit: @ArcaneSgtPepper
-- Count the divisors below a strict cutoff without building a finset in the kernel.
namespace SmallOddPerfect

def divSum (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => divSum n k + if n % k = 0 then k else 0

lemma divSum_eq (n k : ℕ) :
    divSum n k = ∑ i ∈ Finset.range k, if i ∣ n then i else 0 := by
  induction k with
  | zero => simp [divSum]
  | succ k ih =>
    simp only [divSum, Finset.sum_range_succ, ih, Nat.dvd_iff_mod_eq_zero]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma checkOdd : ∀ i : Fin 150, divSum (2 * i.val + 1) (2 * i.val + 1) ≠ 2 * i.val + 1 := by
  decide +kernel

end SmallOddPerfect

theorem OMA.solution : OMA.R_oeis_a239546_R2_H1_R1.H1 := by
  intro m hm hp ho
  obtain ⟨k, rfl⟩ := ho
  have h := hp.1
  rw [← Nat.filter_dvd_eq_properDivisors hp.2.ne', Finset.sum_filter,
    ← SmallOddPerfect.divSum_eq] at h
  exact (SmallOddPerfect.checkOdd ⟨k, by omega⟩ h).elim
