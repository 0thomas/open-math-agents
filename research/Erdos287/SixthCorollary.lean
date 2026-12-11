import Erdos287SixthCount

/-! The registered sixth-root lower bound also counts shifted primes with
at most five prime factors, including multiplicity. -/
namespace Erdos287SixthCorollary
open Finset Filter Real
open ArithmeticFunction (cardFactors)
open scoped Classical
noncomputable section

lemma minimum_product (R : ℕ) (l : List ℕ) (h : ∀ r ∈ l, R ≤ r) :
    R^l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons r l ih =>
    rw [List.length_cons,pow_succ,List.prod_cons,mul_comm]
    exact Nat.mul_le_mul (h r (by simp)) (ih fun t ht => h t (by simp [ht]))

lemma at_most_five {m N : ℕ} (hm : 1 < m) (hmN : m ≤ 2*N)
    (rough : ∀ r : ℕ, r.Prime → r^6 ≤ 2*N → ¬r ∣ m) : cardFactors m ≤ 5 := by
  have hp := Nat.minFac_prime hm.ne'
  have hg : 2*N < m.minFac^6 := lt_of_not_ge fun h => rough _ hp h (Nat.minFac_dvd m)
  have he := minimum_product m.minFac m.primeFactorsList fun r hr =>
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hr).two_le (Nat.dvd_of_mem_primeFactorsList hr)
  rw [Nat.prod_primeFactorsList (by omega)] at he
  change m.primeFactorsList.length ≤ 5
  by_contra! h
  have hpow := Nat.pow_le_pow_right hp.pos (show 6 ≤ m.primeFactorsList.length by omega)
  omega

theorem many_at_most_five : ∀ᶠ N : ℕ in atTop,
    (17:ℝ)/10*N/(log N)^2 ≤ (((Icc ((N+2)/2) N).filter
      (fun q => q.Prime ∧ cardFactors (2*q-1) ≤ 5)).card:ℝ) := by
  obtain ⟨N₀,h⟩ := OMA.solution
  filter_upwards [eventually_ge_atTop N₀] with N hn
  apply (h N hn).trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro q hq
  obtain ⟨hw,hp,hr⟩ := mem_filter.mp hq
  have h2 := hp.two_le
  have hu := (mem_Icc.mp hw).2
  exact mem_filter.mpr ⟨hw,hp,at_most_five (by omega) (by omega) hr⟩

end
end Erdos287SixthCorollary
