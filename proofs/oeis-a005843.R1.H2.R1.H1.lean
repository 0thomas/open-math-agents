import OMAReductions.R_oeis_a005843_R1_H2_R1
import Mathlib

open OMA.S_oeis_a005843

private lemma odd_of_prime_sum {n p q : ℕ} (hn : 2 < n) (hp : p.Prime) (hq : q.Prime)
    (hsum : p + q = 2 * n) : Odd p := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · have hq_even : 2 ∣ q := ⟨n - 1, by omega⟩
    rcases (hq.dvd_iff_eq (by decide : (2 : ℕ) ≠ 1)).mp hq_even with h2 | _
    omega
  · exact hodd

private lemma goldbach_eq_odd {n : ℕ} (hn : 2 < n) :
    goldbachPrimes n = oddGoldbachPrimes n := by
  ext p
  constructor
  · rintro ⟨hp, q, hq, hsum⟩
    exact ⟨hp, odd_of_prime_sum hn hp hq hsum, q, hq,
      odd_of_prime_sum hn hq hp (by omega), hsum⟩
  · rintro ⟨hp, _, q, hq, _, hsum⟩
    exact ⟨hp, q, hq, hsum⟩

theorem OMA.solution : OMA.R_oeis_a005843_R1_H2_R1.H1 := by
  intro n hn ⟨p, q, hp, hq, hpq⟩
  have heq := goldbach_eq_odd hn
  have hne : (oddGoldbachPrimes n).Nonempty := by
    rw [← heq]
    exact ⟨p, hp, q, hq, hpq⟩
  let s := sInf (oddGoldbachPrimes n)
  have hs_mem : s ∈ oddGoldbachPrimes n := Nat.sInf_mem hne
  have hs_le : ∀ x ∈ oddGoldbachPrimes n, s ≤ x := fun x hx => Nat.sInf_le hx
  have hs_gb : s ∈ goldbachPrimes n := by rwa [heq]
  rcases hs_gb with ⟨hs_p, g, hg_p, hsg⟩
  refine ⟨g, s, ?_, ⟨hs_mem, hs_le⟩, ?_⟩
  · refine ⟨⟨hg_p, s, hs_p, by omega⟩, ?_⟩
    intro x hx
    rcases hx with ⟨hx_p, y, hy_p, hxy⟩
    have hy_mem : y ∈ oddGoldbachPrimes n := by
      rw [← heq]
      exact ⟨hy_p, x, hx_p, by omega⟩
    have hsy : s ≤ y := hs_le y hy_mem
    omega
  · unfold a
    omega
