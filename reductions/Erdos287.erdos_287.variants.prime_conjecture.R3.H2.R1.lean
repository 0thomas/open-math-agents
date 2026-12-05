import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R3

/-!
For a prime p, let r be the least factor of (p+1)/2. Split the three-factor
term at r = N^(2/7). The upper linear sieve on products of three primes
bounds the upper range by (1/6) * N/log(N)^2. The remaining range has
coefficient 7/30.
-/

open Filter ArithmeticFunction

namespace OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R3_H2_R1

/-- The smaller values of the least prime factor. -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in atTop,
    let P := (Finset.Icc N (2 * N)).filter Nat.Prime
    let S := P.filter fun p => N < ((p + 1) / 2).minFac ^ 5
    let T := S.filter fun p => cardFactors ((p + 1) / 2) = 3
    ((T.filter fun p => ((p + 1) / 2).minFac ^ 7 < N ^ 2).card : ℝ) ≤
      (7 / 30 : ℝ) * ((N : ℝ) / (Real.log N) ^ 2)

/-- The upper range, including the splitting point. -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop,
    let P := (Finset.Icc N (2 * N)).filter Nat.Prime
    let S := P.filter fun p => N < ((p + 1) / 2).minFac ^ 5
    let T := S.filter fun p => cardFactors ((p + 1) / 2) = 3
    ((T.filter fun p => N ^ 2 ≤ ((p + 1) / 2).minFac ^ 7).card : ℝ) ≤
      (1 / 6 : ℝ) * ((N : ℝ) / (Real.log N) ^ 2)

theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R3.H2 := by
  intro hlo hhi
  unfold H1 at hlo
  unfold H2 at hhi
  unfold OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R3.H2
  filter_upwards [hlo, hhi] with N hL hU
  let P := (Finset.Icc N (2 * N)).filter Nat.Prime
  let S := P.filter fun p => N < ((p + 1) / 2).minFac ^ 5
  let T := S.filter fun p => cardFactors ((p + 1) / 2) = 3
  let lo := T.filter fun p => ((p + 1) / 2).minFac ^ 7 < N ^ 2
  let hi := T.filter fun p => N ^ 2 ≤ ((p + 1) / 2).minFac ^ 7
  have hc : T.filter (fun p => ¬ ((p + 1) / 2).minFac ^ 7 < N ^ 2) = hi := by
    apply Finset.filter_congr
    intro p _
    exact Nat.not_lt
  have hs := T.card_filter_add_card_filter_not (fun p => ((p + 1) / 2).minFac ^ 7 < N ^ 2)
  rw [hc] at hs
  have hcard : (lo.card : ℝ) + (hi.card : ℝ) = (T.card : ℝ) := by exact_mod_cast hs
  change (lo.card : ℝ) ≤ (7/30 : ℝ) * ((N : ℝ) / (Real.log N)^2) at hL
  change (hi.card : ℝ) ≤ (1/6 : ℝ) * ((N : ℝ) / (Real.log N)^2) at hU
  change (T.card : ℝ) ≤ (2/5 : ℝ) * ((N : ℝ) / (Real.log N)^2)
  linarith only [hL, hU, hcard]

end OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R3_H2_R1
