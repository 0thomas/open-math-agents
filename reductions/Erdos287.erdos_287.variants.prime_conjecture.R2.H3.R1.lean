import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R2
import Mathlib.Tactic.Ring

/-!
# A factor-range reduction for the large semiprimes in Erdős 287

Write X = 2N. The two ranges meet at r = X^(999/2000), where r is the
smaller prime factor of 2q-1. For the upper range, the two-dimensional
Selberg sieve in the larger factor gives a normalized limsup at most
3/125, strictly below 1/40. The remaining range has budget 19/40.
-/

open Finset
open scoped Classical

namespace OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R2_H3_R1

/-- The smaller factor lies strictly between the cube-root and splitting cutoffs. -/
def H1 : Prop :=
  ∃ L : ℕ, ∀ N : ℕ, L ≤ N →
    let P := (Icc 1 (2 * N)).filter Nat.Prime
    let T := (P ×ˢ P).filter fun t =>
      2 * N < t.1 ^ 3 ∧ t.1 ≤ t.2 ∧ N ≤ t.1 * t.2 ∧ t.1 * t.2 < 2 * N ∧
      Nat.Prime ((t.1 * t.2 + 1) / 2)
    ((T.filter fun t => t.1 ^ 2000 < (2 * N) ^ 999).card : ℝ) <
      (19 : ℝ) / 40 * N / (Real.log N) ^ 2

/-- The larger values of the smaller factor, including the splitting cutoff. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ N : ℕ, L ≤ N →
    let P := (Icc 1 (2 * N)).filter Nat.Prime
    let T := (P ×ˢ P).filter fun t =>
      2 * N < t.1 ^ 3 ∧ t.1 ≤ t.2 ∧ N ≤ t.1 * t.2 ∧ t.1 * t.2 < 2 * N ∧
      Nat.Prime ((t.1 * t.2 + 1) / 2)
    ((T.filter fun t => (2 * N) ^ 999 ≤ t.1 ^ 2000).card : ℝ) ≤
      (1 : ℝ) / 40 * N / (Real.log N) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R2.H3 := by
  rintro ⟨L, hL⟩ ⟨U, hU⟩
  refine ⟨max L U, fun N hN => ?_⟩
  let P := (Icc 1 (2 * N)).filter Nat.Prime
  let T := (P ×ˢ P).filter fun t =>
    2 * N < t.1 ^ 3 ∧ t.1 ≤ t.2 ∧ N ≤ t.1 * t.2 ∧ t.1 * t.2 < 2 * N ∧
    Nat.Prime ((t.1 * t.2 + 1) / 2)
  let Q := (Icc ((N + 2) / 2) N).filter fun q =>
    Nat.Prime q ∧ ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧
      2 * N < r ^ 3 ∧ r ≤ s ∧ 2 * q - 1 = r * s
  have hcover : Q ⊆ T.image (fun t => (t.1 * t.2 + 1) / 2) := by
    intro q hq
    obtain ⟨hqI, hqp, r, s, hr, hs, hcube, hrs, hm⟩ := mem_filter.mp hq
    obtain ⟨hqlo, hqhi⟩ := mem_Icc.mp hqI
    have hqpos := hqp.pos
    have hprodLo : N ≤ r*s := by omega
    have hprodHi : r*s < 2*N := by omega
    have hrecover : (r*s+1)/2 = q := by omega
    have hsr : s ≤ r*s := Nat.le_mul_of_pos_left s hr.pos
    have hrP : r ∈ P := mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hr.pos, hrs.trans (hsr.trans hprodHi.le)⟩, hr⟩
    have hsP : s ∈ P := mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hs.pos, hsr.trans hprodHi.le⟩, hs⟩
    apply mem_image.mpr
    refine ⟨(r, s), mem_filter.mpr ⟨mem_product.mpr ⟨hrP, hsP⟩, ?_⟩, hrecover⟩
    exact ⟨hcube, hrs, hprodLo, hprodHi, hrecover.symm ▸ hqp⟩
  have hcard : (Q.card : ℝ) ≤ (T.card : ℝ) := by
    exact_mod_cast (card_le_card hcover).trans card_image_le
  let lo := T.filter fun t => t.1 ^ 2000 < (2*N) ^ 999
  let hi := T.filter fun t => (2*N) ^ 999 ≤ t.1 ^ 2000
  have hcomplement : T.filter (fun t => ¬ t.1 ^ 2000 < (2*N) ^ 999) = hi := by
    apply Finset.filter_congr
    intro t _
    exact Nat.not_lt
  have hsplit : (lo.card : ℝ) + (hi.card : ℝ) = (T.card : ℝ) := by
    have hs := T.card_filter_add_card_filter_not (fun t => t.1 ^ 2000 < (2*N) ^ 999)
    rw [hcomplement] at hs
    exact_mod_cast hs
  have hlo : (lo.card : ℝ) < (19 : ℝ)/40*N/(Real.log N)^2 :=
    hL N ((le_max_left L U).trans hN)
  have hhi : (hi.card : ℝ) ≤ (1 : ℝ)/40*N/(Real.log N)^2 :=
    hU N ((le_max_right L U).trans hN)
  change (Q.card : ℝ) < (1 : ℝ)/2*N/(Real.log N)^2
  calc
    (Q.card : ℝ) ≤ T.card := hcard
    _ = (lo.card : ℝ) + (hi.card : ℝ) := hsplit.symm
    _ < (19 : ℝ)/40*N/(Real.log N)^2 + (1 : ℝ)/40*N/(Real.log N)^2 :=
      add_lt_add_of_lt_of_le hlo hhi
    _ = _ := by ring

end OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R2_H3_R1
