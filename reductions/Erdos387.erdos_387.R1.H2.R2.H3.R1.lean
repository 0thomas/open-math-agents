import OMAReductions.R_Erdos387_erdos_387_R1_H2_R2

namespace OMA.R_Erdos387_erdos_387_R1_H2_R2_H3_R1

open Finset
open scoped Classical

/-- A purely multiplicative shell estimate. For fixed dimension and polynomial
scale, one coordinate must be large. Its rough harmonic mass in a fixed
ratio interval saves a logarithm, while the other coordinates have bounded
rough harmonic mass. -/
def H1 : Prop := ∀ B k d : ℕ, 3 ≤ B → 3 ≤ k → 0 < d →
  ∃ t₀ : ℕ, ∀ t ≥ t₀,
    let X := t ^ d
    let A := (Fintype.piFinset (fun _ : Fin k => Icc 1 (2 * X))).filter
      (fun u => X < B * (∏ i, u i) ∧ (∏ i, u i) ≤ 2 * X ∧
        ∀ p : ℕ, p.Prime → p ∣ (∏ i, u i) → t ≤ p)
    (∑ u ∈ A, (1 : ℝ) / ↑(∏ i, u i)) < 1 / 32

/-- Signed upper discrepancy for the two types of moduli together.
The summands count full interval congruence classes, with no window
depending on n and no factorial allocation g. Cancellation is allowed
across moduli. -/
def H2 : Prop := ∀ B : ℕ, 3 ≤ B → ∃ K : ℕ, ∀ k ≥ max 3 K, ∀ a : ℕ,
  ∃ t₀ : ℕ, ∀ t ≥ max (max (2 * B) k) t₀,
    let M := ∏ p ∈ (range (k + 1)).filter Nat.Prime, p ^ (Nat.log p k + 1)
    let X := t ^ (600 * k ^ 100)
    let L : ℝ := (X : ℝ) / (M : ℝ) * ∏ p ∈ (Ioo k t).filter Nat.Prime, (1 - (k : ℝ) / p)
    let S := (Ioc X (2 * X)).filter (fun n => n ≡ a [MOD M] ∧
      ∀ p : ℕ, p.Prime → p ∣ n.choose k → t ≤ p)
    let A := (Fintype.piFinset (fun _ : Fin k => Icc 1 (2 * X))).filter
      (fun u => X < B * (∏ i, u i) ∧ (∏ i, u i) ≤ 2 * X ∧
        ∀ p : ℕ, p.Prime → p ∣ (∏ i, u i) → t ≤ p)
    let D := A.filter (fun u =>
      ((∀ i, u i ≤ t ^ (303 * k ^ 100)) ∧ (∃ i, t ^ (202 * k ^ 100) < u i)) ∨
      ((∀ i, u i ≤ t ^ (202 * k ^ 100)) ∧
        (∃ i r s, u i = r * s ∧ t ^ 600 < r ∧ t ^ 600 < s)))
    (∑ u ∈ D, (((S.filter (fun n => ∀ i : Fin k, u i ∣ n - i)).card : ℝ) -
      L * (1 / ↑(∏ i, u i)))) < L / 32

theorem main : H1 → H2 → OMA.R_Erdos387_erdos_387_R1_H2_R2.H3 := by
  intro mass disc B hB
  obtain ⟨K, hK⟩ := disc B hB
  refine ⟨K, ?_⟩
  intro k hk a g M hg hprod hprog
  have hk3 := (le_max_left 3 K).trans hk
  obtain ⟨t₁, h₁⟩ := mass B k (600 * k ^ 100) hB hk3 (by positivity)
  obtain ⟨t₂, h₂⟩ := hK k hk a
  refine ⟨max t₁ t₂, ?_⟩
  intro t ht X L S
  obtain ⟨htB, ht₀⟩ := max_le_iff.mp ht
  obtain ⟨ht₁, ht₂⟩ := max_le_iff.mp ht₀
  specialize h₁ t ht₁
  specialize h₂ t (max_le htB ht₂)
  let A := (Fintype.piFinset (fun _ : Fin k => Icc 1 (2 * X))).filter
    (fun u => X < B * (∏ i, u i) ∧ (∏ i, u i) ≤ 2 * X ∧
      ∀ p : ℕ, p.Prime → p ∣ (∏ i, u i) → t ≤ p)
  let R := fun u : Fin k → ℕ =>
    ((∀ i, u i ≤ t ^ (303 * k ^ 100)) ∧ (∃ i, t ^ (202 * k ^ 100) < u i)) ∨
    ((∀ i, u i ≤ t ^ (202 * k ^ 100)) ∧
      (∃ i r s, u i = r * s ∧ t ^ 600 < r ∧ t ^ 600 < s))
  let D := A.filter R
  let C := fun u : Fin k → ℕ => S.filter (fun n => ∀ i : Fin k, u i ∣ n - i)
  let w := fun u : Fin k → ℕ => (1 : ℝ) / ↑(∏ i, u i)
  change (∑ u ∈ A, w u) < 1 / 32 at h₁
  change (∑ u ∈ D, (((C u).card : ℝ) - L * w u)) < L / 32 at h₂
  rw [sum_sub_distrib, ← mul_sum] at h₂
  have hw : (∑ u ∈ D, w u) ≤ 1 / 32 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset R A)
      (fun u _ _ => by unfold w; positivity)).trans h₁.le
  have hL : 0 ≤ L := by
    apply mul_nonneg (by positivity)
    apply prod_nonneg
    intro p hp
    have hkp := (mem_Ioo.mp (mem_filter.mp hp).1).1
    exact sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast hkp.le) (by positivity))
  have bound : ((D.biUnion C).card : ℝ) < L / 16 := by
    have hc : ((D.biUnion C).card : ℝ) ≤ ∑ u ∈ D, ((C u).card : ℝ) := by
      exact_mod_cast card_biUnion_le
    linarith [mul_le_mul_of_nonneg_left hw hL]
  have cover (n : ℕ) (hn : n ∈ S) (u : Fin k → ℕ)
      (hu : ∀ i : Fin k, u i ∣ (n - i) / g i)
      (lo : n < B * (∏ i, u i)) (hi : (∏ i, u i) ≤ n) (hr : R u) :
      n ∈ D.biUnion C := by
    obtain ⟨hnI, hnM, rough⟩ := mem_filter.mp hn
    obtain ⟨hx, h2x⟩ := mem_Ioc.mp hnI
    have hkn := (R_Erdos387_erdos_387_R1_H2_R2.k_lt_X hB hk3 htB).trans hx
    have hd := (hprog n hkn hnM).1
    have dvd (i : Fin k) : u i ∣ n - i :=
      (hu i).trans (Nat.div_dvd_of_dvd (hd i))
    refine mem_biUnion.mpr ⟨u, mem_filter.mpr ⟨?_, hr⟩, mem_filter.mpr ⟨hn, dvd⟩⟩
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, hx.trans lo, hi.trans h2x, ?_⟩
    · intro i
      have hp : 0 < n - i.val := Nat.sub_pos_of_lt (i.isLt.trans hkn)
      exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (dvd i) hp,
        (Nat.le_of_dvd hp (dvd i)).trans ((Nat.sub_le _ _).trans h2x)⟩
    · intro p hp hpu
      apply rough p hp
      rw [R_Erdos387_erdos_387_R1.cofactorization n k g hprod hd]
      exact hpu.trans (prod_dvd_prod_of_dvd _ _ fun i _ => hu i)
  constructor
  · apply lt_of_le_of_lt _ bound
    apply Nat.cast_le.mpr
    apply card_le_card
    intro n hn
    obtain ⟨hs, u, hu, lo, hi, hr⟩ := mem_filter.mp hn
    exact cover n hs u hu lo hi (.inl hr)
  · apply lt_of_le_of_lt _ (show ((D.biUnion C).card : ℝ) < L / 8 by linarith)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro n hn
    obtain ⟨hs, u, hu, lo, hi, hr⟩ := mem_filter.mp hn
    exact cover n hs u hu lo hi (.inr hr)

end OMA.R_Erdos387_erdos_387_R1_H2_R2_H3_R1
