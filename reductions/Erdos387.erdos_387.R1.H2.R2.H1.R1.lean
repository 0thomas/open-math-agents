import OMAReductions.R_Erdos387_erdos_387_R1_H2_R2

namespace OMA.R_Erdos387_erdos_387_R1_H2_R2_H1_R1

open Finset
open scoped Classical


/-- Combinatorial lower weights. The minorant is tested on arbitrary subsets
of primes, independently of the sequence being sifted. -/
def H1 : Prop := ∃ K : ℕ, ∀ k ≥ max 3 K, ∃ T : ℕ, ∀ t ≥ max k T,
  ∃ (D : Finset (Finset ℕ)) (w : Finset ℕ → ℝ),
    (∀ d ∈ D, d ⊆ ((Ioo k t).filter Nat.Prime) ∧ (∏ p ∈ d, p) ≤ (t ^ (100 * k ^ 100) : ℕ)) ∧
    (∑ d ∈ D, |w d|) ≤ ((t ^ (100 * k ^ 100) : ℕ) : ℝ) ∧
    (∀ A ⊆ ((Ioo k t).filter Nat.Prime), (∑ d ∈ D, if d ⊆ A then w d else 0) ≤
      if A = ∅ then 1 else 0) ∧
    3 / 4 * (∏ p ∈ ((Ioo k t).filter Nat.Prime), (1 - (k : ℝ) / p)) ≤ ∑ d ∈ D, w d * (∏ p ∈ d, (k : ℝ) / p)

/-- CRT discrepancy for simultaneous falling factorial divisibilities.
There are k choices of residue at each prime. -/
def H2 : Prop := ∀ (k t X M a : ℕ), 3 ≤ k → k ≤ t → k ≤ X → 0 < M →
  (∀ p ∈ ((Ioo k t).filter Nat.Prime), ¬ p ∣ M) → ∀ d ⊆ ((Ioo k t).filter Nat.Prime),
  let F := (Ioc X (2 * X)).filter (fun n => n ≡ a [MOD M])
  |(((F.filter (fun n => d ⊆ (((Ioo k t).filter Nat.Prime).filter (fun p => p ∣ n.descFactorial k)))).card : ℝ) -
    (X : ℝ) / M * (∏ p ∈ d, (k : ℝ) / p))| ≤ ((∏ p ∈ d, p : ℕ) : ℝ)

/-- Elementary telescoping bound obtained by including composite factors too. -/
def H3 : Prop := ∀ k t : ℕ, 3 ≤ k → k ≤ t → 1 ≤ (t : ℝ) ^ k * (∏ p ∈ ((Ioo k t).filter Nat.Prime), (1 - (k : ℝ) / p))

lemma transfer (F : Finset ℕ) (D : Finset (Finset ℕ)) (w r : Finset ℕ → ℝ)
    (A : ℕ → Finset ℕ) (Y E R : ℝ) (hy : 0 ≤ Y) (hr : 0 ≤ R)
    (hw : ∑ d ∈ D, |w d| ≤ R)
    (hm : ∀ n ∈ F, (∑ d ∈ D, if d ⊆ A n then w d else 0) ≤
      if A n = ∅ then 1 else 0)
    (he : 3 / 4 * E ≤ ∑ d ∈ D, w d * r d)
    (hc : ∀ d ∈ D, |((F.filter (fun n => d ⊆ A n)).card : ℝ) - Y * r d| ≤ R)
    (hb : 4 * R ^ 2 ≤ Y * E) :
    Y * E / 2 ≤ ((F.filter (fun n => A n = ∅)).card : ℝ) := by
  calc
    _ ≤ Y * (∑ d ∈ D, w d * r d) - (∑ d ∈ D, |w d|) * R := by
      nlinarith [mul_le_mul_of_nonneg_left he hy, mul_le_mul_of_nonneg_right hw hr]
    _ ≤ ∑ d ∈ D, ∑ n ∈ F, if d ⊆ A n then w d else 0 := by
      rw [mul_sum, sum_mul, ← sum_sub_distrib]
      refine sum_le_sum fun d hd => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have h := mul_le_mul_of_nonneg_left (hc d hd) (abs_nonneg (w d))
      rw [← abs_mul] at h
      linarith [(abs_le.mp h).1]
    _ ≤ ∑ n ∈ F, if A n = ∅ then (1 : ℝ) else 0 := by
      rw [sum_comm]
      exact sum_le_sum hm
    _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem main : H1 → H2 → H3 → OMA.R_Erdos387_erdos_387_R1_H2_R2.H1 := by
  rintro ⟨K, weights⟩ count lower B _
  refine ⟨K, ?_⟩
  intro k hk a g M _ _ small
  obtain ⟨T, ht⟩ := weights k hk
  refine ⟨max T (4 * M), ?_⟩
  intro t h X L S
  have hk3 : 3 ≤ k := (le_max_left _ _).trans hk
  have hkt : k ≤ t := by omega
  have hm : 0 < M := by
    unfold M
    exact prod_pos fun p hp => pow_pos (mem_filter.mp hp).2.pos _
  have hkpow : k ≤ k ^ 100 := Nat.le_self_pow (by decide) k
  have hx : k ≤ X := hkt.trans (Nat.le_self_pow (by omega) t)
  let P := (Ioo k t).filter Nat.Prime
  have cop : ∀ p ∈ P, ¬ p ∣ M := by
    intro p hp hd
    obtain ⟨hi,hp'⟩ := mem_filter.mp hp
    obtain ⟨q,hq,hdiv⟩ := ((hp'.prime.dvd_finsetProd_iff (fun q => q ^ (Nat.log q k + 1))).mp hd)
    have eq := (Nat.prime_dvd_prime_iff_eq hp' (mem_filter.mp hq).2).mp
      (hp'.dvd_of_dvd_pow hdiv)
    have := mem_range.mp (mem_filter.mp hq).1
    have := (mem_Ioo.mp hi).1
    omega
  obtain ⟨D,w,hd,hw,hmin,he⟩ := ht t (by omega)
  let F := (Ioc X (2 * X)).filter (fun n => n ≡ a [MOD M])
  let A := fun n : ℕ => P.filter (fun p => p ∣ n.descFactorial k)
  let E := ∏ p ∈ P, (1 - (k : ℝ) / p)
  let R : ℝ := ↑(t ^ (100 * k ^ 100) : ℕ)
  have budget : 4 * R ^ 2 ≤ (X : ℝ) / M * E := by
    have base : 1 ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
    have hM : 4 * (M : ℝ) ≤ t := by exact_mod_cast (show 4 * M ≤ t by omega)
    have bound : 4 * (M : ℝ) * R ^ 2 * (t : ℝ) ^ k ≤ X := by
      refine le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hM (sq_nonneg R)) (by positivity)) ?_
      unfold R X
      push_cast
      rw [← pow_mul, ← pow_succ', ← pow_add]
      exact pow_le_pow_right₀ base (by omega)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < M)]
    have el := lower k t hk3 hkt
    change 1 ≤ (t : ℝ) ^ k * E at el
    have ep : 0 ≤ E := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (t : ℝ)^k * E)
      (by positivity)
    linarith [mul_le_mul_of_nonneg_right bound ep,
      mul_le_mul_of_nonneg_left el (show 0 ≤ 4 * (M : ℝ) * R ^ 2 by positivity)]
  have result := transfer F D w (fun d => ∏ p ∈ d, (k : ℝ) / p) A
    ((X : ℝ) / M) E R (by positivity) (by positivity) hw
    (fun n _ => hmin (A n) (filter_subset _ _)) he
    (fun d hD => (count k t X M a hk3 hkt hx hm cop d (hd d hD).1).trans
      (Nat.cast_le.mpr (hd d hD).2)) budget
  refine result.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro n hn
  obtain ⟨hf,ha⟩ := mem_filter.mp hn
  obtain ⟨hi,hmod⟩ := mem_filter.mp hf
  refine mem_filter.mpr ⟨hi,hmod,?_⟩
  intro p hp hdv
  by_contra! hpt
  have hkp : k < p := by
    by_contra! hpk
    exact (small n (hx.trans_lt (mem_Ioc.mp hi).1) hmod).2 p hp hpk hdv
  have hmem : p ∈ A n := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioo.mpr ⟨hkp,hpt⟩,hp⟩,
    by rw [Nat.descFactorial_eq_factorial_mul_choose]; exact dvd_mul_of_dvd_right hdv _⟩
  rw [ha] at hmem
  exact notMem_empty _ hmem

end OMA.R_Erdos387_erdos_387_R1_H2_R2_H1_R1
