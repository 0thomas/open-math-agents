import OMAReductions.R_Erdos387_erdos_387_R1_H2_R2

namespace OMA.R_Erdos387_erdos_387_R1_H2_R2_H4_R1
open Finset
open scoped Classical

/-- Rough tuples in a fixed multiplicative shell. For fixed k one expects
O(k,B; 1/log t) by summing the largest coordinate last. -/
def H1 : Prop := ∀ B k : ℕ, 3 ≤ B → 3 ≤ k → ∃ t0 : ℕ, ∀ t ≥ t0,
    let X := t ^ (600 * k ^ 100)
    let A := (Fintype.piFinset (fun _ : Fin k => Icc 1 (t ^ (202 * k ^ 100)))).filter
      (fun u => X < B * (∏ i, u i) ∧ (∏ i, u i) ≤ 2 * X ∧
        ∀ i, ∀ p : ℕ, p.Prime → p ∣ u i → t ≤ p)
    (∑ u ∈ A, (1 : ℝ) / (∏ i, u i : ℕ)) < 1 / 32

/-- Upper sieve weights for k forbidden residues per prime. -/
def H2 : Prop := ∀ k : ℕ, 3 ≤ k → ∃ t0 : ℕ, ∀ t ≥ t0,
    let P := ∏ p ∈ (Ioo k t).filter Nat.Prime, p
    let D := (Icc 1 (t ^ (100 * k ^ 3))).filter (fun d => d ∣ P)
    let ρ := fun d : ℕ => ∏ p ∈ d.primeFactors, (k : ℝ) / p
    let E := ∏ p ∈ (Ioo k t).filter Nat.Prime, (1 - (k : ℝ) / p)
    ∃ w : ℕ → ℝ, (∀ d ∈ D, |w d| ≤ 1) ∧
      (∀ m : ℕ, (if ∀ p : ℕ, p.Prime → p ∣ m → t ≤ p then (1 : ℝ) else 0) ≤
        ∑ d ∈ D, if d ∣ m then w d else 0) ∧
      (∑ d ∈ D, w d * ρ d) ≤ 2 * E

/-- Unsifted distribution in auxiliary moduli. Cancellation over the separated
allocations occurs inside each absolute value. -/
def H3 : Prop := ∀ B : ℕ, 3 ≤ B → ∃ K : ℕ, ∀ k ≥ max 3 K, ∀ a : ℕ, ∀ g : Fin k → ℕ,
  let M := ∏ p ∈ (range (k + 1)).filter Nat.Prime, p ^ (Nat.log p k + 1)
  (∀ i, B ≤ g i) → (∏ i, g i) = k.factorial → (∀ n > k, n ≡ a [MOD M] →
    (∀ i : Fin k, g i ∣ n - i) ∧ ∀ p : ℕ, p.Prime → p ≤ k → ¬ p ∣ n.choose k) →
  ∃ t0 : ℕ, ∀ t ≥ max (max (2 * B) k) t0,
    let X := t ^ (600 * k ^ 100)
    let A := (Fintype.piFinset (fun _ : Fin k => Icc 1 (t ^ (202 * k ^ 100)))).filter
      (fun u => X < B * (∏ i, u i) ∧ (∏ i, u i) ≤ 2 * X ∧
        ∀ i, ∀ p : ℕ, p.Prime → p ∣ u i → t ≤ p)
    let C := A.filter (fun u => ∃ f q : Fin k → ℕ,
      (∀ i, u i = f i * q i ∧ f i ≤ (t ^ 600) ^ 3 ∧
        (q i = 1 ∨ (q i).Prime ∧ t ^ 600 < q i)) ∧
      ∃ i j : Fin k, i ≠ j ∧ (q i).Prime ∧ t ^ (300 * k ^ 99) < q j ∧
        t ^ (300 * k ^ 99 + 600 * k ^ 96) < q i ∧ q i ≤ t ^ (202 * k ^ 100) ∧
        t ^ (396 * k ^ 100) < ∏ l ∈ univ.erase i, (f l * q l) ∧
        ∀ l, l ≠ i → t ^ (600 * k ^ 96) * q l ≤ q i)
    let T := fun u : Fin k → ℕ => (Ioc X (2 * X)).filter (fun n =>
      n ≡ a [MOD M] ∧ ∀ i, u i ∣ n - i)
    let P := ∏ p ∈ (Ioo k t).filter Nat.Prime, p
    let D := (Icc 1 (t ^ (100 * k ^ 3))).filter (fun d => d ∣ P)
    let ρ := fun d : ℕ => ∏ p ∈ d.primeFactors, (k : ℝ) / p
    let E := ∏ p ∈ (Ioo k t).filter Nat.Prime, (1 - (k : ℝ) / p)
    (∑ d ∈ D, |(∑ u ∈ C, (((T u).filter (fun n => d ∣ n.choose k)).card : ℝ)) -
      (X : ℝ) / M * (∑ u ∈ C, (1 : ℝ) / (∏ i, u i : ℕ)) * ρ d|) ≤
      (X : ℝ) / M * E / 16

theorem main : H1 → H2 → H3 → OMA.R_Erdos387_erdos_387_R1_H2_R2.H4 := by
  intro h1 h2 h3 B hB
  obtain ⟨K,hK⟩ := h3 B hB
  refine ⟨K, ?_⟩
  intro k hk a g M hg hp ha
  have hk3 := (le_max_left 3 K).trans hk
  obtain ⟨r,hr⟩ := h1 B k hB hk3
  obtain ⟨s,hs⟩ := h2 k hk3
  obtain ⟨v,hv⟩ := hK k hk a g hg hp ha
  refine ⟨max v (max r s), ?_⟩
  intro t ht X L S
  have ht' : max (2 * B) k ≤ t := by omega
  specialize hr t (by omega)
  obtain ⟨w,hw,hm,he⟩ := hs t (by omega)
  specialize hv t (by omega)
  let A := (Fintype.piFinset (fun _ : Fin k => Icc 1 (t ^ (202 * k ^ 100)))).filter
    (fun u => X < B * (∏ i, u i) ∧ (∏ i, u i) ≤ 2 * X ∧
      ∀ i, ∀ p : ℕ, p.Prime → p ∣ u i → t ≤ p)
  let C := A.filter (fun u => ∃ f q : Fin k → ℕ,
    (∀ i, u i = f i * q i ∧ f i ≤ (t ^ 600) ^ 3 ∧
      (q i = 1 ∨ (q i).Prime ∧ t ^ 600 < q i)) ∧
    ∃ i j : Fin k, i ≠ j ∧ (q i).Prime ∧ t ^ (300 * k ^ 99) < q j ∧
      t ^ (300 * k ^ 99 + 600 * k ^ 96) < q i ∧ q i ≤ t ^ (202 * k ^ 100) ∧
      t ^ (396 * k ^ 100) < ∏ l ∈ univ.erase i, (f l * q l) ∧
      ∀ l, l ≠ i → t ^ (600 * k ^ 96) * q l ≤ q i)
  let T := fun u : Fin k → ℕ => (Ioc X (2 * X)).filter (fun n =>
    n ≡ a [MOD M] ∧ ∀ i, u i ∣ n - i)
  let P := ∏ p ∈ (Ioo k t).filter Nat.Prime, p
  let D := (Icc 1 (t ^ (100 * k ^ 3))).filter (fun d => d ∣ P)
  let ρ := fun d : ℕ => ∏ p ∈ d.primeFactors, (k : ℝ) / p
  let E := ∏ p ∈ (Ioo k t).filter Nat.Prime, (1 - (k : ℝ) / p)
  let R := fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n.choose k → t ≤ p
  let N := fun d : ℕ => ∑ u ∈ C, (((T u).filter (fun n => d ∣ n.choose k)).card : ℝ)
  let F := ∑ u ∈ C, (1 : ℝ) / (∏ i, u i : ℕ)
  let Y := (X : ℝ) / M * F
  change (∑ d ∈ D, |N d - Y * ρ d|) ≤ L / 16 at hv
  change (∑ d ∈ D, w d * ρ d) ≤ 2 * E at he
  refine lt_of_le_of_lt (b := ((C.biUnion fun u => (T u).filter R).card : ℝ)) ?_ ?_
  · apply Nat.cast_le.mpr
    apply card_le_card
    intro n hn
    obtain ⟨hsn,f,q,hfq,hlo,hhi,hsep⟩ := mem_filter.mp hn
    obtain ⟨hnI,hnM,hnR⟩ := mem_filter.mp hsn
    obtain ⟨hx,h2x⟩ := mem_Ioc.mp hnI
    have hnk : k < n := lt_trans (OMA.R_Erdos387_erdos_387_R1_H2_R2.k_lt_X hB hk3 ht') hx
    have hd := (ha n hnk hnM).1
    let u := fun i => f i * q i
    have hpos (i : Fin k) : 0 < u i := by
      by_contra! hz
      have hz' : u i = 0 := by omega
      change n < B * ∏ l, u l at hlo
      rw [prod_eq_zero (mem_univ i) hz', mul_zero] at hlo
      omega
    apply mem_biUnion.mpr
    refine ⟨u, mem_filter.mpr ⟨?_, f,q,fun i => ⟨rfl,(hfq i).2.2⟩, hsep⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨hnI, hnM, fun i =>
        dvd_trans (hfq i).1 (Nat.div_dvd_of_dvd (hd i))⟩, hnR⟩⟩
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i =>
      mem_Icc.mpr ⟨hpos i, (hfq i).2.1⟩), hx.trans hlo, hhi.trans h2x, ?_⟩
    intro i p hpr hpu
    apply hnR p hpr
    rw [OMA.R_Erdos387_erdos_387_R1.cofactorization n k g hp hd]
    exact dvd_trans (dvd_trans hpu (hfq i).1) (dvd_prod_of_mem _ (mem_univ i))
  have hmajor (u : Fin k → ℕ) :
      (((T u).filter R).card : ℝ) ≤ ∑ d ∈ D, w d *
        (((T u).filter (fun n => d ∣ n.choose k)).card : ℝ) := by
    simp only [← sum_boole, mul_sum, mul_ite, mul_one, mul_zero]
    rw [sum_comm (s := D)]
    exact sum_le_sum fun n _ => hm (n.choose k)
  have hF : F < 1 / 32 :=
    lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => by positivity)) hr
  have hL : 0 < L := OMA.R_Erdos387_erdos_387_R1_H2_R2.euler_prod_pos hB ht'
  have hY : 0 ≤ Y := by unfold Y F; positivity
  calc
    _ ≤ ∑ u ∈ C, (((T u).filter R).card : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := C) (t := fun u => (T u).filter R))
    _ ≤ ∑ u ∈ C, ∑ d ∈ D, w d *
        (((T u).filter (fun n => d ∣ n.choose k)).card : ℝ) :=
      sum_le_sum fun u _ => hmajor u
    _ = ∑ d ∈ D, w d * N d := by rw [sum_comm]; simp only [N, mul_sum]
    _ ≤ ∑ d ∈ D, (Y * (w d * ρ d) + |N d - Y * ρ d|) := by
      apply sum_le_sum
      intro d hd
      have h := (le_abs_self (w d * (N d - Y * ρ d))).trans
        (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hw d hd) :
          |w d * (N d - Y * ρ d)| ≤ |N d - Y * ρ d|)
      linarith
    _ ≤ Y * (2 * E) + L / 16 := by
      rw [sum_add_distrib, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left he hY) hv
    _ = L * (2 * F) + L / 16 := by
      change (X : ℝ) / M * F * (2 * E) + L / 16 = (X : ℝ) / M * E * (2 * F) + L / 16
      ring
    _ < L / 8 := by nlinarith [mul_lt_mul_of_pos_left hF hL]

end OMA.R_Erdos387_erdos_387_R1_H2_R2_H4_R1
