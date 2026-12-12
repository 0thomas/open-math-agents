import OMAReductions.R_Erdos124_erdos124_ne_zero_R3

/-!
An interval in a finite prefix can be propagated by adjoining powers in
increasing order. The numerical condition only involves the total weight
below each later power and the two margins lost at the ends of the prefix.
Labels distinguish equal powers. The open certificate H1 needs only one
finite interval per instance. H2, the propagation principle, is proved here.
-/

namespace OMA.R_Erdos124_erdos124_ne_zero_R3_H1_R1

open Finset Filter
open scoped Pointwise

/-- Find a finite interval and bound subsequent weights using only prefix totals. -/
def H1 : Prop :=
  let weight (p : ℕ × ℕ) : ℕ := p.1 ^ p.2
  let pool (D : Finset ℕ) (k x : ℕ) : Finset (ℕ × ℕ) :=
    (D ×ˢ range x).filter fun p => k ≤ p.2 ∧ weight p < x
  let Covers (s : Finset (ℕ × ℕ)) (a b : ℕ) : Prop :=
    ∀ n : ℕ, a ≤ n → n ≤ b → ∃ t ⊆ s, ∑ p ∈ t, weight p = n
  ∀ (D : Finset ℕ) (k : ℕ), (∀ d ∈ D, 3 ≤ d) →
    1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹ → 1 ≤ k → D.gcd id = 1 →
    ∃ T a L : ℕ, Covers (pool D k T) a (a + L) ∧
      ∀ d ∈ D, ∀ j : ℕ, k ≤ j → T ≤ d ^ j →
        d ^ j ≤ L + 1 + ∑ p ∈ pool D k (d ^ j) \ pool D k T, weight p

/-- A finite version of Brown's criterion with an initial interval. -/
def H2 : Prop :=
  let weight (p : ℕ × ℕ) : ℕ := p.1 ^ p.2
  let Covers (s : Finset (ℕ × ℕ)) (a b : ℕ) : Prop :=
    ∀ n : ℕ, a ≤ n → n ≤ b → ∃ t ⊆ s, ∑ p ∈ t, weight p = n
  ∀ (s r : Finset (ℕ × ℕ)) (a L : ℕ), Disjoint s r → Covers s a (a + L) →
    (∀ p ∈ r, weight p ≤ L + 1 + ∑ q ∈ r.filter (fun q => weight q < weight p), weight q) →
    Covers (s ∪ r) a (a + L + ∑ p ∈ r, weight p)

theorem propagate : H2 := by
  unfold H2
  intro weight Covers s r a L
  induction r using induction_on_max_value weight with
  | empty => simp
  | insert p r hp hmax ih =>
    intro hd hc hb
    have hdr : Disjoint s r := hd.mono_right (subset_insert _ _)
    have prev := ih hdr hc (by
      intro q hq
      have h := hb q (mem_insert_of_mem hq)
      rwa [filter_insert, if_neg (not_lt.mpr (hmax q hq))] at h)
    have bound := hb p (mem_insert_self p r)
    rw [filter_insert, if_neg (lt_irrefl _)] at bound
    have sub : ∑ q ∈ r.filter (fun q => weight q < weight p), weight q ≤
        ∑ q ∈ r, weight q := sum_le_sum_of_subset (filter_subset _ _)
    intro n hn hu
    rw [sum_insert hp] at hu
    rw [Finset.union_insert]
    by_cases h : n ≤ a + L + ∑ q ∈ r, weight q
    · obtain ⟨t, ht, he⟩ := prev n hn h
      exact ⟨t, ht.trans (subset_insert _ _), he⟩
    obtain ⟨t, ht, he⟩ := prev (n - weight p) (by omega) (by omega)
    have hpt : p ∉ t := by
      intro hm
      rcases mem_union.mp (ht hm) with hs | hr
      · exact Finset.disjoint_left.mp hd hs (mem_insert_self _ _)
      · exact hp hr
    refine ⟨insert p t, insert_subset_insert _ ht, ?_⟩
    rw [sum_insert hpt, he]
    omega

lemma pool_mono (D : Finset ℕ) (k x y : ℕ) (h : x ≤ y) :
  let weight (p : ℕ × ℕ) : ℕ := p.1 ^ p.2
  let pool (D : Finset ℕ) (k x : ℕ) : Finset (ℕ × ℕ) :=
    (D ×ˢ range x).filter fun p => k ≤ p.2 ∧ weight p < x
  pool D k x ⊆ pool D k y := by
  intro weight pool p hp
  simp only [pool, mem_filter, mem_product, mem_range] at hp ⊢
  exact ⟨⟨hp.1.1, hp.1.2.trans_le h⟩, hp.2.1, hp.2.2.trans_le h⟩

theorem main : H1 → H2 → OMA.R_Erdos124_erdos124_ne_zero_R3.H1 := by
  intro cert extend D k hD hsum hk _ hg
  let weight (p : ℕ × ℕ) : ℕ := p.1 ^ p.2
  let pool (D : Finset ℕ) (k x : ℕ) : Finset (ℕ × ℕ) :=
    (D ×ˢ range x).filter fun p => k ≤ p.2 ∧ weight p < x
  let Covers (s : Finset (ℕ × ℕ)) (a b : ℕ) : Prop :=
    ∀ n : ℕ, a ≤ n → n ≤ b → ∃ t ⊆ s, ∑ p ∈ t, weight p = n
  obtain ⟨T, a, L, hc, hb⟩ := cert D k hD hsum hk hg
  obtain ⟨d, hd⟩ : D.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hsum
    norm_num at hsum
  refine eventually_atTop.2 ⟨a, ?_⟩
  intro n hn
  let j := n + k + T
  have hj : j < d ^ j := Nat.lt_pow_self (by have := hD d hd; omega)
  let X := d ^ j + 1
  let r := pool D k X \ pool D k T
  have big : (d,j) ∈ r := by
    simp only [r, pool, Finset.mem_sdiff, mem_filter, mem_product, mem_range, weight, X]
    exact ⟨⟨⟨hd, by omega⟩, by unfold j; omega, by omega⟩, by
      intro h; have := h.1.2; unfold j at this; omega⟩
  have total : weight (d,j) ≤ ∑ p ∈ r, weight p :=
    single_le_sum (f := weight) (fun _ _ => Nat.zero_le _) big
  change d ^ j ≤ _ at total
  have cov : Covers (pool D k T ∪ r) a (a + L + ∑ p ∈ r, weight p) := by
    apply extend _ _ _ _ (Finset.disjoint_left.mpr (fun _ hs hr => (Finset.mem_sdiff.mp hr).2 hs)) hc
    intro p hp
    obtain ⟨hx, ht⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hm, hpk, hpx⟩ := mem_filter.mp hx
    have hpd := (mem_product.mp hm).1
    have hpt : T ≤ weight p := by
      by_contra! h
      have he : p.2 < p.1 ^ p.2 := Nat.lt_pow_self (by have := hD _ hpd; omega)
      exact ht (mem_filter.mpr ⟨mem_product.mpr ⟨hpd, mem_range.mpr
        (he.trans h)⟩, hpk, h⟩)
    refine (hb _ hpd _ hpk hpt).trans (Nat.add_le_add_left ?_ _)
    apply sum_le_sum_of_subset
    intro q hq
    obtain ⟨hmq, hnq⟩ := Finset.mem_sdiff.mp hq
    exact mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨pool_mono D k _ X hpx.le hmq, hnq⟩,
      (mem_filter.mp hmq).2.2⟩
  obtain ⟨t, ht, he⟩ := cov n hn (by omega)
  have valid : ∀ p ∈ t, p.1 ∈ D ∧ k ≤ p.2 := by
    intro p hp
    have h : p ∈ pool D k X := by
      rcases mem_union.mp (ht hp) with h | h
      · exact pool_mono D k T X (by unfold X; omega) h
      · exact (Finset.mem_sdiff.mp h).1
    exact ⟨(mem_product.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2.1⟩
  let g := fun d : ℕ => (t.filter (fun p => p.1 = d)).image Prod.snd
  have eq : ∑ d ∈ D, ∑ i ∈ g d, d ^ i = n := by
    rw [← he, ← sum_fiberwise_of_maps_to (fun p hp => (valid p hp).1) weight]
    apply sum_congr rfl
    intro e _
    unfold g
    rw [sum_image]
    · apply sum_congr rfl
      intro p hp
      unfold weight
      rw [(mem_filter.mp hp).2]
    · intro p hp q hq hpq
      exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) hpq
  rw [← eq]
  apply OMA.R_Erdos124_erdos124_ne_zero_R3.sum_mem_level
  intro e _ i hi
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
  exact (valid p (mem_filter.mp hp).1).2

end OMA.R_Erdos124_erdos124_ne_zero_R3_H1_R1
