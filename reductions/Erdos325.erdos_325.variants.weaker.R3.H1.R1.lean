import OMAReductions.R_Erdos325_erdos_325_variants_weaker_R3

/-!
# Removing one difference at a time

Let D consist of the distinct nonzero signed differences of two k-th powers in the box.
A disjoint collision gives three elements of D with sum zero.

* H1 controls the cost of passing from values back to representations. For a fixed
  positive difference d, the gap between the two bases divides d and determines the
  bases by strict convexity (the parent's fiber_unique). Negative d follows by swapping.
* H2 asks for just one element with few partners in each large subset S of D.
  All multiplicities are discarded. Sets of size at most B^(3/2) need no estimate.

Deleting the element furnished by H2 destroys at most three times its number of
partners in ordered zero-sum triples. Iterating costs a harmonic factor, which is
absorbed together with the three representation bounds into the exponent.
-/

namespace OMA.R_Erdos325_erdos_325_variants_weaker_R3_H1_R1

open Finset

/-- Uniform subpolynomial multiplicity of one nonzero difference. -/
def H1 : Prop :=
  ∀ δ > (0 : ℝ), ∀ k : ℕ, 3 ≤ k → k < 26 → ∃ A : ℝ, 0 ≤ A ∧
    ∀ B : ℕ, 1 ≤ B → ∀ d : ℤ, d ≠ 0 →
      (((Icc 1 B ×ˢ Icc 1 B).filter fun p : ℕ × ℕ =>
        (p.1 : ℤ) ^ k - (p.2 : ℤ) ^ k = d).card : ℝ) ≤ A * (B : ℝ) ^ δ

/-- A low-degree element in each large subset of the difference set. -/
def H2 : Prop :=
  ∀ δ > (0 : ℝ), ∀ k : ℕ, 3 ≤ k → k < 26 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ B : ℕ, 1 ≤ B →
      let D := ((Icc 1 B ×ˢ Icc 1 B).image fun p : ℕ × ℕ =>
        (p.1 : ℤ) ^ k - (p.2 : ℤ) ^ k).erase 0
      ∀ S : Finset ℤ, S ⊆ D → B ^ 3 < S.card ^ 2 →
        ∃ d ∈ S, (S.card : ℝ) * ((S.filter fun e => -d - e ∈ S).card : ℝ) ≤
          C * (B : ℝ) ^ (3 + δ)

/-- Encode a zero-sum triple by its first two entries. The removed element
can occur in any of the three positions, including more than one at once. -/
lemma erase_bound (S : Finset ℤ) (d : ℤ) :
    let T := fun U : Finset ℤ => (U ×ˢ U).filter fun p => -p.1 - p.2 ∈ U
    (T S).card ≤ (T (S.erase d)).card + 3 * (S.filter fun e => -d - e ∈ S).card := by
  intro T
  let N := S.filter fun e => -d - e ∈ S
  let X := N.image fun e => (d, e)
  let Y := N.image fun e => (e, d)
  let Z := N.image fun e => (e, -d - e)
  have cover : T S ⊆ T (S.erase d) ∪ (X ∪ (Y ∪ Z)) := by
    rintro ⟨a, b⟩ hp
    obtain ⟨⟨ha, hb⟩, hc⟩ : (a ∈ S ∧ b ∈ S) ∧ -a - b ∈ S := by
      simpa only [T, mem_filter, mem_product] using hp
    by_cases h₁ : a = d
    · subst a
      exact mem_union_right _ (mem_union_left _ (mem_image.mpr
        ⟨b, mem_filter.mpr ⟨hb, hc⟩, rfl⟩))
    by_cases h₂ : b = d
    · subst b
      have haN : a ∈ N := mem_filter.mpr ⟨ha, by rwa [show -d - a = -a - d by omega]⟩
      exact mem_union_right _ (mem_union_right _ (mem_union_left _
        (mem_image.mpr ⟨a, haN, rfl⟩)))
    by_cases h₃ : -a - b = d
    · have he : -d - a = b := by omega
      have haN : a ∈ N := mem_filter.mpr ⟨ha, by rwa [he]⟩
      exact mem_union_right _ (mem_union_right _ (mem_union_right _
        (mem_image.mpr ⟨a, haN, Prod.ext rfl he⟩)))
    exact mem_union_left _ (mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_erase.mpr ⟨h₁, ha⟩, mem_erase.mpr ⟨h₂, hb⟩⟩,
        mem_erase.mpr ⟨h₃, hc⟩⟩)
  have hx : X.card ≤ N.card := card_image_le
  have hy : Y.card ≤ N.card := card_image_le
  have hz : Z.card ≤ N.card := card_image_le
  have h := (card_le_card cover).trans (card_union_le _ _)
  have hxy := card_union_le X (Y ∪ Z)
  have hyz := card_union_le Y Z
  change (T S).card ≤ (T (S.erase d)).card + 3 * N.card
  omega

/-- A finite deletion argument valid for any set of integers. -/
lemma count_by_deletion (D : Finset ℤ) (B : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (low : ∀ S : Finset ℤ, S ⊆ D → B ^ 3 < S.card ^ 2 →
      ∃ d ∈ S, (S.card : ℝ) * ((S.filter fun e => -d - e ∈ S).card : ℝ) ≤ M)
    (S : Finset ℤ) (hs : S ⊆ D) :
    (((S ×ˢ S).filter fun p => -p.1 - p.2 ∈ S).card : ℝ) ≤
      (B : ℝ) ^ 3 + 3 * M * (harmonic S.card : ℝ) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hsmall : S.card ^ 2 ≤ B ^ 3
    · have hcard : ((S ×ˢ S).filter fun p => -p.1 - p.2 ∈ S).card ≤ B ^ 3 := by
        apply (card_filter_le _ _).trans
        rw [card_product, ← sq]
        exact hsmall
      have hh : (0 : ℝ) ≤ (harmonic S.card : ℝ) := by
        by_cases h : S.card = 0
        · simp [h]
        exact_mod_cast (harmonic_pos h).le
      exact le_add_of_le_of_nonneg (by exact_mod_cast hcard) (by positivity)
    obtain ⟨d, hd, hdeg⟩ := low S hs (lt_of_not_ge hsmall)
    have hprev := ih (S.erase d) (erase_ssubset hd) ((erase_subset d S).trans hs)
    have hp : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr ⟨d, hd⟩
    have hcost : ((S.filter fun e => -d - e ∈ S).card : ℝ) ≤ M * (S.card : ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hp, mul_comm]
      exact hdeg
    have hh : (harmonic S.card : ℝ) =
        (harmonic (S.erase d).card : ℝ) + (S.card : ℝ)⁻¹ := by
      rw [← card_erase_add_one hd, harmonic_succ]
      push_cast
      rfl
    have he := erase_bound S d
    dsimp only at he
    have heR := Nat.cast_le (α := ℝ) |>.mpr he
    push_cast at heR
    rw [hh]
    linarith

/-- The deletion loss is logarithmic since there are at most B² differences. -/
lemma harmonic_bound (n B : ℕ) (hn : n ≤ B ^ 2) (hB : 1 ≤ B)
    (δ : ℝ) (hδ : 0 < δ) :
    (harmonic n : ℝ) ≤ (1 + 2 / δ) * (B : ℝ) ^ δ := by
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hbδ := Real.one_le_rpow hb hδ.le
  by_cases h : n = 0
  · rw [h, harmonic_zero, Rat.cast_zero]
    positivity
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < n)
    (show (n : ℝ) ≤ (B : ℝ) ^ 2 by exact_mod_cast hn)
  rw [Real.log_pow] at hl
  push_cast at hl
  calc
    (harmonic n : ℝ) ≤ 1 + Real.log n := harmonic_le_one_add_log n
    _ ≤ 1 + 2 * ((B : ℝ) ^ δ / δ) := by
      linarith [Real.log_le_rpow_div (Nat.cast_nonneg B) hδ]
    _ ≤ (1 + 2 / δ) * (B : ℝ) ^ δ := by
      rw [add_mul, one_mul, div_mul_eq_mul_div, ← mul_div_assoc]
      exact add_le_add_left hbδ _

/-- Count lifts of each ordered pair of differences. Their sum fixes the third
difference, so a single uniform representation bound is used three times. -/
lemma count_lifts (U : Finset (ℕ × ℕ)) (q : ℕ × ℕ → ℤ) (D : Finset ℤ)
    (L : ℝ)
    (mult : ∀ d ∈ D, ((U.filter fun x => q x = d).card : ℝ) ≤ L)
    (P : Finset ((Fin 3 → ℕ) × (Fin 3 → ℕ)))
    (box : ∀ p ∈ P, ∀ i : Fin 3, (p.1 i, p.2 i) ∈ U)
    (values : ∀ p ∈ P, ∀ i : Fin 3, q (p.1 i, p.2 i) ∈ D)
    (zero : ∀ p ∈ P, (∑ i : Fin 3, q (p.1 i, p.2 i)) = 0) :
    (P.card : ℝ) ≤ (((D ×ˢ D).filter fun t => -t.1 - t.2 ∈ D).card : ℝ) * L ^ 3 := by
  let T := (D ×ˢ D).filter fun t => -t.1 - t.2 ∈ D
  let a := fun (p : (Fin 3 → ℕ) × (Fin 3 → ℕ)) (i : Fin 3) => (p.1 i, p.2 i)
  let f := fun p => (q (a p 0), q (a p 1))
  have third (p : (Fin 3 → ℕ) × (Fin 3 → ℕ)) (hp : p ∈ P) :
      - (f p).1 - (f p).2 = q (a p 2) := by
    have h : (∑ i : Fin 3, q (a p i)) = 0 := zero p hp
    rw [Fin.sum_univ_three] at h
    dsimp only [f]
    omega
  have maps : Set.MapsTo f (↑P) (↑T) := by
    intro p hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨values p hp 0, values p hp 1⟩,
      (third p hp).symm ▸ (show q (a p 2) ∈ D from values p hp 2)⟩
  rw [card_eq_sum_card_fiberwise maps, Nat.cast_sum]
  refine (sum_le_sum (g := fun _ => L ^ 3) ?_).trans (by simp [T])
  intro t ht
  obtain ⟨h12, h3⟩ := mem_filter.mp ht
  obtain ⟨h1, h2⟩ := mem_product.mp h12
  let r : Fin 3 → ℤ := ![t.1, t.2, -t.1 - t.2]
  have hr (i : Fin 3) : r i ∈ D := by
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
  let F := fun i : Fin 3 => U.filter fun x => q x = r i
  have hinj : Function.Injective a := by
    intro p p' e
    exact Prod.ext (funext fun i => congrArg Prod.fst (congrFun e i))
      (funext fun i => congrArg Prod.snd (congrFun e i))
  have hf : (P.filter fun p => f p = t).card ≤ (Fintype.piFinset F).card := by
    refine card_le_card_of_injOn a ?_ hinj.injOn
    intro p hp
    obtain ⟨hp', he⟩ := mem_filter.mp hp
    apply Fintype.mem_piFinset.mpr
    intro i
    refine mem_filter.mpr ⟨box p hp' i, ?_⟩
    fin_cases i
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he
    · have h := third p hp'
      rw [he] at h
      exact h.symm
  rw [Fintype.card_piFinset] at hf
  refine (Nat.cast_le.mpr hf).trans ?_
  rw [Nat.cast_prod]
  calc
    (∏ i, ((F i).card : ℝ)) ≤ ∏ _i : Fin 3, L :=
      prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => mult _ (hr i))
    _ = L ^ 3 := by simp

/-- Allocate one fifth of the exponent loss to each of three lifts, the
degree estimate and the harmonic factor. -/
lemma combine (B : ℕ) (hB : 1 ≤ B) (A C δ : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hδ : 0 < δ) (n : ℕ) (hn : n ≤ B ^ 2) :
    ((B : ℝ) ^ 3 + 3 * (C * (B : ℝ) ^ (3 + δ)) * (harmonic n : ℝ)) *
      (A * (B : ℝ) ^ δ) ^ 3 ≤
    ((1 + 3 * C * (1 + 2 / δ)) * A ^ 3) * (B : ℝ) ^ (3 + 5 * δ) := by
  have hb : (0 : ℝ) < B := by exact_mod_cast hB
  have hb1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hbδ := Real.one_le_rpow hb1 hδ.le
  have hexp : (B : ℝ) ^ (3 + 5 * δ) = (B : ℝ) ^ 3 * ((B : ℝ) ^ δ) ^ 5 := by
    rw [Real.rpow_add hb, show (5 : ℝ) * δ = δ * ((5 : ℕ) : ℝ) by norm_num; ring,
      Real.rpow_mul_natCast hb.le, Real.rpow_ofNat]
  have hbase : (B : ℝ) ^ 3 ≤ (B : ℝ) ^ 3 * ((B : ℝ) ^ δ) ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ hbδ)
  rw [hexp, Real.rpow_add hb, Real.rpow_ofNat]
  refine le_trans (mul_le_mul_of_nonneg_right (add_le_add hbase
    (mul_le_mul_of_nonneg_left (harmonic_bound n B hn hB δ hδ) (by positivity)))
    (by positivity)) ?_
  exact le_of_eq (by ring)

theorem main : H1 → H2 → OMA.R_Erdos325_erdos_325_variants_weaker_R3.H1 := by
  intro h1 h2 ε hε k hk hk26
  let δ := ε / 5
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨A, hA, hmult⟩ := h1 δ hδ k hk hk26
  obtain ⟨C, hC, hlow⟩ := h2 δ hδ k hk hk26
  refine ⟨(1 + 3 * C * (1 + 2 / δ)) * A ^ 3, ?_⟩
  intro B hB
  let U := Icc 1 B ×ˢ Icc 1 B
  let q := fun p : ℕ × ℕ => (p.1 : ℤ) ^ k - (p.2 : ℤ) ^ k
  let D := (U.image q).erase 0
  let V := Fintype.piFinset fun _ : Fin 3 => Icc 1 B
  let P := (V ×ˢ V).filter fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
    (∑ i, p.1 i ^ k) = ∑ i, p.2 i ^ k ∧ ∀ i j : Fin 3, p.1 i ≠ p.2 j
  have box (p : (Fin 3 → ℕ) × (Fin 3 → ℕ)) (hp : p ∈ P) (i : Fin 3) :
      (p.1 i, p.2 i) ∈ U := by
    obtain ⟨hl, hr⟩ := mem_product.mp (mem_filter.mp hp).1
    exact mem_product.mpr ⟨Fintype.mem_piFinset.mp hl i, Fintype.mem_piFinset.mp hr i⟩
  have vals (p : (Fin 3 → ℕ) × (Fin 3 → ℕ)) (hp : p ∈ P) (i : Fin 3) :
      q (p.1 i, p.2 i) ∈ D := by
    refine mem_erase.mpr ⟨?_, mem_image_of_mem q (box p hp i)⟩
    intro hz
    have he : (p.1 i : ℤ) ^ k = (p.2 i : ℤ) ^ k := sub_eq_zero.mp hz
    have he' : p.1 i ^ k = p.2 i ^ k := by exact_mod_cast he
    exact (mem_filter.mp hp).2.2 i i (Nat.pow_left_injective (by omega : k ≠ 0) he')
  have zero (p : (Fin 3 → ℕ) × (Fin 3 → ℕ)) (hp : p ∈ P) :
      (∑ i : Fin 3, q (p.1 i, p.2 i)) = 0 := by
    simp only [q, sum_sub_distrib, sub_eq_zero]
    exact_mod_cast (mem_filter.mp hp).2.1
  have hD : D.card ≤ B ^ 2 := by
    calc
      D.card ≤ (U.image q).card := card_le_card (erase_subset _ _)
      _ ≤ U.card := card_image_le
      _ = B ^ 2 := by simp [U, Nat.card_Icc, sq]
  have htr := count_by_deletion D B (C * (B : ℝ) ^ (3 + δ)) (by positivity)
    (hlow B hB) D (Subset.refl D)
  have hlift := count_lifts U q D (A * (B : ℝ) ^ δ)
    (fun d hd => hmult B hB d (mem_erase.mp hd).1) P box vals zero
  refine hlift.trans ((mul_le_mul_of_nonneg_right htr (by positivity)).trans ?_)
  have he := combine B hB A C δ hA hC hδ D.card hD
  rwa [show (3 : ℝ) + 5 * δ = 3 + ε by unfold δ; ring] at he

end OMA.R_Erdos325_erdos_325_variants_weaker_R3_H1_R1
