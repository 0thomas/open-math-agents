import OMAReductions.R_Erdos345_erdos_345_R1_H2_R1_H2_R1

/- Adapted for Lean 4.33.1 from Howe, Huffman, Kohlmeyer and Kruer,
https://github.com/Ghuffy1/erdos345 at 78012848fd02d20ffd2d2dec70fdc7408483f201,
FiniteFamilyInterval and its dependencies. -/
-- Erdos345.ResidueEndpointGrowth 59

namespace Erdos345

noncomputable def naturalResidueImage (A : Finset ℕ) (q : ℕ) : Finset (ZMod q) :=
  A.image (fun n : ℕ => (n : ZMod q))

/-- In each occupied residue class, translating its largest member by q
produces a new point outside the original finite set. -/
theorem exists_new_residue_endpoint (A : Finset ℕ) (q : ℕ) (hq : 0 < q)
    (r : ZMod q) (hr : r ∈ naturalResidueImage A q) :
    ∃ n : ℕ, n ∈ A.image (fun a => a + q) ∧ n ∉ A ∧ (n : ZMod q) = r := by
  classical
  obtain ⟨a₀, ha₀, hr₀⟩ := Finset.mem_image.mp hr
  let S := A.filter (fun a : ℕ => (a : ZMod q) = r)
  have hS : S.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, hr₀⟩⟩
  let a := S.max' hS
  have haS : a ∈ S := Finset.max'_mem S hS
  have haA : a ∈ A := (Finset.mem_filter.mp haS).1
  have har : (a : ZMod q) = r := (Finset.mem_filter.mp haS).2
  have hnew : ((a + q : ℕ) : ZMod q) = r := by
    simpa only [Nat.cast_add, ZMod.natCast_self, add_zero] using har
  refine ⟨a + q, Finset.mem_image.mpr ⟨a, haA, rfl⟩, ?_, hnew⟩
  intro hn
  have hle := Finset.le_max' S (a + q) (Finset.mem_filter.mpr ⟨hn, hnew⟩)
  change a + q ≤ a at hle
  omega

theorem residue_endpoint_card_growth (A : Finset ℕ) (q : ℕ) (hq : 0 < q) :
    A.card + (naturalResidueImage A q).card ≤
      (A ∪ A.image (fun a => a + q)).card := by
  classical
  let R := naturalResidueImage A q
  choose f hf using (fun r : R => exists_new_residue_endpoint A q hq r.val r.prop)
  let D := (A.image (fun a => a + q)) \ A
  have hmap : ∀ r : R, f r ∈ D := by
    intro r
    exact Finset.mem_sdiff.mpr ⟨(hf r).1, (hf r).2.1⟩
  have hinj : Function.Injective f := by
    intro r s hrs
    apply Subtype.ext
    exact (hf r).2.2.symm.trans ((congrArg (fun n : ℕ => (n : ZMod q)) hrs).trans (hf s).2.2)
  let g : R → D := fun r => ⟨f r, hmap r⟩
  have hg : Function.Injective g := by
    intro r s hrs
    exact hinj (congrArg Subtype.val hrs)
  have hc : R.card ≤ D.card := Finset.card_le_card_of_injective hg
  have heq : (A ∪ A.image (fun a => a + q)).card = A.card + D.card := by
    rw [← Finset.union_sdiff_self_eq_union]
    apply Finset.card_union_of_disjoint
    apply Finset.disjoint_left.mpr
    intro n hn hm
    exact (Finset.mem_sdiff.mp hm).2 hn
  rw [heq]
  exact Nat.add_le_add_left hc _

end Erdos345

-- Erdos345.IndexedSumset 60

namespace Erdos345

open scoped Pointwise

theorem mem_indexed_sumset {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (A : ι → Finset ℕ) (m : ℕ) :
    m ∈ ∑ i ∈ I, A i ↔
      ∃ f : ι → ℕ, (∀ i ∈ I, f i ∈ A i) ∧ ∑ i ∈ I, f i = m := by
  change m ∈ ((∑ i ∈ I, A i : Finset ℕ) : Set ℕ) ↔ _
  rw [Finset.coe_sum, Set.mem_finsetSum]
  constructor
  · rintro ⟨f, hf, hsum⟩
    exact ⟨f, fun i hi => hf hi, hsum⟩
  · rintro ⟨f, hf, hsum⟩
    exact ⟨f, fun hi => hf _ hi, hsum⟩

theorem indexed_sumset_nonempty {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (A : ι → Finset ℕ) (hA : ∀ i ∈ I, (A i).Nonempty) :
    (∑ i ∈ I, A i).Nonempty := by
  classical
  have hex : ∀ i, ∃ a : ℕ, i ∈ I → a ∈ A i := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨a, ha⟩ := hA i hi
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => False.elim (hi h)⟩
  choose f hf using hex
  exact ⟨∑ i ∈ I, f i, (mem_indexed_sumset I A _).mpr ⟨f, hf, rfl⟩⟩

theorem indexed_sumset_bound {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (A : ι → Finset ℕ) (L : ι → ℕ)
    (hA : ∀ i ∈ I, A i ⊆ Finset.Icc 0 (L i)) :
    (∑ i ∈ I, A i) ⊆ Finset.Icc 0 (∑ i ∈ I, L i) := by
  intro m hm
  obtain ⟨f, hf, rfl⟩ := (mem_indexed_sumset I A m).mp hm
  apply Finset.mem_Icc.mpr
  exact ⟨Nat.zero_le _, Finset.sum_le_sum (fun i hi => (Finset.mem_Icc.mp (hA i hi (hf i hi))).2)⟩

theorem indexed_sumset_card_lower {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (A : ι → Finset ℕ) (hA : ∀ i ∈ I, (A i).Nonempty) :
    (∑ i ∈ I, ((A i).card - 1)) + 1 ≤ (∑ i ∈ I, A i).card := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have hAi := hA i (Finset.mem_insert_self _ _)
    have hrest : ∀ j ∈ I, (A j).Nonempty := fun j hj => hA j (Finset.mem_insert_of_mem hj)
    have hI := indexed_sumset_nonempty I A hrest
    have hstep := cauchy_davenport_add_of_linearOrder_isCancelAdd hAi hI
    have hrec := ih hrest
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hpos := Finset.card_pos.mpr hAi
    omega

end Erdos345

-- Erdos345.EndpointSumsetGrowth 50

namespace Erdos345

open scoped Pointwise

/-- Every residue occupied by S contributes a new point outside A,
provided S contains A and the translate A+q. -/
theorem endpoint_extension_card_growth (A S : Finset ℕ) (q : ℕ) (hq : 0 < q)
    (hA : A ⊆ S) (htranslate : A.image (fun a => a + q) ⊆ S) :
    A.card + (naturalResidueImage S q).card ≤ S.card := by
  classical
  let R := naturalResidueImage S q
  have hex : ∀ r : R, ∃ n : ℕ, n ∈ S ∧ n ∉ A ∧ (n : ZMod q) = r.val := by
    intro r
    by_cases hr : r.val ∈ naturalResidueImage A q
    · obtain ⟨n, hn, hnot, hcast⟩ := exists_new_residue_endpoint A q hq r.val hr
      exact ⟨n, htranslate hn, hnot, hcast⟩
    · obtain ⟨n, hn, hcast⟩ := Finset.mem_image.mp r.prop
      refine ⟨n, hn, ?_, hcast⟩
      intro hnA
      exact hr (Finset.mem_image.mpr ⟨n, hnA, hcast⟩)
  choose f hf using hex
  let D := S \ A
  have hmem (r : R) : f r ∈ D := Finset.mem_sdiff.mpr ⟨(hf r).1, (hf r).2.1⟩
  let g : R → D := fun r => ⟨f r, hmem r⟩
  have hg : Function.Injective g := by
    intro r s hrs
    apply Subtype.ext
    have hfs : f r = f s := congrArg Subtype.val hrs
    exact (hf r).2.2.symm.trans ((congrArg (fun n : ℕ => (n : ZMod q)) hfs).trans (hf s).2.2)
  have hc : R.card ≤ D.card := Finset.card_le_card_of_injective hg
  have hd : D.card + A.card = S.card := Finset.card_sdiff_add_card_eq_card hA
  change A.card + R.card ≤ S.card
  omega

/-- For B containing both 0 and q, growth of the integer sumset is at
least the number of residue classes occupied by the whole new sumset. -/
theorem sumset_residue_growth (A B : Finset ℕ) (q : ℕ) (hq : 0 < q)
    (hzero : 0 ∈ B) (hqB : q ∈ B) :
    A.card + (naturalResidueImage (A + B) q).card ≤ (A + B).card := by
  apply endpoint_extension_card_growth A (A + B) q hq
  · intro a ha
    exact Finset.mem_add.mpr ⟨a, ha, 0, hzero, by omega⟩
  · intro n hn
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_add.mpr ⟨a, ha, q, hqB, rfl⟩

end Erdos345

-- Erdos345.FiniteFiberBounds 43

namespace Erdos345

theorem fiber_card_defect_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → β) (b : β) (d : ℕ)
    (hb : b ∈ S.image f) (hf : ∀ c ∈ S.image f, (S.filter (fun a => f a = c)).card ≤ d) :
    S.card + d ≤ (S.filter (fun a => f a = b)).card + (S.image f).card * d := by
  classical
  let R := S.image f
  have hsum : S.card = (S.filter (fun a => f a = b)).card +
      ∑ c ∈ R.erase b, (S.filter (fun a => f a = c)).card := by
    rw [Finset.card_eq_sum_card_image f S]
    exact (Finset.add_sum_erase R (fun c => (S.filter (fun a => f a = c)).card) hb).symm
  have hrest : (∑ c ∈ R.erase b, (S.filter (fun a => f a = c)).card) ≤ (R.erase b).card * d := by
    calc
      _ ≤ ∑ _c ∈ R.erase b, d := Finset.sum_le_sum (fun c hc => hf c (Finset.mem_of_mem_erase hc))
      _ = _ := by simp
  calc
    S.card + d ≤ (S.filter (fun a => f a = b)).card + ((R.erase b).card * d + d) := by omega
    _ = (S.filter (fun a => f a = b)).card + ((R.erase b).card + 1) * d := by ring
    _ = _ := by rw [Finset.card_erase_add_one hb]

theorem image_filter_preimage {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (S : Finset α) (f : α → β) (g : β → γ) (c : γ) :
    (S.filter (fun a => g (f a) = c)).image f = (S.image f).filter (fun b => g b = c) := by
  ext b
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨a, ⟨ha, hga⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, hga⟩
  · rintro ⟨⟨a, ha, rfl⟩, hga⟩
    exact ⟨a, ⟨ha, hga⟩, rfl⟩

theorem fiber_card_le_preimage_card {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (S : Finset α) (f : α → β) (g : β → γ) (c : γ) :
    ((S.image f).filter (fun b => g b = c)).card ≤ (S.filter (fun a => g (f a) = c)).card := by
  rw [← image_filter_preimage]
  exact Finset.card_image_le

end Erdos345

-- Erdos345.CamKneserStabilizer 416
/-
Copyright (c) 2023 Mantas Bakšys, Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mantas Bakšys, Yaël Dillies
Adaptation for the pinned Erdős 345 development: see CAM_KNESER_SOURCE.md.
-/


/-!
# Stabilizer of a finset

This file defines the stabilizer of a finset of a group as a finset.

## Main declarations

* `Finset.mulStab`: The stabilizer of a **nonempty** finset as a finset.
-/


open Function MulAction
open scoped Pointwise

namespace Finset
variable {ι α : Type*}


section Group
variable [Group α] [DecidableEq α] {s t : Finset α} {a : α}


instance (s : Finset α) : DecidablePred (· ∈ stabilizer α (s : Set α)) :=
  fun a ↦ decidable_of_iff (a ∈ stabilizer α s) (by simp)

/-- The stabilizer of `s` as a finset. As an exception, this sends `∅` to `∅`. -/

def mulStab (s : Finset α) : Finset α := {a ∈ s / s | a • s = s}

@[simp]
lemma mem_mulStab (hs : s.Nonempty) : a ∈ s.mulStab ↔ a • s = s := by
  rw [mulStab, mem_filter, mem_div, and_iff_right_of_imp]
  obtain ⟨b, hb⟩ := hs
  exact fun h ↦ ⟨_, by rw [← h]; exact smul_mem_smul_finset hb, _, hb, mul_div_cancel_right _ _⟩


lemma mulStab_subset_div : s.mulStab ⊆ s / s := filter_subset _ _


lemma mulStab_subset_div_right (ha : a ∈ s) : s.mulStab ⊆ s / {a} := by
  refine fun b hb ↦ mem_div.2 ⟨_, ?_, _, mem_singleton_self _, mul_div_cancel_right _ _⟩
  rw [mem_mulStab ⟨a, ha⟩] at hb
  rw [← hb]
  exact smul_mem_smul_finset ha

@[simp]
lemma coe_mulStab (hs : s.Nonempty) : (s.mulStab : Set α) = stabilizer α (s : Set α) := by
  ext; simp [mem_mulStab hs]


lemma mem_mulStab_iff_subset_smul_finset (hs : s.Nonempty) : a ∈ s.mulStab ↔ s ⊆ a • s := by
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset,
    mem_stabilizer_finset_iff_subset_smul_finset]


lemma mem_mulStab_iff_smul_finset_subset (hs : s.Nonempty) : a ∈ s.mulStab ↔ a • s ⊆ s := by
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset,
    mem_stabilizer_finset_iff_smul_finset_subset]


lemma mem_mulStab' (hs : s.Nonempty) : a ∈ s.mulStab ↔ ∀ ⦃b⦄, b ∈ s → a • b ∈ s := by
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset, mem_stabilizer_finset']

@[simp]
lemma mulStab_empty : mulStab (∅ : Finset α) = ∅ := by simp [mulStab]

@[simp]
lemma mulStab_singleton (a : α) : mulStab ({a} : Finset α) = 1 := by
  simp [mulStab, singleton_one, filter_true_of_mem]


lemma Nonempty.of_mulStab : s.mulStab.Nonempty → s.Nonempty := by
  simp_rw [nonempty_iff_ne_empty, not_imp_not]; rintro rfl; exact mulStab_empty

@[simp]
lemma one_mem_mulStab : (1 : α) ∈ s.mulStab ↔ s.Nonempty :=
  ⟨fun h ↦ Nonempty.of_mulStab ⟨_, h⟩, fun h ↦ (mem_mulStab h).2 <| one_smul _ _⟩

 protected alias ⟨_, Nonempty.one_mem_mulStab⟩ := one_mem_mulStab


lemma Nonempty.mulStab (h : s.Nonempty) : s.mulStab.Nonempty := ⟨_, h.one_mem_mulStab⟩

@[simp]
lemma mulStab_nonempty : s.mulStab.Nonempty ↔ s.Nonempty := ⟨Nonempty.of_mulStab, Nonempty.mulStab⟩

@[simp]
lemma card_mulStab_eq_one : #s.mulStab = 1 ↔ s.mulStab = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, card_one]⟩
  obtain ⟨a, ha⟩ := card_eq_one.1 h
  rw [ha]
  rw [eq_singleton_iff_nonempty_unique_mem, mulStab_nonempty, ← one_mem_mulStab] at ha
  rw [← ha.2 _ ha.1, singleton_one]


lemma Nonempty.mulStab_nontrivial (h : s.Nonempty) : s.mulStab.Nontrivial ↔ s.mulStab ≠ 1 :=
  nontrivial_iff_ne_singleton h.one_mem_mulStab


lemma subset_mulStab_mul_left (ht : t.Nonempty) : s.mulStab ⊆ (s * t).mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  simp_rw [subset_iff, mem_mulStab hs, mem_mulStab (hs.mul ht)]
  rintro a h
  rw [← smul_mul_assoc, h]

@[simp]
lemma mulStab_mul (s : Finset α) : s.mulStab * s = s := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · exact mul_empty _
  · simp only [← coe_inj, hs, coe_mul, coe_mulStab, stabilizer_mul_self]


lemma mul_subset_right_iff (ht : t.Nonempty) : s * t ⊆ t ↔ s ⊆ t.mulStab := by
  simp_rw [← smul_eq_mul, ← biUnion_smul_finset, biUnion_subset,
    ← mem_mulStab_iff_smul_finset_subset ht, subset_iff]


lemma mul_subset_right : s ⊆ t.mulStab → s * t ⊆ t := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  · exact (mul_subset_right_iff ht).2


lemma smul_mulStab (ha : a ∈ s.mulStab) : a • s.mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe] at ha
  rw [← coe_inj, coe_smul_finset, coe_mulStab hs, smul_coe_set ha]

@[simp]
lemma mulStab_mul_mulStab (s : Finset α) : s.mulStab * s.mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · simp_rw [← smul_eq_mul, ← biUnion_smul_finset, biUnion_congr rfl fun _ ↦ smul_mulStab,
      ← sup_eq_biUnion, sup_const hs.mulStab]


lemma inter_mulStab_subset_mulStab_union : s.mulStab ∩ t.mulStab ⊆ (s ∪ t).mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  intro x hx
  rw [mem_mulStab (hs.mono subset_union_left), smul_finset_union,
    (mem_mulStab hs).mp (mem_of_mem_inter_left hx),
    (mem_mulStab ht).mp (mem_of_mem_inter_right hx)]

end Group

variable [CommGroup α] [DecidableEq α] {s t : Finset α} {a : α}


lemma mulStab_subset_div_left (ha : a ∈ s) : s.mulStab ⊆ {a} / s := by
  refine fun b hb ↦ mem_div.2 ⟨_, mem_singleton_self _, _, ?_, div_div_cancel _ _⟩
  rw [mem_mulStab ⟨a, ha⟩] at hb
  rwa [← hb, ← inv_smul_mem_iff, smul_eq_mul, inv_mul_eq_div] at ha


lemma subset_mulStab_mul_right (hs : s.Nonempty) : t.mulStab ⊆ (s * t).mulStab := by
  rw [mul_comm]; exact subset_mulStab_mul_left hs

@[simp]
lemma mul_mulStab (s : Finset α) : s * s.mulStab = s := by rw [mul_comm]; exact mulStab_mul _

@[simp]
lemma mul_mulStab_mul_mul_mul_mulStab_mul :
    s * (s * t).mulStab * (t * (s * t).mulStab) = s * t := by
  rw [mul_mul_mul_comm, mulStab_mul_mulStab, mul_mulStab]


lemma smul_finset_mulStab_subset (ha : a ∈ s) : a • s.mulStab ⊆ s :=
  (smul_finset_subset_smul ha).trans s.mul_mulStab.subset


lemma mul_subset_left_iff (hs : s.Nonempty) : s * t ⊆ s ↔ t ⊆ s.mulStab := by
  rw [mul_comm, mul_subset_right_iff hs]


lemma mul_subset_left : t ⊆ s.mulStab → s * t ⊆ s := by rw [mul_comm]; exact mul_subset_right

@[simp]
lemma mulStab_idem (s : Finset α) : s.mulStab.mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rw [← coe_inj, coe_mulStab hs, coe_mulStab hs.mulStab, coe_mulStab hs]
  simp

@[simp]
lemma mulStab_smul (a : α) (s : Finset α) : (a • s).mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · rw [← coe_inj, coe_mulStab hs, coe_mulStab hs.smul_finset, stabilizer_coe_finset,
    stabilizer_coe_finset, stabilizer_smul_eq_right]


lemma mulStab_image_coe_quotient (hs : s.Nonempty) :
    (s.image (↑) : Finset (α ⧸ stabilizer α (s : Set α))).mulStab = 1 := by
  simp_rw [← coe_inj, coe_mulStab (hs.image _), coe_image, coe_one]
  rw [stabilizer_image_coe_quotient, Subgroup.coe_bot, Set.singleton_one]


lemma preimage_image_quotientMk_stabilizer_eq_mul_mulStab (ht : t.Nonempty) (s : Finset α) :
    QuotientGroup.mk ⁻¹' (Set.image ((↑) : α → α ⧸ stabilizer α (t : Set α)) s) = s * t.mulStab := by
  rw [QuotientGroup.preimage_image_mk_eq_mul, coe_mulStab ht, stabilizer_coe_finset]

omit [DecidableEq α] in

lemma preimage_image_quotientMk_mulStabilizer (s : Finset α) :
    QuotientGroup.mk ⁻¹' (Set.image ((↑) : α → α ⧸ stabilizer α (s : Set α)) s) = s := by
  classical
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · rw [preimage_image_quotientMk_stabilizer_eq_mul_mulStab hs s, ← coe_mul, mul_mulStab]


lemma pairwiseDisjoint_smul_finset_mulStab (s : Finset α) :
    (Set.range fun a : α ↦ a • s.mulStab).PairwiseDisjoint id := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  simp only [onFun, id_eq]
  simp_rw [← disjoint_coe, ← coe_injective.ne_iff, coe_smul_finset, coe_mulStab hs]
  exact fun h ↦ isBlock_subgroup h


lemma disjoint_smul_finset_mulStab_mul_mulStab :
    ¬a • s.mulStab ⊆ t * s.mulStab → Disjoint (a • s.mulStab) (t * s.mulStab) := by
  simp_rw [@not_imp_comm (_ ≤ _), ← smul_eq_mul, ← biUnion_smul_finset, disjoint_biUnion_right,
    Classical.not_forall]
  rintro ⟨b, hb, h⟩
  rw [s.pairwiseDisjoint_smul_finset_mulStab.eq (Set.mem_range_self _) (Set.mem_range_self _) h]
  exact subset_biUnion_of_mem (· • mulStab s) hb


lemma card_mulStab_dvd_card_mul_mulStab (s t : Finset α) : #t.mulStab ∣ #(s * t.mulStab) :=
  card_dvd_card_smul_right <|
    t.pairwiseDisjoint_smul_finset_mulStab.subset <| Set.image_subset_range _ _


lemma card_mulStab_dvd_card (s : Finset α) : #s.mulStab ∣ #s := by
  simpa only [mul_mulStab] using s.card_mulStab_dvd_card_mul_mulStab s


lemma card_mulStab_le_card : #s.mulStab ≤ #s := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · rfl
  · exact Nat.le_of_dvd hs.card_pos s.card_mulStab_dvd_card

/-- A fintype instance for the stabilizer of a nonempty finset `s` in terms of `s.mulStab`. -/

private def fintypeStabilizerOfMulStab (hs : s.Nonempty) : Fintype (stabilizer α s) where
  elems := s.mulStab.attach.map
    ⟨Subtype.map id fun _ ↦ (mem_mulStab hs).1, Subtype.map_injective _ injective_id⟩
  complete a := mem_map.2
    ⟨⟨_, (mem_mulStab hs).2 a.2⟩, mem_attach _ ⟨_, (mem_mulStab hs).2 a.2⟩, Subtype.ext rfl⟩


lemma card_mulStab_dvd_card_mulStab (hs : s.Nonempty) (h : s.mulStab ⊆ t.mulStab) :
    #s.mulStab ∣ #t.mulStab := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  rw [← coe_subset, coe_mulStab hs, coe_mulStab ht, SetLike.coe_subset_coe] at h
  let : Fintype (stabilizer α s) := fintypeStabilizerOfMulStab hs
  let : Fintype (stabilizer α t) := fintypeStabilizerOfMulStab ht
  convert Subgroup.card_dvd_of_le h using 1
  · simp only [stabilizer_coe_finset, Nat.card_eq_fintype_card]
    change _ = #(s.mulStab.attach.map
    ⟨Subtype.map id fun _ ↦ (mem_mulStab hs).1, Subtype.map_injective _ injective_id⟩)
    simp
  · simp only [stabilizer_coe_finset, Nat.card_eq_fintype_card]
    change _ = #(t.mulStab.attach.map
      ⟨Subtype.map id fun _ ↦ (mem_mulStab ht).1, Subtype.map_injective _ injective_id⟩)
    simp

/-- A version of Lagrange's theorem. -/

lemma card_mulStab_mul_card_image_coe' (s t : Finset α)
    [DecidableEq (α ⧸ stabilizer α (t : Set α))] :
    #t.mulStab * #(Finset.image ((↑) : α → α ⧸ stabilizer α (t : Set α)) s) = #(s * t.mulStab) := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have := QuotientGroup.preimageMkEquivSubgroupProdSet _ (Set.image ((↑) : α → α ⧸ stabilizer α (t : Set α)) s)
  have that : ↥(stabilizer α (t : Set α)) = ↥t.mulStab := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab ht, Finset.coe_sort_coe]
  have temp := this.trans ((Equiv.cast that).prodCongr (Equiv.refl _))
  rw [preimage_image_quotientMk_stabilizer_eq_mul_mulStab ht] at temp
  simpa only [coe_sort_coe, ← coe_mul, Fintype.card_prod, Fintype.card_coe, Fintype.card_ofFinset,
    toFinset_coe, mem_image, Set.mem_image, mem_coe, forall_const, eq_comm]
    using Fintype.card_congr temp


lemma card_mul_card_eq_mulStab_card_mul_coe (s t : Finset α) :
    #(s * t) = #(s * t).mulStab * #(Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) (s * t)) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have := QuotientGroup.preimageMkEquivSubgroupProdSet _ <|
    Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) ↑(s * t)
  have that : ↥(stabilizer α (↑(s * t) : Set α)) = ↥(s * t).mulStab := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab (hs.mul ht), Finset.coe_sort_coe]
  have temp := this.trans <| (Equiv.cast that).prodCongr (Equiv.refl _)
  rw [preimage_image_quotientMk_mulStabilizer] at temp
  simpa [-coe_mul] using Fintype.card_congr temp

/-- A version of Lagrange's theorem. -/

lemma card_mulStab_mul_card_image_coe (s t : Finset α) :
    #(s * t).mulStab *
      #((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s) * (Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t)) =
        #(s * t) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  let this := QuotientGroup.preimageMkEquivSubgroupProdSet (stabilizer α (↑(s * t) : Set α))
    ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s) * (Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t))
  have image_coe_mul :
    (Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) (↑(s * t) : Set α)) =
      (Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s) * (Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t) := by
    simpa [coe_mul] using Set.image_mul (QuotientGroup.mk' (stabilizer α (↑(s * t) : Set α)))
  rw [← image_coe_mul, preimage_image_quotientMk_mulStabilizer, image_coe_mul] at this
  have that :
    (stabilizer α (↑(s * t) : Set α) ×
      ↥((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s) * (Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t))) =
      ((s * t).mulStab ×
        ↥((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s) * (Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t))) := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab (hs.mul ht), Finset.coe_sort_coe]
  let temp := this.trans (Equiv.cast that)
  replace temp := Fintype.card_congr temp
  simp only [Fintype.card_prod, Fintype.card_coe] at temp
  have h1 : Fintype.card ((s * t : Finset α) : Set α) = Fintype.card (s * t) := by congr
  have h2 : (Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s) * (Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t) =
    ↑((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s) * (Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t)) := by simp
  have h3 :
    Fintype.card ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s) * (Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t)) =
      Fintype.card ((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s) *
        (Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t)) := by
    simp_rw [h2]
    congr
  simp only [h1, h3, Fintype.card_coe] at temp
  rw [temp]


lemma subgroup_mul_card_eq_mul_of_mul_stab_subset (s : Subgroup α) [DecidablePred (· ∈ s)]
    (t : Finset α) (hst : (s : Set α) ⊆ t.mulStab) : Nat.card s * #(Finset.image ((↑) : α → α ⧸ s) t) = #t := by
  suffices h : (t : Set α) * s = t by
    simpa [h, eq_comm] using s.card_mul_eq_card_subgroup_mul_card_quotient  t
  apply Set.Subset.antisymm (Set.Subset.trans (Set.mul_subset_mul_left hst) _)
  · intro x
    rw [Set.mem_mul]
    aesop
  · rw [← coe_mul, mul_mulStab]


lemma mulStab_quotient_commute_subgroup (s : Subgroup α) [DecidablePred (· ∈ s)] (t : Finset α)
    (hst : (s : Set α) ⊆ t.mulStab) : (Finset.image ((↑) : α → α ⧸ s) t.mulStab) = (Finset.image ((↑) : α → α ⧸ s) t).mulStab := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have hti : (image (QuotientGroup.mk (s := s)) t).Nonempty := by aesop
  ext x;
  simp only [mem_image, mem_mulStab hti]
  constructor
  · rintro ⟨a, hax⟩
    rw [← hax.2]
    ext z
    simp only [mem_smul_finset, mem_image, smul_eq_mul, exists_exists_and_eq_and]
    constructor
    · rintro ⟨b, hbt, hbaz⟩
      use (b * a)
      rw [← mul_mulStab t]
      refine ⟨mul_mem_mul hbt hax.1, ?_⟩
      rw [← hbaz, QuotientGroup.mk_mul, mul_comm]
    · rintro ⟨b, hbt, hbz⟩
      rw [← hbz, ← mul_mulStab t, mul_comm]
      use a⁻¹ * b
      refine ⟨mul_mem_mul ?_ hbt, by simp⟩
      rw [← mem_coe, coe_mulStab ht]
      aesop
  · intro hx
    have : s ≤ stabilizer α t := by aesop
    obtain ⟨y, hyx⟩ := Quotient.exists_rep x
    refine ⟨y, (mem_mulStab_iff_subset_smul_finset ht).mpr ?_, by simpa⟩
    intros z hzt
    replace hx : image QuotientGroup.mk (y • t) = image (QuotientGroup.mk (s := s)) t := by
      rw [← hx, ← hyx]
      exact image_smul_comm QuotientGroup.mk y t (congrFun rfl)
    have hyz : QuotientGroup.mk z ∈ image (QuotientGroup.mk (s := s)) (y • t) := by aesop
    simp only [mem_image] at hyz
    obtain ⟨a, ha, hayz⟩ := hyz
    obtain ⟨b, hbt, haby⟩ := mem_smul_finset.mp ha
    subst a
    rw [QuotientGroup.eq, smul_eq_mul] at hayz
    replace : ∃ c ∈ mulStab t, (y • b)⁻¹ * z = c := by aesop
    obtain ⟨c, hct, hcbyz⟩ := this
    rw [inv_mul_eq_iff_eq_mul] at hcbyz
    rw [hcbyz, smul_mul_assoc, mul_comm, ← smul_eq_mul]
    exact smul_mem_smul_finset ((mem_mulStab' ht).mp hct hbt)

end Finset

-- Erdos345.CamKneser 536
/-
Copyright (c) 2023 Mantas Bakšys, Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mantas Bakšys, Yaël Dillies
Adaptation for the pinned Erdős 345 development: see CAM_KNESER_SOURCE.md.
-/


/-!
# Kneser's addition theorem

This file proves Kneser's theorem. This states that `|s + H| + |t + H| - |H| ≤ |s + t|` where `s`,
`t` are finite nonempty sets in a commutative group and `H` is the stabilizer of `s + t`. Further,
if the inequality is strict, then we in fact have `|s + H| + |t + H| ≤ |s + t|`.

## Main declarations

* `Finset.mul_kneser`: Kneser's theorem.
* `Finset.mul_strict_kneser`: Strict Kneser theorem.

## References

* [Imre Ruzsa, *Sumsets and structure*][ruzsa2009]
* Matt DeVos, *A short proof of Kneser's addition theorem*
-/


open Function MulAction
open scoped Pointwise

variable {α : Type*} [CommGroup α] [DecidableEq α] {s s' t t' C : Finset α} {a b : α}

namespace Finset

/-! ### Auxiliary results -/


lemma mulStab_mul_ssubset_mulStab (hs₁ : (s ∩ a • C.mulStab).Nonempty)
    (ht₁ : (t ∩ b • C.mulStab).Nonempty) (hab : ¬(a * b) • C.mulStab ⊆ s * t) :
    (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab ⊂ C.mulStab := by
  have hCne : C.Nonempty := by
    contrapose! hab
    simp only [hab, mulStab_empty, smul_finset_empty, empty_subset]
  obtain ⟨x, hx⟩ := hs₁
  obtain ⟨y, hy⟩ := ht₁
  obtain ⟨c, hc, hac⟩ := mem_smul_finset.mp (mem_of_mem_inter_right hx)
  obtain ⟨d, hd, had⟩ := mem_smul_finset.mp (mem_of_mem_inter_right hy)
  have hsubset : (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab ⊆ C.mulStab := by
    have hxymem : x * y ∈ s ∩ a • C.mulStab * (t ∩ b • C.mulStab) := mul_mem_mul hx hy
    apply subset_trans (mulStab_subset_div_right hxymem)
    have : s ∩ a • C.mulStab * (t ∩ b • C.mulStab) ⊆ (x * y) • C.mulStab := by
      apply subset_trans (mul_subset_mul inter_subset_right inter_subset_right)
      rw [smul_mul_smul_comm]
      rw [← hac, ← had, smul_mul_smul_comm, smul_assoc]
      apply smul_finset_subset_smul_finset
      rw [← smul_smul]
      rw [mul_subset_iff]
      intro x hx y hy
      rw [smul_mulStab hd, smul_mulStab hc, mem_mulStab hCne, ← smul_smul,
        (mem_mulStab hCne).mp hy, (mem_mulStab hCne).mp hx]
    apply subset_trans (div_subset_div_right this) _
    simp [singleton_mul, div_eq_inv_mul, smul_smul, mul_assoc]
  have : (a * b) • C.mulStab = (a * c * (b * d)) • C.mulStab := by
    rw [smul_eq_iff_eq_inv_smul, ← smul_assoc, smul_eq_mul, mul_assoc, mul_comm c _, ← mul_assoc, ←
      mul_assoc, ← mul_assoc, mul_assoc _ a b, inv_mul_cancel (a * b), one_mul, ← smul_eq_mul,
      smul_assoc, smul_mulStab hc, smul_mulStab hd]
  have hsub : s ∩ a • C.mulStab * (t ∩ b • C.mulStab) ⊆ (a * b) • C.mulStab := by
    apply subset_trans (mul_subset_mul inter_subset_right inter_subset_right)
    simp only [smul_mul_smul_comm, mulStab_mul_mulStab, subset_refl]
  have hxy : x * y ∈ s ∩ a • C.mulStab * (t ∩ b • C.mulStab) := mul_mem_mul hx hy
  rw [this] at hsub
  rw [this] at hab
  obtain ⟨z, hz, hzst⟩ := not_subset.1 hab
  obtain ⟨w, hw, hwz⟩ := mem_smul_finset.mp hz
  refine (Finset.ssubset_iff_of_subset hsubset).mpr ⟨w, hw, ?_⟩
  rw [mem_mulStab' ⟨x * y, hxy⟩]
  push Not
  refine ⟨a * c * (b * d), by simp_all, ?_⟩
  rw [smul_eq_mul, mul_comm w, ← smul_eq_mul (b := w), hwz]
  exact notMem_mono (mul_subset_mul inter_subset_left inter_subset_left) hzst


lemma mulStab_union (hs₁ : (s ∩ a • C.mulStab).Nonempty) (ht₁ : (t ∩ b • C.mulStab).Nonempty)
    (hab : ¬(a * b) • C.mulStab ⊆ s * t)
    (hC : Disjoint C (s ∩ a • C.mulStab * (t ∩ b • C.mulStab))) :
    (C ∪ s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab =
      (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab := by
  obtain rfl | hCne := C.eq_empty_or_nonempty
  · simp
  refine
    ((subset_inter (mulStab_mul_ssubset_mulStab hs₁ ht₁ hab).subset Subset.rfl).trans
          inter_mulStab_subset_mulStab_union).antisymm'
      fun x hx => ?_
  replace hx := (mem_mulStab <| (hs₁.mul ht₁).mono subset_union_right).mp hx
  rw [smul_finset_union] at hx
  suffices hxC : x ∈ C.mulStab by
    rw [(mem_mulStab hCne).mp hxC] at hx
    rw [mem_mulStab_iff_subset_smul_finset (hs₁.mul ht₁)]
    exact hC.symm.left_le_of_le_sup_left (le_sup_right.trans hx.ge)
  rw [mem_mulStab_iff_smul_finset_subset hCne]
  obtain h | h := disjoint_or_nonempty_inter (x • C) (s ∩ a • C.mulStab * (t ∩ b • C.mulStab))
  · exact h.left_le_of_le_sup_right (le_sup_left.trans_eq hx)
  have hUn :
    ((C.biUnion fun y => x • y • C.mulStab) ∩
        (s ∩ a • C.mulStab * (t ∩ b • C.mulStab))).Nonempty := by
    have : (x • C.biUnion fun y => y • C.mulStab) = C.biUnion fun y => x • y • C.mulStab :=
      biUnion_image
    simpa [← this]
  simp_rw [biUnion_inter, biUnion_nonempty, ← smul_assoc, smul_eq_mul] at hUn
  obtain ⟨y, hy, hyne⟩ := hUn
  have hxyCsubC : (x * y) • C.mulStab ⊆ x • C := by
    rw [← smul_eq_mul, smul_assoc, smul_finset_subset_smul_finset_iff]
    exact smul_finset_mulStab_subset hy
  have hxyC : Disjoint ((x * y) • C.mulStab) C := by
    convert disjoint_smul_finset_mulStab_mul_mulStab fun hxyC => _
    · exact C.mul_mulStab.symm
    rw [mul_mulStab] at hxyC
    exact hyne.not_disjoint (hC.mono_left hxyC)
  have hxysub : (x * y) • C.mulStab ⊆ s ∩ a • C.mulStab * (t ∩ b • C.mulStab) :=
    hxyC.left_le_of_le_sup_left (hxyCsubC.trans <| subset_union_left.trans hx.subset)
  suffices s ∩ a • C.mulStab * (t ∩ b • C.mulStab) ⊂ (a * b) • C.mulStab by
    have := (card_le_card hxysub).not_gt ((card_lt_card this).trans_eq ?_)
    cases this
    simp_rw [card_smul_finset]
  apply ssubset_of_subset_not_subset
  · refine (mul_subset_mul inter_subset_right inter_subset_right).trans ?_
    simp only [smul_mul_smul_comm, mulStab_mul_mulStab, subset_refl]
  · contrapose hab
    exact hab.trans (mul_subset_mul inter_subset_left inter_subset_left)


lemma mul_aux1
    (ih : #(s' * (s' * t').mulStab) + #(t' * (s' * t').mulStab) ≤ #(s' * t') + #(s' * t').mulStab)
    (hconv : #(s ∩ t) + #((s ∪ t) * C.mulStab) ≤ #C + #C.mulStab)
    (hnotconv :
      #(C ∪ s' * t') + #(C ∪ s' * t').mulStab < #(s ∩ t) + #((s ∪ t) * (C ∪ s' * t').mulStab))
    (hCun : (C ∪ s' * t').mulStab = (s' * t').mulStab) (hdisj : Disjoint C (s' * t')) :
    (#((s ∪ t) * C.mulStab) - #((s ∪ t) * (s' * t').mulStab) : ℤ) <
      #C.mulStab - #(s' * (s' * t').mulStab) - #(t' * (s' * t').mulStab) := by
  set H := C.mulStab
  set H' := (s' * t').mulStab
  set C' := C ∪ s' * t'
  zify at hconv hnotconv ih
  calc
    (#((s ∪ t) * H) - #((s ∪ t) * H') : ℤ) < #C + #H - #(s ∩ t) - (#C' + #H' - #(s ∩ t)) := by
      rw [← hCun]
      linarith [hconv, hnotconv]
    _ = #H - #(s' * t') - #H' := by
      rw [card_union_of_disjoint hdisj, Int.natCast_add]
      abel
    _ ≤ #H - #(s' * H') - #(t' * H') := by linarith [ih]


lemma disjoint_smul_mulStab (hst : s ⊆ t) (has : ¬a • s.mulStab ⊆ t) :
    Disjoint s (a • s.mulStab) := by
  suffices Disjoint (a • s.mulStab) (s * s.mulStab) by
    simpa [mul_comm, disjoint_comm, mulStab_mul]
  apply disjoint_smul_finset_mulStab_mul_mulStab
  rw [mul_comm, mulStab_mul]
  contrapose has
  exact subset_trans has hst


lemma disjoint_mul_sub_card_le {a : α} (b : α) {s t C : Finset α} (has : a ∈ s)
    (hsC : Disjoint t (a • C.mulStab))
    (hst : (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab ⊆ C.mulStab) :
    (#C.mulStab : ℤ) -
        #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) ≤
      #((s ∪ t) * C.mulStab) -
        #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) := by
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp
  calc
    (#C.mulStab : ℤ) -
          #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) =
        #(a • C.mulStab \
            (s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab)) := by
      rw [card_sdiff_of_subset
          (subset_trans (mul_subset_mul_left hst)
            (subset_trans (mul_subset_mul_right inter_subset_right) _)),
        card_smul_finset, Int.ofNat_sub]
      · apply le_trans (card_le_card (mul_subset_mul_left hst))
        apply
          le_trans (card_le_card inter_mul_subset)
            (le_of_le_of_eq (card_le_card inter_subset_right) _)
        rw [smul_mul_assoc, mulStab_mul_mulStab, card_smul_finset]
      · simp only [smul_mul_assoc, mulStab_mul_mulStab, Subset.rfl]
    _ ≤ #((s ∪ t) * C.mulStab) -
          #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) := by
      rw [← Int.ofNat_sub (card_le_card (mul_subset_mul_left hst)),
        ← card_sdiff_of_subset (mul_subset_mul_left hst)]
      norm_cast
      gcongr #?_
      refine fun x hx => mem_sdiff.mpr ⟨?_, ?_⟩
      · apply smul_finset_subset_smul (mem_union_left t has) (mem_sdiff.mp hx).1
      have hx' := (mem_sdiff.mp hx).2
      contrapose hx'
      obtain ⟨y, hyst, d, hd, hxyd⟩ := mem_mul.mp hx'
      obtain ⟨c, hc, hcx⟩ := mem_smul_finset.mp (mem_sdiff.mp hx).1
      rw [← hcx, ← eq_mul_inv_iff_mul_eq] at hxyd
      have hyC : y ∈ a • C.mulStab := by
        rw [hxyd, smul_mul_assoc, smul_mem_smul_finset_iff, ← mulStab_mul_mulStab]
        apply mul_mem_mul hc ((mem_mulStab hC).mpr (inv_smul_eq_iff.mpr _))
        exact Eq.symm ((mem_mulStab hC).mp (hst hd))
      replace hyst : y ∈ s := by
        apply or_iff_not_imp_right.mp (mem_union.mp hyst)
        contrapose hsC
        exact not_disjoint_iff.mpr ⟨y, hsC, hyC⟩
      rw [eq_mul_inv_iff_mul_eq, hcx] at hxyd
      rw [← hxyd]
      exact mul_mem_mul (mem_inter.mpr ⟨hyst, hyC⟩) hd


lemma inter_mul_sub_card_le {a : α} {s t C : Finset α} (has : a ∈ s)
    (hst : (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab ⊆ C.mulStab) :
    (#C.mulStab : ℤ) -
          #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) -
        #(t ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) ≤
      #((s ∪ t) * C.mulStab) -
        #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) := by
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp
  calc
    (#C.mulStab : ℤ) -
            #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) -
          #(t ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) ≤
        #(a • C.mulStab \
            ((s ∩ a • C.mulStab ∪ t ∩ a • C.mulStab) *
              (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab)) := by
      rw [card_sdiff_of_subset, Int.ofNat_sub (card_le_card _), card_smul_finset]
      · grw [union_mul, le_sub_iff_add_le, card_union_le]
        norm_num
      all_goals
        apply subset_trans (mul_subset_mul_left hst)
        rw [← union_inter_distrib_right]
        refine subset_trans (mul_subset_mul_right inter_subset_right) ?_
        simp only [smul_mul_assoc, mulStab_mul_mulStab, Subset.rfl]
    _ ≤ #((s ∪ t) * C.mulStab) -
          #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) := by
      rw [← Int.ofNat_sub (card_le_card (mul_subset_mul_left hst)),
        ← card_sdiff_of_subset (mul_subset_mul_left hst)]
      norm_cast
      apply card_le_card
      refine fun x hx => mem_sdiff.mpr ⟨?_, ?_⟩
      · apply smul_finset_subset_smul (mem_union_left t has) (mem_sdiff.mp hx).1
      have hx' := (mem_sdiff.mp hx).2
      contrapose hx'
      rw [← union_inter_distrib_right]
      obtain ⟨y, hyst, d, hd, hxyd⟩ := mem_mul.mp hx'
      obtain ⟨c, hc, hcx⟩ := mem_smul_finset.mp (mem_sdiff.mp hx).1
      rw [← hcx, ← eq_mul_inv_iff_mul_eq] at hxyd
      have hyC : y ∈ a • C.mulStab := by
        rw [hxyd, smul_mul_assoc, smul_mem_smul_finset_iff, ← mulStab_mul_mulStab]
        apply mul_mem_mul hc ((mem_mulStab hC).mpr (inv_smul_eq_iff.mpr _))
        exact Eq.symm ((mem_mulStab hC).mp (hst hd))
      rw [eq_mul_inv_iff_mul_eq, hcx] at hxyd
      rw [← hxyd]
      exact mul_mem_mul (mem_inter.mpr ⟨hyst, hyC⟩) hd


private lemma card_mul_add_card_lt (hC : C.Nonempty) (hs : s' ⊆ s) (ht : t' ⊆ t)
    (hCst : C ⊆ s * t) (hCst' : Disjoint C (s' * t')) :
    #(s' * t') + #s' < #(s * t) + #s :=
  add_lt_add_of_lt_of_le
      (by
        rw [← tsub_pos_iff_lt, ← card_sdiff_of_subset (mul_subset_mul hs ht), card_pos]
        exact hC.mono (subset_sdiff.2 ⟨hCst, hCst'⟩)) <|
    card_le_card hs

/-! ### Kneser's theorem -/

variable (s t)

/-- **Kneser's multiplication theorem**: A lower bound on the size of `s * t` in terms of its
stabilizer. -/

theorem mul_kneser :
    #(s * (s * t).mulStab) + #(t * (s * t).mulStab)
      ≤ #(s * t) + #(s * t).mulStab := by
  -- We're doing induction on `#(s * t) + #s` generalizing the group. This is a bit tricky
  -- in Lean.
  set n : ℕ := #(s * t) + #s with hn
  clear_value n
  induction n using Nat.strong_induction_on generalizing α with | h n ih =>
  subst hn
  -- The cases `s = ∅` and `t = ∅` are easily taken care of.
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  classical
  -- We distinguish whether `s * t` has trivial stabilizer.
  obtain hstab | hstab := ne_or_eq (s * t).mulStab 1
  · have image_coe_mul :
      ((s * t).image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) =
        s.image (↑) * t.image (↑) :=
      image_mul (QuotientGroup.mk' _ : α →* α ⧸ stabilizer α (↑(s * t) : Set α))
    suffices hineq :
      #(s * t).mulStab *
          (#(s.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) +
              #(t.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) -  1) ≤
        #(s * t) by
    -- now to prove that `#(s * (s * t).mulStab) = #(s * t).mulStab * #(s.image (↑))` and
    -- the analogous statement for `s` and `t` interchanged
    -- this will conclude the proof of the first case immediately
      rw [mul_tsub, mul_one, mul_add, tsub_le_iff_left, card_mulStab_mul_card_image_coe',
        card_mulStab_mul_card_image_coe'] at hineq
      convert! hineq using 1
      exact add_comm _ _
    refine le_of_le_of_eq (mul_le_mul_right ?_ _) (card_mul_card_eq_mulStab_card_mul_coe s t).symm
    have := ih _ ?_ (s.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) (t.image (↑)) rfl
    · classical
      simpa only [← image_coe_mul, mulStab_image_coe_quotient (hs.mul ht), mul_one,
        tsub_le_iff_right, card_one] using this
    rw [← image_coe_mul, card_mul_card_eq_mulStab_card_mul_coe]
    exact
      add_lt_add_of_lt_of_le
        (lt_mul_left ((hs.mul ht).image _).card_pos <|
          Finset.one_lt_card.2 ((hs.mul ht).mulStab_nontrivial.2 hstab))
        card_image_le
  -- Simplify the induction hypothesis a bit. We will only need it over `α` from now on.
  simp only [hstab, mul_one, card_one] at ih ⊢
  replace ih := fun s' t' h => @ih _ h α _ _ s' t' rfl
  obtain ⟨a, rfl⟩ | ⟨a, ha, b, hb, hab⟩ := hs.exists_eq_singleton_or_nontrivial
  · rw [card_singleton, card_singleton_mul, add_comm]
  have : b / a ∉ t.mulStab := by
    refine fun h => hab (Eq.symm (eq_of_div_eq_one ?_))
    replace h := subset_mulStab_mul_right hs h
    rw [hstab, mem_one] at h
    exact h
  simp only [mem_mulStab' ht, smul_eq_mul, Classical.not_forall, exists_prop] at this
  obtain ⟨c, hc, hbac⟩ := this
  set t' := (a / c) • t with ht'
  clear_value t'
  rw [← inv_smul_eq_iff] at ht'
  subst ht'
  rename' t' => t
  rw [mem_inv_smul_finset_iff, smul_eq_mul, div_mul_cancel] at hc
  rw [div_mul_comm, mem_inv_smul_finset_iff, smul_eq_mul, ← mul_assoc, div_mul_div_cancel',
    div_self', one_mul] at hbac
  rw [smul_finset_nonempty] at ht
  simp only [mul_smul_comm, mulStab_smul, card_smul_finset] at *
  have hst : (s ∩ t).Nonempty := ⟨_, mem_inter.2 ⟨ha, hc⟩⟩
  have hsts : s ∩ t ⊂ s :=
    ⟨inter_subset_left, not_subset.2 ⟨_, hb, fun h => hbac <| inter_subset_right h⟩⟩
  clear! a b
  set convergent : Set (Finset α) :=
    {C | C ⊆ s * t ∧ #(s ∩ t) + #((s ∪ t) * C.mulStab) ≤ #C + #C.mulStab}
  have convergent_nonempty : convergent.Nonempty := by
    refine ⟨s ∩ t * (s ∪ t), inter_mul_union_subset, (add_le_add_left (card_le_card <|
      subset_mul_left _ <| one_mem_mulStab.2 <| hst.mul <| hs.mono subset_union_left) _).trans <|
        ih (s ∩ t) (s ∪ t) ?_⟩
    exact add_lt_add_of_le_of_lt (card_le_card inter_mul_union_subset) (card_lt_card hsts)
  let C := argminOn (fun C : Finset α => #C.mulStab) _ convergent_nonempty
  set H := C.mulStab with hH
  obtain ⟨hCst, hCcard⟩ : C ∈ convergent := argminOn_mem _ _ _
  have hCmin (D : Finset α) (hDH : D.mulStab ⊂ H) : D ∉ convergent := fun hD ↦
    (card_lt_card hDH).not_ge <| argminOn_le (fun D : Finset α => #D.mulStab) _ hD
  clear_value C
  clear convergent_nonempty
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp [hst.ne_empty] at hCcard
  -- If the stabilizer of `C` is trivial, then
  -- `#s + #t - 1 = #(s ∩ t) + #(s ∪ t) - 1 = ≤ #C ≤ #(s * t)`
  obtain hCstab | hCstab := eq_singleton_or_nontrivial (one_mem_mulStab.2 hC)
  · simp only [hCstab, card_singleton, card_mul_singleton, card_inter_add_card_union] at hCcard
    grw [hCcard, hCst]
  exfalso
  have : ¬s * t * H ⊆ s * t := by
    rw [mul_subset_left_iff (hs.mul ht), hstab, ← coe_subset, coe_one]
    exact hCstab.coe.not_subset_singleton
  simp_rw [mul_subset_iff_left, Classical.not_forall, mem_mul] at this
  obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, hab⟩ := this
  set s₁ := s ∩ a • H with hs₁
  set s₂ := s ∩ b • H with hs₂
  set t₁ := t ∩ b • H with ht₁
  set t₂ := t ∩ a • H with ht₂
  have hs₁s : s₁ ⊆ s := inter_subset_left
  have hs₂s : s₂ ⊆ s := inter_subset_left
  have ht₁t : t₁ ⊆ t := inter_subset_left
  have ht₂t : t₂ ⊆ t := inter_subset_left
  have has₁ : a ∈ s₁ := mem_inter.mpr ⟨ha, mem_smul_finset.2 ⟨1, one_mem_mulStab.2 hC, mul_one _⟩⟩
  have hbt₁ : b ∈ t₁ := mem_inter.mpr ⟨hb, mem_smul_finset.2 ⟨1, one_mem_mulStab.2 hC, mul_one _⟩⟩
  have hs₁ne : s₁.Nonempty := ⟨_, has₁⟩
  have ht₁ne : t₁.Nonempty := ⟨_, hbt₁⟩
  set C₁ := C ∪ s₁ * t₁
  set C₂ := C ∪ s₂ * t₂
  set H₁ := (s₁ * t₁).mulStab with hH₁
  set H₂ := (s₂ * t₂).mulStab
  have hC₁st : C₁ ⊆ s * t := union_subset hCst (mul_subset_mul hs₁s ht₁t)
  have hC₂st : C₂ ⊆ s * t := union_subset hCst (mul_subset_mul hs₂s ht₂t)
  have hstabH₁ : s₁ * t₁ ⊆ (a * b) • H := by
    rw [hH, ← mulStab_mul_mulStab C, ← smul_mul_smul_comm]
    apply mul_subset_mul inter_subset_right inter_subset_right
  have hstabH₂ : s₂ * t₂ ⊆ (a * b) • H := by
    rw [hH, ← mulStab_mul_mulStab C, ← smul_mul_smul_comm, mul_comm s₂ t₂]
    apply mul_subset_mul inter_subset_right inter_subset_right
  have hCst₁ := disjoint_of_subset_right hstabH₁ (disjoint_smul_mulStab hCst hab)
  have hCst₂ := disjoint_of_subset_right hstabH₂ (disjoint_smul_mulStab hCst hab)
  have hst₁ : #(s₁ * t₁) + #s₁ < #(s * t) + #s :=
    card_mul_add_card_lt hC hs₁s ht₁t hCst hCst₁
  have hst₂ : #(s₂ * t₂) + #s₂ < #(s * t) + #s :=
    card_mul_add_card_lt hC hs₂s ht₂t hCst hCst₂
  have hC₁stab : C₁.mulStab = H₁ := mulStab_union hs₁ne ht₁ne hab hCst₁
  have hH₁H : H₁ ⊂ H := mulStab_mul_ssubset_mulStab hs₁ne ht₁ne hab
  have aux1₁ :=
    mul_aux1 (ih _ _ hst₁) hCcard
      (not_le.1 fun h => hCmin _ (hC₁stab.trans_ssubset hH₁H) ⟨hC₁st, h⟩) hC₁stab hCst₁
  obtain ht₂ | ht₂ne := t₂.eq_empty_or_nonempty
  · have aux₁_contr :=
      disjoint_mul_sub_card_le b (hs₁s has₁) (disjoint_iff_inter_eq_empty.2 ht₂) hH₁H.subset
    linarith [aux1₁, aux₁_contr, Int.natCast_nonneg #(t₁ * (s₁ * t₁).mulStab)]
  obtain hs₂ | hs₂ne := s₂.eq_empty_or_nonempty
  · have aux1₁_contr :
      (#C.mulStab : ℤ) - #(t₁ * (s₁ * t₁).mulStab) ≤
        #((s ∪ t) * C.mulStab) - #((s ∪ t) * (s₁ * t₁).mulStab) := by
      simpa [union_comm, mul_comm s₁ t₁] using
        disjoint_mul_sub_card_le a (ht₁t hbt₁) (disjoint_iff_inter_eq_empty.2 hs₂)
          (by rw [mul_comm]; exact hH₁H.subset)
    linarith [aux1₁, aux1₁_contr, Int.natCast_nonneg #(s₁ * (s₁ * t₁).mulStab)]
  have hC₂stab : C₂.mulStab = H₂ := mulStab_union hs₂ne ht₂ne (by rwa [mul_comm]) hCst₂
  have hH₂H : H₂ ⊂ H := mulStab_mul_ssubset_mulStab hs₂ne ht₂ne (by rwa [mul_comm])
  have aux1₂ :=
    mul_aux1 (ih _ _ hst₂) hCcard
      (not_le.1 fun h => hCmin _ (hC₂stab.trans_ssubset hH₂H) ⟨hC₂st, h⟩) hC₂stab hCst₂
  obtain habH | habH := eq_or_ne (a • H) (b • H)
  · rw [hH₁, hs₁, ht₁, ← habH, hH] at hH₁H
    refine aux1₁.not_ge ?_
    simp only [hs₁, ht₁, ← habH, inter_mul_sub_card_le (hs₁s has₁) hH₁H.subset, H]
  -- temporarily skipping deduction of inequality (2)
  set S := a • H \ (s₁ ∪ t₂) with hS
  set T := b • H \ (s₂ ∪ t₁) with hT
  have hST : Disjoint S T :=
    (C.pairwiseDisjoint_smul_finset_mulStab (Set.mem_range_self _) (Set.mem_range_self _)
          habH).mono
      sdiff_le sdiff_le
  have hSst : S ⊆ a • H \ (s ∪ t) := by
    simp only [hS, hs₁, ht₂, ← union_inter_distrib_right, sdiff_inter_self_right, Subset.rfl]
  have hTst : T ⊆ b • H \ (s ∪ t) := by
    simp only [hT, hs₂, ht₁, ← union_inter_distrib_right, sdiff_inter_self_right, Subset.rfl]
  have hSTst : Disjoint (S ∪ T) (s ∪ t) := (subset_sdiff.1 hSst).2.sup_left (subset_sdiff.1 hTst).2
  have hstconv : s * t ∉ convergent := by
    apply hCmin (s * t)
    rw [hstab]
    refine (hC.mulStab_nontrivial.mp hCstab).symm.ssubset_of_subset ?_
    simp only [one_subset, one_mem_mulStab, hC]
  simp only [Set.mem_ofPred_eq, Subset.rfl, true_and, not_le, hstab, mul_one, card_one,
    convergent] at hstconv
  zify at hstconv
  have hSTcard : (#S : ℤ) + #T + #(s ∪ t) ≤ #((s ∪ t) * H) := by
    norm_cast
    conv_lhs => rw [← card_union_of_disjoint hST, ← card_union_of_disjoint hSTst, ← mul_one (s ∪ t)]
    refine card_le_card
      (union_subset (union_subset ?_ ?_) <| mul_subset_mul_left <| one_subset.2 hC.one_mem_mulStab)
    · exact hSst.trans (sdiff_subset.trans <| smul_finset_subset_smul <| mem_union_left _ ha)
    · exact hTst.trans (sdiff_subset.trans <| smul_finset_subset_smul <| mem_union_right _ hb)
  have hH₁ne : H₁.Nonempty := (hs₁ne.mul ht₁ne).mulStab
  have hH₂ne : H₂.Nonempty := (hs₂ne.mul ht₂ne).mulStab
  -- Now we prove inequality (2)
  have aux2₁ : (#s₁ : ℤ) + #t₁ + #H₁ ≤ #H := by
    rw [← le_sub_iff_add_le']
    refine (Int.le_of_dvd ((sub_nonneg_of_le <| Nat.cast_le.2 <| card_le_card <|
      mul_subset_mul_left hH₁H.subset).trans_lt aux1₁) <| dvd_sub
        (dvd_sub (card_mulStab_dvd_card_mulStab (hs₁ne.mul ht₁ne) hH₁H.subset).natCast
          (card_mulStab_dvd_card_mul_mulStab _ _).natCast) <|
        (card_mulStab_dvd_card_mul_mulStab _ _).natCast).trans ?_
    rw [sub_sub]
    gcongr _ - (Nat.cast ?_ + Nat.cast ?_) <;> exact card_le_card_mul_right hH₁ne
  have aux2₂ : (#s₂ : ℤ) + #t₂ + #H₂ ≤ #H := by
    rw [← le_sub_iff_add_le']
    refine (Int.le_of_dvd ((sub_nonneg_of_le <| Nat.cast_le.2 <| card_le_card <|
      mul_subset_mul_left hH₂H.subset).trans_lt aux1₂) <| dvd_sub
        (dvd_sub (card_mulStab_dvd_card_mulStab (hs₂ne.mul ht₂ne) hH₂H.subset).natCast
          (card_mulStab_dvd_card_mul_mulStab _ _).natCast) <|
        (card_mulStab_dvd_card_mul_mulStab _ _).natCast).trans ?_
    rw [sub_sub]
    exact sub_le_sub_left (add_le_add (Nat.cast_le.2 <| card_le_card_mul_right hH₂ne) <|
      Nat.cast_le.2 <| card_le_card_mul_right hH₂ne) _
  -- Now we deduce inequality (3) using the above lemma in addition to the facts that `s * t` is not
  -- convergent and then induction hypothesis applied to `sᵢ` and `tᵢ`
  have aux3₁ : (#S : ℤ) + #T + #s₁ + #t₁ - #H₁ < #H :=
    calc
      (#S : ℤ) + #T + #s₁ + #t₁ - #H₁
        < #S + #T + #(s ∪ t) + #(s ∩ t) - #(s * t) + #(s₁ * t₁) := by
        have ih₁ :=
          (add_le_add (card_le_card_mul_right hH₁ne) <| card_le_card_mul_right hH₁ne).trans
            (ih _ _ hst₁)
        zify at ih₁
        linarith [hstconv, ih₁]
      _ ≤ #((s ∪ t) * H) + #(s ∩ t) - #C := by
        suffices (#C : ℤ) + #(s₁ * t₁) ≤ #(s * t) by linarith [this, hSTcard]
        · norm_cast
          simpa only [← card_union_of_disjoint hCst₁] using card_le_card hC₁st
      _ ≤ #H := by
        simpa only [sub_le_iff_le_add, ← Int.natCast_add, Int.ofNat_le, add_comm _ #C,
          add_comm _ #(s ∩ t)] using hCcard
  have aux3₂ : (#S : ℤ) + #T + #s₂ + #t₂ - #H₂ < #H :=
    calc
      (#S : ℤ) + #T + #s₂ + #t₂ - #H₂
       < #S + #T + #(s ∪ t) + #(s ∩ t) - #(s * t) + #(s₂ * t₂) := by
        have ih₂ :=
          (add_le_add (card_le_card_mul_right hH₂ne) <| card_le_card_mul_right hH₂ne).trans
            (ih _ _ hst₂)
        zify at hstconv ih₂
        linarith [ih₂]
      _ ≤ #((s ∪ t) * H) + #(s ∩ t) - #C := by
        suffices (#C : ℤ) + #(s₂ * t₂) ≤ #(s * t) by linarith [this, hSTcard]
        · norm_cast
          simpa only [← card_union_of_disjoint hCst₂] using card_le_card hC₂st
      _ ≤ #H := by
        simpa only [sub_le_iff_le_add, ← Int.natCast_add, Int.ofNat_le, add_comm _ #C,
          add_comm _ #(s ∩ t)] using hCcard
  have aux4₁ : #H ≤ #S + (#s₁ + #t₂) := by
    grw [← card_smul_finset a H, card_le_card_sdiff_add_card, card_union_le]
  have aux4₂ : #H ≤ #T + (#s₂ + #t₁) := by
    grw [← card_smul_finset b H, card_le_card_sdiff_add_card, card_union_le]
  linarith [aux2₁, aux2₂, aux3₁, aux3₂, aux4₁, aux4₂]

/-- The strict version of **Kneser's multiplication theorem**. If the LHS of `Finset.mul_kneser`
does not equal the RHS, then it is in fact much smaller. -/

lemma mul_strict_kneser (h : #(s * (s * t).mulStab) + #(t * (s * t).mulStab) <
      #(s * t) + #(s * t).mulStab) :
    #(s * (s * t).mulStab) + #(t * (s * t).mulStab) ≤ #(s * t) :=
  Nat.le_of_lt_add_of_dvd h
      ((card_mulStab_dvd_card_mul_mulStab _ _).add <| card_mulStab_dvd_card_mul_mulStab _ _) <|
    card_mulStab_dvd_card _

end Finset

namespace Finset
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {s t : Finset G}

def addStab (S : Finset G) : Finset G := mulStab (α := Multiplicative G) S

lemma Nonempty.addStab (hs : s.Nonempty) : s.addStab.Nonempty :=
  Nonempty.mulStab (α := Multiplicative G) (s := s) hs

lemma addStab_add_addStab (S : Finset G) : S.addStab + S.addStab = S.addStab :=
  mulStab_mul_mulStab (α := Multiplicative G) S

lemma add_addStab (S : Finset G) : S + S.addStab = S :=
  mul_mulStab (α := Multiplicative G) S

lemma subset_addStab_add_left (ht : t.Nonempty) : s.addStab ⊆ (s + t).addStab :=
  subset_mulStab_mul_left (α := Multiplicative G) (s := s) (t := t) ht

lemma add_subset_left_iff (hs : s.Nonempty) : s + t ⊆ s ↔ t ⊆ s.addStab :=
  mul_subset_left_iff (α := Multiplicative G) (s := s) (t := t) hs

lemma add_kneser (S T : Finset G) :
    #(S + (S + T).addStab) + #(T + (S + T).addStab) ≤ #(S + T) + #(S + T).addStab :=
  mul_kneser (α := Multiplicative G) S T

lemma coe_addStab (hs : s.Nonempty) :
    (s.addStab : Set G) = AddAction.stabilizer G (s : Set G) :=
  coe_mulStab (α := Multiplicative G) (s := s) hs

lemma card_addStab_add_card_image_coe' (S T : Finset G)
    [dec : DecidableEq (G ⧸ AddAction.stabilizer G (T : Set G))] :
    #T.addStab * #(S.image ((↑) : G → G ⧸ AddAction.stabilizer G (T : Set G))) =
    #(S + T.addStab) :=
  @card_mulStab_mul_card_image_coe' (Multiplicative G) _ _ S T dec
end Finset

namespace Erdos345

open scoped Pointwise

theorem group_sumset_nonempty {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [DecidableEq G]
    (I : Finset ι) (A : ι → Finset G) (hA : ∀ i ∈ I, (A i).Nonempty) :
    (∑ i ∈ I, A i).Nonempty := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (hA i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hA j (Finset.mem_insert_of_mem hj)))

theorem sumset_add_idempotent {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [DecidableEq G]
    (I : Finset ι) (hI : I.Nonempty) (A : ι → Finset G) (H : Finset G) (hH : H + H = H) :
    (∑ i ∈ I, (A i + H)) = (∑ i ∈ I, A i) + H := by
  induction I using Finset.induction_on with
  | empty => simp at hI
  | @insert i I hi ih =>
    by_cases hempty : I = ∅
    · subst I
      simp
    · have hI' : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ih hI']
      calc
        A i + H + ((∑ j ∈ I, A j) + H) = (A i + ∑ j ∈ I, A j) + (H + H) := by ac_rfl
        _ = _ := by rw [hH]

theorem stabilizer_subset_group_sumset {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [DecidableEq G]
    (I : Finset ι) (hI : I.Nonempty) (A : ι → Finset G) (H : Finset G)
    (hA : ∀ i ∈ I, (A i).Nonempty) (hH : ∀ i ∈ I, H ⊆ (A i).addStab) :
    H ⊆ (∑ i ∈ I, A i).addStab := by
  obtain ⟨i, hi⟩ := hI
  rw [← Finset.add_sum_erase I A hi]
  exact (hH i hi).trans (Finset.subset_addStab_add_left
    (group_sumset_nonempty (I.erase i) A (fun j hj => hA j (Finset.mem_of_mem_erase hj))))

theorem multiple_kneser_fixed_stabilizer {ι G : Type*} [DecidableEq ι]
    [AddCommGroup G] [DecidableEq G] (I : Finset ι) (hI : I.Nonempty)
    (A : ι → Finset G) (H : Finset G)
    (hA : ∀ i ∈ I, (A i).Nonempty) (hH : ∀ i ∈ I, A i + H = A i)
    (hstab : (∑ i ∈ I, A i).addStab = H) :
    (∑ i ∈ I, (A i).card) + H.card ≤
      (∑ i ∈ I, A i).card + I.card * H.card := by
  induction I using Finset.induction_on with
  | empty => simp at hI
  | @insert i I hi ih =>
    by_cases hempty : I = ∅
    · subst I
      simp
    · have hI' : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      have hrest : ∀ j ∈ I, (A j).Nonempty := fun j hj => hA j (Finset.mem_insert_of_mem hj)
      have hAi := hA i (Finset.mem_insert_self _ _)
      have hprefix := group_sumset_nonempty I A hrest
      have hle : (∑ j ∈ I, A j).addStab ⊆ H := by
        rw [Finset.sum_insert hi] at hstab
        rw [← hstab, add_comm (A i)]
        exact Finset.subset_addStab_add_left hAi
      have hge : H ⊆ (∑ j ∈ I, A j).addStab := by
        apply stabilizer_subset_group_sumset I hI' A H hrest
        intro j hj
        apply (Finset.add_subset_left_iff (hrest j hj)).mp
        exact (hH j (Finset.mem_insert_of_mem hj)).le
      have hprefixstab : (∑ j ∈ I, A j).addStab = H := Finset.Subset.antisymm hle hge
      have hrec := ih hI' hrest (fun j hj => hH j (Finset.mem_insert_of_mem hj)) hprefixstab
      have hprefixH : (∑ j ∈ I, A j) + H = ∑ j ∈ I, A j := by
        rw [← hprefixstab, Finset.add_addStab]
      have hstep := Finset.add_kneser (A i) (∑ j ∈ I, A j)
      rw [Finset.sum_insert hi] at hstab
      rw [hstab, hH i (Finset.mem_insert_self _ _), hprefixH] at hstep
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
        Nat.add_mul, one_mul]
      omega

/-- Kneser's inequality for an arbitrary finite nonempty family, with
the stabilizer of its actual full sumset. -/
theorem multiple_kneser {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [DecidableEq G]
    (I : Finset ι) (hI : I.Nonempty) (A : ι → Finset G)
    (hA : ∀ i ∈ I, (A i).Nonempty) :
    let H := (∑ i ∈ I, A i).addStab
    (∑ i ∈ I, (A i + H).card) ≤ (∑ i ∈ I, A i).card + (I.card - 1) * H.card := by
  classical
  dsimp only
  let S := ∑ i ∈ I, A i
  let H := S.addStab
  have hS : S.Nonempty := group_sumset_nonempty I A hA
  have hH : H.Nonempty := hS.addStab
  have hidem : H + H = H := Finset.addStab_add_addStab S
  have hsum : (∑ i ∈ I, (A i + H)) = S := by
    rw [sumset_add_idempotent I hI A H hidem]
    exact Finset.add_addStab S
  have hfixed (i : ι) (_hi : i ∈ I) : (A i + H) + H = A i + H := by
    rw [add_assoc, hidem]
  have hbound := multiple_kneser_fixed_stabilizer I hI (fun i => A i + H) H
    (fun i hi => (hA i hi).add hH) hfixed (by rw [hsum])
  rw [hsum] at hbound
  have hcard : 0 < I.card := Finset.card_pos.mpr hI
  have heq : I.card = (I.card - 1) + 1 := by omega
  rw [heq, Nat.add_mul, one_mul] at hbound
  change (∑ i ∈ I, (A i + H).card) ≤ S.card + (I.card - 1) * H.card
  omega

end Erdos345

-- Erdos345.QuotientFiberBounds 35

namespace Erdos345

open scoped Classical Pointwise

theorem quotient_full_fiber_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : AddSubgroup G) [DecidableEq (G ⧸ H)] (c : G ⧸ H) :
    ((Finset.univ : Finset G).filter (fun a => QuotientAddGroup.mk a = c)).card = Nat.card H := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card]
  have h := Fintype.card_congr (QuotientAddGroup.preimageMkEquivAddSubgroupProdSet H ({c} : Set (G ⧸ H)))
  simpa only [Set.preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Fintype.card_prod,
    Fintype.card_unique, mul_one, Fintype.card_subtype] using h

theorem quotient_fiber_card_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : AddSubgroup G) [DecidableEq (G ⧸ H)] (S : Finset G) (c : G ⧸ H) :
    (S.filter (fun a => QuotientAddGroup.mk a = c)).card ≤ Nat.card H := by
  classical
  rw [← quotient_full_fiber_card H c]
  apply Finset.card_le_card
  exact Finset.filter_subset_filter _ (Finset.subset_univ _)

theorem quotient_fiber_defect_bound {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : AddSubgroup G) [DecidableEq (G ⧸ H)] (S : Finset G) (c : G ⧸ H)
    (hc : c ∈ S.image QuotientAddGroup.mk) :
    S.card + Nat.card H ≤ (S.filter (fun a => QuotientAddGroup.mk a = c)).card +
      (S.image (QuotientAddGroup.mk : G → G ⧸ H)).card * Nat.card H :=
  fiber_card_defect_bound S (QuotientAddGroup.mk : G → G ⧸ H) c (Nat.card H)
    hc (fun b _ => quotient_fiber_card_le H S b)

end Erdos345

-- Erdos345.StabilizerQuotientCard 61

namespace Erdos345

open scoped Classical Pointwise

theorem stabilizer_natCard {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (R : Finset G) (hR : R.Nonempty) :
    Nat.card (AddAction.stabilizer G (R : Set G)) = R.addStab.card := by
  have heq := Finset.coe_addStab hR
  have hc := Nat.card_congr (Equiv.cast (congrArg (fun S : Set G => ↥S) heq))
  calc
    Nat.card (AddAction.stabilizer G (R : Set G)) = Nat.card R.addStab := hc.symm
    _ = R.addStab.card := Nat.card_eq_finsetCard _

theorem stabilizer_quotient_saturation_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (R S : Finset G) [DecidableEq (G ⧸ AddAction.stabilizer G (R : Set G))]
    (hR : R.Nonempty) :
    (S.image (QuotientAddGroup.mk : G → G ⧸ AddAction.stabilizer G (R : Set G))).card *
      Nat.card (AddAction.stabilizer G (R : Set G)) = (S + R.addStab).card := by
  rw [stabilizer_natCard R hR, Nat.mul_comm]
  convert Finset.card_addStab_add_card_image_coe' S R using 1

theorem stabilizer_quotient_self_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (R : Finset G) [DecidableEq (G ⧸ AddAction.stabilizer G (R : Set G))]
    (hR : R.Nonempty) :
    R.card = (R.image (QuotientAddGroup.mk : G → G ⧸ AddAction.stabilizer G (R : Set G))).card *
      Nat.card (AddAction.stabilizer G (R : Set G)) := by
  simpa only [Finset.add_addStab] using (stabilizer_quotient_saturation_card R R hR).symm

theorem stabilizer_quotient_mem_image {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (R S : Finset G) [DecidableEq (G ⧸ AddAction.stabilizer G (R : Set G))]
    (hR : R.Nonempty) (g : G) :
    QuotientAddGroup.mk g ∈
        S.image (QuotientAddGroup.mk : G → G ⧸ AddAction.stabilizer G (R : Set G)) ↔
      g ∈ S + R.addStab := by
  classical
  constructor
  · intro hg
    obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp hg
    change (QuotientAddGroup.mk' (AddAction.stabilizer G (R : Set G))) s =
      (QuotientAddGroup.mk' (AddAction.stabilizer G (R : Set G))) g at heq
    obtain ⟨z, hz, hsz⟩ := (QuotientAddGroup.mk'_eq_mk' _).mp heq
    have hz' : z ∈ R.addStab := by
      change z ∈ (R.addStab : Set G)
      rw [Finset.coe_addStab hR]
      exact hz
    exact Finset.mem_add.mpr ⟨s, hs, z, hz', hsz⟩
  · intro hg
    obtain ⟨s, hs, z, hz, rfl⟩ := Finset.mem_add.mp hg
    apply Finset.mem_image.mpr
    refine ⟨s, hs, ?_⟩
    change (QuotientAddGroup.mk' (AddAction.stabilizer G (R : Set G))) s =
      (QuotientAddGroup.mk' (AddAction.stabilizer G (R : Set G))) (s + z)
    apply (QuotientAddGroup.mk'_eq_mk' _).mpr
    refine ⟨z, ?_, rfl⟩
    change z ∈ (AddAction.stabilizer G (R : Set G) : Set G)
    rw [← Finset.coe_addStab hR]
    exact hz

end Erdos345

-- Erdos345.FiniteFiberPartition 49

namespace Erdos345

theorem image_filter_mem {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → β) (P : Finset β) :
    (S.filter (fun a => f a ∈ P)).image f = S.image f ∩ P := by
  ext b
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
  constructor
  · rintro ⟨a, ⟨ha, hp⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, hp⟩
  · rintro ⟨⟨a, ha, rfl⟩, hp⟩
    exact ⟨a, ⟨ha, hp⟩, rfl⟩

theorem image_filter_mem_preimage {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (S : Finset α) (f : α → β) (g : β → γ) (P : Finset γ) :
    (S.filter (fun a => g (f a) ∈ P)).image f =
      (S.image f).filter (fun b => g b ∈ P) := by
  ext b
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨a, ⟨ha, hp⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, hp⟩
  · rintro ⟨⟨a, ha, rfl⟩, hp⟩
    exact ⟨a, ⟨ha, hp⟩, rfl⟩

theorem fiber_partition_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → β) (P : Finset β) :
    (S.filter (fun a => f a ∈ P)).card +
        (S.filter (fun a => f a ∈ S.image f \ P)).card = S.card := by
  have heq : S.filter (fun a => f a ∈ S.image f \ P) =
      S.filter (fun a => f a ∉ P) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · exact fun h => ⟨h.1, Finset.mem_image_of_mem f h.1, h.2⟩
  rw [heq]
  exact Finset.card_filter_add_card_filter_not ..

theorem fiber_region_card_eq_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → β) (P : Finset β) :
    (S.filter (fun a => f a ∈ P)).card =
      ∑ b ∈ P, (S.filter (fun a => f a = b)).card := by
  exact (Finset.sum_card_fiberwise_eq_card_filter S P f).symm

end Erdos345

-- Erdos345.QuotientRegionGrowth 58

namespace Erdos345

open scoped Classical Pointwise

theorem quotient_region_residue_image (S T : Finset ℕ) (q : ℕ) [NeZero q]
    (hR : (naturalResidueImage S q).Nonempty)
    (hsat : naturalResidueImage T q + (naturalResidueImage S q).addStab ⊆
      naturalResidueImage S q) :
    let R := naturalResidueImage S q
    let P := naturalResidueImage T q
    let H := AddAction.stabilizer (ZMod q) (R : Set (ZMod q))
    let U := S.filter (fun n : ℕ => QuotientAddGroup.mk (n : ZMod q) ∈
      P.image (QuotientAddGroup.mk : ZMod q → ZMod q ⧸ H))
    naturalResidueImage U q = P + R.addStab := by
  dsimp only
  rw [naturalResidueImage, image_filter_mem_preimage]
  ext r
  simp only [Finset.mem_filter]
  rw [stabilizer_quotient_mem_image _ _ hR]
  exact ⟨fun h => h.2, fun h => ⟨hsat h, h⟩⟩

theorem quotient_old_region_growth (S T : Finset ℕ) (q : ℕ) (hq : 0 < q) [NeZero q]
    (hR : (naturalResidueImage S q).Nonempty)
    (hT : T ⊆ S) (htrans : T.image (fun n => n + q) ⊆ S)
    (hsat : naturalResidueImage T q + (naturalResidueImage S q).addStab ⊆
      naturalResidueImage S q) :
    let R := naturalResidueImage S q
    let P := naturalResidueImage T q
    let H := AddAction.stabilizer (ZMod q) (R : Set (ZMod q))
    T.card + (P + R.addStab).card ≤
      (S.filter (fun n : ℕ => QuotientAddGroup.mk (n : ZMod q) ∈
        P.image (QuotientAddGroup.mk : ZMod q → ZMod q ⧸ H))).card := by
  dsimp only
  let R := naturalResidueImage S q
  let P := naturalResidueImage T q
  let H := AddAction.stabilizer (ZMod q) (R : Set (ZMod q))
  let U := S.filter (fun n : ℕ => QuotientAddGroup.mk (n : ZMod q) ∈
    P.image (QuotientAddGroup.mk : ZMod q → ZMod q ⧸ H))
  have hTU : T ⊆ U := by
    intro n hn
    exact Finset.mem_filter.mpr ⟨hT hn,
      Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hn)⟩
  have htranslate : T.image (fun n => n + q) ⊆ U := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    apply Finset.mem_filter.mpr
    refine ⟨htrans (Finset.mem_image_of_mem _ hm), ?_⟩
    simp only [Nat.cast_add, ZMod.natCast_self, add_zero]
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hm)
  have hb := endpoint_extension_card_growth T U q hq hTU htranslate
  rw [quotient_region_residue_image S T q hR hsat] at hb
  exact hb

end Erdos345

-- Erdos345.AdditiveProjection 60

namespace Erdos345

open scoped Pointwise

theorem image_indexed_sumset {ι M N : Type*} [DecidableEq ι]
    [AddCommMonoid M] [AddCommMonoid N] [DecidableEq M] [DecidableEq N]
    (I : Finset ι) (A : ι → Finset M) (f : M →+ N) :
    (∑ i ∈ I, A i).image f = ∑ i ∈ I, (A i).image f := by
  induction I using Finset.induction_on with
  | empty =>
    change ({0} : Finset M).image f = ({0} : Finset N)
    simp
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.image_add, ih]

theorem indexed_sumset_card_add {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (A : ι → Finset ℕ) (hA : ∀ i ∈ I, (A i).Nonempty) :
    (∑ i ∈ I, (A i).card) + 1 ≤ (∑ i ∈ I, A i).card + I.card := by
  have h := indexed_sumset_card_lower I A hA
  have heq : (∑ i ∈ I, (A i).card) = (∑ i ∈ I, ((A i).card - 1)) + I.card := by
    calc
      _ = ∑ i ∈ I, ((A i).card - 1 + 1) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hp := Finset.card_pos.mpr (hA i hi)
        omega
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_id]
  omega

theorem sum_of_input_fibers_subset {ι G : Type*} [DecidableEq ι] [AddCommMonoid G] [DecidableEq G]
    (I : Finset ι) (A : ι → Finset ℕ) (f : ℕ →+ G) (b : ι → G) :
    (∑ i ∈ I, (A i).filter (fun n => f n = b i)) ⊆
      (∑ i ∈ I, A i).filter (fun n => f n = ∑ i ∈ I, b i) := by
  classical
  intro n hn
  obtain ⟨a, ha, rfl⟩ := (mem_indexed_sumset I (fun i => (A i).filter (fun n => f n = b i)) n).mp hn
  apply Finset.mem_filter.mpr
  constructor
  · exact (mem_indexed_sumset I A _).mpr ⟨a, (fun i hi => (Finset.mem_filter.mp (ha i hi)).1), rfl⟩
  · rw [map_sum]
    exact Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp (ha i hi)).2)

theorem sumset_fiber_card_bound {ι G : Type*} [DecidableEq ι] [AddCommMonoid G] [DecidableEq G]
    (I : Finset ι) (A : ι → Finset ℕ) (f : ℕ →+ G) (b : ι → G)
    (hb : ∀ i ∈ I, b i ∈ (A i).image f) :
    (∑ i ∈ I, ((A i).filter (fun n => f n = b i)).card) + 1 ≤
      ((∑ i ∈ I, A i).filter (fun n => f n = ∑ i ∈ I, b i)).card + I.card := by
  classical
  have hnon : ∀ i ∈ I, ((A i).filter (fun n => f n = b i)).Nonempty := by
    intro i hi
    obtain ⟨n, hn, hnb⟩ := Finset.mem_image.mp (hb i hi)
    exact ⟨n, Finset.mem_filter.mpr ⟨hn, hnb⟩⟩
  have hcard := Finset.card_le_card (sum_of_input_fibers_subset I A f b)
  exact (indexed_sumset_card_add I (fun i => (A i).filter (fun n => f n = b i)) hnon).trans
    (Nat.add_le_add_right hcard _)

end Erdos345

-- Erdos345.QuotientSumsetFibers 58

namespace Erdos345

open scoped Classical Pointwise

/-- A lower bound on each occupied quotient-class fiber of an integer
sumset. It combines the coset deficit bound with ordered sumset growth. -/
theorem quotient_sumset_fiber_bound {ι G : Type*} [DecidableEq ι]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    (I : Finset ι) (A : ι → Finset ℕ) (f : ℕ →+ G) (H : AddSubgroup G) [DecidableEq (G ⧸ H)]
    (b : ι → G ⧸ H)
    (hb : ∀ i ∈ I, b i ∈ ((A i).image f).image (QuotientAddGroup.mk : G → G ⧸ H)) :
    (∑ i ∈ I, ((A i).image f).card) + I.card * Nat.card H + 1 ≤
      ((∑ i ∈ I, A i).filter (fun n => QuotientAddGroup.mk (f n) = ∑ i ∈ I, b i)).card + I.card +
        ∑ i ∈ I, (((A i).image f).image (QuotientAddGroup.mk : G → G ⧸ H)).card * Nat.card H := by
  classical
  have heach (i : ι) (hi : i ∈ I) :
      ((A i).image f).card + Nat.card H ≤
        ((A i).filter (fun n => QuotientAddGroup.mk (f n) = b i)).card +
          (((A i).image f).image (QuotientAddGroup.mk : G → G ⧸ H)).card * Nat.card H := by
    have hd := quotient_fiber_defect_bound H ((A i).image f) (b i) (hb i hi)
    have hl := fiber_card_le_preimage_card (A i) f (QuotientAddGroup.mk : G → G ⧸ H) (b i)
    exact hd.trans (Nat.add_le_add_right hl _)
  have hsum := Finset.sum_le_sum heach
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at hsum
  have hb' (i : ι) (hi : i ∈ I) :
      b i ∈ (A i).image ((QuotientAddGroup.mk' H).comp f) := by
    change b i ∈ (A i).image (fun n => QuotientAddGroup.mk (f n))
    have hh := hb i hi
    rw [Finset.image_image] at hh
    exact hh
  have hc := sumset_fiber_card_bound I A ((QuotientAddGroup.mk' H).comp f) b hb'
  change (∑ i ∈ I, ((A i).filter (fun n => QuotientAddGroup.mk (f n) = b i)).card) + 1 ≤
    ((∑ i ∈ I, A i).filter (fun n => QuotientAddGroup.mk (f n) = ∑ i ∈ I, b i)).card + I.card at hc
  omega

theorem quotient_sumset_fiber_bound_of_mem {ι G : Type*} [DecidableEq ι]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    (I : Finset ι) (A : ι → Finset ℕ) (f : ℕ →+ G) (H : AddSubgroup G) [DecidableEq (G ⧸ H)] (c : G ⧸ H)
    (hc : c ∈ ((∑ i ∈ I, A i).image f).image (QuotientAddGroup.mk : G → G ⧸ H)) :
    (∑ i ∈ I, ((A i).image f).card) + I.card * Nat.card H + 1 ≤
      ((∑ i ∈ I, A i).filter (fun n => QuotientAddGroup.mk (f n) = c)).card + I.card +
        ∑ i ∈ I, (((A i).image f).image (QuotientAddGroup.mk : G → G ⧸ H)).card * Nat.card H := by
  classical
  have hci : c ∈ ∑ i ∈ I, ((A i).image f).image (QuotientAddGroup.mk' H) := by
    rw [← image_indexed_sumset I (fun i => (A i).image f) (QuotientAddGroup.mk' H),
      ← image_indexed_sumset I A f]
    exact hc
  change c ∈ ((∑ i ∈ I, ((A i).image f).image (QuotientAddGroup.mk' H) : Finset (G ⧸ H)) : Set (G ⧸ H)) at hci
  rw [Finset.coe_sum, Set.mem_finsetSum] at hci
  obtain ⟨b, hb, hsum⟩ := hci
  have h := quotient_sumset_fiber_bound I A f H b (fun i hi => hb hi)
  rw [hsum] at h
  exact h

end Erdos345

-- Erdos345.StabilizedFiberBound 35

namespace Erdos345

open scoped Classical Pointwise

theorem stabilized_sumset_fiber_bound {ι G : Type*} [DecidableEq ι]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    (I : Finset ι) (A : ι → Finset ℕ) (f : ℕ →+ G) (R : Finset G)
    [DecidableEq (G ⧸ AddAction.stabilizer G (R : Set G))]
    (hR : R.Nonempty) (himage : R = (∑ i ∈ I, A i).image f)
    (c : G ⧸ AddAction.stabilizer G (R : Set G))
    (hc : c ∈ R.image (QuotientAddGroup.mk : G → G ⧸ AddAction.stabilizer G (R : Set G))) :
    (∑ i ∈ I, ((A i).image f).card) +
        I.card * Nat.card (AddAction.stabilizer G (R : Set G)) + 1 ≤
      ((∑ i ∈ I, A i).filter (fun n => QuotientAddGroup.mk (f n) = c)).card +
        I.card + ∑ i ∈ I, ((A i).image f + R.addStab).card := by
  classical
  have hc' : c ∈ ((∑ i ∈ I, A i).image f).image
      (QuotientAddGroup.mk : G → G ⧸ AddAction.stabilizer G (R : Set G)) := by
    rw [← himage]
    exact hc
  have hb := quotient_sumset_fiber_bound_of_mem I A f (AddAction.stabilizer G (R : Set G)) c hc'
  have heq : (∑ i ∈ I, (((A i).image f).image
      (QuotientAddGroup.mk : G → G ⧸ AddAction.stabilizer G (R : Set G))).card *
        Nat.card (AddAction.stabilizer G (R : Set G))) =
      ∑ i ∈ I, ((A i).image f + R.addStab).card := by
    apply Finset.sum_congr rfl
    intro i hi
    exact stabilizer_quotient_saturation_card R ((A i).image f) hR
  rw [heq] at hb
  exact hb

end Erdos345

-- Erdos345.PeriodicLiftingArithmetic 21

namespace Erdos345

/-- Arithmetic used to combine one new quotient class with Kneser's
deficit bound. All quantities are natural cardinalities. -/
theorem periodic_lifting_arithmetic (h d x z p r t k a s : ℕ)
    (hh : 0 < h) (ht : 0 < t) (hpr : p + t = r)
    (hz : z ≤ r * d + (h - 1) * d)
    (hbad : r * d + h ≤ x)
    (hk : k + (h + z) = x + h * d + 1)
    (hlift : a + p * d + t * k ≤ s) :
    a + x + 1 ≤ s + h := by
  have hh' : h - 1 + 1 = h := by omega
  have hz' : z + d ≤ r * d + h * d := by nlinarith
  have hdk : d ≤ k := by omega
  have ht' : t - 1 + 1 = t := by omega
  have hmul := Nat.mul_le_mul_left (t - 1) hdk
  nlinarith

end Erdos345

-- Erdos345.PeriodicSumsetLifting 108

namespace Erdos345

open scoped Classical Pointwise

set_option maxHeartbeats 400000 in
/-- Periodic lifting from a strict expansion in the stabilizer quotient.
No analytic or arithmetic progression hypothesis is hidden in this lemma. -/
theorem periodic_sumset_lifting {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (hI : I.Nonempty) (A : ι → Finset ℕ)
    (hA : ∀ i ∈ I, (A i).Nonempty) (T : Finset ℕ) (q : ℕ)
    (hq : 0 < q) [NeZero q]
    (hT : T ⊆ ∑ i ∈ I, A i)
    (htrans : T.image (fun n => n + q) ⊆ ∑ i ∈ I, A i)
    (hsat : naturalResidueImage T q + (naturalResidueImage (∑ i ∈ I, A i) q).addStab ⊆
      naturalResidueImage (∑ i ∈ I, A i) q)
    (hnew :
      let R := naturalResidueImage (∑ i ∈ I, A i) q
      let H := AddAction.stabilizer (ZMod q) (R : Set (ZMod q))
      (naturalResidueImage T q).image (QuotientAddGroup.mk : ZMod q → ZMod q ⧸ H) ⊂
        R.image (QuotientAddGroup.mk : ZMod q → ZMod q ⧸ H)) :
    T.card + (∑ i ∈ I, (naturalResidueImage (A i) q).card) + 1 ≤
      (∑ i ∈ I, A i).card + I.card := by
  classical
  let S := ∑ i ∈ I, A i
  let X := fun i => naturalResidueImage (A i) q
  let R := naturalResidueImage S q
  let P := naturalResidueImage T q
  let H := AddAction.stabilizer (ZMod q) (R : Set (ZMod q))
  let π := (QuotientAddGroup.mk' H)
  let Rq := R.image π
  let Pq := P.image π
  let C := Rq \ Pq
  let d := Nat.card H
  let h := I.card
  let x := ∑ i ∈ I, (X i).card
  let z := ∑ i ∈ I, (X i + R.addStab).card
  let f := Nat.castAddMonoidHom (ZMod q)
  let φ := π.comp f
  have hR : R.Nonempty := by
    exact Finset.image_nonempty.mpr (indexed_sumset_nonempty I A hA)
  have hRsum : R = ∑ i ∈ I, X i := image_indexed_sumset I A f
  have hRcard : R.card = Rq.card * d := stabilizer_quotient_self_card R hR
  have hPcard : (P + R.addStab).card = Pq.card * d :=
    (stabilizer_quotient_saturation_card R P hR).symm
  have hz : z ≤ Rq.card * d + (h - 1) * d := by
    have hb := multiple_kneser I hI X (fun i hi => Finset.image_nonempty.mpr (hA i hi))
    dsimp only at hb
    rw [← hRsum] at hb
    change z ≤ R.card + (h - 1) * R.addStab.card at hb
    rw [hRcard, ← stabilizer_natCard R hR] at hb
    exact hb
  have hglobal : T.card + R.card ≤ S.card := endpoint_extension_card_growth T S q hq hT htrans
  change T.card + x + 1 ≤ S.card + h
  by_cases hbad : R.card + h ≤ x
  · have hnew' : Pq ⊂ Rq := hnew
    have hC : C.Nonempty := Finset.sdiff_nonempty.mpr hnew'.not_superset
    have ht : 0 < C.card := Finset.card_pos.mpr hC
    have hpr : Pq.card + C.card = Rq.card := by
      have hb := Finset.card_sdiff_add_card_eq_card hnew'.subset
      change C.card + Pq.card = Rq.card at hb
      omega
    have hbad' : Rq.card * d + h ≤ x := by simpa only [hRcard] using hbad
    have hh : 0 < h := Finset.card_pos.mpr hI
    have hh' : h - 1 + 1 = h := by omega
    have hz' : z + d ≤ Rq.card * d + h * d := by nlinarith [hz]
    have hsz : h + z ≤ x + h * d + 1 := by omega
    let k := x + h * d + 1 - (h + z)
    have hk : k + (h + z) = x + h * d + 1 := Nat.sub_add_cancel hsz
    have hphi : S.image φ = Rq := by
      change S.image (fun n : ℕ => QuotientAddGroup.mk (n : ZMod q)) =
        (S.image (fun n : ℕ => (n : ZMod q))).image π
      rw [Finset.image_image]
      rfl
    let O := S.filter (fun n => φ n ∈ Pq)
    let U := S.filter (fun n => φ n ∈ C)
    have hpart : O.card + U.card = S.card := by
      have hb := fiber_partition_card S φ Pq
      rw [hphi] at hb
      exact hb
    have hold : T.card + Pq.card * d ≤ O.card := by
      have hb := quotient_old_region_growth S T q hq hR hT htrans hsat
      change T.card + (P + R.addStab).card ≤ O.card at hb
      rw [hPcard] at hb
      exact hb
    have hfiber : ∀ c ∈ C, k ≤ (S.filter (fun n => φ n = c)).card := by
      intro c hc
      have hcr : c ∈ R.image (QuotientAddGroup.mk : ZMod q → ZMod q ⧸ H) := by
        change c ∈ Rq
        exact (Finset.mem_sdiff.mp hc).1
      have hb := stabilized_sumset_fiber_bound I A f R hR rfl c hcr
      change x + h * d + 1 ≤ (S.filter (fun n => φ n = c)).card + h + z at hb
      omega
    have hU : C.card * k ≤ U.card := by
      rw [show U.card = ∑ c ∈ C, (S.filter (fun n => φ n = c)).card from
        fiber_region_card_eq_sum S φ C]
      calc
        C.card * k = ∑ _c ∈ C, k := by simp
        _ ≤ _ := Finset.sum_le_sum hfiber
    apply periodic_lifting_arithmetic h d x z Pq.card Rq.card C.card k T.card S.card
      hh ht hpr hz hbad' hk
    omega
  · omega

end Erdos345

-- Erdos345.QuotientNewClasses 71

namespace Erdos345

open scoped Classical Pointwise

/-- Unless a sumset fills the whole finite group, a generating summand
introduces a new class modulo the stabilizer of the full sumset. -/
theorem quotient_new_class_of_generating {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    (P B : Finset G) (hP : P.Nonempty) (hzero : 0 ∈ B)
    (hgen : AddSubgroup.closure (B : Set G) = ⊤)
    (hne : P + B ≠ Finset.univ) :
    let R := P + B
    let H := AddAction.stabilizer G (R : Set G)
    P.image (QuotientAddGroup.mk : G → G ⧸ H) ⊂
      R.image (QuotientAddGroup.mk : G → G ⧸ H) := by
  classical
  let R := P + B
  let H := AddAction.stabilizer G (R : Set G)
  let π := (QuotientAddGroup.mk' H)
  have hR : R.Nonempty := hP.add ⟨0, hzero⟩
  have hPR : P ⊆ R := by
    intro p hp
    exact Finset.mem_add.mpr ⟨p, hp, 0, hzero, add_zero p⟩
  have hsat : P + R.addStab ⊆ R := by
    calc
      P + R.addStab ⊆ R + R.addStab := Finset.add_subset_add hPR (Finset.Subset.refl _)
      _ = R := Finset.add_addStab R
  change P.image π ⊂ R.image π
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.image_subset_image hPR, ?_⟩
  intro heq
  have hRP : R = P + R.addStab := by
    apply Finset.Subset.antisymm
    · intro g hg
      apply (stabilizer_quotient_mem_image R P hR g).mp
      change π g ∈ P.image π
      rw [heq]
      exact Finset.mem_image_of_mem π hg
    · exact hsat
  have hfixed : R + B = R := by
    calc
      R + B = (P + R.addStab) + B := by rw [← hRP]
      _ = (P + B) + R.addStab := by ac_rfl
      _ = R := Finset.add_addStab R
  have hB : B ⊆ R.addStab := (Finset.add_subset_left_iff hR).mp hfixed.subset
  have hH : H = ⊤ := by
    apply top_unique
    rw [← hgen]
    apply (AddSubgroup.closure_le H).2
    intro g hg
    change g ∈ (AddAction.stabilizer G (R : Set G) : Set G)
    rw [← Finset.coe_addStab hR]
    exact hB hg
  apply hne
  change R = Finset.univ
  apply Finset.eq_univ_of_forall
  intro g
  have hRcopy := hR
  obtain ⟨r, hr⟩ := hRcopy
  have hd : g - r ∈ R.addStab := by
    change g - r ∈ (R.addStab : Set G)
    rw [Finset.coe_addStab hR]
    change g - r ∈ H
    rw [hH]
    trivial
  rw [← Finset.add_addStab R]
  exact Finset.mem_add.mpr ⟨r, hr, g - r, hd, by abel⟩

end Erdos345

-- Erdos345.IntegerSumsetGrowth 74

namespace Erdos345

open scoped Classical Pointwise

/-- The integer growth estimate underlying Lev's theorem, stated with
the explicit residue-generation hypothesis of the last summand. -/
theorem integer_sumset_growth_of_generating {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (A : ι → Finset ℕ) (j : ι) (hj : j ∈ I)
    (hA : ∀ i ∈ I, (A i).Nonempty) (q : ℕ) (hq : 0 < q) [NeZero q]
    (hzero : 0 ∈ A j) (hendpoint : q ∈ A j)
    (hgen : AddSubgroup.closure (naturalResidueImage (A j) q : Set (ZMod q)) = ⊤) :
    (∑ i ∈ I.erase j, A i).card +
        min q ((∑ i ∈ I, (naturalResidueImage (A i) q).card) + 1 - I.card) ≤
      (∑ i ∈ I, A i).card := by
  classical
  let T := ∑ i ∈ I.erase j, A i
  let S := ∑ i ∈ I, A i
  let P := naturalResidueImage T q
  let R := naturalResidueImage S q
  let B := naturalResidueImage (A j) q
  have hsum : S = T + A j := by
    change (∑ i ∈ I, A i) = (∑ i ∈ I.erase j, A i) + A j
    rw [← Finset.add_sum_erase I A hj, add_comm]
  have hT : T ⊆ S := by
    rw [hsum]
    intro t ht
    exact Finset.mem_add.mpr ⟨t, ht, 0, hzero, add_zero t⟩
  have htrans : T.image (fun n => n + q) ⊆ S := by
    rw [hsum]
    intro n hn
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_add.mpr ⟨t, ht, q, hendpoint, rfl⟩
  have hres : R = P + B := by
    change S.image (Nat.castAddMonoidHom (ZMod q)) =
      T.image (Nat.castAddMonoidHom (ZMod q)) + (A j).image (Nat.castAddMonoidHom (ZMod q))
    rw [hsum, Finset.image_add]
  have hP : P.Nonempty := Finset.image_nonempty.mpr
    (indexed_sumset_nonempty (I.erase j) A (fun i hi => hA i (Finset.mem_of_mem_erase hi)))
  have hR : R.Nonempty := Finset.image_nonempty.mpr (indexed_sumset_nonempty I A hA)
  have hglobal := endpoint_extension_card_growth T S q hq hT htrans
  by_cases hfull : R = Finset.univ
  · have hcard : R.card = q := by rw [hfull, Finset.card_univ, ZMod.card]
    change T.card + R.card ≤ S.card at hglobal
    rw [hcard] at hglobal
    exact (Nat.add_le_add_left (Nat.min_le_left _ _) T.card).trans hglobal
  · have hsat : P + R.addStab ⊆ R := by
      have hPR : P ⊆ R := Finset.image_subset_image hT
      calc
        P + R.addStab ⊆ R + R.addStab := Finset.add_subset_add hPR (Finset.Subset.refl _)
        _ = R := Finset.add_addStab R
    have hnew :
        let R' := naturalResidueImage S q
        let H := AddAction.stabilizer (ZMod q) (R' : Set (ZMod q))
        P.image (QuotientAddGroup.mk : ZMod q → ZMod q ⧸ H) ⊂
          R'.image (QuotientAddGroup.mk : ZMod q → ZMod q ⧸ H) := by
      dsimp only
      change P.image (QuotientAddGroup.mk : ZMod q → ZMod q ⧸ AddAction.stabilizer (ZMod q) (R : Set (ZMod q))) ⊂
        R.image (QuotientAddGroup.mk : ZMod q → ZMod q ⧸ AddAction.stabilizer (ZMod q) (R : Set (ZMod q)))
      rw [hres]
      apply quotient_new_class_of_generating P B hP
      · exact Finset.mem_image.mpr ⟨0, hzero, by simp⟩
      · exact hgen
      · rwa [← hres]
    have hb := periodic_sumset_lifting I ⟨j, hj⟩ A hA T q hq hT htrans hsat hnew
    change T.card + (∑ i ∈ I, (naturalResidueImage (A i) q).card) + 1 ≤ S.card + I.card at hb
    have htcard : T.card ≤ S.card := Finset.card_le_card hT
    have hmin := Nat.min_le_right q ((∑ i ∈ I, (naturalResidueImage (A i) q).card) + 1 - I.card)
    change T.card + min q ((∑ i ∈ I, (naturalResidueImage (A i) q).card) + 1 - I.card) ≤ S.card
    omega

end Erdos345

-- Erdos345.NaturalResidueGeneration 55

namespace Erdos345

theorem natural_gcd_mem_addSubgroup (q : ℕ) (H : AddSubgroup (ZMod q))
    (a b : ℕ) (ha : (a : ZMod q) ∈ H) (hb : (b : ZMod q) ∈ H) :
    (Nat.gcd a b : ZMod q) ∈ H := by
  have heq := congrArg (fun n : ℤ => (n : ZMod q)) (Nat.gcd_eq_gcd_ab a b)
  simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul] at heq
  rw [heq]
  have hs := H.add_mem (H.zsmul_mem ha (Nat.gcdA a b)) (H.zsmul_mem hb (Nat.gcdB a b))
  simpa only [zsmul_eq_mul, mul_comm] using hs

theorem natural_finset_gcd_mem_addSubgroup (q : ℕ) (H : AddSubgroup (ZMod q))
    (A : Finset ℕ) (hA : ∀ a ∈ A, (a : ZMod q) ∈ H) :
    ((A.gcd id : ℕ) : ZMod q) ∈ H := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa only [Finset.gcd_empty, Nat.cast_zero] using H.zero_mem
  | @insert a A ha ih =>
    rw [Finset.gcd_insert]
    exact natural_gcd_mem_addSubgroup q H a (A.gcd id)
      (hA a (Finset.mem_insert_self _ _))
      (ih (fun b hb => hA b (Finset.mem_insert_of_mem hb)))

theorem natural_residue_generates_of_gcd_one (A : Finset ℕ) (q : ℕ) [NeZero q]
    (hgcd : A.gcd id = 1) :
    AddSubgroup.closure (naturalResidueImage A q : Set (ZMod q)) = ⊤ := by
  let H := AddSubgroup.closure (naturalResidueImage A q : Set (ZMod q))
  have hA : ∀ a ∈ A, (a : ZMod q) ∈ H := by
    intro a ha
    apply AddSubgroup.subset_closure
    exact Finset.mem_image_of_mem _ ha
  have hone : (1 : ZMod q) ∈ H := by
    have h := natural_finset_gcd_mem_addSubgroup q H A hA
    simpa only [hgcd, Nat.cast_one] using h
  apply top_unique
  intro r _
  have hm := H.nsmul_mem hone r.val
  simpa only [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val] using hm

theorem natural_residue_generates_of_no_progression (A : Finset ℕ) (q : ℕ) [NeZero q]
    (hA : ∀ d a : ℕ, (∀ n ∈ A, n % d = a % d) → d = 1) :
    AddSubgroup.closure (naturalResidueImage A q : Set (ZMod q)) = ⊤ := by
  apply natural_residue_generates_of_gcd_one A q
  apply hA (A.gcd id) 0
  intro n hn
  have hd : (A.gcd id : ℕ) ∣ n := Finset.gcd_dvd (f := id) hn
  rw [Nat.mod_eq_zero_of_dvd hd, Nat.zero_mod]

end Erdos345

-- Erdos345.ResidueProjectionCount 65

namespace Erdos345

/-- Within [0,q], the only nontrivial collision modulo q is the pair 0,q. -/
theorem natCast_eq_on_closed_interval (q x y : ℕ) (hq : 0 < q)
    (hx : x ≤ q) (hy : y ≤ q) :
    (x : ZMod q) = (y : ZMod q) ↔
      x = y ∨ (x = 0 ∧ y = q) ∨ (x = q ∧ y = 0) := by
  constructor
  · intro h
    have hv : x % q = y % q := by
      simpa only [ZMod.val_natCast] using congrArg (fun z : ZMod q => z.val) h
    by_cases hxq : x = q
    · subst x
      by_cases hyq : y = q
      · exact Or.inl hyq.symm
      · rw [Nat.mod_self, Nat.mod_eq_of_lt (by omega : y < q)] at hv
        exact Or.inr (Or.inr ⟨rfl, hv.symm⟩)
    · by_cases hyq : y = q
      · subst y
        rw [Nat.mod_eq_of_lt (by omega : x < q), Nat.mod_self] at hv
        exact Or.inr (Or.inl ⟨hv, rfl⟩)
      · rw [Nat.mod_eq_of_lt (by omega : x < q), Nat.mod_eq_of_lt (by omega : y < q)] at hv
        exact Or.inl hv
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact congrArg (fun n : ℕ => (n : ZMod q)) h
    · simp
    · simp

theorem naturalResidueImage_card_of_not_both_endpoints (A : Finset ℕ) (q : ℕ)
    (hq : 0 < q) (hA : A ⊆ Finset.Icc 0 q) (hends : ¬ (0 ∈ A ∧ q ∈ A)) :
    (naturalResidueImage A q).card = A.card := by
  classical
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  have h := (natCast_eq_on_closed_interval q x y hq
    (Finset.mem_Icc.mp (hA hx)).2 (Finset.mem_Icc.mp (hA hy)).2).mp hxy
  rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact False.elim (hends ⟨hx, hy⟩)
  · exact False.elim (hends ⟨hy, hx⟩)

theorem naturalResidueImage_card_closed_interval (A : Finset ℕ) (q : ℕ)
    (hq : 0 < q) (hA : A ⊆ Finset.Icc 0 q) :
    (naturalResidueImage A q).card = if 0 ∈ A ∧ q ∈ A then A.card - 1 else A.card := by
  classical
  by_cases hends : 0 ∈ A ∧ q ∈ A
  · rw [if_pos hends]
    have himage : naturalResidueImage A q = naturalResidueImage (A.erase q) q := by
      apply Finset.Subset.antisymm
      · intro r hr
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
        by_cases hxq : x = q
        · subst x
          exact Finset.mem_image.mpr ⟨0, Finset.mem_erase.mpr ⟨by omega, hends.1⟩, by simp⟩
        · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxq, hx⟩, rfl⟩
      · exact Finset.image_subset_image (Finset.erase_subset _ _)
    rw [himage, naturalResidueImage_card_of_not_both_endpoints (A.erase q) q hq
      ((Finset.erase_subset _ _).trans hA) (by simp), Finset.card_erase_of_mem hends.2]
  · rw [if_neg hends]
    exact naturalResidueImage_card_of_not_both_endpoints A q hq hA hends

end Erdos345

-- Erdos345.LevIntegerGrowth 61

namespace Erdos345

open scoped Classical Pointwise

/-- Lev's integer growth inequality for sets normalized into [0,q].
The last summand has both endpoints and is in no proper progression. -/
theorem lev_integer_growth {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (A : ι → Finset ℕ) (j : ι) (hj : j ∈ I)
    (hA : ∀ i ∈ I, (A i).Nonempty) (q : ℕ) (hq : 0 < q) [NeZero q]
    (hbound : ∀ i ∈ I, A i ⊆ Finset.Icc 0 q)
    (hzero : 0 ∈ A j) (hendpoint : q ∈ A j)
    (hprimitive : ∀ d a : ℕ, (∀ n ∈ A j, n % d = a % d) → d = 1) :
    (∑ i ∈ I.erase j, A i).card +
        min q ((∑ i ∈ I, if 0 ∈ A i ∧ q ∈ A i then (A i).card - 1 else (A i).card) +
          1 - I.card) ≤ (∑ i ∈ I, A i).card := by
  have hg := natural_residue_generates_of_no_progression (A j) q hprimitive
  have hb := integer_sumset_growth_of_generating I A j hj hA q hq hzero hendpoint hg
  have heq : (∑ i ∈ I, (naturalResidueImage (A i) q).card) =
      ∑ i ∈ I, if 0 ∈ A i ∧ q ∈ A i then (A i).card - 1 else (A i).card := by
    apply Finset.sum_congr rfl
    intro i hi
    exact naturalResidueImage_card_closed_interval (A i) q hq (hbound i hi)
  rwa [heq] at hb

theorem lev_uniform_growth {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (A : ι → Finset ℕ) (j : ι) (hj : j ∈ I)
    (q n : ℕ) (hq : 0 < q) [NeZero q] (hn : 2 ≤ n)
    (hcard : ∀ i ∈ I, n ≤ (A i).card)
    (hbound : ∀ i ∈ I, A i ⊆ Finset.Icc 0 q)
    (hzero : 0 ∈ A j) (hendpoint : q ∈ A j)
    (hprimitive : ∀ d a : ℕ, (∀ v ∈ A j, v % d = a % d) → d = 1) :
    (∑ i ∈ I.erase j, A i).card + min q (I.card * (n - 2) + 1) ≤
      (∑ i ∈ I, A i).card := by
  have hA : ∀ i ∈ I, (A i).Nonempty := by
    intro i hi
    apply Finset.card_pos.mp
    have hc := hcard i hi
    omega
  have hb := lev_integer_growth I A j hj hA q hq hbound hzero hendpoint hprimitive
  let f := fun i => if 0 ∈ A i ∧ q ∈ A i then (A i).card - 1 else (A i).card
  have hsum : I.card * (n - 1) ≤ ∑ i ∈ I, f i := by
    calc
      I.card * (n - 1) = ∑ _i ∈ I, (n - 1) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        have hc := hcard i hi
        dsimp only [f]
        split_ifs <;> omega
  have heq : I.card * (n - 1) = I.card * (n - 2) + I.card := by
    have heq' : n - 1 = (n - 2) + 1 := by omega
    rw [heq', Nat.mul_add, mul_one]
  have hm : I.card * (n - 2) + 1 ≤ (∑ i ∈ I, f i) + 1 - I.card := by omega
  have hmin := min_le_min_left q hm
  exact (Nat.add_le_add_left hmin _).trans hb

end Erdos345

-- Erdos345.FiniteSumsetSpan 46

namespace Erdos345

open scoped Pointwise

def natSetSpan (A : Finset ℕ) : ℕ := A.sup id

theorem le_natSetSpan {A : Finset ℕ} {a : ℕ} (ha : a ∈ A) : a ≤ natSetSpan A :=
  Finset.le_sup (f := id) ha

theorem natSetSpan_mem {A : Finset ℕ} (hA : A.Nonempty) : natSetSpan A ∈ A := by
  simpa only [natSetSpan, Set.image_id, Finset.mem_coe] using
    (Finset.sup_mem_of_nonempty (f := id) hA)

theorem natSetSpan_upper (A : Finset ℕ) : A ⊆ Finset.Icc 0 (natSetSpan A) := by
  intro a ha
  exact Finset.mem_Icc.mpr ⟨Nat.zero_le a, le_natSetSpan ha⟩

theorem natSetSpan_le_of_bound {A : Finset ℕ} {L : ℕ} (hA : A ⊆ Finset.Icc 0 L) :
    natSetSpan A ≤ L := by
  apply Finset.sup_le
  intro a ha
  exact (Finset.mem_Icc.mp (hA ha)).2

theorem indexed_sumset_span {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (A : ι → Finset ℕ) (hA : ∀ i ∈ I, (A i).Nonempty) :
    natSetSpan (∑ i ∈ I, A i) = ∑ i ∈ I, natSetSpan (A i) := by
  apply le_antisymm
  · exact natSetSpan_le_of_bound (indexed_sumset_bound I A (fun i => natSetSpan (A i))
      (fun i _ => natSetSpan_upper (A i)))
  · apply le_natSetSpan
    exact (mem_indexed_sumset I A _).mpr
      ⟨fun i => natSetSpan (A i), (fun i hi => natSetSpan_mem (hA i hi)), rfl⟩

theorem indexed_sumset_zero {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (A : ι → Finset ℕ) (hA : ∀ i ∈ I, 0 ∈ A i) : 0 ∈ ∑ i ∈ I, A i := by
  apply (mem_indexed_sumset I A 0).mpr
  exact ⟨fun _ => 0, hA, by simp⟩

theorem card_le_natSetSpan_add_one (A : Finset ℕ) : A.card ≤ natSetSpan A + 1 := by
  have h := Finset.card_le_card (natSetSpan_upper A)
  simpa using h

end Erdos345

-- Erdos345.SortedPrefixGrowth 60

namespace Erdos345

open scoped Classical Pointwise

theorem sorted_prefix_growth_step (A : ℕ → Finset ℕ) (k n j : ℕ)
    (hn : 2 ≤ n) (hj : j < k)
    (hcard : ∀ i < k, n ≤ (A i).card)
    (hzero : ∀ i < k, 0 ∈ A i)
    (hprimitive : ∀ i < k, ∀ d a : ℕ, (∀ v ∈ A i, v % d = a % d) → d = 1)
    (hmono : ∀ i l, i ≤ l → l < k → natSetSpan (A i) ≤ natSetSpan (A l)) :
    (∑ i ∈ Finset.range j, A i).card +
        min (natSetSpan (A j)) ((j + 1) * (n - 2) + 1) ≤
      (∑ i ∈ Finset.range (j + 1), A i).card := by
  have hAj : (A j).Nonempty := ⟨0, hzero j hj⟩
  have hq : 0 < natSetSpan (A j) := by
    have hc := card_le_natSetSpan_add_one (A j)
    have hcn := hcard j hj
    omega
  let _ : NeZero (natSetSpan (A j)) := ⟨by omega⟩
  have hb := lev_uniform_growth (Finset.range (j + 1)) A j (by simp)
    (natSetSpan (A j)) n hq hn
    (fun i hi => hcard i (by have := Finset.mem_range.mp hi; omega))
    (fun i hi => by
      intro v hv
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le _,
        (le_natSetSpan hv).trans (hmono i j (by have := Finset.mem_range.mp hi; omega) hj)⟩)
    (hzero j hj) (natSetSpan_mem hAj) (hprimitive j hj)
  have herase : (Finset.range (j + 1)).erase j = Finset.range j := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_range]
    omega
  simpa only [Finset.card_range, herase] using hb

/-- Accumulating Lev's growth estimate along a family ordered by span. -/
theorem sorted_prefix_card_lower (A : ℕ → Finset ℕ) (k n : ℕ)
    (hn : 2 ≤ n)
    (hcard : ∀ i < k, n ≤ (A i).card)
    (hzero : ∀ i < k, 0 ∈ A i)
    (hprimitive : ∀ i < k, ∀ d a : ℕ, (∀ v ∈ A i, v % d = a % d) → d = 1)
    (hmono : ∀ i l, i ≤ l → l < k → natSetSpan (A i) ≤ natSetSpan (A l)) :
    1 + (∑ j ∈ Finset.range k, min (natSetSpan (A j)) ((j + 1) * (n - 2) + 1)) ≤
      (∑ i ∈ Finset.range k, A i).card := by
  have hprefix : ∀ l ≤ k,
      1 + (∑ j ∈ Finset.range l, min (natSetSpan (A j)) ((j + 1) * (n - 2) + 1)) ≤
        (∑ i ∈ Finset.range l, A i).card := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      intro hl
      have hprev := ih (by omega)
      have hstep := sorted_prefix_growth_step A k n l hn (by omega) hcard hzero hprimitive hmono
      rw [Finset.sum_range_succ]
      omega
  exact hprefix k le_rfl

end Erdos345

-- Erdos345.SortedPrefixDensity 62

namespace Erdos345

open scoped Classical Pointwise

/-- A paired estimate sufficient for the 64-summand blocks used here.
The upper half of the growth terms is saturated. -/
theorem paired_span_min_bound (L : ℕ → ℕ) (h n : ℕ) (hn : 2 ≤ n)
    (hlower : ∀ i < 2 * h, n - 1 ≤ L i)
    (hupper : ∀ i < 2 * h, L i ≤ (h + 1) * (n - 2) + 1)
    (hpair : ∀ i < h, L i ≤ L (h + i)) :
    (∑ i ∈ Finset.range (2 * h), L i) + 2 * h * (n - 1) ≤
      2 * ∑ i ∈ Finset.range (2 * h), min (L i) ((i + 1) * (n - 2) + 1) := by
  let M := fun i => min (L i) ((i + 1) * (n - 2) + 1)
  have hlow : h * (n - 1) ≤ ∑ i ∈ Finset.range h, M i := by
    calc
      h * (n - 1) = ∑ _i ∈ Finset.range h, (n - 1) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have hLi := hlower i (by omega)
        have hm : n - 1 ≤ (i + 1) * (n - 2) + 1 := by
          have heq : n - 1 = (n - 2) + 1 := by omega
          nlinarith [Nat.zero_le (i * (n - 2))]
        exact le_min hLi hm
  have hsat : (∑ i ∈ Finset.range h, M (h + i)) = ∑ i ∈ Finset.range h, L (h + i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hLi := hupper (h + i) (by omega)
    have hm : (h + 1) * (n - 2) ≤ (h + i + 1) * (n - 2) := by
      nlinarith [Nat.zero_le (i * (n - 2))]
    exact min_eq_left (hLi.trans (Nat.add_le_add_right hm 1))
  have hpairs : (∑ i ∈ Finset.range h, L i) ≤ ∑ i ∈ Finset.range h, L (h + i) :=
    Finset.sum_le_sum (fun i hi => hpair i (Finset.mem_range.mp hi))
  change (∑ i ∈ Finset.range (2 * h), L i) + 2 * h * (n - 1) ≤
    2 * ∑ i ∈ Finset.range (2 * h), M i
  rw [show 2 * h = h + h by omega, Finset.sum_range_add, Finset.sum_range_add, hsat]
  nlinarith

theorem sorted_prefix_density (A : ℕ → Finset ℕ) (h n : ℕ) (hn : 2 ≤ n)
    (hcard : ∀ i < 2 * h, n ≤ (A i).card)
    (hzero : ∀ i < 2 * h, 0 ∈ A i)
    (hprimitive : ∀ i < 2 * h, ∀ d a : ℕ, (∀ v ∈ A i, v % d = a % d) → d = 1)
    (hmono : ∀ i l, i ≤ l → l < 2 * h → natSetSpan (A i) ≤ natSetSpan (A l))
    (hupper : ∀ i < 2 * h, natSetSpan (A i) ≤ (h + 1) * (n - 2) + 1) :
    natSetSpan (∑ i ∈ Finset.range (2 * h), A i) + 2 * h * (n - 1) + 2 ≤
      2 * (∑ i ∈ Finset.range (2 * h), A i).card := by
  have hnon : ∀ i ∈ Finset.range (2 * h), (A i).Nonempty :=
    fun i hi => ⟨0, hzero i (Finset.mem_range.mp hi)⟩
  have hg := sorted_prefix_card_lower A (2 * h) n hn hcard hzero hprimitive hmono
  have hp := paired_span_min_bound (fun i => natSetSpan (A i)) h n hn
    (fun i hi => by
      have hc := hcard i hi
      have hs := card_le_natSetSpan_add_one (A i)
      omega) hupper (fun i hi => hmono i (h + i) (by omega) (by omega))
  rw [indexed_sumset_span (Finset.range (2 * h)) A hnon]
  nlinarith

end Erdos345

-- Erdos345.AlternatingSums 46

namespace Erdos345

theorem sum_range_even_odd {M : Type*} [AddCommMonoid M] (f : ℕ → M) (k : ℕ) :
    (∑ i ∈ Finset.range (2 * k), f i) =
      (∑ i ∈ Finset.range k, f (2 * i)) + (∑ i ∈ Finset.range k, f (2 * i + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ac_rfl

theorem alternating_span_balance (L : ℕ → ℕ) (k l : ℕ)
    (hmono : ∀ i j, i ≤ j → j < 2 * k → L i ≤ L j)
    (hbound : ∀ i < 2 * k, L i ≤ l) :
    (∑ i ∈ Finset.range k, L (2 * i)) ≤ (∑ i ∈ Finset.range k, L (2 * i + 1)) ∧
      (∑ i ∈ Finset.range k, L (2 * i + 1)) ≤ (∑ i ∈ Finset.range k, L (2 * i)) + l := by
  constructor
  · apply Finset.sum_le_sum
    intro i hi
    exact hmono _ _ (by omega) (by have := Finset.mem_range.mp hi; omega)
  · have htel : ∀ h ≤ k,
        (∑ i ∈ Finset.range h, L (2 * i + 1)) + L 0 ≤
          (∑ i ∈ Finset.range h, L (2 * i)) + L (2 * h - 1) := by
      intro h
      induction h with
      | zero => simp
      | succ h ih =>
        intro hh
        have hi := ih (by omega)
        have hnext : L (2 * h - 1) ≤ L (2 * h) := hmono _ _ (by omega) (by omega)
        rw [Finset.sum_range_succ, Finset.sum_range_succ,
          show 2 * (h + 1) - 1 = 2 * h + 1 by omega]
        omega
    by_cases hk : k = 0
    · subst k
      simp
    · have ht := htel k le_rfl
      have hb := hbound (2 * k - 1) (by omega)
      omega

end Erdos345

-- Erdos345.DenseIntervalAddition 93

namespace Erdos345

/-- A direct pigeonhole version of the dense two-sum interval lemma.
No additive-combinatorial structure theorem is an assumption. -/
theorem dense_int_sumset_interval (A B : Finset ℤ) (L₁ L₂ : ℕ)
    (hA : A ⊆ Finset.Icc 0 (L₁ : ℤ)) (hB : B ⊆ Finset.Icc 0 (L₂ : ℤ))
    (hL₁ : (L₁ : ℤ) ≤ (A.card + B.card : ℕ) - 2)
    (hL₂ : (L₂ : ℤ) ≤ (A.card + B.card : ℕ) - 2)
    (g : ℤ) (hlo : (L₁ : ℤ) + L₂ - ((A.card + B.card : ℕ) - 2) ≤ g)
    (hhi : g ≤ (A.card + B.card : ℕ) - 2) :
    ∃ a ∈ A, ∃ b ∈ B, a + b = g := by
  classical
  let R := B.image (fun b => g - b)
  let U := Finset.Icc (min 0 (g - L₂)) (max (L₁ : ℤ) g)
  have hAU : A ⊆ U := by
    intro a ha
    have ha' := Finset.mem_Icc.mp (hA ha)
    apply Finset.mem_Icc.mpr
    omega
  have hRU : R ⊆ U := by
    intro r hr
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hr
    have hb' := Finset.mem_Icc.mp (hB hb)
    apply Finset.mem_Icc.mpr
    omega
  have hRcard : R.card = B.card := by
    change (B.image (fun b => g - b)).card = B.card
    apply Finset.card_image_of_injective
    intro a b hab
    change g - a = g - b at hab
    omega
  have hUcard : (U.card : ℤ) = max (L₁ : ℤ) g + 1 - min 0 (g - L₂) := by
    change ((Finset.Icc (min 0 (g - L₂)) (max (L₁ : ℤ) g)).card : ℤ) = _
    rw [Int.card_Icc]
    omega
  have hU : U.card < A.card + R.card := by
    rw [hRcard]
    have h : (U.card : ℤ) < (A.card + B.card : ℕ) := by omega
    exact_mod_cast h
  obtain ⟨a, ha⟩ := Finset.inter_nonempty_of_card_lt_card_add_card hAU hRU hU
  obtain ⟨haA, haR⟩ := Finset.mem_inter.mp ha
  obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp haR
  exact ⟨a, haA, b, hb, by omega⟩

/-- Natural-number form with an inclusive interval of endpoint
difference twice the density excess. -/
theorem dense_nat_sumset_interval (A B : Finset ℕ) (L₁ L₂ : ℕ)
    (hA : A ⊆ Finset.Icc 0 L₁) (hB : B ⊆ Finset.Icc 0 L₂)
    (hL₁ : L₁ + 2 ≤ A.card + B.card) (hL₂ : L₂ + 2 ≤ A.card + B.card)
    (g : ℕ) (hlo : L₁ + L₂ ≤ g + (A.card + B.card - 2))
    (hhi : g ≤ A.card + B.card - 2) :
    ∃ a ∈ A, ∃ b ∈ B, a + b = g := by
  classical
  let A' := A.image (fun a : ℕ => (a : ℤ))
  let B' := B.image (fun b : ℕ => (b : ℤ))
  have hcast : Function.Injective (fun n : ℕ => (n : ℤ)) := by
    intro m n hmn
    change (m : ℤ) = (n : ℤ) at hmn
    exact Int.ofNat.inj hmn
  have hAi : A'.card = A.card := Finset.card_image_of_injective _ hcast
  have hBi : B'.card = B.card := Finset.card_image_of_injective _ hcast
  have hAs : A' ⊆ Finset.Icc 0 (L₁ : ℤ) := by
    intro a ha
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ha
    have hn' := Finset.mem_Icc.mp (hA hn)
    exact Finset.mem_Icc.mpr ⟨by positivity, by exact_mod_cast hn'.2⟩
  have hBs : B' ⊆ Finset.Icc 0 (L₂ : ℤ) := by
    intro b hb
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hb
    have hn' := Finset.mem_Icc.mp (hB hn)
    exact Finset.mem_Icc.mpr ⟨by positivity, by exact_mod_cast hn'.2⟩
  have h₁ : (L₁ : ℤ) ≤ (A'.card + B'.card : ℕ) - 2 := by
    rw [hAi, hBi]
    omega
  have h₂ : (L₂ : ℤ) ≤ (A'.card + B'.card : ℕ) - 2 := by
    rw [hAi, hBi]
    omega
  have hg₁ : (L₁ : ℤ) + L₂ - ((A'.card + B'.card : ℕ) - 2) ≤ g := by
    rw [hAi, hBi]
    omega
  have hg₂ : (g : ℤ) ≤ (A'.card + B'.card : ℕ) - 2 := by
    rw [hAi, hBi]
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := dense_int_sumset_interval A' B' L₁ L₂ hAs hBs h₁ h₂ g hg₁ hg₂
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
  exact ⟨u, hu, v, hv, by exact_mod_cast hab⟩

end Erdos345

-- Erdos345.DenseBalancedInterval 33

namespace Erdos345

open scoped Classical Pointwise

/-- Two dense sumsets with balanced spans contain an interval whose
length is the sum of their density margins. -/
theorem interval_of_dense_balanced_sumsets (A B : Finset ℕ) (l m : ℕ)
    (hdA : natSetSpan A + m + 2 ≤ 2 * A.card)
    (hdB : natSetSpan B + m + 2 ≤ 2 * B.card)
    (hbalance : natSetSpan A ≤ natSetSpan B ∧ natSetSpan B ≤ natSetSpan A + l)
    (hl : l ≤ 2 * m) :
    ∃ a L : ℕ, 2 * m ≤ L ∧ ∀ g ∈ Finset.Icc a (a + L), g ∈ A + B := by
  let s := natSetSpan A + natSetSpan B
  let c := A.card + B.card - 2
  have hcardA := card_le_natSetSpan_add_one A
  have hcardB := card_le_natSetSpan_add_one B
  have hc : c ≤ s := by dsimp only [c, s]; omega
  have hd : s + 2 * m ≤ 2 * c := by dsimp only [c, s]; omega
  have hA : natSetSpan A + 2 ≤ A.card + B.card := by dsimp only [s, c] at *; omega
  have hB : natSetSpan B + 2 ≤ A.card + B.card := by dsimp only [s, c] at *; omega
  refine ⟨s - c, 2 * c - s, ?_, ?_⟩
  · omega
  · intro g hg
    have hgg := Finset.mem_Icc.mp hg
    obtain ⟨a, ha, b, hb, hab⟩ := dense_nat_sumset_interval A B (natSetSpan A) (natSetSpan B)
      (natSetSpan_upper A) (natSetSpan_upper B) hA hB g
      (by change s ≤ g + c; omega) (by change g ≤ c; omega)
    exact Finset.mem_add.mpr ⟨a, ha, b, hb, hab⟩

end Erdos345

-- Erdos345.SortedBlocksInterval 60

namespace Erdos345

open scoped Classical Pointwise

theorem sorted_128_sumset_interval (A : ℕ → Finset ℕ) (n l : ℕ) (hn : 2 ≤ n)
    (hcard : ∀ i < 128, n ≤ (A i).card)
    (hzero : ∀ i < 128, 0 ∈ A i)
    (hprimitive : ∀ i < 128, ∀ d a : ℕ, (∀ v ∈ A i, v % d = a % d) → d = 1)
    (hmono : ∀ i j, i ≤ j → j < 128 → natSetSpan (A i) ≤ natSetSpan (A j))
    (hupper : ∀ i < 128, natSetSpan (A i) ≤ l)
    (hl : l ≤ 33 * (n - 2) + 1) :
    ∃ a L : ℕ, 128 * (n - 1) ≤ L ∧
      ∀ g ∈ Finset.Icc a (a + L), g ∈ ∑ i ∈ Finset.range 128, A i := by
  let E := fun i => A (2 * i)
  let O := fun i => A (2 * i + 1)
  let S₀ := ∑ i ∈ Finset.range 64, E i
  let S₁ := ∑ i ∈ Finset.range 64, O i
  have he : natSetSpan S₀ + 64 * (n - 1) + 2 ≤ 2 * S₀.card := by
    apply sorted_prefix_density E 32 n hn
    · intro i hi
      exact hcard _ (by omega)
    · intro i hi
      exact hzero _ (by omega)
    · intro i hi
      exact hprimitive _ (by omega)
    · intro i j hij hj
      exact hmono _ _ (by omega) (by omega)
    · intro i hi
      exact (hupper _ (by omega)).trans hl
  have ho : natSetSpan S₁ + 64 * (n - 1) + 2 ≤ 2 * S₁.card := by
    apply sorted_prefix_density O 32 n hn
    · intro i hi
      exact hcard _ (by omega)
    · intro i hi
      exact hzero _ (by omega)
    · intro i hi
      exact hprimitive _ (by omega)
    · intro i j hij hj
      exact hmono _ _ (by omega) (by omega)
    · intro i hi
      exact (hupper _ (by omega)).trans hl
  have hbalance : natSetSpan S₀ ≤ natSetSpan S₁ ∧ natSetSpan S₁ ≤ natSetSpan S₀ + l := by
    have hnE : ∀ i ∈ Finset.range 64, (E i).Nonempty :=
      fun i hi => ⟨0, hzero _ (by have := Finset.mem_range.mp hi; omega)⟩
    have hnO : ∀ i ∈ Finset.range 64, (O i).Nonempty :=
      fun i hi => ⟨0, hzero _ (by have := Finset.mem_range.mp hi; omega)⟩
    rw [indexed_sumset_span (Finset.range 64) E hnE, indexed_sumset_span (Finset.range 64) O hnO]
    exact alternating_span_balance (fun i => natSetSpan (A i)) 64 l hmono hupper
  have hl' : l ≤ 2 * (64 * (n - 1)) := by omega
  obtain ⟨a, L, hL, hI⟩ := interval_of_dense_balanced_sumsets S₀ S₁ l (64 * (n - 1)) he ho hbalance hl'
  refine ⟨a, L, by omega, ?_⟩
  intro g hg
  rw [show 128 = 2 * 64 by norm_num, sum_range_even_odd]
  exact hI g hg

end Erdos345

-- Erdos345.FiniteFamilyInterval 45

namespace Erdos345

open scoped Classical Pointwise

/-- A sufficient interval theorem for the actual 128-set construction.
The stronger ratio margin avoids needing Lev's sharp density threshold. -/
theorem interval_for_128_sets (A : Fin 128 → Finset ℕ) (n l : ℕ) (hn : 2 ≤ n)
    (hcard : ∀ i, n ≤ (A i).card) (hzero : ∀ i, 0 ∈ A i)
    (hprimitive : ∀ i, ∀ d a : ℕ, (∀ v ∈ A i, v % d = a % d) → d = 1)
    (hbound : ∀ i, A i ⊆ Finset.Icc 0 l) (hl : l ≤ 33 * (n - 2) + 1) :
    ∃ a L : ℕ, 128 * (n - 1) ≤ L ∧
      ∀ g ∈ Finset.Icc a (a + L), g ∈ ∑ i, A i := by
  classical
  let f := fun i : Fin 128 => natSetSpan (A i)
  let σ := Tuple.sort f
  let D := fun i : ℕ => A (σ (Fin.ofNat 128 i))
  have hsort : Monotone (f ∘ σ) := Tuple.monotone_sort f
  have hmono : ∀ i j, i ≤ j → j < 128 → natSetSpan (D i) ≤ natSetSpan (D j) := by
    intro i j hij hj
    have hi : i < 128 := by omega
    apply hsort
    change i % 128 ≤ j % 128
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]
    exact hij
  have hupper : ∀ i < 128, natSetSpan (D i) ≤ l := by
    intro i _
    exact natSetSpan_le_of_bound (hbound _)
  obtain ⟨a, L, hL, hI⟩ := sorted_128_sumset_interval D n l hn
    (fun i _ => hcard _) (fun i _ => hzero _) (fun i _ => hprimitive _)
    hmono hupper hl
  have hsum : (∑ i ∈ Finset.range 128, D i) = ∑ i, A i := by
    calc
      _ = ∑ i : Fin 128, D i.val := (Fin.sum_univ_eq_sum_range D 128).symm
      _ = ∑ i : Fin 128, A (σ i) := by simp only [D, Fin.ofNat_val_eq_self]
      _ = _ := Equiv.sum_comp σ A
  refine ⟨a, L, hL, ?_⟩
  intro g hg
  rw [← hsum]
  exact hI g hg

end Erdos345


theorem OMA.solution : OMA.R_Erdos345_erdos_345_R1_H2_R1_H2_R1.H2 := by
  intro A n l hn hl hz hc hb hp
  obtain ⟨a, L, hL, hI⟩ := Erdos345.interval_for_128_sets A n l (by omega) hc hz hp hb hl
  refine ⟨a, ?_⟩
  intro t ht
  obtain ⟨f, hf, he⟩ := (Erdos345.mem_indexed_sumset Finset.univ A (a+t)).mp
    (hI _ (Finset.mem_Icc.mpr (by omega)))
  exact ⟨f, fun i => hf i (Finset.mem_univ i), he⟩
