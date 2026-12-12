import OMAReductions.R_Erdos210_erdos_210_variants_green_tao_R2

/-!
# Counting with an exceptional set of pairs

Split at the first four-point line. With no such line, parity settles even
cardinalities, leaving an odd orchard problem. In the other case seek a line
with m points on it and t off it. Charge an ordered pair of off-line points
if its line contains a third off-line point. Write R for the number charged
and M for the number of ordinary lines crossing the partition.

We prove two estimates by counting the fibers of the map taking a pair to
its span. The first settles m ≥ t. The second gives
  t(t-1) + 3M ≤ 2 #ordinary + mt + R.
This absorbs R up to t(t-m)/8. Only the gaps t-m = 1, 2, 3 need a directional
estimate on M. In particular, the structural input allows collinear triples
away from the distinguished line, with a larger allowance as the gap grows.
-/

open Finset EuclideanGeometry
open scoped Classical EuclideanGeometry

namespace OMA.R_Erdos210_erdos_210_variants_green_tao_R2_H2_R1

/-- In the cubic regime with a four-point line and at most 3n/5 ordinary
lines, find a majority line or a line whose complement has few charged pairs. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ s : Finset ℝ², N ≤ s.card →
    ¬ Collinear ℝ (s : Set ℝ²) →
    5 * (ordinaryLines s).card ≤ 3 * s.card →
    (∃ (C : ℕ) (c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ : ℝ), C ≤ s.card / 4 ∧
      ¬ (c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 ∧ c₅ = 0 ∧
          c₆ = 0 ∧ c₇ = 0 ∧ c₈ = 0 ∧ c₉ = 0) ∧
      (s.filter (fun z => ¬ (c₀ + c₁ * (z 0) + c₂ * (z 1) + c₃ * (z 0) ^ 2 +
          c₄ * (z 0) * (z 1) + c₅ * (z 1) ^ 2 + c₆ * (z 0) ^ 3 +
          c₇ * (z 0) ^ 2 * (z 1) + c₈ * (z 0) * (z 1) ^ 2 + c₉ * (z 1) ^ 3 = 0))).card
        ≤ C) →
    let F := s.offDiag.image fun p => line[ℝ, p.1, p.2]
    (∃ l ∈ F, 4 ≤ (s.filter (· ∈ l)).card) →
    ∃ L ∈ F,
      let T := s.filter (· ∉ L)
      let m := (s.filter (· ∈ L)).card
      let k := fun l : AffineSubspace ℝ ℝ² => (T.filter (· ∈ l)).card
      let R := ∑ l ∈ F, if 3 ≤ k l then k l * (k l - 1) else 0
      0 < T.card ∧ (T.card ≤ m ∨ 8 * R ≤ T.card * (T.card - m))

/-- A weak orchard bound, only for odd sets without four collinear points. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ s : Finset ℝ², N ≤ s.card → Odd s.card →
    let F := s.offDiag.image fun p => line[ℝ, p.1, p.2]
    (∀ l ∈ F, (s.filter (· ∈ l)).card ≤ 3) →
    6 * (F.filter fun l => (s.filter (· ∈ l)).card = 3).card ≤
      s.card * (s.card - 3) + 18

/-- Direction estimate for the three small gaps. A sufficient geometric
lemma is that at most t/2 points of L see no singleton fiber in T when T
is noncollinear (use the two extreme supporting lines in each direction
after sending L to infinity). For even t, each other point sees at least
two singletons unless there is a fiber of size ≥ 3. For odd t one singleton
suffices. All such large fibers can be paid for by R. -/
def H3 : Prop :=
  ∀ s : Finset ℝ²,
    let F := s.offDiag.image fun p => line[ℝ, p.1, p.2]
    ∀ L ∈ F,
      let A := s.filter (· ∈ L)
      let T := s.filter (· ∉ L)
      let k := fun l : AffineSubspace ℝ ℝ² => (T.filter (· ∈ l)).card
      let R := ∑ l ∈ F, if 3 ≤ k l then k l * (k l - 1) else 0
      let M := (F.filter fun l => (A.filter (· ∈ l)).card = 1 ∧ k l = 1).card
      4 ≤ T.card → A.card < T.card → T.card ≤ A.card + 3 →
        2 * A.card ≤ M + T.card + R

lemma secant (s : Finset ℝ²) (l : AffineSubspace ℝ ℝ²)
    (hl : l ∈ s.offDiag.image fun p => line[ℝ, p.1, p.2])
    (x y : ℝ²) (hne : x ≠ y) :
    line[ℝ, x, y] = l ↔ x ∈ l ∧ y ∈ l := by
  obtain ⟨p, _, rfl⟩ := mem_image.mp hl
  constructor
  · intro h
    rw [← h]
    exact ⟨left_mem_affineSpan_pair ℝ x y, right_mem_affineSpan_pair ℝ x y⟩
  · exact fun h => affineSpan_pair_eq_of_mem_of_mem_of_ne h.1 h.2 hne

lemma ordinary_eq (s : Finset ℝ²) :
    ordinaryLines s = (s.offDiag.image fun p => line[ℝ, p.1, p.2]).filter
      fun l => (s.filter (· ∈ l)).card = 2 := by
  ext l
  simp only [mem_ordinaryLines, mem_filter, mem_image, mem_offDiag, Prod.exists]
  aesop

lemma pair_count (s T : Finset ℝ²) (hT : T ⊆ s) :
    let F := s.offDiag.image fun p => line[ℝ, p.1, p.2]
    let k := fun l : AffineSubspace ℝ ℝ² => (T.filter (· ∈ l)).card
    T.card * (T.card - 1) = ∑ l ∈ F, k l * (k l - 1) := by
  let f := fun p : ℝ² × ℝ² => line[ℝ,p.1,p.2]
  let F := s.offDiag.image f
  have maps : Set.MapsTo f (↑T.offDiag) (↑F) := by
    intro p hp
    obtain ⟨h, h', ne⟩ := mem_offDiag.mp hp
    exact mem_image.mpr ⟨p, mem_offDiag.mpr ⟨hT h, hT h', ne⟩, rfl⟩
  have count (U : Finset ℝ²) : U.offDiag.card = U.card * (U.card - 1) := by
    rw [offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
  dsimp only
  rw [← count T, card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro l hl
  rw [← count]
  congr 1
  ext p
  simp only [mem_filter, mem_offDiag]
  constructor
  · rintro ⟨⟨hx, hy, ne⟩, e⟩
    obtain ⟨a,b⟩ := (secant s l hl _ _ ne).mp e
    exact ⟨⟨hx,a⟩,⟨hy,b⟩,ne⟩
  · rintro ⟨⟨hx,a⟩,⟨hy,b⟩,ne⟩
    exact ⟨⟨hx,hy,ne⟩,(secant s l hl _ _ ne).mpr ⟨a,b⟩⟩

lemma mixed_count (s : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :
    let A := s.filter (· ∈ L)
    let T := s.filter (· ∉ L)
    let F := s.offDiag.image fun p => line[ℝ, p.1, p.2]
    A.card * T.card = ∑ l ∈ F, (A.filter (· ∈ l)).card * (T.filter (· ∈ l)).card := by
  let A := s.filter (· ∈ L)
  let T := s.filter (· ∉ L)
  let f := fun p : ℝ² × ℝ² => line[ℝ,p.1,p.2]
  let F := s.offDiag.image f
  have ne {x y : ℝ²} (hx : x ∈ A) (hy : y ∈ T) : x ≠ y := by
    rintro rfl
    exact (mem_filter.mp hy).2 (mem_filter.mp hx).2
  have maps : Set.MapsTo f (↑(A ×ˢ T)) (↑F) := by
    intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    exact mem_image.mpr ⟨p, mem_offDiag.mpr
      ⟨(mem_filter.mp hx).1, (mem_filter.mp hy).1, ne hx hy⟩, rfl⟩
  dsimp only
  rw [← card_product, card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro l hl
  rw [← card_product]
  congr 1
  ext p
  change p ∈ (A ×ˢ T).filter (fun x => f x = l) ↔
    p ∈ (A.filter (· ∈ l)) ×ˢ (T.filter (· ∈ l))
  simp only [mem_filter, mem_product]
  constructor
  · rintro ⟨⟨hx,hy⟩,e⟩
    obtain ⟨a,b⟩ := (secant s l hl _ _ (ne hx hy)).mp e
    exact ⟨⟨hx,a⟩,⟨hy,b⟩⟩
  · rintro ⟨⟨hx,a⟩,⟨hy,b⟩⟩
    exact ⟨⟨hx,hy⟩,(secant s l hl _ _ (ne hx hy)).mpr ⟨a,b⟩⟩

lemma local_bounds (a k n : ℕ) (hs : a + k = n) (ha : 0 < k → a ≤ 1) :
    a * k ≤ k * (k - 1) + (if n = 2 then 1 else 0) ∧
    k * (k - 1) + 3 * (if a = 1 ∧ k = 1 then 1 else 0) ≤
      2 * (if n = 2 then 1 else 0) + a * k +
        (if 3 ≤ k then k * (k - 1) else 0) := by
  by_cases h : 3 ≤ k
  · have h1 := Nat.mul_le_mul_right k (show a ≤ k - 1 by have := ha (by omega); omega)
    rw [Nat.mul_comm (k - 1)] at h1
    simp only [if_pos h, if_neg (show ¬ (a = 1 ∧ k = 1) by omega)]
    omega
  · interval_cases k <;> simp <;> split_ifs <;> omega

lemma estimates (s : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :
    let A := s.filter (· ∈ L)
    let T := s.filter (· ∉ L)
    let F := s.offDiag.image fun p => line[ℝ, p.1, p.2]
    let k := fun l : AffineSubspace ℝ ℝ² => (T.filter (· ∈ l)).card
    let R := ∑ l ∈ F, if 3 ≤ k l then k l * (k l - 1) else 0
    let M := (F.filter fun l => (A.filter (· ∈ l)).card = 1 ∧ k l = 1).card
    A.card * T.card ≤ T.card * (T.card - 1) + (ordinaryLines s).card ∧
    T.card * (T.card - 1) + 3 * M ≤ 2 * (ordinaryLines s).card + A.card * T.card + R := by
  intro A T F k R M
  let a := fun l : AffineSubspace ℝ ℝ² => (A.filter (· ∈ l)).card
  let n := fun l : AffineSubspace ℝ ℝ² => (s.filter (· ∈ l)).card
  have split_card (l : AffineSubspace ℝ ℝ²) : a l + k l = n l := by
    have e := card_filter_add_card_filter_not (s := s.filter (· ∈ l)) (fun x => x ∈ L)
    simpa only [a, k, A, T, n, filter_filter, and_comm] using e
  have unique (l : AffineSubspace ℝ ℝ²) (hl : l ∈ F) (hk : 0 < k l) : a l ≤ 1 := by
    obtain ⟨p, hp⟩ := card_pos.mp hk
    obtain ⟨hpT,hpl⟩ := mem_filter.mp hp
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hxA,hxl⟩ := mem_filter.mp hx
    obtain ⟨hyA,hyl⟩ := mem_filter.mp hy
    by_contra hne
    have sub : line[ℝ,x,y] ≤ L :=
      affineSpan_pair_le_of_mem_of_mem (mem_filter.mp hxA).2 (mem_filter.mp hyA).2
    rw [(secant s l hl x y hne).mpr ⟨hxl,hyl⟩] at sub
    exact (mem_filter.mp hpT).2 (sub hpl)
  have h := fun l hl => local_bounds (a l) (k l) (n l) (split_card l) (unique l hl)
  have p := pair_count s T (filter_subset _ _)
  have q := mixed_count s L
  have one := sum_le_sum (s := F) (fun l hl => (h l hl).1)
  have two := sum_le_sum (s := F) (fun l hl => (h l hl).2)
  simp only [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id] at one two
  rw [ordinary_eq s, p, q]
  exact ⟨one,two⟩

lemma numerical (m t r u o : ℕ) (ht : 0 < t) (hs : 60 ≤ m + t)
    (h : t ≤ m ∨ 8 * r ≤ t * (t - m))
    (h1 : m * t ≤ t * (t - 1) + o)
    (h2 : t * (t - 1) + 3 * u ≤ 2 * o + m * t + r)
    (h3 : 4 ≤ t → m < t → t ≤ m + 3 → 2 * m ≤ u + t + r) :
    m + t ≤ 2 * o := by
  have e : t * (t - 1) + t = t * t := by
    simpa [Nat.mul_add] using congrArg (t * ·) (Nat.sub_add_cancel (show 1 ≤ t by omega))
  by_cases hle : t ≤ m
  · have b := Nat.mul_le_mul (show 1 ≤ t by omega) (Nat.le_refl (m - t))
    rw [one_mul, Nat.mul_sub_left_distrib] at b
    rw [Nat.mul_comm m t] at h1
    have := Nat.mul_le_mul_left t hle
    omega
  · have b := h.resolve_left hle
    rw [Nat.mul_sub_left_distrib] at b
    rw [Nat.mul_comm m t] at h2
    have d := Nat.mul_le_mul_left t (show m + 1 ≤ t by omega)
    rw [Nat.mul_add, Nat.mul_one] at d
    by_cases small : t ≤ m + 3
    · -- Here t ≥ 30. The direction estimate gives u ≥ t − 6 − r,
      -- and t(t − m) pays both for 4r and for at least t/2.
      have := h3 (by omega) (by omega) small
      omega
    · have c := Nat.mul_le_mul_left t (show m + 4 ≤ t by omega)
      rw [Nat.mul_add] at c
      omega

/-- In even cardinality, each pencil has an odd number of other points.
If all lines have at most three points this forces an ordinary line. -/
lemma even_case (s : Finset ℝ²) (he : Even s.card)
    (cap : ∀ l ∈ s.offDiag.image (fun p => line[ℝ, p.1, p.2]),
      (s.filter (· ∈ l)).card ≤ 3) :
    s.card ≤ 2 * (ordinaryLines s).card := by
  let F := s.offDiag.image fun p => line[ℝ, p.1, p.2]
  let U := fun l : AffineSubspace ℝ ℝ² => s.filter (· ∈ l)
  have cover : s ⊆ (ordinaryLines s).biUnion U := by
    intro x hx
    let f := fun y : ℝ² => line[ℝ,x,y]
    let B := (s.erase x).image f
    have maps : Set.MapsTo f (↑(s.erase x)) (↑B) := fun y hy => mem_image_of_mem f hy
    by_contra missing
    have ev : Even (s.erase x).card := by
      rw [card_eq_sum_card_fiberwise maps]
      apply even_sum
      intro l hl
      obtain ⟨y,hy,eq⟩ := mem_image.mp hl
      obtain ⟨hne,hys⟩ := mem_erase.mp hy
      have hlF : l ∈ F :=
        mem_image.mpr ⟨(x,y), mem_offDiag.mpr ⟨hx,hys,hne.symm⟩, eq⟩
      have hxl : x ∈ l := eq ▸ left_mem_affineSpan_pair ℝ x y
      have hxU : x ∈ U l := mem_filter.mpr ⟨hx,hxl⟩
      have hn : (U l).card ≠ 2 := by
        intro h
        apply missing
        apply mem_biUnion.mpr
        exact ⟨l,mem_ordinaryLines.mpr ⟨⟨x,hx,y,hys,hne.symm,eq⟩,h⟩,hxU⟩
      have hf : (s.erase x).filter (fun z => f z = l) = (U l).erase x := by
        ext z
        simp only [U, mem_filter, mem_erase]
        constructor
        · rintro ⟨⟨ne,hz⟩,e⟩
          exact ⟨ne,hz,((secant s l hlF x z ne.symm).mp e).2⟩
        · rintro ⟨ne,hz,hzl⟩
          exact ⟨⟨ne,hz⟩,(secant s l hlF x z ne.symm).mpr ⟨hxl,hzl⟩⟩
      rw [hf, card_erase_of_mem hxU]
      have hcap : (U l).card ≤ 3 := cap l hlF
      rw [Nat.even_iff]
      omega
    rw [card_erase_of_mem hx] at ev
    have hp := card_pos.mpr (show s.Nonempty from ⟨x,hx⟩)
    rw [Nat.even_iff] at he ev
    omega
  calc
    _ ≤ _ := card_le_card cover
    _ ≤ ∑ l ∈ ordinaryLines s, (U l).card := card_biUnion_le
    _ = ∑ _l ∈ ordinaryLines s, 2 := sum_congr rfl fun _ hl => (mem_ordinaryLines.mp hl).2
    _ = _ := by simp [Nat.mul_comm]

lemma orchard_case (s : Finset ℝ²) (hs : 18 ≤ s.card)
    (cap : ∀ l ∈ s.offDiag.image (fun p => line[ℝ, p.1, p.2]),
      (s.filter (· ∈ l)).card ≤ 3)
    (orchard : 6 * ((s.offDiag.image fun p => line[ℝ, p.1, p.2]).filter
      fun l => (s.filter (· ∈ l)).card = 3).card ≤ s.card * (s.card - 3) + 18) :
    s.card ≤ 2 * (ordinaryLines s).card := by
  let F := s.offDiag.image fun p => line[ℝ, p.1, p.2]
  let k := fun l : AffineSubspace ℝ ℝ² => (s.filter (· ∈ l)).card
  have per (l : AffineSubspace ℝ ℝ²) (hl : l ∈ F) :
      k l * (k l - 1) ≤ 2 * (if k l = 2 then 1 else 0) +
        6 * (if k l = 3 then 1 else 0) := by
    have h : k l ≤ 3 := cap l hl
    interval_cases k l <;> decide
  have h := sum_le_sum per
  simp only [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id] at h
  have bound : s.card * (s.card - 1) ≤ 2 * (ordinaryLines s).card +
      6 * (F.filter fun l => k l = 3).card := by
    rw [pair_count s s (Subset.refl s), ordinary_eq]
    exact h
  have eq : s.card * (s.card - 1) = s.card * (s.card - 3) + s.card * 2 := by
    rw [← Nat.mul_add, show s.card - 3 + 2 = s.card - 1 by omega]
  change 6 * (F.filter fun l => k l = 3).card ≤ _ at orchard
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos210_erdos_210_variants_green_tao_R2.H2 := by
  rintro ⟨N, structure_bound⟩ ⟨B, orchard⟩ directions
  refine ⟨max 60 (max N B), ?_⟩
  intro s hs hcol cubic
  let F := s.offDiag.image fun p => line[ℝ, p.1, p.2]
  by_cases rich : ∃ l ∈ F, 4 ≤ (s.filter (· ∈ l)).card
  · by_contra! few
    obtain ⟨L,hl,ht,h⟩ := structure_bound s (by omega) hcol (by omega) cubic rich
    have split_card : (s.filter (· ∈ L)).card + (s.filter (· ∉ L)).card = s.card :=
      card_filter_add_card_filter_not _
    obtain ⟨h1,h2⟩ := estimates s L
    have bound := numerical _ _ _ _ _ ht (by rw [split_card]; omega) h h1 h2
      (directions s L hl)
    omega
  · have cap : ∀ l ∈ F, (s.filter (· ∈ l)).card ≤ 3 := by
      intro l hl
      exact Nat.le_of_not_gt fun h => rich ⟨l,hl,h⟩
    rcases Nat.even_or_odd s.card with he | ho
    · exact even_case s he cap
    · exact orchard_case s (by omega) cap (orchard s (by omega) ho cap)

end OMA.R_Erdos210_erdos_210_variants_green_tao_R2_H2_R1
