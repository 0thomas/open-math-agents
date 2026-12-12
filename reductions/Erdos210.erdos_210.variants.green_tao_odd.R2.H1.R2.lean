import OMAReductions.R_Erdos210_erdos_210_variants_green_tao_odd_R2

/-!
A stability reduction following the model types of Green and Tao,
On sets defining few ordinary lines, Theorem 1.5 and Section 8.

The coarse input has threshold n and allows an arbitrary bounded number of
edits. The local input concerns just one pencil in an exact balanced model.
We count the surviving old lines and two separate pencils after all edits.
This avoids classifying the allowed single edits or controlling the number
of polygon diagonals concurrent at an exterior point.
-/

namespace OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R2_H1_R2

open Finset EuclideanGeometry
open scoped Classical

/-- Coarse incidence form of the structure theorem. Either almost everything
lies on one line, or we are within K edits of a model M. The two models
represent a cubic coset and a polygon with its directions. The auxiliary
configuration u permits a change of affine chart to keep all model points
finite. Only cardinality, ordinary lines and line sizes need to transfer.
The uniform incidence bound models the tangents of a cubic or conic. -/
def H1 : Prop := ∃ K N : ℕ, ∀ s : Finset ℝ², N ≤ s.card →
    ¬ Collinear ℝ (s : Set ℝ²) → (ordinaryLines s).card ≤ s.card →
    (∃ a b : ℝ², s.card ≤ (s.filter (· ∈ line[ℝ, a, b])).card + K) ∨
    ∃ u M : Finset ℝ², u.card = s.card ∧
      (ordinaryLines u).card = (ordinaryLines s).card ∧
      (∀ a b : ℝ², ∃ c d : ℝ², (u.filter (· ∈ line[ℝ, a, b])).card ≤
        (s.filter (· ∈ line[ℝ, c, d])).card) ∧
      ((M \ u) ∪ (u \ M)).card ≤ K ∧
      (∀ p : ℝ², ((ordinaryLines M).filter (fun l => p ∈ l)).card ≤ 6) ∧
      (M.card ≤ (ordinaryLines M).card + K ∨
        ∃ a b : ℝ², let L := line[ℝ, a, b]
        M.card = 2 * (M.filter (· ∈ L)).card ∧
        ∀ p q : ℝ², ((M.filter (· ∉ L)).filter (· ∈ line[ℝ, p, q])).card ≤ 2)

/-- One-point pencil count. Remove a model point on L or insert an external
point off L. At least (m - 6)/2 lines through the point become ordinary.
For deletion, partition the m off-line points into pairs and singletons.
For insertion, look at the m lines to the points on L. At most six have
one off-line point, so at least (m - 6)/2 have none. -/
def H2 : Prop := ∀ (M : Finset ℝ²) (a b : ℝ²), let L := line[ℝ, a, b]
    M.card = 2 * (M.filter (· ∈ L)).card →
    (∀ p q : ℝ², ((M.filter (· ∉ L)).filter (· ∈ line[ℝ, p, q])).card ≤ 2) →
    (∀ p : ℝ², ((ordinaryLines M).filter (fun l => p ∈ l)).card ≤ 6) →
    ∀ x : ℝ², (x ∈ M ↔ x ∈ L) →
      let v := if x ∈ M then M.erase x else insert x M
      (M.filter (· ∈ L)).card ≤
        2 * ((ordinaryLines v).filter (fun l => x ∈ l)).card + 6

lemma point_outside (s : Finset ℝ²) (hc : ¬ Collinear ℝ (s : Set ℝ²)) (a b : ℝ²) :
    ∃ p ∈ s, p ∉ line[ℝ, a, b] := by
  by_contra! h
  apply hc
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (h p hp)
  exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩

/-- Discard all lines meeting the edit set. The loss is bounded by the
sum of the degrees at the edited points. -/
lemma survive (v u E : Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²)) (d : ℕ)
    (hF : F ⊆ ordinaryLines v) (hagree : ∀ p ∉ E, p ∈ v ↔ p ∈ u)
    (hdeg : ∀ p ∈ E, (F.filter (fun l => p ∈ l)).card ≤ d) :
    ∃ G ⊆ ordinaryLines u, G ⊆ F ∧ (∀ l ∈ G, ∀ p ∈ E, p ∉ l) ∧
      F.card ≤ G.card + E.card * d := by
  let B := E.biUnion fun p => F.filter fun l => p ∈ l
  have hB : B.card ≤ E.card * d := card_biUnion_le_card_mul E _ d hdeg
  have avoid : ∀ l ∈ F \ B, ∀ p ∈ E, p ∉ l := by
    intro l hl p hp hpl
    obtain ⟨hlF, hlB⟩ := mem_sdiff.mp hl
    exact hlB (mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hlF, hpl⟩⟩)
  refine ⟨F \ B, ?_, sdiff_subset, avoid,
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_left hB _)⟩
  intro l hl
  have eq : (v : Set ℝ²) ∩ (l : Set ℝ²) = (u : Set ℝ²) ∩ (l : Set ℝ²) := by
    ext p
    by_cases hp : p ∈ E
    · simp [avoid l hl p hp]
    · simp [hagree p hp]
  rw [ordinaryLines_eq, ← eq]
  exact ordinaryLines_eq.mp (hF (mem_sdiff.mp hl).1)

/-- Away from its vertex a pencil has incidence degree at most one. -/
lemma pencil_degree (v : Finset ℝ²) (x p : ℝ²) (hne : p ≠ x) :
    (((ordinaryLines v).filter (fun l => x ∈ l)).filter (fun l => p ∈ l)).card ≤ 1 := by
  have heq : ∀ l ∈ ((ordinaryLines v).filter (fun l => x ∈ l)).filter (fun l => p ∈ l),
      line[ℝ, p, x] = l := by
    intro l hl
    obtain ⟨hx, hp⟩ := mem_filter.mp hl
    obtain ⟨hv, hxl⟩ := mem_filter.mp hx
    obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := mem_ordinaryLines.mp hv
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hxl hne
  exact card_le_one.mpr fun l hl k hk => (heq l hl).symm.trans (heq k hk)

/-- A pencil produced by one edit retains all but at most one line per
other edit. Its survivors meet the edit set only at their vertex. -/
lemma survive_pencil (M u E : Finset ℝ²) (x : ℝ²) (m : ℕ)
    (hagree : ∀ p ∉ E, p ∈ M ↔ p ∈ u) (hx : ¬ (x ∈ M ↔ x ∈ u))
    (hsize : let v := if x ∈ M then M.erase x else insert x M
             m ≤ 2 * ((ordinaryLines v).filter (fun l => x ∈ l)).card + 6) :
    ∃ G ⊆ ordinaryLines u, (∀ l ∈ G, x ∈ l) ∧
      (∀ l ∈ G, ∀ p ∈ E, p ≠ x → p ∉ l) ∧ m ≤ 2 * G.card + 2 * E.card + 6 := by
  let v := if x ∈ M then M.erase x else insert x M
  let F := (ordinaryLines v).filter (fun l => x ∈ l)
  have hv : ∀ p ∉ E.erase x, p ∈ v ↔ p ∈ u := by
    intro p hp
    by_cases hpx : p = x
    · subst p
      by_cases hm : x ∈ M
      · have hu : x ∉ u := fun h => hx (iff_of_true hm h)
        simp [v, hm, hu]
      · have hu : x ∈ u := by
          by_contra h
          exact hx (iff_of_false hm h)
        simp [v, hm, hu]
    · have he : p ∉ E := fun h => hp (mem_erase.mpr ⟨hpx, h⟩)
      by_cases hm : x ∈ M <;> simp [v, hm, hpx, hagree p he]
  obtain ⟨G, hG, hsub, hav, hcard⟩ := survive v u (E.erase x) F 1
    (filter_subset _ _) hv (fun p hp => pencil_degree v x p (mem_erase.mp hp).1)
  refine ⟨G, hG, fun l hl => (mem_filter.mp (hsub hl)).2,
    fun l hl p hp hpx => hav l hl p (mem_erase.mpr ⟨hpx, hp⟩), ?_⟩
  change m ≤ 2 * F.card + 6 at hsize
  have hle := card_le_card (erase_subset x E)
  omega

/-- Each deletion on the line and each insertion off the line contributes
one to the possible increase of the off-line count over the on-line count. -/
lemma two_edits (M u E : Finset ℝ²) (L : AffineSubspace ℝ ℝ²)
    (hagree : ∀ p ∉ E, p ∈ M ↔ p ∈ u)
    (hbal : M.card = 2 * (M.filter (· ∈ L)).card)
    (hshort : 2 * (u.filter (· ∈ L)).card + 1 < u.card) :
    ∃ x ∈ E, ∃ y ∈ E, x ≠ y ∧ (x ∈ M ↔ x ∈ L) ∧ (y ∈ M ↔ y ∈ L) := by
  let B := E.filter (fun x => x ∈ M ↔ x ∈ L)
  have hon : M.filter (· ∈ L) ⊆ u.filter (· ∈ L) ∪ B.filter (· ∈ L) := by
    intro x hx
    obtain ⟨hm, hl⟩ := mem_filter.mp hx
    by_cases he : x ∈ E
    · exact mem_union_right _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨he, iff_of_true hm hl⟩, hl⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨(hagree x he).mp hm, hl⟩)
  have hoff : u.filter (· ∉ L) ⊆ M.filter (· ∉ L) ∪ B.filter (· ∉ L) := by
    intro x hx
    obtain ⟨hu, hl⟩ := mem_filter.mp hx
    by_cases hm : x ∈ M
    · exact mem_union_left _ (mem_filter.mpr ⟨hm, hl⟩)
    · have he : x ∈ E := by
        by_contra h
        exact hm ((hagree x h).mpr hu)
      exact mem_union_right _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨he, iff_of_false hm hl⟩, hl⟩)
  have h₁ := (card_le_card hon).trans (card_union_le _ _)
  have h₂ := (card_le_card hoff).trans (card_union_le _ _)
  have split (S : Finset ℝ²) :
      (S.filter (· ∈ L)).card + (S.filter (· ∉ L)).card = S.card :=
    card_filter_add_card_filter_not _
  have hB : 1 < B.card := by
    have := split M
    have := split u
    have := split B
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hB
  exact ⟨x, (mem_filter.mp hx).1, y, (mem_filter.mp hy).1, hxy,
    (mem_filter.mp hx).2, (mem_filter.mp hy).2⟩

/-- Combine three disjoint families. The first avoids all edits, and the
other two each meet exactly one edit. -/
lemma combine (u E : Finset ℝ²) (m : ℕ) (x y : ℝ²)
    (hx : x ∈ E) (hy : y ∈ E) (hne : x ≠ y)
    (F G H : Finset (AffineSubspace ℝ ℝ²))
    (hf : F ⊆ ordinaryLines u) (hg : G ⊆ ordinaryLines u) (hh : H ⊆ ordinaryLines u)
    (hf₀ : ∀ l ∈ F, ∀ p ∈ E, p ∉ l)
    (hg₁ : ∀ l ∈ G, x ∈ l) (hg₀ : ∀ l ∈ G, ∀ p ∈ E, p ≠ x → p ∉ l)
    (hh₁ : ∀ l ∈ H, y ∈ l)
    (hF : m ≤ F.card + E.card * 6)
    (hG : m ≤ 2 * G.card + 2 * E.card + 6)
    (hH : m ≤ 2 * H.card + 2 * E.card + 6) :
    2 * m ≤ (ordinaryLines u).card + 8 * E.card + 6 := by
  have hfg : Disjoint F G :=
    disjoint_left.mpr fun l hl hl' => hf₀ l hl x hx (hg₁ l hl')
  have hfgh : Disjoint (F ∪ G) H := by
    apply disjoint_left.mpr
    intro l hl hl'
    rcases mem_union.mp hl with h | h
    · exact hf₀ l h y hy (hh₁ l hl')
    · exact hg₀ l h y hy hne.symm (hh₁ l hl')
  have hsum := card_le_card (union_subset (union_subset hf hg) hh)
  rw [card_union_of_disjoint hfgh, card_union_of_disjoint hfg] at hsum
  omega

/-- In a balanced model with m points on each side the old mixed secants
already supply m ordinary lines before perturbation. -/
lemma balanced_bound (M : Finset ℝ²) (L : AffineSubspace ℝ ℝ²)
    (hbal : M.card = 2 * (M.filter (· ∈ L)).card) :
    (M.filter (· ∈ L)).card ≤ (ordinaryLines M).card := by
  let A := M.filter (· ∈ L)
  let T := M.filter (· ∉ L)
  change M.card = 2 * A.card at hbal
  have hs : A.card + T.card = M.card := card_filter_add_card_filter_not _
  have hm := OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R2.mixed_secant_bound M L
  change T.card * (A.card - (T.card - 1)) ≤ (ordinaryLines M).card at hm
  change A.card ≤ (ordinaryLines M).card
  by_cases hz : A.card = 0
  · omega
  · rw [show A.card - (T.card - 1) = 1 by omega, mul_one] at hm
    omega

theorem main : H1 → H2 → OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R2.H1 := by
  rintro ⟨K, N, hstruct⟩ hpencil
  refine ⟨9 * K + 7, max N (2 * K), ?_⟩
  intro s hn hc hfew
  rcases hstruct s (by omega) hc (by omega) with hline | hmodel
  · obtain ⟨a, b, h⟩ := hline
    obtain ⟨p, hp, hpL⟩ := point_outside s hc a b
    exact ⟨a, b, p, hp, hpL, by omega⟩
  obtain ⟨u, M, hu, hord, htransfer, hK, hdeg, hmodels⟩ := hmodel
  let E := (M \ u) ∪ (u \ M)
  change E.card ≤ K at hK
  have he : ∀ p : ℝ², p ∈ E ↔ ¬ (p ∈ M ↔ p ∈ u) := by
    intro p
    simp only [E, mem_union, mem_sdiff]
    tauto
  have hagree : ∀ p ∉ E, p ∈ M ↔ p ∈ u := by
    intro p hp
    exact of_not_not (fun h => hp ((he p).mpr h))
  have hsub : u ⊆ M ∪ E := by
    intro p hp
    by_cases h : p ∈ E
    · exact mem_union_right _ h
    · exact mem_union_left _ ((hagree p h).mpr hp)
  have hnM := (card_le_card hsub).trans (card_union_le _ _)
  obtain ⟨F, hf, _, hf₀, hF⟩ := survive M u E (ordinaryLines M) 6
    (fun _ h => h) hagree (fun p _ => hdeg p)
  rcases hmodels with hcubic | hbal
  · have := card_le_card hf
    omega
  obtain ⟨a, b, hsize, harc⟩ := hbal
  let L := line[ℝ, a, b]
  let m := (M.filter (· ∈ L)).card
  change M.card = 2 * m at hsize
  obtain ⟨c, d, hcd⟩ := htransfer a b
  obtain ⟨p, hp, hpd⟩ := point_outside s hc c d
  refine ⟨c, d, p, hp, hpd, ?_⟩
  by_cases hshort : 2 * (u.filter (· ∈ L)).card + 1 < u.card
  · obtain ⟨x, hx, y, hy, hne, hxm, hym⟩ := two_edits M u E L hagree hsize hshort
    have localBound := hpencil M a b hsize harc hdeg
    obtain ⟨G, hg, hg₁, hg₀, hG⟩ := survive_pencil M u E x m hagree
      ((he x).mp hx) (localBound x hxm)
    obtain ⟨H, hh, hh₁, _, hH⟩ := survive_pencil M u E y m hagree
      ((he y).mp hy) (localBound y hym)
    have hbase : m ≤ (ordinaryLines M).card := balanced_bound M L hsize
    have htotal := combine u E m x y hx hy hne F G H hf hg hh hf₀ hg₁ hg₀ hh₁
      (hbase.trans hF) hG hH
    omega
  · change (u.filter (· ∈ L)).card ≤ _ at hcd
    omega

end OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R2_H1_R2
