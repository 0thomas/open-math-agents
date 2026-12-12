import OMAReductions.R_Erdos210_erdos_210_variants_green_tao_R2_H2_R1

/-!
# Two extremes in each pencil

Represent each point off the distinguished line by an affine function of
a coordinate on the line. At each parameter take the maximum and minimum,
breaking ties by slope in the same order as the values. A unique extreme
gives a mixed ordinary line. For a tied extreme we charge the point selected
by the slope rule, which can only be charged once.
-/

open Finset EuclideanGeometry
open scoped Classical EuclideanGeometry
open OMA.R_Erdos210_erdos_210_variants_green_tao_R2_H2_R1

namespace PencilExtremes

structure Chart (L : AffineSubspace ℝ ℝ²) where
  x : ℝ² → ℝ
  u : ℝ² → ℝ
  v : ℝ² → ℝ
  inj : ∀ a ∈ L, ∀ b ∈ L, x a = x b → a = b
  sep : ∀ p ∉ L, ∀ q ∉ L, u p = u q → v p = v q → p = q
  fiber : ∀ a ∈ L, ∀ p ∉ L, ∀ q ∉ L, q ∈ line[ℝ, a, p] →
    u q + x a * v q = u p + x a * v p

lemma coord (a p : ℝ²) (r : ℝ) (i : Fin 2) :
    AffineMap.lineMap a p r i = (1 - r) * a i + r * p i := by
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

/-- Use one varying coordinate along the line and a signed height above it. -/
lemma chartOfPair (a b : ℝ²) (i j : Fin 2) (hne : b i ≠ a i)
    (cover : ∀ k : Fin 2, k = i ∨ k = j) : Nonempty (Chart line[ℝ, a, b]) := by
  let d := (b j - a j) / (b i - a i)
  let h := fun p : ℝ² => p j - a j - (p i - a i) * d
  have hd : (b i - a i) * d = b j - a j := mul_div_cancel₀ _ (sub_ne_zero.mpr hne)
  have affine (p q : ℝ²) (r : ℝ) :
      h (AffineMap.lineMap p q r) = (1 - r) * h p + r * h q := by
    unfold h
    rw [coord, coord]
    ring
  have zero (p : ℝ²) (hp : p ∈ line[ℝ, a, b]) : h p = 0 := by
    obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
    rw [affine]
    simp [h, hd]
  have ext' (p q : ℝ²) (hi : p i = q i) (hh : h p = h q) : p = q := by
    apply PiLp.ext
    intro k
    rcases cover k with rfl | rfl
    · exact hi
    · unfold h at hh
      rw [hi] at hh
      linarith only [hh]
  have nz (p : ℝ²) (hp : p ∉ line[ℝ, a, b]) : h p ≠ 0 := by
    intro he
    apply hp
    let r := (p i - a i) / (b i - a i)
    have hr : r * (b i - a i) = p i - a i := div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨r, ext' _ _ ?_ ?_⟩
    · rw [coord]
      linarith
    · rw [affine, he]
      simp [h, hd]
  refine ⟨⟨fun p => p i, fun p => -(p i) / h p, fun p => (h p)⁻¹, ?_, ?_, ?_⟩⟩
  · intro p hp q hq e
    exact ext' p q e ((zero p hp).trans (zero q hq).symm)
  · intro p hp q _ e e'
    have eh : h p = h q := inv_injective e'
    rw [← eh] at e
    exact ext' p q (neg_injective ((div_left_inj' (nz p hp)).mp e)) eh
  · intro z hz p hp q hq hline
    have np := nz p hp
    have nq := nz q hq
    have rel : (z i - q i) * h p = (z i - p i) * h q := by
      obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hline
      rw [coord, affine, zero z hz]
      ring
    field_simp
    linarith only [rel]

lemma chart (a b : ℝ²) (hne : a ≠ b) : Nonempty (Chart line[ℝ, a, b]) := by
  by_cases e : b 0 = a 0
  · have ne : b 1 ≠ a 1 := by
      intro e'
      apply hne
      apply PiLp.ext
      intro i
      fin_cases i
      · exact e.symm
      · exact e'.symm
    exact chartOfPair a b 1 0 ne (by decide)
  · exact chartOfPair a b 0 1 e (by decide)

def orient (c : Bool) (r : ℝ) : ℝ := if c then r else -r

def Wins (T : Finset ℝ²) (u v : ℝ² → ℝ) (x : ℝ) (c : Bool) (p : ℝ²) : Prop :=
  ∀ q ∈ T, q ≠ p →
    orient c (u q + x * v q) ≤ orient c (u p + x * v p) ∧
    (u q + x * v q = u p + x * v p → orient c (v q) < orient c (v p))

def Tied (T : Finset ℝ²) (u v : ℝ² → ℝ) (x : ℝ) (p : ℝ²) : Prop :=
  ∃ q ∈ T, q ≠ p ∧ u q + x * v q = u p + x * v p

lemma winner (T : Finset ℝ²) (u v : ℝ² → ℝ) (hT : T.Nonempty)
    (sep : ∀ p ∈ T, ∀ q ∈ T, u p = u q → v p = v q → p = q)
    (x : ℝ) (c : Bool) : ∃ p ∈ T, Wins T u v x c p := by
  let f := fun p => u p + x * v p
  obtain ⟨a, ha, top⟩ := T.exists_max_image (fun p => orient c (f p)) hT
  let S := T.filter fun p => f p = f a
  obtain ⟨p, hp, slope⟩ := S.exists_max_image (fun p => orient c (v p))
    ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩
  obtain ⟨hpT, ep⟩ := mem_filter.mp hp
  refine ⟨p, hpT, ?_⟩
  intro q hq ne
  change orient c (f q) ≤ orient c (f p) ∧ (f q = f p → _)
  refine ⟨ep.symm ▸ top q hq, ?_⟩
  intro eq
  refine lt_of_le_of_ne (slope q (mem_filter.mpr ⟨hq, eq.trans ep⟩)) ?_
  intro he
  have hv : v q = v p := by cases c <;> simpa [orient] using he
  apply ne
  apply sep q hq p hpT _ hv
  unfold f at eq
  rw [hv] at eq
  linarith only [eq]

/-- A tie at x excludes a win at any earlier parameter in the same
orientation, and at any later or equal parameter in the opposite one. -/
lemma compareWins {T : Finset ℝ²} {u v : ℝ² → ℝ} {x y : ℝ} {c d : Bool} {p : ℝ²}
    (w : Wins T u v x c p) (t : Tied T u v x p) (w' : Wins T u v y d p) :
    if c = d then x ≤ y else y < x := by
  obtain ⟨q, hq, ne, e⟩ := t
  have h := (w q hq ne).2 e
  obtain ⟨h', k⟩ := w' q hq ne
  cases c <;> cases d <;> simp [orient] at h h' k ⊢
  · by_contra! hy
    nlinarith only [e, h', mul_pos (sub_pos.mpr hy) (sub_pos.mpr h)]
  · rcases lt_trichotomy y x with hy | rfl | hy
    · exact hy
    · exact (lt_asymm h (k e)).elim
    · nlinarith only [e, h', mul_pos (sub_pos.mpr hy) (sub_pos.mpr h)]
  · rcases lt_trichotomy y x with hy | rfl | hy
    · exact hy
    · exact (lt_asymm h (k e)).elim
    · nlinarith only [e, h', mul_pos (sub_pos.mpr hy) (sub_pos.mpr h)]
  · by_contra! hy
    nlinarith only [e, h', mul_pos (sub_pos.mpr hy) (sub_pos.mpr h)]

lemma tied_unique {T : Finset ℝ²} {u v : ℝ² → ℝ} {x y : ℝ} {c d : Bool} {p : ℝ²}
    (w : Wins T u v x c p) (t : Tied T u v x p)
    (w' : Wins T u v y d p) (t' : Tied T u v y p) : x = y ∧ c = d := by
  have a := compareWins w t w'
  have b := compareWins w' t' w
  by_cases e : c = d
  · rw [if_pos e] at a
    rw [if_pos e.symm] at b
    exact ⟨le_antisymm a b, e⟩
  · rw [if_neg e] at a
    rw [if_neg (Ne.symm e)] at b
    exact (lt_asymm a b).elim

lemma untied_unique {T : Finset ℝ²} {u v : ℝ² → ℝ} {x : ℝ} {c d : Bool} {p : ℝ²}
    (ht : 1 < T.card) (w : Wins T u v x c p) (w' : Wins T u v x d p)
    (t : ¬ Tied T u v x p) : c = d := by
  obtain ⟨r, hr, s, hs, ne⟩ := one_lt_card.mp ht
  obtain ⟨q, hq, hne⟩ : ∃ q ∈ T, q ≠ p := by
    by_cases e : r = p
    · exact ⟨s, hs, e ▸ ne.symm⟩
    · exact ⟨r, hr, e⟩
  have h := (w q hq hne).1
  have k := (w' q hq hne).1
  by_contra hcd
  apply t
  refine ⟨q, hq, hne, ?_⟩
  cases c <;> cases d <;> simp [orient] at hcd h k <;> linarith only [h, k]

lemma singletons (s : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) (C : Chart L) :
    let A := s.filter (· ∈ L)
    let T := s.filter (· ∉ L)
    ∀ a ∈ A, ∀ p ∈ T, ¬ Tied T C.u C.v (C.x a) p →
      let l := line[ℝ, a, p]
      l ∈ s.offDiag.image (fun z => line[ℝ, z.1, z.2]) ∧
      A.filter (· ∈ l) = {a} ∧ T.filter (· ∈ l) = {p} := by
  intro A T a ha p hp nt l
  obtain ⟨has, haL⟩ := mem_filter.mp ha
  obtain ⟨hps, hpL⟩ := mem_filter.mp hp
  have ne : a ≠ p := fun e => hpL (e ▸ haL)
  have hl : l ∈ s.offDiag.image (fun z => line[ℝ, z.1, z.2]) :=
    mem_image.mpr ⟨(a,p), mem_offDiag.mpr ⟨has,hps,ne⟩, rfl⟩
  have hal : a ∈ l := left_mem_affineSpan_pair ℝ a p
  have hpl : p ∈ l := right_mem_affineSpan_pair ℝ a p
  refine ⟨hl, ?_, ?_⟩
  · ext b
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hb, hbl⟩
      by_contra hne
      have sub : line[ℝ, b, a] ≤ L :=
        affineSpan_pair_le_of_mem_of_mem (mem_filter.mp hb).2 haL
      rw [(secant s l hl b a hne).mpr ⟨hbl, hal⟩] at sub
      exact hpL (sub hpl)
    · rintro rfl
      exact ⟨ha, hal⟩
  · ext q
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hq, hql⟩
      by_contra hne
      exact nt ⟨q, hq, hne, C.fiber a haL p hpL q (mem_filter.mp hq).2 hql⟩
    · rintro rfl
      exact ⟨hp, hpl⟩

/-- Inject the two choices at each point of A into the disjoint sum of
the off-line points and the mixed ordinary lines. -/
lemma bound (s : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) (C : Chart L) :
    let F := s.offDiag.image fun p => line[ℝ, p.1, p.2]
    let A := s.filter (· ∈ L)
    let T := s.filter (· ∉ L)
    let B := F.filter fun l => (A.filter (· ∈ l)).card = 1 ∧ (T.filter (· ∈ l)).card = 1
    1 < T.card → 2 * A.card ≤ T.card + B.card := by
  intro F A T B ht
  have hT : T.Nonempty := card_pos.mp (by omega)
  have sep : ∀ p ∈ T, ∀ q ∈ T, C.u p = C.u q → C.v p = C.v q → p = q :=
    fun p hp q hq => C.sep p (mem_filter.mp hp).2 q (mem_filter.mp hq).2
  choose pick mem win using fun (a : ℝ²) (c : Bool) => winner T C.u C.v hT sep (C.x a) c
  let D := A ×ˢ (univ : Finset Bool)
  let charge : ℝ² × Bool → ℝ² ⊕ AffineSubspace ℝ ℝ² := fun z =>
    if Tied T C.u C.v (C.x z.1) (pick z.1 z.2) then Sum.inl (pick z.1 z.2)
    else Sum.inr line[ℝ, z.1, pick z.1 z.2]
  have maps : Set.MapsTo charge (↑D) (↑(T.disjSum B)) := by
    rintro ⟨a,c⟩ hz
    have ha : a ∈ A := (mem_product.mp hz).1
    change charge (a,c) ∈ T.disjSum B
    dsimp only [charge]
    split
    · exact inl_mem_disjSum.mpr (mem a c)
    · rename_i nt
      obtain ⟨hl, ea, ep⟩ := singletons s L C a ha _ (mem a c) nt
      apply inr_mem_disjSum.mpr
      exact mem_filter.mpr ⟨hl, card_eq_one.mpr ⟨a, ea⟩, card_eq_one.mpr ⟨_, ep⟩⟩
  have inj : Set.InjOn charge (↑D) := by
    rintro ⟨a,c⟩ hz ⟨b,d⟩ hz' eq
    have ha : a ∈ A := (mem_product.mp hz).1
    have hb : b ∈ A := (mem_product.mp hz').1
    dsimp only [charge] at eq
    split_ifs at eq with ta tb tb
    · have e := Sum.inl.inj eq
      have w := win a c
      rw [e] at ta w
      obtain ⟨ex, ec⟩ := tied_unique w ta (win b d) tb
      exact Prod.ext (C.inj a (mem_filter.mp ha).2 b (mem_filter.mp hb).2 ex) ec
    · have e := Sum.inr.inj eq
      obtain ⟨_, ea, ep⟩ := singletons s L C a ha _ (mem a c) ta
      obtain ⟨_, eb, eq'⟩ := singletons s L C b hb _ (mem b d) tb
      rw [e] at ea ep
      have ab : a = b := singleton_injective (ea.symm.trans eb)
      have pq : pick a c = pick b d := singleton_injective (ep.symm.trans eq')
      subst b
      have w := win a c
      rw [pq] at w
      exact Prod.ext rfl (untied_unique ht w (win a d) tb)
  have h := card_le_card_of_injOn charge maps inj
  rw [card_disjSum] at h
  simpa only [D, card_product, card_univ, Fintype.card_bool, Nat.mul_comm] using h

end PencilExtremes

theorem OMA.solution : OMA.R_Erdos210_erdos_210_variants_green_tao_R2_H2_R1.H3 := by
  intro s F L hL A T k R M ht _ _
  obtain ⟨⟨a,b⟩, hab, rfl⟩ := mem_image.mp hL
  obtain ⟨C⟩ := PencilExtremes.chart a b (mem_offDiag.mp hab).2.2
  have h : 2 * A.card ≤ T.card + M := PencilExtremes.bound s _ C (show 1 < T.card by omega)
  omega
