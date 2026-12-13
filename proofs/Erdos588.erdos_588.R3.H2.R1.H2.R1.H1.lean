import OMAReductions.R_Erdos588_erdos_588_R3_H2_R1_H2_R1

/-! Separate the anchor supports by deleting collisions and counting recolourings. -/
open EuclideanGeometry
open scoped Classical
namespace AnchorSelection
noncomputable section

lemma average {X A : Type} [Fintype A] {k m : ℕ} [NeZero k]
    (s : Finset X) (P : X → (A → Fin k) → Prop)
    (h : ∀ x ∈ s, ∃ U : Finset A, U.card ≤ m ∧ ∃ g : A → Fin k,
      ∀ f : A → Fin k, (∀ a ∈ U, f a = g a) → P x f) :
    ∃ f, s.card ≤ k^m * (s.filter fun x => P x f).card := by
  let C := Finset.univ (α := A → Fin k)
  let D := fun x => C.filter (P x)
  let E := fun f => s.filter fun x => P x f
  obtain ⟨f, _, hf⟩ := C.exists_max_image (fun g => (E g).card) Finset.univ_nonempty
  refine ⟨f, Nat.le_of_mul_le_mul_right ?_ (Finset.card_pos.mpr
    (show C.Nonempty from Finset.univ_nonempty))⟩
  have lower : ∀ x ∈ s, C.card ≤ k^m * (D x).card := by
    intro x hx
    obtain ⟨U, hu, g, hg⟩ := h x hx
    let F : (A → Fin k) → (U → Fin k) × ↥(D x) := fun t =>
      (fun a => t a, ⟨fun a => if a ∈ U then g a else t a,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg _ (by intro a ha; simp [ha])⟩⟩)
    have inj : Function.Injective F := by
      intro t u e
      funext a
      by_cases ha : a ∈ U
      · exact congrFun (congrArg Prod.fst e) ⟨a, ha⟩
      · simpa [F, ha] using congrFun (congrArg Subtype.val (congrArg Prod.snd e)) a
    have b := Fintype.card_le_of_injective F inj
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at b
    simp only [C, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    exact b.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (NeZero.pos k) hu))
  have swap : ∑ x ∈ s, (D x).card = ∑ t ∈ C, (E t).card := by
    simp only [D, E, Finset.card_filter]
    exact Finset.sum_comm
  calc
    _ = ∑ _x ∈ s, C.card := by simp
    _ ≤ ∑ x ∈ s, k^m * (D x).card := Finset.sum_le_sum lower
    _ = k^m * ∑ t ∈ C, (E t).card := by rw [← Finset.mul_sum, swap]
    _ ≤ k^m * ∑ _t ∈ C, (E f).card := Nat.mul_le_mul_left _ (Finset.sum_le_sum hf)
    _ = _ := by simp [E]; ring

abbrev PlaneLine := AffineSubspace ℝ ℝ²

lemma col (a b : ℝ²) : Collinear ℝ (line[ℝ,a,b] : Set ℝ²) := by
  rw [Collinear, ← direction_affineSpan, AffineSubspace.affineSpan_coe, direction_affineSpan]
  exact collinear_pair ℝ a b

def joins (A B : Finset ℝ²) : Finset PlaneLine :=
  (A ×ˢ B).image fun p => line[ℝ,p.1,p.2]

lemma size (A B : Finset ℝ²) : (joins A B).card ≤ A.card * B.card :=
  Finset.card_image_le.trans (Finset.card_product ..).le

lemma join_mem {A B : Finset ℝ²} {a b : ℝ²} {L : PlaneLine}
    (h : Collinear ℝ (L : Set ℝ²)) (ha : a ∈ A) (hb : b ∈ B)
    (al : a ∈ L) (bl : b ∈ L) (ne : a ≠ b) : L ∈ joins A B := by
  refine Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, ?_⟩
  exact (h.affineSpan_eq_of_ne al bl ne).trans (AffineSubspace.affineSpan_coe L)

def pts (T : Finset ℝ²) (L : PlaneLine) := T.filter fun p => p ∈ L

lemma pts_card (T : Finset ℝ²) (L : PlaneLine) :
    (pts T L).card = ((L : Set ℝ²) ∩ ↑T).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext
  simp [pts, and_comm]

lemma union_bound {X Y : Type} [DecidableEq Y] (s : Finset X) (f : X → Finset Y) (n : ℕ)
    (h : ∀ x, (f x).card ≤ n) : (s.biUnion f).card ≤ s.card * n := by
  apply Finset.card_biUnion_le.trans
  simpa using Finset.sum_le_sum (s := s) (fun x _ => h x)

def made (S : Finset ℝ²) (p : ℝ²) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
    a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
    p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]

def near (T B : Finset ℝ²) (a : ℝ²) :=
  B.biUnion fun b => pts T line[ℝ,a,b]

def group {k : ℕ} {B : Finset ℝ²} (f : B → Fin k) (i : Fin k) :=
  B.filter fun a => ∃ ha : a ∈ B, f ⟨a,ha⟩ = i

lemma support {k : ℕ} {T B : Finset ℝ²} {p : ℝ²} (hp : p ∈ T) (h : made B p) :
    ∃ U : Finset ↥B, U.card ≤ 4 ∧ (∀ a ∈ U, p ∈ near T B a) ∧
      ∀ (f : B → Fin k) i, (∀ a ∈ U, f a = i) → made (group f i) p := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,ab,cd,e,l,r⟩ := h
  let U : Finset ↥B := {⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩}
  refine ⟨U, ?_, ?_, ?_⟩
  · unfold U
    iterate 3 (refine (Finset.card_insert_le _ _).trans ?_; apply Nat.succ_le_succ)
    simp
  · intro x hx
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
    have aux (u v : ℝ²) (hv : v ∈ B) (hl : p ∈ line[ℝ,u,v]) : p ∈ near T B u :=
      Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_filter.mpr ⟨hp,hl⟩⟩
    rcases hx with rfl|rfl|rfl|rfl
    · exact aux a b hb l
    · exact aux b a ha (by rwa [Set.pair_comm])
    · exact aux c d hd r
    · exact aux d c hc (by rwa [Set.pair_comm])
  · intro f i hi
    have mem (x : ℝ²) (hx : x ∈ B) (hu : (⟨x,hx⟩ : ↥B) ∈ U) : x ∈ group f i :=
      Finset.mem_filter.mpr ⟨hx,hx,hi _ hu⟩
    exact ⟨a,mem a ha (by simp [U]),b,mem b hb (by simp [U]),
      c,mem c hc (by simp [U]),d,mem d hd (by simp [U]),ab,cd,e,l,r⟩

lemma small {k : ℕ} {T B : Finset ℝ²} (cap : NonCollinearFor (k+1) (T : Set ℝ²))
    (a : ℝ²) : (near T B a).card ≤ B.card * k := by
  refine union_bound B (fun b => pts T line[ℝ,a,b]) k ?_
  intro b
  by_contra! h
  obtain ⟨s,hs,he⟩ := Finset.exists_subset_card_eq (show k+1 ≤ (pts T line[ℝ,a,b]).card from h)
  apply cap ↑s (fun _ hx => (Finset.mem_filter.mp (hs hx)).1) s.finite_toSet
    ((Set.ncard_coe_finset s).trans he)
  exact (col a b).subset fun _ hx => (Finset.mem_filter.mp (hs hx)).2

def wins {k : ℕ} (T : Finset ℝ²) (G : Fin k → Finset ℝ²) (L : PlaneLine) : Prop :=
  ∃ x : Fin k → ℝ², Function.Injective x ∧ ∀ i, x i ∈ T ∧ x i ∈ L ∧ made (G i) (x i)

def bad (T B : Finset ℝ²) :=
  joins B T ∪ B.biUnion fun a => joins (near T B a) (near T B a)

lemma prescribe {k : ℕ} [NeZero k] {T B : Finset ℝ²}
    (gen : ∀ p ∈ T, p ∈ B ∨ made B p) {L : PlaneLine}
    (hl : L ∈ linesWithPointsFor k ↑T) (good : L ∉ bad T B) :
    ∃ U : Finset ↥B, U.card ≤ 4*k ∧ ∃ g : B → Fin k, ∀ f : B → Fin k,
      (∀ a ∈ U, f a = g a) → wins T (group f) L := by
  obtain ⟨⟨a,ha,b,hb,ab,eq⟩,hc⟩ := hl
  subst L
  let L := line[ℝ,a,b]
  have cl := col a b
  let e : Fin k ≃ ↥(pts T L) := (Fintype.equivFinOfCardEq
    ((Fintype.card_coe _).trans ((pts_card T L).trans hc))).symm
  let x : Fin k → ℝ² := fun i => e i
  have inj : Function.Injective x := Subtype.val_injective.comp e.injective
  have mem (i) : x i ∈ T ∧ x i ∈ L := Finset.mem_filter.mp (e i).property
  have madeX (i) : made B (x i) := by
    apply (gen _ (mem i).1).resolve_left
    intro hi
    apply good
    apply Finset.mem_union_left
    by_cases h : x i = a
    · exact join_mem cl hi hb (mem i).2 (right_mem_affineSpan_pair ..) (h ▸ ab)
    · exact join_mem cl hi ha (mem i).2 (left_mem_affineSpan_pair ..) h
  choose S bound loc useS using fun i => support (k := k) (mem i).1 (madeX i)
  let U := Finset.univ.biUnion S
  have hu : U.card ≤ 4*k := by
    simpa [mul_comm] using union_bound Finset.univ S 4 bound
  let g : B → Fin k := fun u => if h : ∃ i, u ∈ S i then h.choose else 0
  refine ⟨U,hu,g,fun f hf => ⟨x,inj,fun i => ⟨(mem i).1,(mem i).2,useS i f i ?_⟩⟩⟩
  intro u h
  rw [hf u (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,h⟩)]
  have ex : ∃ j, u ∈ S j := ⟨i,h⟩
  unfold g
  rw [dif_pos ex]
  by_contra ne
  apply good
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u.val,u.property,
    join_mem cl (loc _ _ ex.choose_spec) (loc _ _ h) (mem _).2 (mem _).2 (inj.ne ne)⟩)

end
end AnchorSelection
open AnchorSelection

theorem OMA.solution : OMA.R_Erdos588_erdos_588_R3_H2_R1_H2_R1.H1 := by
  intro k hk T B cap _ gen
  letI : NeZero k := ⟨by omega⟩
  let R := linesWithPointsFor k (T : Set ℝ²)
  have fin : R.Finite := by
    apply (joins T T).finite_toSet.subset
    rintro L ⟨⟨a,ha,b,hb,_,e⟩,_⟩
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,e⟩
  let s := fin.toFinset \ bad T B
  have hs (L) (h : L ∈ s) : L ∈ R ∧ L ∉ bad T B :=
    ⟨fin.mem_toFinset.mp (Finset.mem_sdiff.mp h).1,(Finset.mem_sdiff.mp h).2⟩
  obtain ⟨f,hf⟩ := average (A := ↥B) (k := k) (m := 4*k) s
    (fun L f => wins T (group f) L) (fun L h => prescribe gen (hs L h).1 (hs L h).2)
  refine ⟨group f,fun i => Finset.filter_subset _ _,?_,?_⟩
  · intro i j ne
    apply Finset.disjoint_left.mpr
    intro a hi hj
    obtain ⟨_,ei⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨_,ej⟩ := (Finset.mem_filter.mp hj).2
    exact ne (ei.symm.trans ej)
  have err : (bad T B).card ≤ B.card*T.card + k^2*B.card^3 := by
    unfold bad
    apply (Finset.card_union_le ..).trans
    refine Nat.add_le_add (size B T) ?_
    rw [show k^2*B.card^3 = B.card * ((B.card*k)*(B.card*k)) by ring]
    refine union_bound B (fun a => joins (near T B a) (near T B a)) _ ?_
    intro a
    exact (size _ _).trans (Nat.mul_le_mul (small cap a) (small cap a))
  let W := {L ∈ R | wins T (group f) L}
  have ok : (s.filter fun L => wins T (group f) L).card ≤ W.ncard := by
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard _ (fin.subset (show W ⊆ R from fun _ h => h.1))
    intro L h
    obtain ⟨hl,hw⟩ := Finset.mem_filter.mp h
    exact ⟨(hs L hl).1,hw⟩
  change R.ncard ≤ _ + k^(4*k)*W.ncard
  rw [Set.ncard_eq_toFinset_card R fin, add_comm]
  exact Finset.card_le_card_sdiff_add_card.trans
    (Nat.add_le_add (hf.trans (Nat.mul_le_mul_left _ ok)) err)
