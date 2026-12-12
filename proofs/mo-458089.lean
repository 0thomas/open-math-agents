import OMAStatements.S_mo_458089

/-!
# Marker blocks and cofinal families
Source: https://mathoverflow.net/questions/458089 (Will Brian)
Credit: @MMexicann
-/

open Set Function TopologicalSpace PiNat Cardinal OMA.S_mo_458089
open scoped Cardinal

namespace Blocks458089

-- Some bookkeeping for covers and basic neighbourhoods.
lemma cof_bound {P J : Type} [Preorder P] (g : J → P) (h : ∀ p : P, ∃ j, p ≤ g j) :
    Order.cof P ≤ #J := by
  apply le_trans _ (mk_range_le (f := g))
  apply Order.cof_le
  intro p
  obtain ⟨j,hj⟩ := h p
  exact ⟨g j, mem_range_self _, hj⟩

lemma cover {X : Type} [TopologicalSpace X] {m : Set X} (hm : IsMeagre m) :
    ∃ c : ℕ → Set X, (∀ n, IsClosed (c n) ∧ IsNowhereDense (c n)) ∧ m ⊆ ⋃ n, c n := by
  obtain ⟨S, hd, hc, h⟩ := isMeagre_iff_countable_union_isNowhereDense.mp hm
  obtain ⟨f, hf⟩ := (hc.insert ∅).exists_eq_range (insert_nonempty _ _)
  refine ⟨fun n => closure (f n), fun n => ⟨isClosed_closure, ?_⟩, ?_⟩
  · have hh : f n ∈ insert ∅ S := hf.symm ▸ mem_range_self n
    apply IsNowhereDense.closure
    rcases hh with he | he
    · rw [he]; exact isNowhereDense_empty
    · exact hd _ he
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := h hx
    have hh : s ∈ range f := hf ▸ mem_insert_of_mem _ hs
    obtain ⟨n, rfl⟩ := hh
    exact mem_iUnion.mpr ⟨n, subset_closure hxs⟩

variable {D : Type}
abbrev Seq (D : Type) := ℕ → D

def word (x : Seq D) (n : ℕ) : List D := List.ofFn (fun i : Fin n => x i.val)
def fill (a : D) (p : List D) (i : ℕ) := p[i]?.getD a

@[simp] lemma len (x : Seq D) (n : ℕ) : (word x n).length = n := by simp [word]

lemma fill_eq (x : Seq D) (n : ℕ) (a : D) (i : ℕ) (hi : i < n) :
    fill a (word x n) i = x i := by
  simp [fill, word, hi]

section
variable [TopologicalSpace D] [DiscreteTopology D]

lemma subcyl {s : Set (Seq D)} (hs : IsOpen s) {x : Seq D} (hx : x ∈ s) :
    ∃ n, cylinder x n ⊆ s := by
  obtain ⟨n, hn⟩ := PiNat.exists_disjoint_cylinder hs.isClosed_compl (notMem_compl_iff.mpr hx)
  exact ⟨n, fun _ hy => by_contra fun h => disjoint_left.mp hn h hy⟩

lemma avoid {s : Set (Seq D)} (hs : IsClosed s) (hd : IsNowhereDense s)
    (x : Seq D) (k : ℕ) :
    ∃ n : ℕ, ∃ y ∈ cylinder x k, Disjoint s (cylinder y n) := by
  have hc := (isClosed_isNowhereDense_iff_compl.mp ⟨hs,hd⟩).2
  obtain ⟨y,hy,hy'⟩ := hc.inter_open_nonempty _ (isOpen_cylinder _ x k)
    ⟨x, self_mem_cylinder _ _⟩
  obtain ⟨n, hn⟩ := PiNat.exists_disjoint_cylinder hs hy'
  exact ⟨n, y, hy, hn⟩

end

-- The counter records how many symbols remain before a fresh choice.
-- A free letter i is followed by f i unrestricted letters and a delimiter.
def gap (f : D → ℕ) (x : Seq D) : ℕ → ℕ
  | 0 => 0
  | n+1 => if gap f x n = 0 then f (x n) + 1 else gap f x n - 1

def language (f : D → ℕ) (a : D) : Set (Seq D) :=
  {x | ∀ n, gap f x n = 1 → x n = a}

lemma agree (f : D → ℕ) {x y : Seq D} (n : ℕ) (h : ∀ i < n, x i = y i) :
    gap f x n = gap f y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gap, gap, ih (fun i hi => h i (by omega)), h n (by omega)]

lemma countdown (f : D → ℕ) (x : Seq D) (n j : ℕ) (hj : j ≤ gap f x n) :
    gap f x (n+j) = gap f x n - j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, gap, ih (by omega), ite_eq_right (by omega)]
    omega

lemma reset (f : D → ℕ) (x : Seq D) (n : ℕ) :
    ∃ m ≥ n, gap f x m = 0 :=
  ⟨n + gap f x n, by omega, (countdown f x n _ le_rfl).trans (Nat.sub_self _)⟩

section
variable [TopologicalSpace D] [DiscreteTopology D]

lemma lang_closed (f : D → ℕ) (a : D) : IsClosed (language f a) := by
  apply isClosed_of_closure_subset
  intro x hx n hn
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hx (cylinder x (n+1)) (isOpen_cylinder _ x (n+1))
    (self_mem_cylinder x _)
  rw [← hy n (by omega)]
  exact hy' n ((agree f n (fun i hi => hy i (by omega))).trans hn)

lemma lang_nd [Nontrivial D] (f : D → ℕ) (a : D) : IsNowhereDense (language f a) := by
  rw [(lang_closed f a).isNowhereDense_iff, eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨n, hn⟩ := subcyl isOpen_interior hx
  obtain ⟨m, hm, h0⟩ := reset f x n
  let k := (m+1) + f (x m)
  have hk : gap f x k = 1 := by
    have h1 : gap f x (m+1) = f (x m) + 1 := by rw [gap, ite_eq_left h0]
    unfold k
    rw [countdown f x _ _ (by omega), h1]
    omega
  obtain ⟨b, hb⟩ := exists_ne a
  let y (i : ℕ) := if i < k then x i else b
  have he (i : ℕ) (hi : i < k) : y i = x i := by simp [y,hi]
  have hy : y ∈ language f a :=
    interior_subset (hn (fun i hi => he i (by unfold k; omega)))
  have ht := hy k ((agree f k he).trans hk)
  exact hb (by simpa [y] using ht)
-- Baire yields a whole relative cylinder in one closed piece of a cover.
lemma some_cyl (f : D → ℕ) (a : D) (c : ℕ → Set (Seq D))
    (hc : ∀ i, IsClosed (c i)) (h : language f a ⊆ ⋃ i, c i) :
    ∃ (i : ℕ) (x : Seq D) (k : ℕ), x ∈ language f a ∧
      ∀ y ∈ language f a, y ∈ cylinder x k → y ∈ c i := by
  let L := language f a
  have hL : IsCompletelyMetrizableSpace L := (lang_closed f a).isCompletelyMetrizableSpace
  have hne : Nonempty L := ⟨⟨fun _ => a, fun _ _ => rfl⟩⟩
  let C (i : ℕ) := (Subtype.val : L → Seq D) ⁻¹' c i
  have hu : ⋃ i, C i = Set.univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨n, hn⟩ := mem_iUnion.mp (h x.property)
    exact mem_iUnion.mpr ⟨n,hn⟩
  obtain ⟨i,x,hx⟩ := nonempty_interior_of_iUnion_of_closed
    (f := C) (fun n => (hc n).preimage continuous_subtype_val) hu
  obtain ⟨s, hs, he⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp
    (show IsOpen (interior (C i)) from isOpen_interior)
  rw [← he] at hx
  obtain ⟨k, hk⟩ := subcyl hs (show x.val ∈ s from hx)
  refine ⟨i,x.val,k,x.property,fun y hy hyk => ?_⟩
  have hyx : (⟨y,hy⟩ : L) ∈ interior (C i) := by
    rw [← he]
    exact hk hyk
  exact (show (⟨y,hy⟩ : L) ∈ C i from interior_subset hyx)

end

-- After a reset, a chosen symbol d leaves the next f d letters free.
lemma splice (f : D → ℕ) (a : D) (x : Seq D) (hx : x ∈ language f a)
    (m : ℕ) (h0 : gap f x m = 0) (y : Seq D) (hy : y ∈ cylinder x m) :
    ∃ z ∈ language f a, z ∈ cylinder y (m+1+f (y m)) := by
  let k := m+1+f (y m)
  let z (i : ℕ) := if i < k then y i else a
  have he (i : ℕ) (hi : i < k) : z i = y i := by simp [z,hi]
  have hm (i : ℕ) (hi : i < m) : z i = x i :=
    (he i (by unfold k; omega)).trans (hy i hi)
  have hz : gap f z m = 0 := (agree f m hm).trans h0
  have hz1 : gap f z (m+1) = f (y m) + 1 := by
    rw [gap, ite_eq_left hz, he m (by unfold k; omega)]
  refine ⟨z, ?_, he⟩
  intro i hi
  by_cases hil : i < m
  · rw [hm i hil]
    exact hx i ((agree f i (fun j hj => hm j (by omega))).symm.trans hi)
  by_cases hki : i < k
  · unfold k at hki
    have him : m < i := by
      by_contra! hle
      have hh : i = m := by omega
      rw [hh, hz] at hi
      contradiction
    have ht := countdown f z (m+1) (i-(m+1)) (by omega)
    rw [show m+1+(i-(m+1)) = i by omega] at ht
    omega
  · simp [z,hki]

lemma diagonal (T : Type) : #T < Order.cof (T → ℕ) := by
  obtain ⟨S,hS,he⟩ := Order.exists_cof_eq (T → ℕ)
  rw [← he]
  by_contra! h
  obtain ⟨j⟩ := (Cardinal.le_def _ _).mp h
  let f := Function.extend j (fun i : S => i.val (j i) + 1) (fun _ => 0)
  obtain ⟨g,hg,hfg⟩ := hS f
  let k : S := ⟨g,hg⟩
  have hh := hfg (j k)
  change f (j k) ≤ k.val (j k) at hh
  unfold f at hh
  rw [j.injective.extend_apply] at hh
  exact Nat.not_succ_le_self _ hh

variable [TopologicalSpace D] [DiscreteTopology D]

-- One cofinal family of meagre sets gives a cofinal family of pointwise
-- bounds, paying only for a finite prefix and a countable union index.
lemma domination [Infinite D] : Order.cof (D → ℕ) ≤ Order.cof (MG (Seq D)) := by
  classical
  let a : D := Classical.arbitrary D
  obtain ⟨S,hS,hs⟩ := Order.exists_cof_eq (MG (Seq D))
  choose c hc hsub using fun j : S => cover j.val.property
  let X (p : List D) (d : D) : Seq D := fill d p
  have hav (j : S) (n : ℕ) (p : List D) (d : D) :=
    avoid (hc j n).1 (hc j n).2 (X p d) (p.length+1)
  choose g hg using hav
  have hb : Order.cof (D → ℕ) ≤ #(S × ℕ × List D) := by
    refine cof_bound (fun t : S × ℕ × List D => g t.1 t.2.1 t.2.2) ?_
    intro f
    obtain ⟨M,hM,hf⟩ := hS ⟨language f a, (lang_nd f a).isMeagre⟩
    let j : S := ⟨M,hM⟩
    obtain ⟨n,x,k,hx,ht⟩ := some_cyl f a (c j) (fun i => (hc j i).1)
      (Subset.trans (show language f a ⊆ M.val from hf) (hsub j))
    obtain ⟨m,hm,h0⟩ := reset f x k
    refine ⟨(j,n,word x m), fun d => ?_⟩
    change f d ≤ g j n (word x m) d
    obtain ⟨y,hy,hd⟩ := hg j n (word x m) d
    rw [len] at hy
    have hym : y ∈ cylinder x m := fun i hi =>
      (hy i (by omega)).trans (fill_eq x m d i hi)
    have hd' : y m = d := by
      rw [hy m (by omega)]
      simp [X, fill, word]
    obtain ⟨z,hz,hzy⟩ := splice f a x hx m h0 y hym
    rw [hd'] at hzy
    have hzc : z ∈ c j n :=
      ht z hz (fun i hi => (hzy i (by omega)).trans (hym i (by omega)))
    by_contra! h
    exact disjoint_left.mp hd hzc (cylinder_anti y (by omega) hzy)
  have bu : Order.cof (D → ℕ) ≤ max (#S) (#D) := by
    apply hb.trans
    simp only [mk_prod, lift_id, mk_nat, mk_list_eq_mk]
    have hD : ℵ₀ ≤ max (#S) (#D) := (aleph0_le_mk D).trans (le_max_right _ _)
    exact mul_le_of_le hD (le_max_left _ _) (mul_le_of_le hD hD (le_max_right _ _))
  rw [← hs]
  exact (le_max_iff.mp bu).resolve_right (diagonal D).not_ge
-- For each meagre envelope choose a point outside it in every cylinder.
-- The pointwise bounds choose how small a neighbourhood of each point
-- must be discarded to avoid the closed set being covered.
lemma power [Infinite D] : Order.cof (ND (Seq D)) ≤ Order.cof (MG (Seq D)) := by
  classical
  let a := Classical.arbitrary D
  obtain ⟨e⟩ := (Cardinal.le_def (List D) D).mp (mk_list_eq_mk D).le
  obtain ⟨S,hS,hs⟩ := Order.exists_cof_eq (MG (Seq D))
  obtain ⟨T,hT,ht⟩ := Order.exists_cof_eq (D → ℕ)
  have he (j : S) (p : List D) :
      ∃ x ∈ cylinder (fill a p) p.length, x ∉ j.val.val := by
    by_contra! h
    exact not_isMeagre_of_isOpen (isOpen_cylinder _ (fill a p) p.length)
      ⟨_,self_mem_cylinder _ _⟩ (j.val.property.mono h)
  choose x hx ha using he
  let U (j : S) (k : T) : Set (Seq D) := ⋃ p : List D, cylinder (x j p) (k.val (e p))
  have hd (j : S) (k : T) : IsNowhereDense (U j k)ᶜ := by
    have hu : IsOpen (U j k) := isOpen_iUnion fun p => isOpen_cylinder _ _ _
    have hv : Dense (U j k) := by
      intro y
      apply mem_closure_iff.mpr
      intro s hs' hy
      obtain ⟨m, hm⟩ := subcyl hs' hy
      let p := word y m
      have hh := hx j p
      rw [show p.length = m from len _ _] at hh
      refine ⟨x j p, hm ?_, mem_iUnion.mpr ⟨p,self_mem_cylinder _ _⟩⟩
      exact fun i hi => (hh i hi).trans (fill_eq y m a i hi)
    exact (isClosed_isNowhereDense_iff_compl.mpr
      (show IsOpen (U j k)ᶜᶜ ∧ Dense (U j k)ᶜᶜ by simpa using And.intro hu hv)).2
  have hb : Order.cof (ND (Seq D)) ≤ #(S × T) := by
    refine cof_bound (fun t : S × T => (⟨(U t.1 t.2)ᶜ, hd _ _⟩ : ND (Seq D))) ?_
    intro N
    obtain ⟨M,hM,hsub⟩ := hS ⟨closure N.val, N.property.closure.isMeagre⟩
    let j : S := ⟨M,hM⟩
    have hnot (p : List D) : x j p ∉ closure N.val :=
      fun h => ha j p ((show closure N.val ⊆ M.val from hsub) h)
    choose l hl using fun p => PiNat.exists_disjoint_cylinder isClosed_closure (hnot p)
    obtain ⟨g,hg,hge⟩ := hT (Function.extend e l (fun _ => 0))
    let k : T := ⟨g,hg⟩
    refine ⟨(j,k), ?_⟩
    intro y hy hu
    obtain ⟨p,hp⟩ := mem_iUnion.mp (show y ∈ U j k from hu)
    have hle : l p ≤ g (e p) := by
      have h := hge (e p)
      rwa [e.injective.extend_apply] at h
    exact disjoint_left.mp (hl p) (subset_closure hy) (cylinder_anti _ hle hp)
  apply hb.trans
  rw [mk_prod, lift_id, lift_id, hs, ht]
  have hD := domination (D := D)
  exact mul_le_of_le ((aleph0_le_mk D).trans ((diagonal D).le.trans hD)) le_rfl hD
-- For the relative consistency witness take a discrete sum of copies
-- of the usual Baire space.
abbrev B := ℕ → ℕ
def slabs {D Y : Type} (F : D → Set Y) : Set (D × Y) := {z | z.2 ∈ F z.1}

lemma open_slabs {Y : Type} [TopologicalSpace Y] (F : D → Set Y) (h : ∀ i, IsOpen (F i)) : IsOpen (slabs F) := by
  apply isOpen_prod_iff.mpr
  intro i x hx
  refine ⟨{i}, F i, isOpen_discrete _, h i, rfl, hx, ?_⟩
  rintro ⟨j,y⟩ ⟨hj,hy⟩
  change j = i at hj
  subst j
  exact hy

lemma thin_slabs {Y : Type} [TopologicalSpace Y] (F : D → Set Y) (h : ∀ i, IsClosed (F i) ∧ IsNowhereDense (F i)) :
    IsNowhereDense (slabs F) := by
  have hc : IsClosed (slabs F) :=
    isOpen_compl_iff.mp (open_slabs (fun i => (F i)ᶜ) (fun i => (h i).1.isOpen_compl))
  rw [hc.isNowhereDense_iff, eq_empty_iff_forall_notMem]
  rintro ⟨i,x⟩ hx
  obtain ⟨U,V,_,hv,hi,hx',hs⟩ := isOpen_prod_iff.mp isOpen_interior i x hx
  obtain ⟨y,hy,hy'⟩ := (isClosed_isNowhereDense_iff_compl.mp (h i)).2.inter_open_nonempty
    V hv ⟨x,hx'⟩
  exact hy' (show (i,y) ∈ slabs F from interior_subset (hs ⟨hi,hy⟩))

lemma small_slabs {Y : Type} [TopologicalSpace Y] (F : D → Set Y) (h : ∀ i, IsMeagre (F i)) :
    IsMeagre (slabs F) := by
  choose c hc hsub using fun i => cover (h i)
  have hM : IsMeagre (⋃ n : ℕ, slabs (fun i => c i n)) :=
    isMeagre_iUnion fun n => (thin_slabs _ (fun i => hc i n)).isMeagre
  refine hM.mono ?_
  rintro ⟨i,y⟩ hy
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hsub i hy)
  exact mem_iUnion.mpr ⟨n,hn⟩

lemma slice_open {Y : Type} [TopologicalSpace Y] (i : D) : IsOpenMap (fun x : Y => (i,x)) := by
  intro s hs
  have he : (fun x : Y => (i,x)) '' s = ({i} : Set D) ×ˢ s := by
    ext ⟨j,z⟩
    constructor
    · rintro ⟨x,hx,he⟩
      rw [← he]
      exact ⟨rfl,hx⟩
    · rintro ⟨hi,hz⟩
      change j = i at hi
      subst j
      exact ⟨z,hz,rfl⟩
  rw [he]
  exact (isOpen_discrete _).prod hs
-- Every meagre set in one copy has an envelope coded by a real:
-- record which finite strings extend into each of the closed pieces.
abbrev Code := ℕ → {s : Set B // IsClosed s ∧ IsNowhereDense s}

def recordCode (q : Code) : Set (ℕ × List ℕ) :=
  {u | ∃ x ∈ (q u.1).val, word x u.2.length = u.2}

lemma record_inj : Injective recordCode := by
  have h (q r : Code) (he : recordCode q = recordCode r) (n : ℕ) :
      (q n).val ⊆ (r n).val := by
    intro x hx
    by_contra hn
    obtain ⟨k,hk⟩ := PiNat.exists_disjoint_cylinder (r n).property.1 hn
    have hu : (n,word x k) ∈ recordCode q := ⟨x,hx,by simp⟩
    rw [he] at hu
    obtain ⟨y,hy,hw⟩ := hu
    change word y (word x k).length = word x k at hw
    rw [len] at hw
    apply disjoint_left.mp hk hy
    intro i hi
    rw [← fill_eq y k 0 i hi, hw, fill_eq _ _ _ _ hi]
  intro q r he
  funext n
  exact Subtype.ext (Subset.antisymm (h q r he n) (h r q he.symm n))

lemma real_codes {T : Type} (j : Set ℕ ↪ T) :
    ∃ U : T → MG B, ∀ s : Set B, IsMeagre s → ∃ d, s ⊆ (U d).val := by
  classical
  let e (q : Code) : T := j (Encodable.encode '' recordCode q)
  have he : Injective e := j.injective.comp (Encodable.encode_injective.image_injective.comp record_inj)
  let g (q : Code) : MG B := ⟨⋃ n, (q n).val, isMeagre_iUnion fun n =>
    (q n).property.2.isMeagre⟩
  let U := Function.extend e g (fun _ => (⟨∅, IsMeagre.empty⟩ : MG B))
  refine ⟨U, ?_⟩
  intro s hs
  obtain ⟨c,hc,hh⟩ := cover hs
  let q : Code := fun n => ⟨c n,hc n⟩
  refine ⟨e q, ?_⟩
  unfold U
  rw [he.extend_apply]
  exact hh

lemma upper_sum (j : Set ℕ ↪ D) :
    Order.cof (MG (D × B)) ≤ Order.cof (D → CountSet D) := by
  classical
  obtain ⟨U,hU⟩ := real_codes j
  obtain ⟨S,hS,he⟩ := Order.exists_cof_eq (D → CountSet D)
  let F (t : S) (i : D) : Set B := ⋃ d ∈ (t.val i).val, (U d).val
  have h (t : S) (i : D) : IsMeagre (F t i) :=
    isMeagre_biUnion (t.val i).property fun d _ => (U d).property
  rw [← he]
  refine cof_bound (fun t : S => (⟨slabs (F t),small_slabs _ (h t)⟩ : MG (D × B))) ?_
  intro m
  have hs (i : D) : IsMeagre ((fun x : B => (i,x)) ⁻¹' m.val) :=
    m.property.preimage_of_isOpenMap (continuous_const.prodMk continuous_id) (slice_open i)
  choose d hd using fun i => hU _ (hs i)
  obtain ⟨t,ht,ht'⟩ := hS (fun i => (⟨{d i},countable_singleton _⟩ : CountSet D))
  let p : S := ⟨t,ht⟩
  refine ⟨p,?_⟩
  rintro ⟨i,y⟩ hy
  exact mem_iUnion₂.mpr ⟨d i, (show {d i} ⊆ (t i).val from ht' i) rfl, hd i hy⟩
def eventuallyZero (n : ℕ) : Set B := {x | ∀ m, n ≤ m → x m = 0}

lemma thin_zero (n : ℕ) : IsClosed (eventuallyZero n) ∧ IsNowhereDense (eventuallyZero n) := by
  have hc : IsClosed (eventuallyZero n) := by
    have he : eventuallyZero n = ⋂ m, ⋂ _ : n ≤ m, {x : B | x m = 0} := by
      ext x
      simp [eventuallyZero]
    rw [he]
    exact isClosed_iInter fun m => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply m) continuous_const
  refine ⟨hc, hc.isNowhereDense_iff.mpr ?_⟩
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨k,hk⟩ := subcyl isOpen_interior hx
  let y (i : ℕ) := if i < k then x i else 1
  have hy : y ∈ eventuallyZero n :=
    interior_subset (hk (show y ∈ cylinder x k from fun i hi => by simp [y,hi]))
  have h := hy (k+n) (by omega)
  simp [y] at h

lemma hole (s : ND (D × B)) (i : D) :
    ∃ n : ℕ, ∃ x : B, ∀ y ∈ cylinder x n, (i,y) ∉ s.val := by
  let U := (closure s.val)ᶜ
  have hd : Dense U := (isClosed_isNowhereDense_iff_compl.mp
    ⟨isClosed_closure, s.property.closure⟩).2
  have ho : IsOpen U := isClosed_closure.isOpen_compl
  obtain ⟨p,hp,hpu⟩ := hd.inter_open_nonempty _ ((isOpen_discrete ({i} : Set D)).prod
    (isOpen_univ : IsOpen (Set.univ : Set B))) ⟨(i,0),rfl,mem_univ _⟩
  rcases p with ⟨j,x⟩
  have he : j = i := hp.1
  subst j
  obtain ⟨n,hn⟩ := subcyl (ho.preimage (continuous_const.prodMk continuous_id :
      Continuous fun y : B => (i,y))) (show (i,x) ∈ U from hpu)
  exact ⟨n,x,fun y hy hs => hn hy (subset_closure hs)⟩

lemma lower_sum : Order.cof (D → ℕ) ≤ Order.cof (ND (D × B)) := by
  classical
  obtain ⟨S,hS,he⟩ := Order.exists_cof_eq (ND (D × B))
  choose g x h using fun (s : S) (i : D) => hole s.val i
  rw [← he]
  refine cof_bound g ?_
  intro f
  obtain ⟨s,hs,hsub⟩ := hS ⟨slabs (fun i => eventuallyZero (f i)),
    thin_slabs _ (fun i => thin_zero (f i))⟩
  let t : S := ⟨s,hs⟩
  refine ⟨t, fun i => ?_⟩
  by_contra! hlt
  let y (m : ℕ) := if m < g t i then x t i m else 0
  apply h t i y (fun m hm => by simp [y,hm])
  have hy : y ∈ eventuallyZero (f i) := by
    intro m hm
    exact ite_eq_right (not_lt_of_ge (le_trans hlt.le hm))
  exact (show slabs (fun j => eventuallyZero (f j)) ⊆ s.val from hsub) hy

lemma perfect_sum {T : Type} [TopologicalSpace T] (z : T × B) : ¬ IsOpen ({z} : Set (T × B)) := by
  rcases z with ⟨i,x⟩
  intro ho
  obtain ⟨n,hn⟩ := subcyl (ho.preimage (continuous_const.prodMk continuous_id :
      Continuous fun y : B => (i,y))) (show (i,x) ∈ ({(i,x)} : Set (T × B)) from rfl)
  let y (m : ℕ) := if m < n then x m else x m + 1
  have he : (i,y) = (i,x) := hn (show y ∈ cylinder x n from fun m hm => by simp [y,hm])
  have hh := congrFun (congrArg Prod.snd he) n
  simp [y] at hh
-- Independent patterns. If D can code countable sequences of its elements,
-- any family cofinal in D → ℕ has size at least that of the power set of D.
-- This is the countable case of the independent-family argument in
-- Hathaway, Generalized Domination, Theorem II.26 and Corollary II.27.
abbrev Sample (D : Type) := ((ℕ × ℕ) → D) × (ℕ → Set (ℕ × ℕ))

noncomputable def pattern {D : Type} (A : Set D) (s : Sample D) : ℕ :=
  Function.invFun s.2 (s.1 ⁻¹' A)

lemma patterns {T : Type} [Nonempty T] (A : ℕ → Set T) (h : Injective A) :
    ∃ s : Sample T, ∀ n, pattern (A n) s = n := by
  classical
  have hh (n m : ℕ) : ∃ t : T, n ≠ m → ¬(t ∈ A n ↔ t ∈ A m) := by
    by_cases hn : n = m
    · exact ⟨Classical.arbitrary T,fun hnm => (hnm hn).elim⟩
    by_contra! hne
    exact hn (h (Set.ext fun t => (hne t).2))
  choose u hu using hh
  let v (k : ℕ × ℕ) := u k.1 k.2
  let p (n : ℕ) := v ⁻¹' A n
  have hp : Injective p := by
    intro n m he
    by_contra hnm
    exact hu n m hnm (Set.ext_iff.mp he (n,m))
  exact ⟨(v,p), fun n => leftInverse_invFun hp n⟩

lemma sample_embed {T : Type} [Infinite T] (e : (ℕ → T) ↪ T) :
    Nonempty (Set ℕ ↪ T) ∧ Nonempty (Sample T ↪ T) := by
  classical
  obtain ⟨a,b,hab⟩ := exists_pair_ne T
  let j : Set ℕ ↪ T :=
    ⟨fun s => e (fun n => if n ∈ s then a else b), by
      intro s t h
      ext n
      have hh := congrFun (e.injective h) n
      by_cases hs : n ∈ s <;> by_cases ht : n ∈ t <;> simp_all⟩
  let u (f : ℕ × ℕ → T) := e (fun i => e (fun k => f (i,k)))
  have hu : Injective u := by
    intro f g h
    funext x
    exact congrFun (e.injective (congrFun (e.injective h) x.1)) x.2
  let v (p : ℕ → Set (ℕ × ℕ)) := e (fun i => j (Encodable.encode '' p i))
  have hv : Injective v := by
    intro p q h
    funext n
    exact Encodable.encode_injective.image_injective (j.injective (congrFun (e.injective h) n))
  refine ⟨⟨j⟩,(Cardinal.le_def _ _).mp ?_⟩
  unfold Sample
  rw [mk_prod,lift_id,lift_id]
  exact mul_le_of_le (aleph0_le_mk T) (mk_le_of_injective hu) (mk_le_of_injective hv)

lemma lower_cof {T : Type} [Infinite T] (e : Sample T ↪ T) :
    #(Set T) ≤ Order.cof (T → ℕ) := by
  classical
  obtain ⟨S,hS,he⟩ := Order.exists_cof_eq (T → ℕ)
  let F (A : Set T) := Function.extend e (pattern A) (fun _ => 0)
  have hh (A : Set T) : ∃ s : S, F A ≤ s.val := by
    obtain ⟨g,hg,h⟩ := hS (F A)
    exact ⟨⟨g,hg⟩,h⟩
  choose q hq using hh
  have fin (s : S) : Set.Finite {A | q A = s} := by
    by_contra h
    let j := Set.Infinite.natEmbedding _ h
    let A (n : ℕ) := (j n).val
    obtain ⟨z,hz⟩ := patterns A (Subtype.val_injective.comp j.injective)
    let n := s.val (e z) + 1
    have hu := hq (A n) (e z)
    rw [show q (A n) = s from (j n).property] at hu
    unfold F at hu
    rw [e.injective.extend_apply, hz] at hu
    exact Nat.not_succ_le_self _ hu
  have emb (s : S) : Nonempty (↥{A | q A = s} ↪ ℕ) := by
    let _ := (fin s).countable.toEncodable
    exact ⟨⟨Encodable.encode, Encodable.encode_injective⟩⟩
  let k := fun s => Classical.choice (emb s)
  let code (s : S) (A : Set T) := if h : q A = s then k s ⟨A,h⟩ else 0
  let u (A : Set T) : S × ℕ := (q A,code (q A) A)
  have hi : Injective u := by
    intro A B h
    have heq : q A = q B := congrArg Prod.fst h
    have h' : code (q A) A = code (q B) B := congrArg Prod.snd h
    rw [heq] at h'
    simp only [code, dite_eq_left heq, dite_eq_left rfl] at h'
    exact congrArg Subtype.val ((k (q B)).injective h')
  apply (mk_le_of_injective hi).trans
  rw [mk_prod, lift_id,lift_id,he,mk_nat]
  have hc := (aleph0_le_mk T).trans (diagonal T).le
  exact mul_le_of_le hc le_rfl hc

-- The reverse inequality uses the countably many disjoint clopen
-- slices obtained by specifying the first symbol (Brian, Theorem 4.2).
def splitFirst (T : Type) [TopologicalSpace T] : Seq T ≃ₜ T × Seq T where
  toFun x := (x 0, fun n => x (n+1))
  invFun z := fun n => Nat.casesOn n z.1 z.2
  left_inv x := by funext n; cases n <;> rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_apply 0).prodMk (continuous_pi fun n => continuous_apply (n+1))
  continuous_invFun := by
    refine continuous_pi fun n => ?_
    cases n with
    | zero => exact continuous_fst
    | succ k => exact (continuous_apply k).comp continuous_snd

lemma reverse_power [Infinite D] : Order.cof (MG (Seq D)) ≤ Order.cof (ND (Seq D)) := by
  classical
  let e := Infinite.natEmbedding D
  let P := splitFirst D
  let ins (n : ℕ) (x : Seq D) := P.symm (e n,x)
  have hc (n : ℕ) : Continuous (ins n) :=
    P.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have ho (n : ℕ) : IsOpenMap (ins n) :=
    P.symm.isOpenMap.comp (slice_open (e n))
  obtain ⟨S,hS,he⟩ := Order.exists_cof_eq (ND (Seq D))
  let M (s : S) : Set (Seq D) := ⋃ n : ℕ, ins n ⁻¹' s.val.val
  have hm (s : S) : IsMeagre (M s) := isMeagre_iUnion fun n =>
    s.val.property.isMeagre.preimage_of_isOpenMap (hc n) (ho n)
  rw [← he]
  refine cof_bound (fun s : S => (⟨M s,hm s⟩ : MG (Seq D))) ?_
  intro m
  obtain ⟨c,hc',hsub⟩ := cover m.property
  let F : D → Set (Seq D) := fun d => c (invFun e d)
  have hw : IsNowhereDense (P ⁻¹' slabs F) := by
    unfold IsNowhereDense
    rw [← P.isOpenMap.preimage_closure_eq_closure_preimage P.continuous,
        ← P.isOpenMap.preimage_interior_eq_interior_preimage P.continuous]
    have hn : interior (closure (slabs F)) = ∅ := thin_slabs F fun _ => hc' _
    rw [hn,preimage_empty]
  obtain ⟨N,hN,hs⟩ := hS ⟨P ⁻¹' slabs F, hw⟩
  let s : S := ⟨N,hN⟩
  refine ⟨s,?_⟩
  intro x hx
  obtain ⟨n,hn⟩ := mem_iUnion.mp (hsub hx)
  change x ∈ ⋃ n : ℕ, ins n ⁻¹' N.val
  apply mem_iUnion.mpr
  refine ⟨n,(show P ⁻¹' slabs F ⊆ N.val from hs) ?_⟩
  change P (P.symm (e n,x)) ∈ slabs F
  rw [P.apply_symm_apply]
  change x ∈ c (invFun e (e n))
  rwa [leftInverse_invFun e.injective n]
-- For an order of type ω₁, replacing a bound by its initial segment
-- covers any countable set it bounds, without increasing the family size.
lemma upper_count {D : Type} [LinearOrder D]
    (hinit : ∀ i : D, (Set.Iic i).Countable)
    (hb : ∀ s : Set D, s.Countable → BddAbove s) :
    Order.cof (D → CountSet D) ≤ Order.cof (D → D) := by
  obtain ⟨S, hS, hcard⟩ := Order.exists_cof_eq (D → D)
  rw [← hcard]
  let F (f : S) (i : D) : CountSet D := ⟨Set.Iic (f.val i), hinit _⟩
  apply le_trans _ (Cardinal.mk_range_le (f := F))
  apply Order.cof_le
  intro t
  choose b h using fun i => hb (t i).val (t i).property
  obtain ⟨f, hf, hbf⟩ := hS b
  refine ⟨F ⟨f, hf⟩, Set.mem_range_self _, ?_⟩
  intro i
  show (t i).val ⊆ Set.Iic (f i)
  exact fun _ hx => (h i hx).trans (hbf i)

-- The image of the exceptional set is bounded. Taking a maximum with
-- a single constant turns the eventual bound into a pointwise one.
lemma eventual_count {D J : Type} [Infinite D] [LinearOrder D]
    (hb : ∀ s : Set D, s.Countable → BddAbove s)
    (g : J → D → D) (hj : Cardinal.mk J < Cardinal.mk (Set D))
    (he : ∀ f : D → D, ∃ j, Set.Countable {i | g j i < f i}) :
    Order.cof (D → D) < Cardinal.mk (Set D) := by
  let G (p : J × D) (i : D) := max (g p.1 i) p.2
  have hco : ∀ f : D → D, ∃ p, f ≤ G p := by
    intro f
    obtain ⟨j,hj'⟩ := he f
    obtain ⟨b,hb'⟩ := hb _ (hj'.image f)
    refine ⟨(j,b), fun i => ?_⟩
    rcases le_or_gt (f i) (g j i) with h | h
    · exact le_max_of_le_left h
    · exact le_max_of_le_right (hb' ⟨i,h,rfl⟩)
  apply lt_of_le_of_lt (cof_bound G hco)
  have hc : #D < #(Set D) := by
    rw [Cardinal.mk_set]
    exact Cardinal.cantor _
  rw [mk_prod, lift_id, lift_id]
  exact lt_of_le_of_lt (mul_le_of_le ((aleph0_le_mk D).trans (le_max_right (#J) (#D)))
    (le_max_left _ _) (le_max_right _ _)) (max_lt hj hc)

end Blocks458089

open Blocks458089

theorem OMA.solution : type_of% @OMA.S_mo_458089.main := by
  intro D _ _ _
  refine ⟨?_, le_antisymm power reverse_power, domination⟩
  rintro _ hinit hb ⟨e⟩ J g hj he
  have h := eventual_count hb g hj he
  obtain ⟨⟨j⟩,⟨k⟩⟩ := sample_embed e
  exact ⟨inferInstance, perfect_sum,
    lt_of_le_of_lt ((upper_sum j).trans (upper_count hinit hb))
      (lt_of_lt_of_le h ((lower_cof k).trans lower_sum))⟩
