import OMAStatements.S_mo_397131
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic

namespace OMA.S_mo_397131

/-! ## One assignment for all the lost blocks

Higman is applied to the *rows*, not to the underlying sets or
their elements. A strictly increasing selection of row codes then
avoids all collisions. -/

theorem row_wqo (D : Rows) : WellQuasiOrdered (Below D) := by
  have letters : (Set.univ : Set (Fin D.k)).PartiallyWellOrderedOn Eq :=
    (Set.finite_univ).partiallyWellOrderedOn
  have words := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ Eq letters
  have allWords : {l : List (Fin D.k) | ∀ x, x ∈ l → x ∈ (Set.univ : Set (Fin D.k))} =
      Set.univ := Set.eq_univ_of_forall fun _ _ _ => trivial
  rw [allWords, Set.partiallyWellOrderedOn_univ_iff] at words
  intro f
  exact ((wellQuasiOrdered_le (α := Ordinal.{0})).prod words
    (fun i => (D.copies (f i), D.word (f i)))).imp fun i hi => by
      obtain ⟨j, hij, h₁, h₂⟩ := hi
      exact ⟨j, hij, h₂, h₁⟩

theorem unbounded_rows (D : Rows) :
    ∃ N, ∀ i, N ≤ D.level i → ∀ t, ∃ j, t ≤ D.level j ∧ Below D i j := by
  classical
  by_contra! bad
  have b : ∀ N, ∃ i t, N ≤ D.level i ∧ ∀ j, t ≤ D.level j → ¬Below D i j := by
    intro N
    obtain ⟨i, hi, t, ht⟩ := bad N
    exact ⟨i, t, hi, ht⟩
  choose r bound hr hb using b
  let a : ℕ → ℕ := Nat.rec 0 (fun _ y => y + 1 + bound y)
  have ha : StrictMono a := strictMono_nat_of_lt_succ fun i => by
    change a i < a i + 1 + bound (a i)
    omega
  obtain ⟨i, j, hij, h⟩ := row_wqo D fun i => r (a i)
  have h₁ : bound (a i) ≤ a (i+1) := Nat.le_add_left _ _
  exact hb (a i) _ (h₁.trans ((ha.monotone hij).trans (hr (a j)))) h

theorem finite_bound (D : Rows) (k : ℕ) :
    ∃ t, ∀ j, j < k → D.level j < t := by
  induction k with
  | zero => exact ⟨0, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + D.level k + 1, fun j hj => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with e|h
    · subst j; omega
    have := ht j h
    omega

theorem match_rows (D : Rows) : ∃ N f, Search (Table D N) f ∧ Function.Injective f := by
  classical
  obtain ⟨N, hN⟩ := unbounded_rows D
  have fresh (i b : ℕ) : ∃ j, b ≤ j ∧ Table D N i j := by
    by_cases hi : N ≤ D.level i
    · obtain ⟨t, ht⟩ := finite_bound D b
      obtain ⟨j, hj, h⟩ := hN i hi (D.level i + 1 + t)
      refine ⟨j, ?_, fun _ => ⟨by omega, h⟩⟩
      exact le_of_not_gt fun hlt => by have := ht _ hlt; omega
    exact ⟨b, le_rfl, fun e => (hi e).elim⟩
  let next (i b : ℕ) := Nat.find (fresh i b)
  have hnext (i b : ℕ) : First (Table D N) i b (next i b) := by
    obtain ⟨hle, h⟩ := Nat.find_spec (fresh i b)
    exact ⟨hle, h, fun l hl e => Nat.find_min' (fresh i b) ⟨hl,e⟩⟩
  let f : ℕ → ℕ := Nat.rec (next 0 0) fun i y => next (i+1) (y+1)
  have hs : Search (Table D N) f := ⟨hnext _ _, fun i => hnext (i+1) (f i+1)⟩
  have hm : StrictMono f := strictMono_nat_of_lt_succ (fun i => (hs.2 i).1)
  exact ⟨N, f, hs, hm.injective⟩

end OMA.S_mo_397131

namespace OMA.S_mo_397131

/-! ## Passing from local charts to the row comparison calculus -/

variable {A : Type} {M : World A} {X : ℕ → Set A} {D : Display A}

theorem Charts.same {v w : D.V} {x : A} {a b : D.B} (h : Charts X D)
    (hx : D.entry v x a) (hy : D.entry w x b) : a = b := by
  obtain ⟨_, lv, lw⟩ := h.joint v w
  exact h.unique (lv _ _ hx) (lw _ _ hy)

theorem Charts.single {v w : D.V} {x z : A} {a : D.B} (h : Charts X D)
    (hx : D.entry v x a) (hz : D.entry w z a) (hr : D.row x = D.row z)
    (hc : D.copy x = D.copy z) : x = z := by
  obtain ⟨_, lv, lw⟩ := h.joint v w
  exact h.faithful (lv _ _ hx) (lw _ _ hz) hr hc

theorem Charts.layout (h : Charts X D) (u : Indexed M X D) : Layout M X D.pieces := by
  refine ⟨h.level, ?_, ?_, u.comparisons, u.uniform⟩
  · intro x hx j hj
    obtain ⟨v, a, ha⟩ := h.cover hx
    obtain ⟨_, hξ, hA⟩ := h.sound ha
    obtain ⟨b, hB, hb⟩ := h.extend _ j ((show (0 : Ordinal) ≤ D.copy x from bot_le).trans_lt hξ) hj a hA
    obtain ⟨w, y, hy, hc, he⟩ := h.onto j (D.copy x) (hξ.trans_le hj.2) b hB
    refine ⟨y, (h.sound he).1, hy, hc.symm, v, w, a, b, ha, he, ?_⟩
    rw [hy]
    exact hb
  · rintro x z y _ _ _ hr ⟨hxy, v, w, a, b, ha, hb, hd⟩ ⟨hzy, v', w', c, d, hc, hd', he⟩
    have hbd := h.same hb hd'
    change D.row x = D.row z at hr
    subst d
    rw [← hr] at he
    have hac := h.deterministic hd he
    subst c
    exact h.single ha hc hr (hxy.trans hzy.symm)

theorem Charts.exact (h : Charts X D) (u : SingletonLifts D) : Exact X D.pieces := by
  rintro x y z _ _ _ hr ⟨hxy, v, w, a, b, ha, hb, hd⟩ ⟨hxz, v', w', c, d, hc, hd', he⟩
  change D.row y = D.row z at hr
  have e := h.same ha hc
  subst c
  rw [← hr] at he
  have e' := u hd he
  subst d
  exact h.single hb hd' hr (hxy.symm.trans hxz)

theorem HasCharts.decomposes (h : HasCharts M) : Decomposes M := by
  intro Y hy hn
  obtain ⟨D', hd, hi⟩ := h Y hy hn
  exact ⟨D'.pieces, hd.layout hi⟩

theorem HasRigidCharts.rigid (h : HasRigidCharts M) : RigidBlocks M := by
  intro Y hy hn
  obtain ⟨D', hd, hi, hs⟩ := h Y hy hn
  exact ⟨D'.pieces, hd.layout hi, hd.exact hs⟩

end OMA.S_mo_397131

namespace OMA.S_mo_397131

variable {A : Type} {S T : Set A} {M : World A} {X : ℕ → Set A} {D : Pieces A}

/-- A relation from S to T may have multiple second coordinates.
The converse is a partial function onto S. -/
def PartialCover (S T : Set A) (R : Rel A) :=
  (∀ ⦃x y⦄, R x y → x ∈ S ∧ y ∈ T) ∧
  (∀ ⦃x⦄, x ∈ S → ∃ y, R x y) ∧ Sep R

theorem partial_to_total (h : Closed M) (hs : M.series X) (hn : Nested X)
    (n : ℕ) {R : Rel A} (hr : M.graph R) (hp : PartialCover (X n) (X (n+1)) R) :
    Surj M (X (n+1)) (X n) := by
  by_cases he : (X n).Nonempty
  · obtain ⟨a, ha⟩ := he
    refine ⟨back R (X (n+1)) a, h.reverse hs n hr a ha, ⟨?_, ?_, ?_⟩, ?_⟩
    · rintro y x (hxy | ⟨hy, _, rfl⟩)
      · exact (hp.1 hxy).symm
      exact ⟨hy, ha⟩
    · intro y hy
      by_cases ha' : ∃ x, R x y
      · obtain ⟨x, hx⟩ := ha'
        exact ⟨x, Or.inl hx⟩
      exact ⟨a, Or.inr ⟨hy, ha', rfl⟩⟩
    · rintro y x z (ex | ⟨_, hx, hx'⟩) (ez | ⟨_, hz, hz'⟩)
      · exact hp.2.2 ex ez
      · exact (hz ⟨x, ex⟩).elim
      · exact (hx ⟨z, ez⟩).elim
      · exact hx'.trans hz'.symm
    · intro x hx
      obtain ⟨y, hy⟩ := hp.2.1 hx
      exact ⟨y, Or.inl hy⟩
  exact ⟨fun _ _ => False, h.empty, ⟨fun _ _ e => e.elim,
    fun x hx => (he ⟨x, hn n hx⟩).elim, fun _ _ _ e => e.elim⟩,
    fun x hx => (he ⟨x, hx⟩).elim⟩

theorem mat_imp (h : Closed M) (hm : Mat₂ M) : Mat₁ M := by
  obtain ⟨Y, hs, hn, hno⟩ := hm
  refine ⟨Y, hs, hn, ?_⟩
  rintro n ⟨R, hr, hR, he⟩
  exact hno n (partial_to_total h hs hn n hr ⟨hR.1, hR.2.1, he⟩)

theorem in_first (hn : Nested X) {x : A} (n : ℕ) (hx : x ∈ X n) : x ∈ X 0 := by
  induction n with
  | zero => exact hx
  | succ n ih => exact ih (hn n hx)

theorem follows_search {f : ℕ → ℕ} {N : ℕ} (hs : Search (Table D.toRows N) f)
    (i : ℕ) : Table D.toRows N i (f i) := by
  cases i with
  | zero => exact hs.1.2.1
  | succ i => exact (hs.2 i).2.1

theorem patch_cover (hl : Layout M X D) (hn : Nested X)
    {f : ℕ → ℕ} {N : ℕ} (hs : Search (Table D.toRows N) f) (hf : Function.Injective f) :
    PartialCover (X N) (X (N+1)) (Patch X D f N) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro x y (⟨hx, rfl⟩ | ⟨hx, hi, hy, he, _⟩)
    · exact ⟨hx N, hx (N+1)⟩
    have h := (follows_search hs _ hi).1
    rw [he] at h
    exact ⟨(hl.level hx _).mpr hi, (hl.level hy _).mpr (Nat.lt_of_le_of_lt hi h)⟩
  · intro x hx
    by_cases hc : Core X x
    · exact ⟨x, Or.inl ⟨hc, rfl⟩⟩
    have hm : Moving X x := ⟨in_first hn _ hx, hc⟩
    have hi := (hl.level hm _).mp hx
    obtain ⟨y, hy, he, hed⟩ := hl.reach hm _ (follows_search hs _ hi).2
    exact ⟨y, Or.inr ⟨hm, hi, hy, he.symm, hed⟩⟩
  · rintro x z y (⟨hx, rfl⟩ | ⟨hx, _, hy, ex, hxy⟩)
      (⟨hz, rfl⟩ | ⟨hz, _, hy', ez, hzy⟩)
    · rfl
    · exact (hy'.2 hx).elim
    · exact (hy.2 hz).elim
    exact hl.project hx hz hy (hf (ex.trans ez.symm)) hxy hzy

theorem patch_exact {f : ℕ → ℕ} {N : ℕ} (he : Exact X D) :
    ∀ ⦃x y z⦄, Patch X D f N x y → Patch X D f N x z → y = z := by
  rintro x y z (⟨hx, ex⟩ | ⟨hx, _, hy, ex, hxy⟩)
    (⟨hx', ez⟩ | ⟨hx', _, hz, ez, hxz⟩)
  · exact ex.symm.trans ez
  · exact (hx'.2 hx).elim
  · exact (hx.2 hx').elim
  exact he hx hy hz (ex.symm.trans ez) hxy hxz

theorem no_second (h : Closed M) (hd : Decomposes M) : ¬Mat₂ M := by
  rintro ⟨Y, hs, hn, hno⟩
  obtain ⟨T', hl⟩ := hd Y hs hn
  obtain ⟨N, f, hf, hi⟩ := match_rows T'.toRows
  have hu := hl.uniform f (h.search (hl.comparisons N) hf) N
  exact hno N (partial_to_total h hs hn N hu (patch_cover hl hn hf hi))

theorem no_first (h : Closed M) (hd : RigidBlocks M) : ¬Mat₁ M := by
  rintro ⟨Y, hs, hn, hno⟩
  obtain ⟨T', hl, he⟩ := hd Y hs hn
  obtain ⟨N, f, hf, hi⟩ := match_rows T'.toRows
  have hu := hl.uniform f (h.search (hl.comparisons N) hf) N
  have hc := patch_cover hl hn hf hi
  exact hno N ⟨_, hu, ⟨hc.1, hc.2.1, patch_exact he⟩, hc.2.2⟩

end OMA.S_mo_397131

namespace OMA.S_mo_397131

variable {A : Type} {M : World A} {b : Finset ℚ ↪ A}

theorem fix_map {s : Finset ℚ} {π : Equiv.Perm ℚ} (h : ∀ i ∈ s, π i = i) :
    s.map π.toEmbedding = s := by
  ext i
  rw [Finset.mem_map]
  constructor
  · rintro ⟨j, hj, e⟩
    change π j = i at e
    rw [← e, h j hj]
    exact hj
  exact fun he => ⟨i, he, h i he⟩

theorem move_map {s : Finset ℚ} {π : Equiv.Perm ℚ} {i : ℚ} (hi : i ∈ s)
    (h : π i ≠ i) (hf : ∀ j ∈ s.erase i, π j = j) : s.map π.toEmbedding ≠ s := by
  intro e
  have hm : π i ∈ s.map π.toEmbedding := Finset.mem_map.mpr ⟨_, hi, rfl⟩
  rw [e] at hm
  exact h (π.injective (hf (π i) (Finset.mem_erase.mpr ⟨h, hm⟩)))

/-- The support of the graph controls both arguments of each pair.
Functionality prevents a new free color and injectivity prevents
the loss of an old one. -/
theorem fixed_outside (h : Colors M b) (n : ℕ) {R : Rel A} (hr : M.graph R)
    (hf : MapOn (tails b n) (tails b (n+1)) R) (hi : Sep R) :
    ∃ E : Finset ℚ, ∀ s t, R (b s) (b t) → s \ E = t \ E := by
  obtain ⟨E, hE⟩ := h.support R hr
  refine ⟨E, ?_⟩
  intro s t hst
  ext i
  rw [Finset.mem_sdiff, Finset.mem_sdiff]
  constructor
  · rintro ⟨his, he⟩
    refine ⟨?_, he⟩
    by_contra hit
    obtain ⟨π, hp, _, hfix, act⟩ := hE (s.erase i ∪ t) i he (by simp [hit])
    have ht := act s t hst
    rw [fix_map (s := t) (fun j hj => hfix j (Finset.mem_union_right _ hj))] at ht
    exact move_map his hp (fun j hj => hfix j (Finset.mem_union_left _ hj))
      (b.injective (hi ht hst))
  · rintro ⟨hit, he⟩
    refine ⟨?_, he⟩
    by_contra his
    obtain ⟨π, hp, _, hfix, act⟩ := hE (t.erase i ∪ s) i he (by simp [his])
    have ht := act s t hst
    rw [fix_map (s := s) (fun j hj => hfix j (Finset.mem_union_right _ hj))] at ht
    exact move_map hit hp (fun j hj => hfix j (Finset.mem_union_left _ hj))
      (b.injective (hf.2.2 ht hst))

theorem outside_set (E : Finset ℚ) (n : ℕ) :
    ∃ s : Finset ℚ, s.card = n ∧ Disjoint s E := by
  induction n with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨s, h, hd⟩ := ih
    obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset (s ∪ E)
    have his : i ∉ s := fun he => hi (Finset.mem_union_left _ he)
    have hie : i ∉ E := fun he => hi (Finset.mem_union_right _ he)
    exact ⟨insert i s, by rw [Finset.card_insert_of_notMem his, h],
      Finset.disjoint_insert_left.mpr ⟨hie, hd⟩⟩

theorem no_inj (h : Colors M b) (n : ℕ) :
    ¬ Inj M (tails b n) (tails b (n+1)) := by
  classical
  rintro ⟨R, hr, hf, hi⟩
  obtain ⟨E, hE⟩ := fixed_outside h n hr hf hi
  obtain ⟨s, hs, hd⟩ := outside_set E n
  have ex (u : ↥E.powerset) : ∃ v : ↥E.powerset,
      R (b (s ∪ u.val)) (b (s ∪ v.val)) := by
    have hm : b (s ∪ u.val) ∈ tails b n :=
      ⟨_, hs ▸ Finset.card_le_card Finset.subset_union_left, rfl⟩
    obtain ⟨x, hx⟩ := hf.2.1 hm
    obtain ⟨t, _, rfl⟩ := (hf.1 hx).2
    have hu : u.val ⊆ E := Finset.mem_powerset.mp u.property
    have e : (s ∪ u.val) \ E = s := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun z => z.1.resolve_right (fun a => z.2 (hu a)),
        fun z => ⟨Or.inl z, Finset.disjoint_left.mp hd z⟩⟩
    have e' : s = t \ E := e.symm.trans (hE _ _ hx)
    refine ⟨⟨t ∩ E, Finset.mem_powerset.mpr Finset.inter_subset_right⟩, ?_⟩
    change R _ (b (s ∪ t ∩ E))
    have eq : s ∪ t ∩ E = t := by rw [e', Finset.sdiff_union_inter]
    rw [eq]
    exact hx
  choose g hg using ex
  have hginj : Function.Injective g := by
    intro u v hEq
    have hu := hg u
    rw [hEq] at hu
    have e := b.injective (hi hu (hg v))
    have sub (z : ↥E.powerset) : (s ∪ z.val) ∩ E = z.val := by
      ext i
      simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun w => w.1.resolve_left (fun a => Finset.disjoint_left.mp hd a w.2),
        fun a => ⟨Or.inr a, Finset.mem_powerset.mp z.property a⟩⟩
    exact Subtype.ext ((sub u).symm.trans ((congrArg (fun z => z ∩ E) e).trans (sub v)))
  have bij := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, rfl⟩
  obtain ⟨u, hu⟩ := bij.2 ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have hv := hg u
  rw [hu] at hv
  obtain ⟨t, ht, he⟩ := (hf.1 hv).2
  have et : t = s ∪ ∅ := b.injective he
  rw [et, Finset.union_empty, hs] at ht
  omega

theorem colors_first (h : Colors M b) : Mat₁ M := by
  refine ⟨tails b, h.family, ?_, no_inj h⟩
  rintro n x ⟨s, hs, hx⟩
  exact ⟨s, Nat.le_of_succ_le hs, hx⟩

theorem colors_not_choice (h : Colors M b) : ¬ Choice M := by
  intro hc
  obtain ⟨R, hr, hw⟩ := hc _ h.family
  obtain ⟨E, hE⟩ := h.support R hr
  let S : Set A := {x | ∃ i, i ∉ E ∧ b {i} = x}
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset E
  have hsub : S ⊆ tails b 0 := by
    rintro x ⟨j, _, rfl⟩
    exact ⟨_, Nat.zero_le _, rfl⟩
  obtain ⟨x, ⟨⟨j, hj, rfl⟩, hm⟩, hu⟩ := hw S hsub ⟨b {i}, i, hi, rfl⟩
  obtain ⟨π, hp, fixE, _, act⟩ := hE ∅ j hj (by simp)
  have hπ : π j ∉ E := fun he => hp (π.injective (fixE _ he))
  have e : b {π j} = b {j} := by
    apply hu
    refine ⟨⟨_, hπ, rfl⟩, ?_⟩
    rintro y ⟨l, hl, rfl⟩
    let k := π.symm l
    have ek : π k = l := π.apply_symm_apply l
    have hk : k ∉ E := by
      intro he
      exact hl ((fixE k he).symm.trans ek ▸ he)
    rcases hm (b {k}) ⟨k, hk, rfl⟩ with e|e
    · have he : j = k := Finset.singleton_inj.mp (b.injective e)
      exact Or.inl (by rw [he, ek])
    right
    have he := act {j} {k} e
    simpa only [Finset.map_singleton, Equiv.toEmbedding_apply, ek] using he
  exact hp (Finset.singleton_inj.mp (b.injective e))

end OMA.S_mo_397131

namespace OMA.S_mo_397131

/-! ## The ordered-color calculation, without any forcing hypotheses

We start with the rationals. A finite partial order isomorphism extends
by back and forth. The ideal construction follows the proof of Cantor's
isomorphism theorem in Mathlib, here with a prescribed starting graph.
-/

open Order Order.PartialIso

theorem extend_pairs (p : PartialIso ℚ ℚ) :
    ∃ g : Perm, ∀ a b, (a,b) ∈ p.val → g a = b := by
  let req : ℚ ⊕ ℚ → Cofinal (PartialIso ℚ ℚ) :=
    Sum.elim (definedAtLeft ℚ) (definedAtRight ℚ)
  let I := idealOfCofinals p req
  let f (a : ℚ) := funOfIdeal a I (cofinal_meets_idealOfCofinals p req (Sum.inl a))
  let w (b : ℚ) := invOfIdeal b I (cofinal_meets_idealOfCofinals p req (Sum.inr b))
  have step (a b : ℚ) : cmp a (w b).val = cmp (f a).val b := by
    obtain ⟨u, hu, hx⟩ := (f a).property
    obtain ⟨v, hv, hy⟩ := (w b).property
    obtain ⟨r, _, l, m⟩ := I.directed _ hu _ hv
    exact r.property _ (l hx) _ (m hy)
  refine ⟨OrderIso.ofCmpEqCmp (fun a => (f a).val) (fun b => (w b).val) step, ?_⟩
  intro a b hab
  obtain ⟨u, hu, hx⟩ := (f a).property
  obtain ⟨r, _, l, m⟩ := I.directed _ hu _ (mem_idealOfCofinals p req)
  have e : cmp a a = cmp (f a).val b := r.property _ (l hx) _ (m hab)
  rw [cmp_self_eq_eq] at e
  exact (cmp_eq_eq_iff _ _).mp e.symm

theorem rational_motion (s : Family) (a : ℚ) (ha : a ∉ s) :
    ∃ g : Perm, Holds s g ∧ g a ≠ a := by
  let L := insert a (s.filter (· < a))
  let U := s.filter (a < ·)
  obtain ⟨b, hL, hU⟩ := Order.exists_between_finsets L U (by
    intro i hi j hj
    have h := (Finset.mem_filter.mp hj).2
    rcases Finset.mem_insert.mp hi with e|e
    · exact e.symm ▸ h
    exact lt_trans (Finset.mem_filter.mp e).2 h)
  have hab := hL a (Finset.mem_insert_self _ _)
  have same (i : ℚ) (hi : i ∈ s) : cmp i a = cmp i b := by
    rcases lt_or_gt_of_ne (show i ≠ a from fun e => ha (e ▸ hi)) with l|g
    · have h := hL i (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hi,l⟩))
      rw [(cmp_eq_lt_iff ..).mpr l, (cmp_eq_lt_iff ..).mpr h]
    have h := hU i (Finset.mem_filter.mpr ⟨hi,g⟩)
    rw [(cmp_eq_gt_iff ..).mpr g, (cmp_eq_gt_iff ..).mpr h]
  let u := insert (a,b) (s.image (fun i => (i,i)))
  have good : ∀ p ∈ u, ∀ q ∈ u, cmp p.1 q.1 = cmp p.2 q.2 := by
    intro p hp q hq
    rw [Finset.mem_insert, Finset.mem_image] at hp hq
    rcases hp with rfl|⟨i, hi, rfl⟩ <;> rcases hq with rfl|⟨j, hj, rfl⟩
    · exact (cmp_self_eq_eq a).trans (cmp_self_eq_eq b).symm
    · exact cmp_eq_cmp_symm.mpr (same j hj)
    · exact same i hi
    rfl
  obtain ⟨g, hg⟩ := extend_pairs ⟨u, good⟩
  refine ⟨g, fun i hi => hg _ _ (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨i,hi,rfl⟩)), ?_⟩
  rw [hg a b (Finset.mem_insert_self _ _)]
  exact ne_of_gt hab

theorem moves_mem (g : Perm) (s : Family) (x : ℚ) : g x ∈ moves g s ↔ x ∈ s := by
  rw [moves, Finset.mem_map]
  exact ⟨fun ⟨_, h, e⟩ => g.injective e ▸ h, fun h => ⟨x,h,rfl⟩⟩

theorem moves_id (s : Family) : moves (OrderIso.refl ℚ) s = s :=
  fix_map (π := (OrderIso.refl ℚ).toEquiv) (fun _ _ => rfl)

theorem moves_trans (g h : Perm) (s : Family) :
    moves (g.trans h) s = moves h (moves g s) := by
  unfold moves
  rw [Finset.map_map]
  rfl

theorem moves_inv (g : Perm) (s : Family) : moves g.symm (moves g s) = s := by
  rw [← moves_trans]
  exact fix_map (π := (g.trans g.symm).toEquiv) (fun i _ => g.symm_apply_apply i)

theorem holds_inv {E : Family} {g : Perm} (h : Holds E g) : Holds E g.symm :=
  fun i hi => g.symm_apply_eq.mpr (h i hi).symm

theorem holds_trans {E : Family} {g f : Perm} (hg : Holds E g) (hf : Holds E f) :
    Holds E (g.trans f) := fun i hi => (congrArg f (hg i hi)).trans (hf i hi)

theorem moves_sort (g : Perm) (s : Family) :
    s.sort.map g = (moves g s).sort :=
  StrictMonoOn.map_finsetSort g.toEquiv.toEmbedding s (g.strictMono.strictMonoOn _)

theorem same_on {s : Family} {g h : Perm} (he : moves g s = moves h s) :
    ∀ i ∈ s, g i = h i := by
  have e : s.sort.map g = s.sort.map h := by rw [moves_sort, moves_sort, he]
  exact fun i hi => List.map_inj_left.mp e i ((Finset.mem_sort _).mpr hi)

theorem subset_moves {s : Family} {g : Perm} (h : moves g s ⊆ s) :
    Holds s g := by
  have e : moves g s = s := Finset.eq_of_subset_of_card_le h (by simp [moves])
  exact same_on (e.trans (moves_id s).symm)

theorem ordered_colors : Colors ordered (Function.Embedding.refl _) := by
  constructor
  · refine ⟨∅, ?_⟩
    rintro g _ n x ⟨s, h, rfl⟩
    exact ⟨moves g s, by simpa [moves] using h, rfl⟩
  rintro R ⟨E,hE⟩
  refine ⟨E, fun F i hi hF => ?_⟩
  obtain ⟨g, h, hg⟩ := rational_motion (E ∪ F) i (by simp [hi,hF])
  have he : Holds E g := fun _ hx => h _ (Finset.mem_union_left _ hx)
  exact ⟨g.toEquiv, hg, he, fun _ hx => h _ (Finset.mem_union_right _ hx), hE g he⟩

end OMA.S_mo_397131

namespace OMA.S_mo_397131

theorem ordered_closed : Closed ordered := by
  constructor
  · exact ⟨∅, fun _ _ _ _ h => h.elim⟩
  · rintro X ⟨E, hE⟩ n R ⟨F, hF⟩ a _
    refine ⟨E ∪ F ∪ a, ?_⟩
    intro g hg y x h
    have he : Holds E g := fun i hi => hg i (by simp [hi])
    have hf : Holds F g := fun i hi => hg i (by simp [hi])
    have ha : moves g a = a :=
      fix_map (π := g.toEquiv) (fun i hi => hg i (by simp [hi]))
    rcases h with h|⟨hy,hn,rfl⟩
    · exact Or.inl (hF g hf _ _ h)
    refine Or.inr ⟨hE g he _ _ hy, ?_, ha⟩
    rintro ⟨z,hz⟩
    have h' := hF _ (holds_inv hf) _ _ hz
    rw [moves_inv] at h'
    exact hn ⟨_,h'⟩
  · exact fun _ _ => trivial

/-- Back-and-forth simultaneously matches the chosen letters of a
subword. In particular no arbitrary ordering of the rationals is
chosen by an internal relation. -/
theorem partial_matching (r : ℚ → ℚ → Prop) {u v : List ℚ}
    (h : List.SublistForall₂ r u v) (hu : u.Pairwise (· < ·)) (hv : v.Pairwise (· < ·)) :
    ∃ p : Order.PartialIso ℚ ℚ,
      (∀ z ∈ p.val, z.1 ∈ u ∧ z.2 ∈ v) ∧
      ∀ x ∈ u, ∃ y ∈ v, (x,y) ∈ p.val ∧ r x y := by
  induction h with
  | nil => exact ⟨default, fun _ h => (Finset.notMem_empty _ h).elim,
      fun _ h => (List.not_mem_nil h).elim⟩
  | @cons_right u v y h ih =>
    obtain ⟨p, hp, ht⟩ := ih hu (List.pairwise_cons.mp hv).2
    refine ⟨p, fun z hz => ⟨(hp _ hz).1, List.mem_cons_of_mem _ (hp _ hz).2⟩, ?_⟩
    intro x hx
    obtain ⟨b, hb, h'⟩ := ht x hx
    exact ⟨b,List.mem_cons_of_mem _ hb,h'⟩
  | @cons x y u v hxy h ih =>
    obtain ⟨hl,hu⟩ := List.pairwise_cons.mp hu
    obtain ⟨hr,hv⟩ := List.pairwise_cons.mp hv
    obtain ⟨p, hp, ht⟩ := ih hu hv
    have smaller (z : ℚ × ℚ) (hz : z ∈ p.val) :
        cmp x z.1 = cmp y z.2 :=
      ((cmp_eq_lt_iff ..).mpr (hl _ (hp _ hz).1)).trans
        ((cmp_eq_lt_iff ..).mpr (hr _ (hp _ hz).2)).symm
    have good : ∀ z ∈ insert (x,y) p.val, ∀ w ∈ insert (x,y) p.val,
        cmp z.1 w.1 = cmp z.2 w.2 := by
      intro z hz w hw
      rw [Finset.mem_insert] at hz hw
      rcases hz with rfl|hz <;> rcases hw with rfl|hw
      · exact (cmp_self_eq_eq _).trans (cmp_self_eq_eq _).symm
      · exact smaller _ hw
      · exact cmp_eq_cmp_symm.mpr (smaller _ hz)
      exact p.property _ hz _ hw
    refine ⟨⟨insert (x,y) p.val, good⟩, ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact ⟨List.mem_cons_self, List.mem_cons_self⟩
      exact ⟨List.mem_cons_of_mem _ (hp _ hz).1, List.mem_cons_of_mem _ (hp _ hz).2⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨y,List.mem_cons_self, Finset.mem_insert_self _ _, hxy⟩
    obtain ⟨b, hb, he, hr'⟩ := ht _ ha
    exact ⟨b,List.mem_cons_of_mem _ hb,Finset.mem_insert_of_mem he,hr'⟩

/-- Scan the union of the support and a finite subset in increasing
order, remembering the two membership bits. -/
def symbol (E s : Family) (x : ℚ) : Fin 4 :=
  if x ∈ E then (if x ∈ s then 3 else 2) else (if x ∈ s then 1 else 0)

def shape (E s : Family) := (E ∪ s).sort.map (symbol E s)

theorem same_symbol {E s t : Family} {x y : ℚ} (e : symbol E s x = symbol E t y) :
    (x ∈ E ↔ y ∈ E) ∧ (x ∈ s ↔ y ∈ t) := by
  by_cases hx : x ∈ E <;> by_cases hy : y ∈ E <;>
    by_cases hs : x ∈ s <;> by_cases ht : y ∈ t <;>
    simp [symbol,hx,hy,hs,ht] at e ⊢

theorem subsequence_move {E s t : Family}
    (h : List.SublistForall₂ Eq (shape E s) (shape E t)) :
    ∃ g, Holds E g ∧ moves g s ⊆ t := by
  unfold shape at h
  rw [List.sublistForall₂_map_left_iff, List.sublistForall₂_map_right_iff] at h
  obtain ⟨p, _, ht⟩ := partial_matching _ h
    (Finset.sortedLT_sort _).pairwise (Finset.sortedLT_sort _).pairwise
  obtain ⟨g, hg⟩ := extend_pairs p
  have hs (i : ℚ) (hi : i ∈ E ∪ s) : symbol E s i = symbol E t (g i) := by
    obtain ⟨j, _, hp, hj⟩ := ht i ((Finset.mem_sort _).mpr hi)
    rw [hg _ _ hp]
    exact hj
  refine ⟨g, subset_moves ?_, ?_⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    exact (same_symbol (hs i (Finset.mem_union_left _ hi))).1.mp hi
  intro j hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
  exact (same_symbol (hs i (Finset.mem_union_right _ hi))).2.mp hi

theorem orbit_of_shape {E s t : Family} (h : shape E s = shape E t) :
    ∃ g, Holds E g ∧ moves g s = t := by
  obtain ⟨g, hg, h₁⟩ := subsequence_move (s := s) (t := t) (E := E) (by rw [h]; exact refl _)
  obtain ⟨f, _, h₂⟩ := subsequence_move (s := t) (t := s) (E := E) (by rw [h]; exact refl _)
  have hcard := Finset.card_le_card h₂
  exact ⟨g,hg,Finset.eq_of_subset_of_card_le h₁ (by simpa [moves] using hcard)⟩

theorem shape_move {E : Family} {g : Perm} (hg : Holds E g) (s : Family) :
    shape E (moves g s) = shape E s := by
  have e : moves g E = E := fix_map (π := g.toEquiv) hg
  have h : E ∪ moves g s = moves g (E ∪ s) := by
    unfold moves at *
    rw [Finset.map_union, e]
  unfold shape
  rw [h, ← moves_sort, List.map_map]
  apply List.map_congr_left
  intro i _
  have he : g i ∈ E ↔ i ∈ E := by
    simpa only [e] using moves_mem g E i
  simp only [Function.comp_apply, symbol, he, moves_mem]

end OMA.S_mo_397131

namespace OMA.S_mo_397131

noncomputable section

open Classical

abbrev Shape := List (Fin 4)

def slot (E s : Family) : ℕ := Encodable.encode (shape E s)
def readWord (i : ℕ) : Shape := (Encodable.decode (α := Shape) i).getD []

theorem read_slot (E s : Family) : readWord (slot E s) = shape E s := by
  simp [readWord, slot]

theorem slot_move {E : Family} {g : Perm} (hg : Holds E g) (s : Family) :
    slot E (moves g s) = slot E s := by rw [slot,shape_move hg]; rfl

theorem orbit_of_slot {E s t : Family} (h : slot E s = slot E t) :
    ∃ g, Holds E g ∧ moves g s = t := by
  apply orbit_of_shape
  rw [← read_slot, ← read_slot E t, h]

def Supported (E : Family) (X : ℕ → Set Family) :=
  ∀ g, Holds E g → ∀ n s, s ∈ X n → moves g s ∈ X n

variable {E : Family} {X : ℕ → Set Family} {g : Perm}

theorem mem_move (h : Supported E X) (hg : Holds E g) (s : Family) (n : ℕ) :
    moves g s ∈ X n ↔ s ∈ X n := by
  refine ⟨?_, h g hg n s⟩
  intro hs
  have := h _ (holds_inv hg) _ _ hs
  rwa [moves_inv] at this

theorem moving_move (h : Supported E X) (hg : Holds E g) {s : Family}
    (hs : Moving X s) : Moving X (moves g s) :=
  ⟨(mem_move h hg s 0).mpr hs.1, fun hh => hs.2 fun n => (mem_move h hg s n).mp (hh n)⟩

def Used (E : Family) (X : ℕ → Set Family) (i : ℕ) :=
  ∃ s, Moving X s ∧ slot E s = i

def places (E : Family) (X : ℕ → Set Family) (i : ℕ) : Ordinal.{0} :=
  if Used E X i then 1 else 0

def day (E : Family) (X : ℕ → Set Family) (i : ℕ) : ℕ :=
  if h : ∃ n, ∃ s, slot E s = i ∧ s ∉ X (n+1) then Nat.find h else 0

theorem cutoff (h : Supported E X) (hn : Nested X) {s : Family} (hs : Moving X s) :
    ∀ n, s ∈ X n ↔ n ≤ day E X (slot E s) := by
  have he : ∃ n, ∃ t, slot E t = slot E s ∧ t ∉ X (n+1) := by
    obtain ⟨k, hk⟩ := not_forall.mp hs.2
    cases k with
    | zero => exact (hk hs.1).elim
    | succ k => exact ⟨k,s,rfl,hk⟩
  have down {i j : ℕ} (hij : i ≤ j) (hm : s ∈ X j) : s ∈ X i := by
    induction hij with
    | refl => exact hm
    | step _ ih => exact ih (hn _ hm)
  intro n
  rw [day, dif_pos he]
  constructor
  · intro hsn
    by_contra! lt
    obtain ⟨t,ht,he'⟩ := Nat.find_spec he
    obtain ⟨g', hg', rfl⟩ := orbit_of_slot ht.symm
    exact he' (h _ hg' _ s (down lt hsn))
  intro hle
  cases n with
  | zero => exact hs.1
  | succ n =>
    by_contra he'
    exact Nat.not_lt_of_ge (Nat.find_min' he ⟨s,rfl,he'⟩) hle

/-! For each comparable pair of realized words, fix a nested pair
of representatives. Its translations over the support are the graph
of a projection. -/

def Realizes (E : Family) (i j : ℕ) (p : Family × Family) :=
  slot E p.1 = i ∧ slot E p.2 = j ∧ p.1 ⊆ p.2

def pairAt (E : Family) (i j : ℕ) :=
  if h : ∃ p, Realizes E i j p then h.choose else (∅,∅)

def related (E : Family) (i j : ℕ) (s t : Family) :=
  let p := pairAt E i j
  Realizes E i j p ∧ ∃ g, Holds E g ∧ moves g p.1 = s ∧ moves g p.2 = t

theorem equiv_related {i j : ℕ} {s t : Family}
    (hg : Holds E g) (h : related E i j s t) :
    related E i j (moves g s) (moves g t) := by
  obtain ⟨hr, f, hf, rfl, rfl⟩ := h
  exact ⟨hr, f.trans g, holds_trans hf hg, moves_trans _ _ _, moves_trans _ _ _⟩

theorem related_det {i j : ℕ} {s u t : Family}
    (h : related E i j s t) (h' : related E i j u t) : s = u := by
  obtain ⟨hr, f, _, rfl, rfl⟩ := h
  obtain ⟨_, k, _, rfl, he⟩ := h'
  have agree := same_on he.symm
  have eq := List.map_congr_left
    (l := (pairAt E i j).1.sort) (f := f) (g := k)
    (fun a ha => agree a (hr.2.2 ((Finset.mem_sort _).mp ha)))
  rw [moves_sort, moves_sort] at eq
  simpa only [Finset.sort_toFinset] using congrArg List.toFinset eq

theorem related_onto (h : Supported E X) {i j : ℕ}
    (hj : Used E X j) (hij : List.SublistForall₂ Eq (readWord i) (readWord j))
    {s : Family} (hs : slot E s = i) :
    ∃ t, Moving X t ∧ slot E t = j ∧ related E i j s t := by
  obtain ⟨v,hv,hvj⟩ := hj
  have hex : ∃ p, Realizes E i j p := by
    rw [← hs, ← hvj, read_slot, read_slot] at hij
    obtain ⟨f, hf, hf'⟩ := subsequence_move hij
    exact ⟨(moves f s, v), (slot_move hf s).trans hs, hvj, hf'⟩
  have hp : Realizes E i j (pairAt E i j) := by
    rw [pairAt,dif_pos hex]
    exact hex.choose_spec
  obtain ⟨f,hf,ha⟩ := orbit_of_slot (hp.1.trans hs.symm)
  let t := moves f (pairAt E i j).2
  have ht : slot E t = j := (slot_move hf _).trans hp.2.1
  obtain ⟨k,hk,he⟩ := orbit_of_slot (hvj.trans ht.symm)
  refine ⟨t, he ▸ moving_move h hk hv, ht, hp, f, hf, ha, rfl⟩

end

end OMA.S_mo_397131

namespace OMA.S_mo_397131

noncomputable section

open Classical

def exampleDisplay (E : Family) (X : ℕ → Set Family) : Display Family where
  k := 4
  level := day E X
  word := readWord
  copies := places E X
  V := Unit
  B := Family
  row := slot E
  copy _ := 0
  block i := {s | Moving X s ∧ slot E s = i}
  entry _ x a := Moving X x ∧ x = a
  drop := related E

theorem positive_place (E : Family) (X : ℕ → Set Family) (i : ℕ) :
    0 < places E X i ↔ Used E X i := by
  unfold places
  split <;> simp_all

theorem one_place {E : Family} {X : ℕ → Set Family} {i : ℕ} {ξ : Ordinal.{0}}
    (h : ξ < places E X i) : ξ = 0 := by
  unfold places at h
  split at h
  · simpa using h
  exact (not_lt_of_ge (show (0 : Ordinal) ≤ ξ from bot_le) h).elim

theorem example_charts {E : Family} {X : ℕ → Set Family}
    (h : Supported E X) (hn : Nested X) : Charts X (exampleDisplay E X) := by
  constructor
  · exact fun hx => cutoff h hn hx
  · exact fun {x} hx => ⟨(), x, hx, rfl⟩
  · rintro _ x _ ⟨hx,rfl⟩
    exact ⟨hx,(positive_place E X _).mpr ⟨x,hx,rfl⟩,hx,rfl⟩
  · rintro i ξ hξ a ⟨ha,e⟩
    exact ⟨(), a, e, (one_place hξ).symm, ha, rfl⟩
  · exact fun _ _ => ⟨(), fun _ _ e => e, fun _ _ e => e⟩
  · exact fun hx hy => hx.2.symm.trans hy.2
  · exact fun hx hy _ _ => hx.2.trans hy.2.symm
  · rintro i j hi hij a ⟨_,ha⟩
    have hj : Used E X j := (positive_place E X j).mp (hi.trans_le hij.2)
    obtain ⟨t,ht,et,hp⟩ := related_onto h hj hij.1 ha
    exact ⟨t,⟨ht,et⟩,hp⟩
  exact fun h₁ h₂ => related_det h₁ h₂

theorem example_indexed {E : Family} {X : ℕ → Set Family}
    (h : Supported E X) : Indexed ordered X (exampleDisplay E X) := by
  refine ⟨fun _ => trivial, ?_⟩
  intro f _ n
  refine ⟨E, ?_⟩
  intro g hg x y hp
  rcases hp with ⟨hx,rfl⟩|⟨hx,hn,hy,he,_,_,_,a,b,ha,hb,hr⟩
  · exact Or.inl ⟨fun j => h _ hg _ _ (hx j), rfl⟩
  have ea : x = a := ha.2
  have eb : y = b := hb.2
  subst a b
  have hmx := moving_move h hg hx
  have hmy := moving_move h hg hy
  refine Or.inr ⟨hmx, ?_, hmy, ?_, rfl, (), (), moves g x, moves g y,
    ⟨hmx,rfl⟩, ⟨hmy,rfl⟩, ?_⟩
  · change n ≤ day E X (slot E (moves g x))
    rw [slot_move hg]
    exact hn
  · change f (slot E (moves g x)) = slot E (moves g y)
    rw [slot_move hg,slot_move hg]
    exact he
  · change related E (slot E (moves g x)) (slot E (moves g y)) _ _
    rw [slot_move hg,slot_move hg]
    exact equiv_related hg hr

theorem ordered_charts : HasCharts ordered := by
  rintro X ⟨E, hE⟩ hn
  exact ⟨exampleDisplay E X, example_charts hE hn, example_indexed hE⟩

end

end OMA.S_mo_397131

namespace OMA.S_mo_397131

/-! ## Compatibility of the typed and untyped presentations -/

theorem path_append (s t : ℕ) (a b : Word) :
    Path s (a ++ b) t ↔ ∃ k, Path s a k ∧ Path k b t := by
  induction a generalizing s with
  | nil => simp [Path]
  | cons i a ih =>
    simp only [List.cons_append, Path, ih]
    exact ⟨fun ⟨e,k,ha,hb⟩ => ⟨k, ⟨e,ha⟩,hb⟩,
      fun ⟨k,⟨e,ha⟩,hb⟩ => ⟨e,k,ha,hb⟩⟩

theorem same_end {s t u : ℕ} {a : Word} (ha : Path s a t) (hb : Path s a u) :
    t = u := by
  induction a generalizing s with
  | nil => exact (show s = t from ha).symm.trans hb
  | cons i a ih => rw [Path] at ha hb; exact ih ha.2 hb.2

theorem path_keep (s : ℕ) (a : Word) : ∃ t, Path s (keep s a) t := by
  induction a generalizing s with
  | nil => exact ⟨s,rfl⟩
  | cons i a ih =>
    rw [keep]
    split
    next he =>
      obtain ⟨t, ht⟩ := ih i.target
      exact ⟨t, by rw [Path]; exact ⟨he, ht⟩⟩
    exact ⟨s,rfl⟩

theorem keep_good {s t : ℕ} {a : Word} (ha : Path s a t) (b : Word) :
    keep s (a ++ b) = a ++ keep t b := by
  induction a generalizing s with
  | nil => change s = t at ha; subst s; rfl
  | cons i a ih =>
    rw [Path] at ha
    rw [List.cons_append, keep, if_pos ha.1, ih ha.2, List.cons_append]

theorem keep_wrong {s t u : ℕ} {a : Word} (ha : Path s a t) (hne : a ≠ [])
    (h : u ≠ s) (b : Word) : keep u (a ++ b) = [] := by
  cases a with
  | nil => exact (hne rfl).elim
  | cons i a =>
    rw [Path] at ha
    rw [List.cons_append, keep, if_neg (h ∘ (·.trans ha.1.symm))]

theorem keep_basic {rules : Rel Word} (hp : Parallel rules) {a b : Word}
    (h : rules a b) (l r : Word) (s : ℕ) :
    Rewrite rules (keep s (l ++ a ++ r)) (keep s (l ++ b ++ r)) := by
  obtain ⟨na, nb, u, v, ha, hb⟩ := hp h
  rw [List.append_assoc, List.append_assoc]
  have aux : ∀ (l : Word) (s : ℕ),
      (∃ t, Path s l t) ∨ ∀ x, keep s (l ++ x) = keep s l := by
    intro w
    induction w with
    | nil => intro t; exact Or.inl ⟨t,rfl⟩
    | cons i w ih =>
      intro t
      by_cases he : t = i.source
      · rcases ih i.target with ⟨k, hk⟩|hk
        · exact Or.inl ⟨k, by rw [Path]; exact ⟨he, hk⟩⟩
        exact Or.inr (fun x => by rw [List.cons_append, keep, if_pos he, hk, keep, if_pos he])
      exact Or.inr (fun x => by rw [List.cons_append, keep, if_neg he, keep, if_neg he])
  rcases aux l s with ⟨t, ht⟩|ht
  · rw [keep_good ht, keep_good ht]
    by_cases htu : t = u
    · subst t
      rw [keep_good ha, keep_good hb, ← List.append_assoc, ← List.append_assoc]
      exact Rewrite.basic _ _ _ _ h
    rw [keep_wrong ha na htu, keep_wrong hb nb htu]
    exact .refl _
  rw [ht, ht]
  exact .refl _

theorem path_basic {a b l r : Word} {u v : ℕ} (na : a ≠ [])
    (ha : Path u a v) (hb : Path u b v) (s t : ℕ) (h : Path s (l ++ a ++ r) t) :
    Path s (l ++ b ++ r) t := by
  obtain ⟨j, hj, hr⟩ := (path_append ..).mp h
  obtain ⟨k, hk, he⟩ := (path_append ..).mp hj
  have e : k = u := by
    cases a with
    | nil => exact (na rfl).elim
    | cons i a =>
      rw [Path] at he ha
      exact he.1.trans ha.1.symm
  subst k
  have ev := same_end he ha
  subst j
  exact (path_append ..).mpr ⟨v, (path_append ..).mpr ⟨u, hk, hb⟩, hr⟩

theorem path_equiv {rules : Rel Word} (hp : Parallel rules) {a b : Word}
    (h : Rewrite rules a b) (s t : ℕ) : Path s a t ↔ Path s b t := by
  induction h with
  | basic l r a b h =>
    obtain ⟨na, nb, u, v, ha, hb⟩ := hp h
    exact ⟨path_basic na ha hb s t, path_basic nb hb ha s t⟩
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

theorem retain_types : RetainTypes := by
  intro rules hp
  have step : ∀ a b, Rewrite rules a b → ∀ s, Rewrite rules (keep s a) (keep s b) := by
    intro a b h s
    induction h with
    | basic l r _ _ h => exact keep_basic hp h l r s
    | refl => exact .refl _
    | symm _ ih => exact .symm ih
    | trans _ _ ih ih' => exact .trans ih ih'
  refine ⟨step, fun _ _ h s t => (path_equiv hp h s t).mp, ?_⟩
  intro s t u a b x y ha hb h
  have eq := step _ _ h s
  rw [keep_good ha, keep_good hb] at eq
  obtain ⟨k, hk⟩ := path_keep t x
  have e := (path_equiv hp eq s k).mp ((path_append ..).mpr ⟨t, ha, hk⟩)
  obtain ⟨w, hw, hy⟩ := (path_append ..).mp e
  have := same_end hw hb
  subst w
  exact ⟨_, _, k, hk, hy, eq⟩

end OMA.S_mo_397131

namespace OMA.S_mo_397131

theorem recover : Recover := by
  intro I _ J K n hJ hK hn hm h
  ext i
  have hs := h (i ⊔ n) le_sup_right
  exact ⟨fun hi => hK.1 le_sup_left (hs.mp (hJ.2 hi hn)),
    fun hi => hJ.1 le_sup_left (hs.mpr (hK.2 hi hm))⟩

theorem exact_fibers : ExactFibers := by
  intro I K S C X P h
  constructor
  · intro k l he
    by_contra hne
    have ht := h.present l
    rw [← he] at ht
    exact h.absent k (h.monotone (h.descent (h.present k) ht)
      (h.separate k l hne) Set.inter_subset_left)
  intro k i
  constructor
  · intro hi
    by_contra hn
    exact h.absent k (h.monotone (h.descent (h.present k) hi)
      (h.outside i hn k) Set.inter_subset_left)
  exact fun hi => h.monotone (h.present k) (h.inside i hi k) Set.subset_union_left

end OMA.S_mo_397131

namespace OMA.S_mo_397131

/-- Take a least detector value, transport the preliminary bijection
from the generic moved *back*, and cancel the ambiguity by covariance
under the small subgroup. No invariant well-order of all names is needed. -/
theorem covariant : Covariant := by
  classical
  intro G F J Z _ _ _ _ K fiber enum pattern he hmov hk hdet hpat
  have min (f : F) : ∃ g, ∀ h, pattern f g ≤ pattern f h := by
    obtain ⟨a, ⟨g, rfl⟩, h⟩ := Ordinal.lt_wf.has_min (Set.range (pattern f))
      ⟨_, (1 : G), rfl⟩
    exact ⟨g, fun t => le_of_not_gt (h _ ⟨t,rfl⟩)⟩
  choose pick hp using min
  let tr (g : G) (f : F) (j : J) := g • enum (g⁻¹ • f) (g⁻¹ • j)
  have same (f : F) (g h : G) (e : pattern f g = pattern f h) (j : J) :
      tr g f j = tr h f j := by
    have u := hk (g⁻¹ * h) (hdet f g h e) (h⁻¹ • f) (h⁻¹ • j)
    rw [← mul_smul, ← mul_smul, mul_assoc, mul_inv_cancel, mul_one] at u
    unfold tr
    rw [u, ← mul_smul, ← mul_assoc, mul_inv_cancel, one_mul]
  have equiv (s : G) (f : F) :
      pattern (s • f) (pick (s • f)) = pattern (s • f) (s * pick f) := by
    apply le_antisymm (hp _ _)
    have u := hp f (s⁻¹ * pick (s • f))
    rw [hpat]
    rw [← hpat s f (s⁻¹ * pick (s • f))] at u
    simpa only [mul_inv_cancel_left] using u
  refine ⟨fun f => tr (pick f) f, ?_, ?_⟩
  · intro f
    let g := pick f
    change Function.Injective (tr g f) ∧ Set.range (tr g f) = fiber f
    constructor
    · intro i j e
      unfold tr at e
      have hx := congrArg (fun z => g⁻¹ • z) e
      simp only [inv_smul_smul] at hx
      have h' := (he _).1 hx
      simpa only [smul_inv_smul] using congrArg (fun z => g • z) h'
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      have h₁ : enum (g⁻¹ • f) (g⁻¹ • j) ∈ fiber (g⁻¹ • f) := by
        rw [← (he _).2]
        exact ⟨_,rfl⟩
      have hx := (hmov g _ _).mp h₁
      rw [smul_inv_smul] at hx
      exact hx
    intro hx
    have h' := (hmov g⁻¹ _ _).mp hx
    rw [← (he _).2] at h'
    obtain ⟨j,hj⟩ := h'
    exact ⟨g • j, by unfold tr; rw [inv_smul_smul, hj, smul_inv_smul]⟩
  · intro s f j
    change tr (pick (s • f)) (s • f) (s • j) = s • tr (pick f) f j
    rw [same _ _ _ (equiv s f)]
    unfold tr
    simp only [mul_inv_rev, mul_smul, inv_smul_smul]

end OMA.S_mo_397131

open OMA.S_mo_397131

theorem OMA.solution : type_of% @OMA.S_mo_397131.main := by
  refine ⟨retain_types, recover, exact_fibers, covariant, match_rows,
    ⟨ordered_closed, ordered_charts, ordered_colors, colors_first ordered_colors,
      no_second ordered_closed ordered_charts.decomposes, colors_not_choice ordered_colors⟩,
      ?_⟩
  intro A M h
  refine ⟨mat_imp h, fun hc => no_second h hc.decomposes, ?_,
    fun _ hc => ⟨colors_first hc, colors_not_choice hc⟩, ?_⟩
  · intro hd
    have h₁ := no_first h hd.rigid
    exact ⟨h₁, fun h₂ => h₁ (mat_imp h h₂)⟩
  rintro hc ⟨_,hb⟩
  exact ⟨colors_first hb, no_second h hc.decomposes, colors_not_choice hb⟩
