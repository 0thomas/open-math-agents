import OMAStatements.S_mo_356801

namespace OMA.S_mo_356801
open Cardinal

variable {K C : Type} [LinearOrder K] [WellFoundedLT K]

private theorem buildSeq {Y : Type} (P : ∀ i : K, (Set.Iio i → Y) → Y → Prop)
    (step : ∀ i g, ∃ y, P i g y) :
    ∃ f : K → Y, ∀ i, P i (fun j => f j.val) (f i) := by
  classical
  let s : ∀ i : K, (∀ j : K, j < i → Y) → Y :=
    fun i g => Classical.choose (step i (fun j => g j.val j.property))
  let f : K → Y := wellFounded_lt.fix (C := fun _ => Y) s
  refine ⟨f,fun i => ?_⟩
  have hi : f i = s i (fun j _ => f j) := wellFounded_lt.fix_eq (C := fun _ => Y) s i
  rw [hi]
  exact Classical.choose_spec (step i (fun j => f j.val))

private theorem skipSmall {Y : Type} {D : Set Y} (h : #D < #Y) : ∃ x : Y, x ∉ D := by
  by_contra! he
  have hd : D = Set.univ := Set.eq_univ_of_forall he
  rw [hd,mk_univ] at h
  exact (lt_irrefl _) h


/-- First thin in the forward direction, then color to handle the reverse direction. -/
theorem freeFamily {μ : Cardinal.{0}} (hm : ℵ₀ ≤ μ) (hc : μ < #C) (hk : #C < #K)
    (hi : ∀ i : K, #(Set.Iio i) ≤ #C) (d : K → Set K) (hd : ∀ i, #(d i) ≤ μ) :
    ∃ J : Set K, μ < #J ∧ ∀ i ∈ J, ∀ j ∈ J, i ≠ j → j ∉ d i := by
  classical
  have hinf : ℵ₀ ≤ #C := hm.trans hc.le
  have chooseFirst (i : K) (g : Set.Iio i → K) :
      ∃ k, ∀ j, k ∉ insert (g j) (d (g j)) := by
    let U (j : Set.Iio i) := insert (g j) (d (g j))
    have hU (j) : #(U j) ≤ #C := mk_insert_le.trans
      (add_le_of_le hinf ((hd _).trans hc.le) (one_le_aleph0.trans hinf))
    have ha : #(⋃ j, U j) ≤ #C := (mk_iUnion_le U).trans
      (mul_le_of_le hinf (hi i) (ciSup_le' hU))
    obtain ⟨k,hk'⟩ := skipSmall (ha.trans_lt hk)
    exact ⟨k,fun j hj => hk' (Set.mem_iUnion.mpr ⟨j,hj⟩)⟩
  obtain ⟨f,hf⟩ := buildSeq (fun i g k => ∀ j, k ∉ insert (g j) (d (g j))) chooseFirst
  have avoid {j i : K} (lt : j < i) : f i ≠ f j ∧ f i ∉ d (f j) := by
    have h := hf i ⟨j,lt⟩
    exact ⟨fun e => h (Or.inl e),fun h' => h (Or.inr h')⟩
  have inj : Function.Injective f := by
    intro i j h
    rcases lt_trichotomy i j with lt | eq | gt
    · exact ((avoid lt).1 h.symm).elim
    · exact eq
    · exact ((avoid gt).1 h).elim
  have chooseColor (i : K) (g : Set.Iio i → C) :
      ∃ c : C, ∀ j : Set.Iio i, f j.val ∈ d (f i) → c ≠ g j := by
    let S : Set (Set.Iio i) := {j | f j.val ∈ d (f i)}
    let e : S → d (f i) := fun j => ⟨f j.val.val,j.property⟩
    have ie : Function.Injective e :=
      fun _ _ h => Subtype.ext (Subtype.ext (inj (congrArg Subtype.val h)))
    have hc' : #(g '' S) ≤ μ :=
      mk_image_le.trans ((mk_le_of_injective ie).trans (hd _))
    obtain ⟨c,hn⟩ := skipSmall (hc'.trans_lt hc)
    exact ⟨c,fun j hj eq => hn ⟨j,hj,eq.symm⟩⟩
  obtain ⟨b,hb⟩ := buildSeq (fun i g c => ∀ j, f j.val ∈ d (f i) → c ≠ g j) chooseColor
  let fiber (c : C) : Set K := {i | b i = c}
  have large : ∃ c, μ < #(fiber c) := by
    by_contra! sm
    have all : (⋃ c, fiber c) = Set.univ := Set.eq_univ_of_forall
      (fun i => Set.mem_iUnion.mpr ⟨b i,rfl⟩)
    have hh := (mk_iUnion_le fiber).trans (mul_le_of_le hinf le_rfl
      ((ciSup_le' sm).trans hc.le))
    rw [all,mk_univ] at hh
    exact hk.not_ge hh
  obtain ⟨c,hc'⟩ := large
  refine ⟨f '' fiber c,by rwa [mk_image_eq_of_injOn f _ inj.injOn],?_⟩
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ ne hmem
  rcases lt_trichotomy i j with lt | eq | gt
  · exact (avoid lt).2 hmem
  · exact ne (congrArg f eq)
  · exact hb i ⟨j,gt⟩ hmem (Eq.trans (show b i = c from hi) (Eq.symm hj))

end OMA.S_mo_356801

namespace OMA.S_mo_356801
open Cardinal

private def origin : Square := (false,false)

private theorem reachable (a : Square) : ∃ n : ℕ, tick^[n] origin = a := by
  rcases a with ⟨_|_,_|_⟩
  · exact ⟨0,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨3,rfl⟩

private theorem rotation {p : Square → Square} (hp : Function.Commute p tick) :
    ∃ n : ℕ, p = tick^[n] := by
  obtain ⟨n,hn⟩ := reachable (p origin)
  refine ⟨n,?_⟩
  funext a
  obtain ⟨m,rfl⟩ := reachable a
  rw [hp.iterate_right m origin,← hn,← Function.iterate_add_apply,
    ← Function.iterate_add_apply,Nat.add_comm]

private theorem oddSquare {p : Square → Square} (hp : Function.Commute p tick)
    (ho : (p origin).1 = true) : p (p origin) ≠ origin := by
  obtain ⟨b,hb⟩ : ∃ b : Bool, p origin = (true,b) := ⟨_,Prod.ext ho rfl⟩
  cases b
  · rw [show p origin = tick origin from hb, hp origin,hb]
    decide
  · rw [show p origin = tick^[3] origin from hb, hp.iterate_right 3 origin,hb]
    decide

theorem noTransport {K C X : Type} [LinearOrder K] [WellFoundedLT K] [Nonempty X]
    {μ : Cardinal.{0}} (hm : ℵ₀ ≤ μ) (hc : μ < #C) (hk : #C < #K)
    (hi : ∀ i : K, #(Set.Iio i) ≤ #C) (F : Flips K X) : IsEmpty (Transport F μ) := by
  classical
  constructor
  intro T
  choose D size support using T.small
  obtain ⟨J,hJ,free⟩ := freeFamily hm hc hk hi (fun i => D {i}) (fun i => size {i})
  obtain ⟨i,hiJ,out⟩ : ∃ i ∈ J, i ∉ D J := by
    by_contra! h
    exact hJ.not_ge ((mk_le_mk_of_subset (show J ⊆ D J from fun _ hj => h _ hj)).trans (size J))
  let x := Classical.arbitrary X
  have side : T.move J (F.act {i} x) = T.move J x := by
    have same : sameOn (D J) {i} ∅ := by
      intro j hj
      exact ⟨fun e => (out ((show j = i from e) ▸ hj)).elim,fun h => h.elim⟩
    rw [support J _ _ same x,F.empty]
  have top : T.move {i} (F.act J x) = T.move {i} (F.act {i} x) := by
    apply support
    intro j hj
    constructor
    · exact fun hjJ => (Classical.byContradiction fun hne : j ≠ i => free i hiJ j hjJ (Ne.symm hne) hj : j = i)
    · intro je
      rw [show j = i from je]
      exact hiJ
  have commute : Function.Commute (T.move J x) (T.move {i} x) := by
    obtain ⟨n,hn⟩ := rotation (p := T.move {i} x) (T.edge _ _)
    rw [hn]
    exact Function.Commute.iterate_right (T.edge J x) n
  have transport (b : Square) : T.move {i} (F.act {i} x) b = T.move {i} x b := by
    obtain ⟨a,rfl⟩ := (T.move J x).surjective b
    have h := T.square i J x a
    rw [side,top,commute a] at h
    exact h.symm
  have h := T.twice i x origin
  rw [transport] at h
  exact oddSquare (p := T.move {i} x) (T.edge _ _) (T.odd i x origin) h

end OMA.S_mo_356801

namespace OMA.S_mo_356801

open Function FirstOrder

variable {B : Base} {L : Language.{0,0}} {D : Type}

theorem height (i : Index B) (m : ℕ) : ((next B)^[m] i).1 = i.1 + m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iterate_succ_apply']
    change ((next B)^[m] i).1 + 1 = i.1 + m.succ
    omega

private theorem erased (i : Index B) (m : ℕ) :
    ((next B)^[m+1] i).2.val = clear (i.1+m+1) i.2.val := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iterate_succ_apply']
    change clear (((next B)^[m+1] i).1+1) ((next B)^[m+1] i).2.val = _
    rw [height,ih]
    funext k
    dsimp [clear]
    split_ifs <;> first | rfl | omega

def meet {Y : Type} (f : Y → Y) (a b : Y) := ∃ m n : ℕ, f^[m] a = f^[n] b

theorem converge (i j : Index B) : meet (next B) i j := by
  obtain ⟨k,hk⟩ := (B.classOf _ i.2.property _).mp j.2.property
  let N := i.1+j.1+k
  have ei : i.1+(N-i.1) = N := by dsimp [N]; omega
  have ej : j.1+(N-j.1) = N := by dsimp [N]; omega
  refine ⟨N-i.1+1,N-j.1+1,Prod.ext ?_ (Subtype.ext ?_)⟩
  · rw [height,height,← Nat.add_assoc,← Nat.add_assoc,ei,ej]
  rw [erased,erased,ei,ej]
  funext a
  dsimp [clear]
  split
  · rfl
  · apply hk
    dsimp [N] at *
    omega

theorem constantPath {P : Index B → Prop} (h : ∀ i, P (next B i) ↔ P i) (i j : Index B) :
    P i ↔ P j := by
  have walk (k : Index B) (n : ℕ) : P ((next B)^[n] k) ↔ P k := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',h,ih]
  obtain ⟨m,n,eq⟩ := converge i j
  exact (walk i m).symm.trans ((iff_of_eq (congrArg P eq)).trans (walk j n))

private theorem meet_backward {Y : Type} {f : Y → Y} {a b c : Y}
    (ha : meet f a b) (hb : meet f a c) : meet f b c := by
  obtain ⟨i,j,h⟩ := ha
  obtain ⟨m,n,k⟩ := hb
  refine ⟨m+j,i+n,?_⟩
  rw [iterate_add_apply,iterate_add_apply,← h,← k,
    ← iterate_add_apply,← iterate_add_apply,Nat.add_comm m i]

variable (A : Copies B L D)

def advance (p : Index B × D) := (next B p.1, A.along p.1 p.2)

def edgeEquiv (i : Index B) : D ≃ D :=
  @Language.Equiv.toEquiv L D D (A.localModel i) (A.localModel (next B i)) (A.along i)

def route (i : Index B) : ℕ → D ≃ D
  | 0 => Equiv.refl D
  | n+1 => (route i n).trans (edgeEquiv A ((next B)^[n] i))

theorem advance_eq (i : Index B) (x : D) (n : ℕ) :
    (advance A)^[n] (i,x) = ((next B)^[n] i,route A i n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',ih]
    rfl

private theorem single {i : Index B} {x y : D} (h : meet (advance A) (i,x) (i,y)) : x = y := by
  obtain ⟨m,n,e⟩ := h
  rw [advance_eq,advance_eq] at e
  have first := congrArg (fun z : Index B × D => z.1.1) e
  dsimp only at first
  rw [height,height] at first
  have eq : m = n := Nat.add_left_cancel first
  subst n
  exact (route A i m).injective (congrArg Prod.snd e)

/-- The section through one point is given by following its component. -/
theorem point_bij (i : Index B) : Bijective (point A i) := by
  constructor
  · intro u v huv
    have h (j : Index B) : u.val (next B j) = v.val (next B j) ↔ u.val j = v.val j := by
      rw [u.property,v.property]
      exact (edgeEquiv A j).injective.eq_iff
    exact Subtype.ext (funext fun j =>
      (constantPath (P := fun k => u.val k = v.val k) h i j).mp huv)
  intro x
  have existsValue (j : Index B) : ∃ y, meet (advance A) (i,x) (j,y) := by
    obtain ⟨m,n,e⟩ := converge i j
    refine ⟨(route A j n).symm (route A i m x),m,n,?_⟩
    rw [advance_eq,advance_eq,Equiv.apply_symm_apply,e]
  choose u hu using existsValue
  have compat (j : Index B) : u (next B j) = A.along j (u j) := by
    apply single A (i := next B j)
    apply meet_backward (hu (next B j))
    obtain ⟨m,n,h⟩ := hu j
    refine ⟨m+1,n,?_⟩
    rw [iterate_succ_apply',h,← iterate_succ_apply' (advance A) n,iterate_succ_apply]
    rfl
  exact ⟨⟨u,compat⟩,(single A (hu i)).symm⟩

end OMA.S_mo_356801

namespace OMA.S_mo_356801

open Function FirstOrder

variable {B : Base} {L : Language.{0,0}} {D : Type} (A : Copies B L D)

private def valAt {n : ℕ} (i : Index B) (f : L.Functions n) (v : Fin n → Sections A) : D :=
  @Language.Structure.funMap L D (A.localModel i) n f (point A i ∘ v)

private def relAt {n : ℕ} (i : Index B) (r : L.Relations n) (v : Fin n → Sections A) : Prop :=
  @Language.Structure.RelMap L D (A.localModel i) n r (point A i ∘ v)

private theorem across {n : ℕ} (i : Index B) (v : Fin n → Sections A) :
    point A (next B i) ∘ v = (A.along i) ∘ (point A i ∘ v) := by
  funext k
  exact (v k).property i

private theorem localRel {n : ℕ} (r : L.Relations n) (v : Fin n → Sections A) (i : Index B) :
    relAt A (next B i) r v ↔ relAt A i r v := by
  unfold relAt
  rw [across]
  exact @Language.Equiv.map_rel L D D (A.localModel i) (A.localModel (next B i))
    (A.along i) n r (point A i ∘ v)

abbrev assembled : L.Structure (Sections A) where
  funMap := fun {n} f v => ⟨fun i => valAt A i f v,by
    intro i
    dsimp only [valAt]
    rw [across]
    exact (@Language.Equiv.map_fun L D D (A.localModel i) (A.localModel (next B i))
      (A.along i) n f (point A i ∘ v)).symm⟩
  RelMap := fun r v => ∀ i, relAt A i r v

theorem assembled_correct : Correct A (assembled A) := by
  intro i
  have relation {n : ℕ} (r : L.Relations n) (v : Fin n → Sections A) :
      relAt A i r v ↔ ∀ j, relAt A j r v :=
    ⟨fun h j => (constantPath (P := fun k => relAt A k r v) (localRel A r v) i j).mp h,
      fun h => h i⟩
  refine ⟨@Language.Equiv.mk L (Sections A) D (assembled A) (A.localModel i)
    (Equiv.ofBijective (point A i) (point_bij A i)) (fun _ _ => rfl)
    (fun r v => relation r v),fun _ => rfl⟩

private theorem fixedByMap {Y Z : Type} (M N : L.Structure Y) (R : L.Structure Z)
    (f : @Language.Equiv L Y Z M R) (g : @Language.Equiv L Y Z N R)
    (he : ∀ y, f y = g y) : M = N := by
  have comp {n : ℕ} (v : Fin n → Y) : f ∘ v = g ∘ v := funext fun k => he (v k)
  apply Language.Structure.ext
  · funext n op v
    apply @Language.Equiv.injective L Y Z M R f
    rw [@Language.Equiv.map_fun L Y Z M R f n op v,comp v,he,
      @Language.Equiv.map_fun L Y Z N R g n op v]
  · funext n r v
    apply propext
    rw [← @Language.Equiv.map_rel L Y Z M R f n r v,comp v,
      @Language.Equiv.map_rel L Y Z N R g n r v]

private theorem pull {Y Z : Type} [M : L.Structure Y] [N : L.Structure Z]
    (e : L.Equiv Y Z) (T : L.Theory) (h : models N T) : models M T :=
  (Language.StrongHomClass.elementarilyEquivalent e).theory_model_iff.mpr h

theorem uniqueModel :
    ∃! M : L.Structure (Sections A), Correct A M ∧
      ∀ T : L.Theory, (∀ i, models (A.localModel i) T) → models M T := by
  obtain ⟨s,hs⟩ := B.inhabited
  let i : Index B := (0,⟨s,hs⟩)
  obtain ⟨e,he⟩ := assembled_correct A i
  refine ⟨assembled A,⟨assembled_correct A,fun T h =>
    @pull L (Sections A) D (assembled A) (A.localModel i) e T (h i)⟩,?_⟩
  intro M hM
  obtain ⟨g,hg⟩ := hM.1 i
  exact fixedByMap M (assembled A) (A.localModel i) g e
    (fun u => (hg u).trans (he u).symm)

end OMA.S_mo_356801

open OMA.S_mo_356801

theorem OMA.solution : type_of% @OMA.S_mo_356801.main := by
  constructor
  · intro K C X _ _ _ μ hm hc hk hi F
    exact noTransport hm hc hk hi F
  · intro B L D A
    exact ⟨point_bij A,uniqueModel A⟩
