import OMAStatements.S_mo_437082

namespace OMA.S_mo_437082

variable {I J : Type} {r : I → I → Prop}

theorem minima (uc : UniqueValues) (w : Well r) (p : J → I → Prop) (h : ∀ j, ∃ i, p j i) :
    ∃ f : J → I, ∀ j, p j (f j) ∧ ∀ i, p j i → ¬ r i (f j) := by
  apply uc J I (fun j i => p j i ∧ ∀ k, p j k → ¬ r k i)
  intro j
  obtain ⟨i,hi,mi⟩ := w.least (p j) (h j)
  refine ⟨i,⟨hi,mi⟩,?_⟩
  rintro k ⟨hk,mk⟩
  rcases w.tri k i with lt|eq|gt
  · exact (mi k hk lt).elim
  · exact eq
  · exact (mk i hi gt).elim

theorem Well.back (w : Well r) {f : J → I} (hf : Function.Injective f) :
    Well (fun a b => r (f a) (f b)) where
  irrefl i := w.irrefl (f i)
  trans := w.trans
  tri i j := (w.tri (f i) (f j)).imp_right (fun h => h.imp_left (fun e => hf e))
  least := by
    rintro S ⟨i,hi⟩
    obtain ⟨_,⟨j,hj,rfl⟩,mj⟩ :=
      w.least (fun a => ∃ j, S j ∧ f j = a) ⟨f i,i,hi,rfl⟩
    exact ⟨j,hj,fun k hk => mj (f k) ⟨k,hk,rfl⟩⟩

def SmallSegments {Y : Type} (s : Y → Y → Prop) :=
  ∀ a, ∀ f : Y → Y, Function.Injective f → (∀ b, s (f b) a) → False

/-- A wellorder can be replaced by one with no full-sized proper initial segment. -/
theorem thinOrder (em : ∀ p : Prop, p ∨ ¬p) (h : WO I) :
    ∃ s : I → I → Prop, Well s ∧ SmallSegments s := by
  obtain ⟨s,w⟩ := h
  let big (i : I) := ∃ f : I → I, Function.Injective f ∧ ∀ b, s (f b) i
  rcases em (∃ i, big i) with ex|ne
  · obtain ⟨i,⟨f,hf,lt⟩,mi⟩ := w.least big ex
    refine ⟨_,w.back hf,?_⟩
    intro a g hg h
    exact mi (f a) ⟨f ∘ g,hf.comp hg,h⟩ (lt a)
  · exact ⟨s,w,fun a f hf lt => ne ⟨a,f,hf,lt⟩⟩

def prepend (n : ℕ) (x : R) : R
  | 0 => n
  | k+1 => x k

theorem prepend_inj (n : ℕ) : Function.Injective (prepend n) :=
  fun _ _ h => funext fun k => congrFun h (k+1)

/-- An injection into a closed segment could avoid the endpoint by dropping
one cylinder from its domain. -/
theorem noClosed (em : ∀ p : Prop, p ∨ ¬p) {s : R → R → Prop} (w : Well s)
    (small : SmallSegments s) (a : R) (f : R → R) (hf : Function.Injective f)
    (bound : ∀ x, ¬ s a (f x)) : False := by
  have lt (x : R) (h : f x ≠ a) : s (f x) a := by
    rcases w.tri (f x) a with l|e|g
    · exact l
    · exact (h e).elim
    · exact (bound x g).elim
  rcases em (∃ x, f x = a) with ⟨x,hx⟩|no
  · apply small a (f ∘ prepend (x 0 + 1)) (hf.comp (prepend_inj _))
    intro y
    apply lt
    intro eq
    exact Nat.succ_ne_self _ (congrFun (hf (eq.trans hx.symm)) 0)
  · exact small a f hf (fun x => lt x (fun h => no ⟨x,h⟩))

end OMA.S_mo_437082

namespace OMA.S_mo_437082

private theorem past {x y : R} {n : ℕ} (h : ∀ k < n, x k = y k) :
    hist x n = hist y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hist,hist,ih (fun k hk => h k (Nat.lt_succ_of_lt hk)),h n (Nat.lt_succ_self _)]

/-- For fixed strategies on the two sides there is at most one play. -/
private theorem play {s t x y a b : R} (hx : first s y = x) (hy : second t x = y)
    (ha : first s b = a) (hb : second t a = b) : x = a ∧ y = b := by
  have step (n : ℕ) : x n = a n ∧ y n = b n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have he : x n = a n := (congrFun hx n).symm.trans
        ((congrArg s (past (n := n) (fun k l => (ih k l).2))).trans (congrFun ha n))
      refine ⟨he,(congrFun hy n).symm.trans (Eq.trans (congrArg t ?_) (congrFun hb n))⟩
      apply past
      intro k hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with lt|eq
      · exact (ih k lt).1
      · exact eq.symm ▸ he
  exact ⟨funext fun n => (step n).1,funext fun n => (step n).2⟩

/-- If strategies could be wellordered, make a strategy lose whenever
it is strictly earlier than every opponent realizing the same play. -/
theorem unorderable (em : ∀ p : Prop, p ∨ ¬p) (uc : UniqueValues) (ad : AD) : ¬ WO R := by
  intro h
  obtain ⟨r,w,small⟩ := thinOrder em h
  let P (x y : R) := ∃ t, second t x = y ∧ ∀ s, first s y = x → r t s
  rcases ad P with ⟨s,hs⟩|⟨t,ht⟩
  · obtain ⟨f,hf⟩ := minima uc w
      (fun y t => second t (first s y) = y ∧ ∀ u, first u y = first s y → r t u) hs
    apply small s f _ (fun y => (hf y).1.2 s rfl)
    intro y b eq
    have h1 : second (f b) (first s y) = y := eq ▸ (hf y).1.1
    exact (play (s := s) rfl h1 rfl (hf b).1.1).2
  · have opp (x : R) : ∃ s, first s (second t x) = x ∧ ¬ r t s := by
      rcases em (∃ s, first s (second t x) = x ∧ ¬ r t s) with ex|no
      · exact ex
      apply False.elim
      apply ht x
      refine ⟨t,rfl,fun s eq => ?_⟩
      exact (em (r t s)).resolve_right (fun hn => no ⟨s,eq,hn⟩)
    obtain ⟨f,hf⟩ := minima uc w _ opp
    apply noClosed em w small t f _ (fun x => (hf x).1.2)
    intro x a eq
    have h1 : first (f a) (second t x) = x := eq ▸ (hf x).1.1
    exact (play (t := t) h1 rfl (hf a).1.1 rfl).1

end OMA.S_mo_437082

namespace OMA.S_mo_437082

variable {I J : Type}

theorem realCode : Embeds R R := ⟨id,fun _ _ h => h⟩

theorem sumCode (a : Embeds I R) (b : Embeds J R) : Embeds (I ⊕ J) R := by
  obtain ⟨f,hf⟩ := a
  obtain ⟨g,hg⟩ := b
  refine ⟨Sum.elim (prepend 0 ∘ f) (prepend 1 ∘ g),?_⟩
  rintro (i|j) (k|l) eq
  · exact congrArg Sum.inl (hf (prepend_inj 0 eq))
  · exact (Nat.zero_ne_one (congrFun eq 0)).elim
  · exact (Nat.one_ne_zero (congrFun eq 0)).elim
  · exact congrArg Sum.inr (hg (prepend_inj 1 eq))

private def mix (x y : R) : ℕ → ℕ
  | 0 => x 0
  | n+1 => mix y (fun k => x (k+1)) n

private theorem mixed (x y : R) (n : ℕ) :
    mix x y (n*2) = x n ∧ mix x y (n*2+1) = y n := by
  induction n generalizing x y with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Nat.succ_mul]
    exact ih (fun k => x (k+1)) (fun k => y (k+1))

theorem prodCode (a : Embeds I R) (b : Embeds J R) : Embeds (I × J) R := by
  obtain ⟨f,hf⟩ := a
  obtain ⟨g,hg⟩ := b
  refine ⟨fun z => mix (f z.1) (g z.2),?_⟩
  intro x y h
  apply Prod.ext
  · apply hf
    funext n
    exact (mixed (f x.1) (g x.2) n).1.symm.trans
      ((congrFun h (n*2)).trans (mixed (f y.1) (g y.2) n).1)
  · apply hg
    funext n
    exact (mixed (f x.1) (g x.2) n).2.symm.trans
      ((congrFun h (n*2+1)).trans (mixed (f y.1) (g y.2) n).2)

theorem setCode (a : Embeds I R) : Embeds (Set I) X := by
  obtain ⟨f,hf⟩ := a
  refine ⟨fun s => {x | ∃ i ∈ s, f i = x},?_⟩
  intro s t he
  apply Set.ext
  intro i
  have char (u : Set I) : f i ∈ ({x | ∃ j ∈ u, f j = x} : X) ↔ i ∈ u := by
    constructor
    · rintro ⟨j,hj,e⟩
      exact hf e ▸ hj
    · exact fun h => ⟨i,h,rfl⟩
  dsimp only at he
  rw [← char s,← char t,he]

abbrev Code := (R ⊕ R) ⊕ Unit

def op : Code → X → X
  | .inl (.inl s), A => {y | first s y ∈ A}
  | .inl (.inr t), A => {x | second t x ∉ A}
  | .inr _, A => A

theorem codeRep : Embeds Code R :=
  sumCode (sumCode realCode realCode) ⟨fun _ _ => 0,fun _ _ _ => rfl⟩

/-- Play the game comparing the two sets, allowing a complement on the second side. -/
theorem compareSets (em : ∀ p : Prop, p ∨ ¬p) (ad : AD) (A B : X) :
    (∃ c, op c A = B) ∨ (∃ c, op c B = A) := by
  rcases ad (fun x y => x ∈ A ↔ y ∈ B) with ⟨s,hs⟩|⟨t,ht⟩
  · exact Or.inl ⟨.inl (.inl s),Set.ext hs⟩
  refine Or.inr ⟨.inl (.inr t),Set.ext (fun x => ?_)⟩
  change second t x ∉ B ↔ x ∈ A
  constructor
  · intro hn
    exact (em (x ∈ A)).resolve_right (fun ha => ht x
      ⟨fun h => (ha h).elim,fun h => (hn h).elim⟩)
  · exact fun ha hb => ht x ⟨fun _ => hb,fun _ => ha⟩

end OMA.S_mo_437082

namespace OMA.S_mo_437082

variable {I J : Type} {r : I → I → Prop}

/-- Extend a single-valued partial graph by a specified default value. -/
theorem extendGraph (em : ∀ p : Prop, p ∨ ¬p) (uc : UniqueValues) (b : J)
    (p : I → J → Prop) (sv : ∀ i y z, p i y → p i z → y = z) :
    ∃ f : I → J, ∀ i y, p i y → f i = y := by
  let q (i : I) (z : J) := p i z ∨ ((¬ ∃ y, p i y) ∧ z = b)
  have hit (i) : ∃! z, q i z := by
    rcases em (∃ y, p i y) with ⟨y,hy⟩|none
    · refine ⟨y,Or.inl hy,?_⟩
      rintro z (hz|hn)
      · exact sv i z y hz hy
      · exact (hn.1 ⟨y,hy⟩).elim
    · refine ⟨b,Or.inr ⟨none,rfl⟩,?_⟩
      rintro z (hz|hn)
      · exact (none ⟨z,hz⟩).elim
      · exact hn.2
  obtain ⟨f,hf⟩ := uc I J q hit
  refine ⟨f,?_⟩
  intro i y hy
  rcases hf i with hz|hn
  · exact sv i _ _ hz hy
  · exact (hn.1 ⟨y,hy⟩).elim

theorem reverseInjection (em : ∀ p : Prop, p ∨ ¬p) (uc : UniqueValues) (i : I)
    (h : Embeds I J) : ImageOf J I := by
  obtain ⟨e,he⟩ := h
  obtain ⟨g,hg⟩ := extendGraph em uc i (fun y x => e x = y)
    (fun _ _ _ a b => he (a.trans b.symm))
  exact ⟨g,fun x => ⟨e x,hg _ _ rfl⟩⟩

private def earliest (s : I → I → Prop) (u : I → R → X)
    (f : X → J) (y : J) (x : R) (i : I) :=
  f (u i x) = y ∧ ∀ j, f (u j x) = y → ¬ s j i

/-- Wilson's coding argument. Record also the domain of the partial
map, so the empty set is distinguished from an undefined value. -/
theorem boundImages (rows : Rows) (Y : Type) (f : X → Y) (onto : Function.Surjective f) :
    Embeds Y X := by
  obtain ⟨I,⟨s,w⟩,u,hu⟩ := rows
  let label (y : Y) : Set (R ⊕ (R × R)) :=
    Sum.elim (fun x => ∃ i, earliest s u f y x i)
      (fun a => ∃ i, earliest s u f y a.1 i ∧ a.2 ∈ u i a.1)
  have atPoint (y : Y) (x : R) (i : I) (hi : earliest s u f y x i) (t : R) :
      Sum.inr (x,t) ∈ label y ↔ t ∈ u i x := by
    constructor
    · rintro ⟨j,hj,ht⟩
      rcases w.tri j i with lt|eq|gt
      · exact (hi.2 j hj.1 lt).elim
      · exact eq ▸ ht
      · exact (hj.2 i hi.1 gt).elim
    · exact fun ht => ⟨i,hi,ht⟩
  have inj : Function.Injective label := by
    intro y z eq
    obtain ⟨A,hA⟩ := onto y
    obtain ⟨a,x,hx⟩ := hu A
    obtain ⟨i,hi⟩ := w.least (fun j => f (u j x) = y) ⟨a,(congrArg f hx).trans hA⟩
    have mem : Sum.inl x ∈ label z := eq ▸ (show Sum.inl x ∈ label y from ⟨i,hi⟩)
    obtain ⟨j,hj⟩ := mem
    have same : u i x = u j x := by
      apply Set.ext
      intro t
      rw [← atPoint y x i hi t,eq,atPoint z x j hj t]
    exact hi.1.symm.trans ((congrArg f same).trans hj.1)
  obtain ⟨g,hg⟩ := setCode (sumCode realCode (prodCode realCode realCode))
  exact ⟨g ∘ label,hg.comp inj⟩

end OMA.S_mo_437082

namespace OMA.S_mo_437082

variable {I : Type} {r : I → I → Prop}

def represents (s : I → I → Prop) (i : I) (g : R → I) :=
  ∀ a, s a i → ∃ z, g z = a

def diagram (s : I → I → Prop) (i : I) (g : R → I) : Set (R ⊕ (R × R)) :=
  Sum.elim (fun z => s (g z) i) (fun p => s (g p.1) (g p.2))

/-- There is no need to choose diagrams uniformly. A code for a longer
initial segment conflicts with one for a shorter initial segment. -/
theorem diagram_ne (w : Well r) {i j : I} {f g : R → I} (hg : represents r j g)
    (lt : r i j) : diagram r i f ≠ diagram r j g := by
  intro same
  have cut (z : R) (h : r (g z) j) : r (f z) i :=
    show Sum.inl z ∈ diagram r i f from same.symm ▸
      (show Sum.inl z ∈ diagram r j g from h)
  have compare (z t : R) (h : r (g z) (g t)) : r (f z) (f t) :=
    show Sum.inr (z,t) ∈ diagram r i f from
      same.symm ▸ (show Sum.inr (z,t) ∈ diagram r j g from h)
  let P (a : I) := ∃ z, f z = a ∧ r a (g z) ∧ r (g z) j
  have hit : ∃ a, P a := by
    obtain ⟨z,ez⟩ := hg i lt
    have h : r (g z) j := ez.symm ▸ lt
    exact ⟨f z,z,rfl,by rw [ez]; exact cut z h,h⟩
  obtain ⟨_,⟨z,rfl,ltz,bound⟩,min⟩ := w.least P hit
  obtain ⟨t,et⟩ := hg (f z) (w.trans ltz bound)
  have h : r (f t) (f z) := compare t z (by rw [et];exact ltz)
  apply min (f t) _ h
  exact ⟨t,rfl,by rw [et];exact h,by rw [et];exact w.trans ltz bound⟩

theorem ontoCutoff (em : ∀ p : Prop, p ∨ ¬p) (uc : UniqueValues) (h : Cutoff I) :
    ImageOf X I := by
  obtain ⟨⟨i₀⟩,_,r,w,rep⟩ := h
  obtain ⟨e,he⟩ := setCode (sumCode realCode (prodCode realCode realCode))
  let p (A : X) (i : I) := ∃ f, represents r i f ∧ e (diagram r i f) = A
  have sv : ∀ A i j, p A i → p A j → i = j := by
    rintro A i j ⟨f,hf,ef⟩ ⟨g,hg,eg⟩
    have eq := he (ef.trans eg.symm)
    rcases w.tri i j with lt|eq'|gt
    · exact (diagram_ne w hg lt eq).elim
    · exact eq'
    · exact (diagram_ne w hf gt eq.symm).elim
  obtain ⟨k,hk⟩ := extendGraph em uc i₀ p sv
  refine ⟨k,?_⟩
  intro i
  obtain ⟨f,hf⟩ := rep i
  exact ⟨_,hk _ i ⟨f,hf,rfl⟩⟩

/-- No set of reals can have all the distinct entries of the sequence
as translates. The comparison game then gives coverage in reverse. -/
theorem fromCutoff (em : ∀ p : Prop, p ∨ ¬p) (uc : UniqueValues) (ad : AD)
    (h : Cutoff I) (e : Embeds I X) : Rows := by
  obtain ⟨⟨i₀⟩,no,r,w,_⟩ := h
  obtain ⟨f,hf⟩ := e
  obtain ⟨decode,allCodes⟩ := reverseInjection em uc (.inr ()) codeRep
  refine ⟨I,⟨r,w⟩,fun i z => op (decode z) (f i),?_⟩
  intro A
  rcases em (∃ i z, op (decode z) (f i) = A) with ex|ne
  · exact ex
  exfalso
  apply no
  let p (z : R) (i : I) := op (decode z) A = f i
  obtain ⟨k,hk⟩ := extendGraph em uc i₀ p (fun _ _ _ a b => hf (a.symm.trans b))
  refine ⟨k,?_⟩
  intro i
  rcases compareSets em ad A (f i) with ⟨c,hc⟩|⟨c,hc⟩
  · obtain ⟨z,rfl⟩ := allCodes c
    exact ⟨z,hk z i hc⟩
  · obtain ⟨z,rfl⟩ := allCodes c
    exact (ne ⟨i,z,hc⟩).elim

end OMA.S_mo_437082

namespace OMA.S_mo_437082

private theorem doubleCopy : Embeds (X ⊕ X) X := by
  let mark : X ⊕ X → Set (R ⊕ R) :=
    Sum.elim (fun A => Sum.elim A (fun _ => False)) (fun A => Sum.elim A (fun _ => True))
  have inj : Function.Injective mark := by
    rintro (A|A) (B|B) h
    · exact congrArg Sum.inl (funext (fun x => congrFun h (Sum.inl x)))
    · have e : False = True := congrFun h (Sum.inr (fun _ => 0))
      exact (Eq.mpr e trivial).elim
    · have e : True = False := congrFun h (Sum.inr (fun _ => 0))
      exact (Eq.mp e trivial).elim
    · exact congrArg Sum.inr (funext (fun x => congrFun h (Sum.inl x)))
  obtain ⟨e,he⟩ := setCode (sumCode realCode realCode)
  exact ⟨e ∘ mark,he.comp inj⟩

private theorem asQuotient {Y : Type} (uc : UniqueValues) (h : ImageOf X Y) :
    ∃ E : Setoid X, Embeds Y (Quotient E) := by
  obtain ⟨f,hf⟩ := h
  let E : Setoid X := ⟨fun A B => f A = f B,⟨fun _ => rfl,Eq.symm,Eq.trans⟩⟩
  let p (y : Y) (q : Quotient E) := ∃ A, f A = y ∧ Quotient.mk E A = q
  have unique (y) : ∃! q, p y q := by
    obtain ⟨A,ha⟩ := hf y
    refine ⟨Quotient.mk E A,⟨A,ha,rfl⟩,?_⟩
    rintro _ ⟨B,hb,rfl⟩
    exact Quotient.sound (s := E) (hb.trans ha.symm)
  obtain ⟨g,hg⟩ := uc Y _ p unique
  refine ⟨E,g,?_⟩
  intro y z eq
  obtain ⟨A,ha,ea⟩ := hg y
  obtain ⟨B,hb,eb⟩ := hg z
  have same : f A = f B := Quotient.exact (s := E) (ea.trans (eq.trans eb.symm))
  exact ha.symm.trans (same.trans hb)

/-- Use one copy for singletons, and on the second copy take any
given surjective image. -/
theorem ifNoParadox (em : ∀ p : Prop, p ∨ ¬p) (uc : UniqueValues) {I : Type}
    (h : ImageOf X I) (no : ¬ Paradox X) : Embeds I X := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := reverseInjection em uc (.inl ∅) doubleCopy
  let v : X ⊕ X → X ⊕ I := Sum.elim Sum.inl (Sum.inr ∘ f)
  have onto : Function.Surjective v := by
    rintro (A|i)
    · exact ⟨.inl A,rfl⟩
    · obtain ⟨A,rfl⟩ := hf i
      exact ⟨.inr A,rfl⟩
  obtain ⟨E,k,hk⟩ := asQuotient (Y := X ⊕ I) uc ⟨v ∘ g,onto.comp hg⟩
  rcases em (Embeds (Quotient E) X) with ⟨a,ha⟩|ne
  · exact ⟨a ∘ k ∘ Sum.inr,fun _ _ e => Sum.inr.inj (hk (ha e))⟩
  · exact (no ⟨E,⟨k ∘ Sum.inl,fun _ _ e => Sum.inl.inj (hk e)⟩,ne⟩).elim

theorem noParadox (rows : Rows) : ¬ Paradox X := by
  rintro ⟨E,_,no⟩
  exact no (boundImages rows _ (Quotient.mk E) Quotient.mk_surjective)

end OMA.S_mo_437082

open OMA.S_mo_437082

theorem OMA.solution : type_of% @OMA.S_mo_437082.main := by
  intro em uc
  refine ⟨boundImages,?_,?_⟩
  · intro ad rows
    have inj : Function.Injective (fun x : R => ({x} : X)) := by
      intro a b h
      dsimp only at h
      have mem : a ∈ ({a} : X) := rfl
      exact show a ∈ ({b} : X) from h ▸ mem
    refine ⟨⟨_,inj⟩,?_,noParadox rows⟩
    rintro ⟨r,w⟩
    exact unorderable em uc ad ⟨_,w.back inj⟩
  · intro I cut
    have onto := ontoCutoff em uc cut
    have pull := ifNoParadox em uc onto
    exact ⟨onto,pull,fun ad =>
      ⟨⟨fromCutoff em uc ad cut,fun rows => pull (noParadox rows)⟩,
       ⟨noParadox,fun no => fromCutoff em uc ad cut (pull no)⟩⟩⟩
