import OMAStatements.S_mo_442311

namespace OMA.S_mo_442311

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

/-- Extend a single-valued partial graph by a specified default value. -/
theorem extendGraph (em : EM) (uc : UniqueValues) (b : J)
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

theorem Well.wf (w : Well r) (em : EM) : WellFounded r := by
  constructor
  intro i
  rcases em (Acc r i) with h|no
  · exact h
  obtain ⟨j,hj,mj⟩ := w.least (fun k => ¬ Acc r k) ⟨i,no⟩
  apply False.elim
  apply hj
  exact Acc.intro j (fun k hk => (em (Acc r k)).resolve_right (fun nk => mj k nk hk))

theorem toDual (em : EM) (uc : UniqueValues) (e : Embeds I J) : Dual I J := by
  rcases em (Nonempty I) with yes|ne
  · obtain ⟨i⟩ := yes
    obtain ⟨f,hf⟩ := e
    obtain ⟨g,hg⟩ := extendGraph em uc i (fun y x => f x = y)
      (fun _ _ _ a b => hf (a.trans b.symm))
    exact Or.inr ⟨g,fun x => ⟨f x,hg _ _ rfl⟩⟩
  · exact Or.inl (fun i => ne ⟨i⟩)

theorem noCantor (em : EM) (uc : UniqueValues) (A : Type) : ¬ Embeds (Set A) A := by
  intro h
  rcases toDual em uc h with no|⟨f,hf⟩
  · exact no ∅
  obtain ⟨a,ha⟩ := hf {x | x ∉ f x}
  have e : a ∈ f a ↔ a ∉ f a := Iff.of_eq (congrFun ha a)
  have n : a ∉ f a := fun ha' => e.mp ha' ha'
  exact n (e.mpr n)

theorem codeAll {A : Type} (em : EM) (uc : UniqueValues) (svc : SVC A) (Z : Type) :
    ∃ W : Type, WO W ∧ Embeds Z (W × Set A) := by
  rcases em (Nonempty Z) with ne|empty
  · obtain ⟨W,⟨s,w⟩,u,hu⟩ := svc Z ne
    obtain ⟨row,hr⟩ := minima uc w (fun z i => ∃ a, u i a = z) hu
    let cell (z : Z) := (row z,{a | u (row z) a = z})
    refine ⟨W,⟨s,w⟩,cell,?_⟩
    intro x y eq
    have he : row x = row y := congrArg Prod.fst eq
    obtain ⟨a,ha⟩ := (hr x).1
    have hb : u (row y) a = y :=
      show a ∈ (cell y).2 from eq ▸ (show a ∈ (cell x).2 from ha)
    rw [he] at ha
    exact ha.symm.trans hb
  · have h (z : Z) := empty ⟨z⟩
    refine ⟨Z,⟨fun _ _ => False,?_⟩,fun z => (z,∅),fun a _ _ => (h a).elim⟩
    exact ⟨fun _ => id,fun h _ => h,fun i _ => (h i).elim,
      fun _ ex => ex.elim (fun i _ => (h i).elim)⟩

end OMA.S_mo_442311

namespace OMA.S_mo_442311

variable {W : Type} {r : W → W → Prop}

def init (s : W → W → Prop) (D : Set W) := ∀ a ∈ D, ∀ b, s b a → b ∈ D

def spanSet (p : Set W → W → W) (S : Set W) : Set W := {z | ∃ x ∈ S, p S x = z}

structure Ranks (s : W → W → Prop) (p : Set W → W → W) : Prop where
  inj : ∀ S : Set W, ∀ x ∈ S, ∀ y ∈ S, p S x = p S y → x = y
  closed : ∀ S, init s (spanSet p S)

/-- Enumerate each subset of W by an initial segment of W. Give a member
the first position not used by earlier members, which is at most itself. -/
theorem makeRanks (em : EM) (uc : UniqueValues) (w : Well r) :
    ∃ p, Ranks r p := by
  obtain ⟨pick,hp⟩ := minima uc w
    (fun z : W × Set W => fun b => b ∈ z.2 ∨ b = z.1) (fun z => ⟨z.1,Or.inr rfl⟩)
  let free (S : Set W) (x : W) (g : ∀ y, r y x → W) : Set W :=
    {b | ∀ y, ∀ h : r y x, y ∈ S → g y h ≠ b}
  let step (S : Set W) (x : W) (g : ∀ y, r y x → W) := pick (x,free S x g)
  let p (S : Set W) : W → W := (w.wf em).fix (C := fun _ => W) (step S)
  let unused (S : Set W) (x : W) := free S x (fun y _ => p S y)
  have eq (S : Set W) (x : W) : p S x = pick (x,unused S x) :=
    (w.wf em).fix_eq (C := fun _ => W) (step S) x
  have low (S : Set W) (x : W) : ¬ r x (p S x) := by
    rw [eq]
    exact (hp (x,unused S x)).2 x (Or.inr rfl)
  have good (S : Set W) (x : W) : p S x ∈ unused S x := by
    rw [eq]
    rcases (hp (x,unused S x)).1 with h|h
    · exact h
    · change pick (x,unused S x) = x at h
      rw [h]
      intro y hy _ e
      change p S y = x at e
      exact low S y (e.symm ▸ hy)
  refine ⟨p,?_,?_⟩
  · intro S x hx y hy e
    rcases w.tri x y with lt|eq'|gt
    · exact (good S y x lt hx e).elim
    · exact eq'
    · exact (good S x y gt hy e.symm).elim
  · rintro S _ ⟨x,hx,rfl⟩ b hb
    rcases em (b ∈ spanSet p S) with h|ne
    · exact h
    have hfree : b ∈ unused S x :=
      fun y _ hy e => ne ⟨y,hy,e⟩
    rw [eq] at hb
    exact ((hp (x,unused S x)).2 b (Or.inl hfree) hb).elim

/-- In a decreasing collection of initial segments, the first
position missed anywhere picks out a last member. -/
theorem lastByDrop {I : Type} {s : I → I → Prop} (em : EM) (w : Well r)
    (v : I → Set W) (h : ∀ i, init r (v i)) (P : I → Prop) (ex : ∃ i, P i)
    (drop : ∀ i j, P i → P j → s i j → ¬ v i ⊆ v j) :
    ∃ i, P i ∧ ∀ j, P j → ¬ s i j := by
  let miss (b : W) := ∃ i, P i ∧ b ∉ v i
  rcases em (∃ b, miss b) with hit|none
  · obtain ⟨b,⟨i,hi,hb⟩,least⟩ := w.least miss hit
    refine ⟨i,hi,?_⟩
    intro j hj lt
    apply drop i j hi hj lt
    intro a ha
    rcases em (a ∈ v j) with yes|no
    · exact yes
    rcases w.tri a b with l|e|g
    · exact (least a ⟨j,hj,no⟩ l).elim
    · exact (hb (e ▸ ha)).elim
    · exact (hb (h i a ha b g)).elim
  obtain ⟨i,hi⟩ := ex
  refine ⟨i,hi,?_⟩
  intro j hj lt
  apply drop i j hi hj lt
  intro a _
  exact (em (a ∈ v j)).resolve_right (fun no => none ⟨a,j,hj,no⟩)

end OMA.S_mo_442311

namespace OMA.S_mo_442311

variable {I A W : Type} {F : I → Type} {r : W → W → Prop}
  {e : (Σ i, F i) → W × Set A} {p : Set W → W → W}

def fiber (map : (Σ i, F i) → W × Set A) (i : I) (w : W) : Shape A :=
  {a | ∃ x : F i, map ⟨i,x⟩ = (w,a)}

def spots (map : (Σ i, F i) → W × Set A) (i : I) (b : Shape A) : Set W :=
  {w | fiber map i w = b}

def measures (map : (Σ i, F i) → W × Set A) (rank : Set W → W → W)
    (i : I) (b : Shape A) : Set W :=
  spanSet rank (spots map i b)

def descriptor (map : (Σ i, F i) → W × Set A) (rank : Set W → W → W)
    (i : I) (x : F i) : Shape A × W × Set A :=
  let z := map ⟨i,x⟩
  let b := fiber map i z.1
  (b,rank (spots map i b) z.1,z.2)

theorem descriptor_inj (he : Function.Injective e) (rp : Ranks r p) (i : I) :
    Function.Injective (descriptor e p i) := by
  intro x y eq
  let a := e ⟨i,x⟩
  let b := e ⟨i,y⟩
  have same : fiber e i a.1 = fiber e i b.1 := congrArg Prod.fst eq
  have hr : p (spots e i (fiber e i a.1)) a.1 = p (spots e i (fiber e i b.1)) b.1 :=
    congrArg (fun z => z.2.1) eq
  rw [← same] at hr
  have hp : a.1 = b.1 := rp.inj (spots e i (fiber e i a.1)) _ rfl _ same.symm hr
  have hab : a = b := Prod.ext hp (congrArg (fun z => z.2.2) eq)
  have pair : (⟨i,x⟩ : Σ j, F j) = ⟨i,y⟩ := he hab
  exact eq_of_heq (Sigma.mk.inj pair).2

theorem descriptor_iff (i : I) (b : Shape A) (w : W) (a : Set A) :
    (∃ x, descriptor e p i x = (b,w,a)) ↔ w ∈ measures e p i b ∧ a ∈ b := by
  constructor
  · rintro ⟨x,h⟩
    let z := e ⟨i,x⟩
    have hb : fiber e i z.1 = b := congrArg Prod.fst h
    have hw : p (spots e i (fiber e i z.1)) z.1 = w := congrArg (fun d => d.2.1) h
    have ha : z.2 = a := congrArg (fun d => d.2.2) h
    rw [← hb,← ha]
    exact ⟨⟨z.1,rfl,hw⟩,⟨x,rfl⟩⟩
  · rintro ⟨⟨v,hv,ev⟩,ha⟩
    change fiber e i v = b at hv
    obtain ⟨x,hx⟩ := (show a ∈ fiber e i v by rw [hv];exact ha)
    refine ⟨x,?_⟩
    dsimp only [descriptor]
    rw [hx]
    dsimp only
    rw [hv,ev]

/-- A componentwise bound gives one functional graph across all
shapes. There is no appeal to choice of separate injections. -/
theorem byMeasures (uc : UniqueValues) (he : Function.Injective e) (rp : Ranks r p)
    (i j : I) (h : ∀ b, measures e p i b ⊆ measures e p j b) : Embeds (F i) (F j) := by
  have hit (x : F i) : ∃! y, descriptor e p j y = descriptor e p i x := by
    generalize hd : descriptor e p i x = z
    rcases z with ⟨b,w,a⟩
    have hh := (descriptor_iff i b w a).mp ⟨x,hd⟩
    obtain ⟨y,hy⟩ := (descriptor_iff (e := e) (p := p) j b w a).mpr ⟨h b hh.1,hh.2⟩
    exact ⟨y,hy,fun y' heq => descriptor_inj he rp j (heq.trans hy.symm)⟩
  obtain ⟨f,hf⟩ := uc _ _ _ hit
  exact ⟨f,fun x y eq => descriptor_inj he rp i
    ((hf x).symm.trans ((congrArg (descriptor e p j) eq).trans (hf y)))⟩

end OMA.S_mo_442311

namespace OMA.S_mo_442311

variable {K C : Type} {r : K → K → Prop} {col : K → K → C} {b : K → K → Prop}

def Rule (s : K → K → Prop) (c : K → K → C) (a : K → K → Prop) :=
  ∀ i j, a i j ↔ s i j ∧ ∀ k, a k i → c k i = c k j

def treeStep (s : K → K → Prop) (c : K → K → C)
    (i : K) (g : ∀ k, s k i → K → Prop) (j : K) :=
  s i j ∧ ∀ k, ∀ h : s k i, g k h i → c k i = c k j

def branch (em : EM) (w : Well r) (c : K → K → C) : K → K → Prop :=
  (w.wf em).fix (C := fun _ => K → Prop) (treeStep r c)

theorem makeTree (em : EM) (w : Well r) (c : K → K → C) :
    Rule r c (branch em w c) := by
  let a := branch em w c
  have eq (i j) : a i j = (r i j ∧ ∀ k, r k i → a k i → c k i = c k j) :=
    congrFun ((w.wf em).fix_eq (C := fun _ => K → Prop) (treeStep r c) i) j
  have lt {i j} (h : a i j) : r i j := (Eq.mp (eq i j) h).1
  change Rule r c a
  intro i j
  rw [eq i j]
  exact ⟨fun h => ⟨h.1,fun k hk => h.2 k (lt hk) hk⟩,
    fun h => ⟨h.1,fun k _ => h.2 k⟩⟩

theorem Rule.before (a : Rule r col b) {i j} (h : b i j) : r i j := ((a i j).mp h).1

theorem Rule.color (a : Rule r col b) {i j k} (h : b i j) (g : b j k) :
    col i j = col i k := ((a j k).mp g).2 _ h

theorem Rule.up (a : Rule r col b) (em : EM) (w : Well r) {i j k : K}
    (h : b i j) (g : b j k) : b i k := by
  induction i using (w.wf em).induction generalizing j k with
  | h i ih =>
    apply (a i k).mpr
    refine ⟨w.trans (a.before h) (a.before g),?_⟩
    intro z hz
    exact (a.color hz h).trans (a.color (ih z (a.before hz) hz h) g)

theorem Rule.line (a : Rule r col b) (em : EM) (w : Well r) {i j k : K}
    (h : b i k) (g : b j k) (lt : r i j) : b i j := by
  induction i using (w.wf em).induction with
  | h i ih =>
    apply (a i j).mpr
    refine ⟨lt,?_⟩
    intro z hz
    have zj := ih z (a.before hz) (a.up em w hz h) (w.trans (a.before hz) lt)
    exact (a.color hz h).trans (a.color zj g).symm

theorem Rule.ext (a : Rule r col b) (w : Well r) {i j : K}
    (same : ∀ z, b z i ↔ b z j) (eq : ∀ z, b z i → col z i = col z j) : i = j := by
  rcases w.tri i j with lt|e|gt
  · have h := (a i j).mpr ⟨lt,eq⟩
    exact (w.irrefl _ (a.before ((same i).mpr h))).elim
  · exact e
  · have h := (a j i).mpr ⟨gt,fun z hz => (eq z ((same z).mpr hz)).symm⟩
    exact (w.irrefl _ (a.before ((same j).mp h))).elim

end OMA.S_mo_442311

namespace OMA.S_mo_442311

variable {K T W : Type} {r : K → K → Prop} {s : W → W → Prop}
  {col : K → K → Set T} {b : K → K → Prop}

/-- Existence of an increasing list of n occurrences strictly before i. -/
def many (o : K → K → Prop) (P : K → Prop) (i : K) : ℕ → Prop
  | 0 => True
  | n+1 => ∃ z, o z i ∧ P z ∧ many o P z n

private theorem many_up (w : Well r) {P : K → Prop} {i j : K} (lt : r i j) {n : ℕ}
    (h : many r P i n) : many r P j n := by
  cases n with
  | zero => exact trivial
  | succ n =>
    obtain ⟨z,hz,others⟩ := h
    exact ⟨z,w.trans hz lt,others⟩

/-- On the indices in P we have a strictly decreasing sequence
of initial segments of W. This forces finite occurrence counts. -/
theorem boundedMany (em : EM) (w : Well r) (u : Well s) (v : K → Set W)
    (h : ∀ i, init s (v i)) (P : K → Prop)
    (drop : ∀ i j, P i → P j → r i j → ¬ v i ⊆ v j)
    (i : K) : ∃ n, ¬ many r P i n := by
  induction i using (w.wf em).induction with
  | h i ih =>
    let Q (z : K) := r z i ∧ P z
    rcases em (∃ z, Q z) with ex|none
    · obtain ⟨z,hz,last⟩ := lastByDrop (s := r) em u v h Q ex
        (fun a b ha hb => drop a b ha.2 hb.2)
      obtain ⟨n,hn⟩ := ih z hz.1
      refine ⟨n+1,?_⟩
      rintro ⟨y,lt,hy,e⟩
      rcases w.tri y z with l|eq|g
      · exact hn (many_up w l e)
      · exact hn (eq ▸ e)
      · exact last y ⟨lt,hy⟩ g
    · exact ⟨1,fun hh => hh.elim fun z hz => none ⟨z,hz.1,hz.2.1⟩⟩

def mark (o a : K → K → Prop) (c : K → K → Set T) (i k : K) : Label T :=
  (c i k,{n | many o (fun z => a z k ∧ c z k = c i k) i n})

def Apart (o a : K → K → Prop) (c : K → K → Set T) :=
  ∀ k i j, a i k → a j k → mark o a c i k = mark o a c j k → i = j

theorem distinguish (em : EM) (w : Well r) (u : Well s) (a : Rule r col b)
    (v : K → T → Set W) (h : ∀ i t, init s (v i t))
    (nonempty : ∀ i j, r i j → (col i j).Nonempty)
    (decrease : ∀ i j t, t ∈ col i j → ¬ v i t ⊆ v j t) :
    Apart r b col := by
  have diff (k i j : K) (hi : b i k) (lt : r i j) : mark r b col i k ≠ mark r b col j k := by
    intro eq
    have ec : col i k = col j k := congrArg Prod.fst eq
    obtain ⟨t,ht⟩ := nonempty i k (a.before hi)
    let P (z : K) := b z k ∧ col z k = col i k
    have drop (x y : K) (hx : P x) (hy : P y) (l : r x y) : ¬ v x t ⊆ v y t := by
      apply decrease
      rw [a.color (a.line em w hx.1 hy.1 l) hy.1,hx.2]
      exact ht
    obtain ⟨n,hn⟩ := boundedMany em w u (fun z => v z t) (fun z => h z t) P drop i
    have back (m : ℕ) (hm : many r P j m) : many r P i m := by
      change m ∈ (mark r b col i k).2
      rw [eq]
      change many r (fun z => b z k ∧ col z k = col j k) j m
      rw [← ec]
      exact hm
    apply hn
    clear hn
    induction n with
    | zero => exact trivial
    | succ n ih => exact back _ ⟨i,lt,⟨hi,rfl⟩,ih⟩
  intro k i j hi hj eq
  rcases w.tri i j with l|e|g
  · exact (diff k i j hi l eq).elim
  · exact e
  · exact (diff k j i hj g eq.symm).elim

end OMA.S_mo_442311

namespace OMA.S_mo_442311

variable {K T : Type} {r b : K → K → Prop} {col : K → K → Set T}

def history (o a : K → K → Prop) (c : K → K → Set T) (x : K) : History T :=
  ({m | ∃ i, a i x ∧ mark o a c i x = m},
   {p | ∃ i j, a j x ∧ a i j ∧ mark o a c i x = p.1 ∧ mark o a c j x = p.2})

private theorem belowMatch (apart : Apart r b col) {x y i j : K}
    (eq : history r b col x = history r b col y) (hi : b i x) (hj : b j y)
    (e : mark r b col i x = mark r b col j y) (k : K) (hk : b k i) :
    ∃ t, b t j ∧ mark r b col k x = mark r b col t y := by
  let p := (mark r b col k x,mark r b col i x)
  have mem : p ∈ (history r b col y).2 := eq ▸
    (show p ∈ (history r b col x).2 from ⟨k,i,hi,hk,rfl,rfl⟩)
  obtain ⟨t,l,hl,ht,et,el⟩ := mem
  have same : l = j := apart _ _ _ hl hj (el.trans e)
  exact ⟨t,same ▸ ht,et.symm⟩

/-- The path order and the colors determine every ancestor by induction,
then determine the endpoint itself. -/
theorem history_inj (em : EM) (w : Well r) (a : Rule r col b) (apart : Apart r b col) :
    Function.Injective (history r b col) := by
  intro x y eq
  have matched : ∀ i j, b i x → b j y → mark r b col i x = mark r b col j y → i = j := by
    intro i
    induction i using (w.wf em).induction with
    | h i ih =>
      intro j hi hj e
      have left (k : K) (hk : b k i) : b k j ∧ col k i = col k j := by
        obtain ⟨t,ht,he⟩ := belowMatch apart eq hi hj e k hk
        have same : k = t := ih k (a.before hk) t (a.up em w hk hi) (a.up em w ht hj) he
        subst t
        exact ⟨ht,(a.color hk hi).trans
          ((show col k x = col k y from congrArg Prod.fst he).trans (a.color ht hj).symm)⟩
      have right (t : K) (ht : b t j) : b t i := by
        obtain ⟨k,hk,he⟩ := belowMatch apart eq.symm hj hi e.symm t ht
        have same : k = t := ih k (a.before hk) t (a.up em w hk hi) (a.up em w ht hj) he.symm
        exact same ▸ hk
      exact a.ext w (fun k => ⟨fun hk => (left k hk).1,right k⟩) (fun k hk => (left k hk).2)
  have left (i : K) (hi : b i x) : b i y ∧ col i x = col i y := by
    have mem : mark r b col i x ∈ (history r b col y).1 := by
      rw [← eq]
      exact ⟨i,hi,rfl⟩
    obtain ⟨j,hj,he⟩ := mem
    have same := matched i j hi hj he.symm
    subst j
    exact ⟨hj,congrArg Prod.fst he.symm⟩
  have right (j : K) (hj : b j y) : b j x := by
    have mem : mark r b col j y ∈ (history r b col x).1 := by
      rw [eq]
      exact ⟨j,hj,rfl⟩
    obtain ⟨i,hi,he⟩ := mem
    exact matched i j hi hj he ▸ hi
  exact a.ext w (fun i => ⟨fun hi => (left i hi).1,right i⟩) (fun i hi => (left i hi).2)

end OMA.S_mo_442311

namespace OMA.S_mo_442311

variable {K W T I A : Type} {r : K → K → Prop} {s : W → W → Prop}

def drops (v : K → T → Set W) (x y : K) : Set T := {t | ¬ v x t ⊆ v y t}

def codePath (em : EM) (w : Well r) (v : K → T → Set W) :=
  history r (branch em w (drops v)) (drops v)

theorem codePath_inj (em : EM) (w : Well r) (u : Well s) (v : K → T → Set W)
    (h : ∀ i t, init s (v i t)) (anti : ∀ i j, i ≠ j → ¬ ∀ t, v i t ⊆ v j t) :
    Function.Injective (codePath em w v) := by
  have ne (i j) (lt : r i j) : (drops v i j).Nonempty := by
    rcases em (drops v i j).Nonempty with ex|no
    · exact ex
    apply False.elim
    apply anti i j (fun eq => w.irrefl i (eq.symm ▸ lt))
    exact fun t => (em (v i t ⊆ v j t)).resolve_right (fun hn => no ⟨t,hn⟩)
  have a := makeTree em w (drops v)
  exact history_inj em w a (distinguish em w u a v h ne (fun _ _ _ h => h))

/-- Within each fixed second coordinate of the index code we have
a wellorder. Use the same explicit construction on every such part. -/
theorem allParts (em : EM) (w : Well r) (u : Well s)
    {m : I → K × Set A} (hm : Function.Injective m)
    (v : I → Shape A → Set W) (h : ∀ i t, init s (v i t))
    (anti : ∀ i j, i ≠ j → ¬ ∀ t, v i t ⊆ v j t) : Embeds I (Bound A) := by
  let slice (a : Set A) := {i : I // (m i).2 = a}
  let pos (a : Set A) (i : slice a) := (m i.val).1
  have pInj (a) : Function.Injective (pos a) := by
    intro i j eq
    exact Subtype.ext (hm (Prod.ext eq (i.property.trans j.property.symm)))
  let localV (a : Set A) (i : slice a) := v i.val
  let g (a : Set A) := codePath em (w.back (pInj a)) (localV a)
  have gi (a) : Function.Injective (g a) :=
    codePath_inj em (w.back (pInj a)) u (localV a) (fun i => h i.val)
      (fun i j neq => anti i.val j.val (fun eq => neq (Subtype.ext eq)))
  let label (i : I) := g (m i).2 ⟨i,rfl⟩
  have cast (i : I) (a : Set A) (hi : (m i).2 = a) : label i = g a ⟨i,hi⟩ := by
    subst a
    rfl
  refine ⟨fun i => ((m i).2,label i),?_⟩
  intro i j eq
  have same : (m i).2 = (m j).2 := congrArg Prod.fst eq
  have en : label i = label j := congrArg Prod.snd eq
  have equal : (⟨i,same⟩ : slice (m j).2) = ⟨j,rfl⟩ :=
    gi (m j).2 ((cast i _ same).symm.trans en)
  exact congrArg Subtype.val equal

theorem uniform (em : EM) (uc : UniqueValues) (svc : SVC A) (F : I → Type)
    (anti : ∀ i j, i ≠ j → ¬ Embeds (F i) (F j)) : Embeds I (Bound A) := by
  obtain ⟨K,⟨r,w⟩,m,hm⟩ := codeAll em uc svc I
  obtain ⟨W,⟨s,u⟩,e,he⟩ := codeAll em uc svc (Σ i, F i)
  obtain ⟨p,rp⟩ := makeRanks em uc u
  exact allParts em w u hm (measures e p) (fun i t => rp.closed (spots e i t))
    (fun i j ne bound => anti i j ne (byMeasures uc he rp i j bound))

end OMA.S_mo_442311

namespace OMA.S_mo_442311

theorem largeFamilies (em : EM) (uc : UniqueValues) {A : Type} (svc : SVC A)
    (I : Type) (big : ¬ Embeds I (Bound A)) : Trichotomy I Embeds ∧ Trichotomy I Dual := by
  have comp : Trichotomy I Embeds := by
    intro F
    rcases em (∃ i j, i ≠ j ∧ Embeds (F i) (F j)) with yes|no
    · exact yes
    exact (big (uniform em uc svc F (fun i j ne le => no ⟨i,j,ne,le⟩))).elim
  refine ⟨comp,?_⟩
  intro F
  obtain ⟨i,j,ne,le⟩ := comp F
  exact ⟨i,j,ne,toDual em uc le⟩

end OMA.S_mo_442311

open OMA.S_mo_442311

theorem OMA.solution : type_of% @OMA.S_mo_442311.main := by
  intro em uc A svc
  exact ⟨fun _ F => uniform em uc svc F,largeFamilies em uc svc,
    largeFamilies em uc svc _ (noCantor em uc _)⟩
