import OMAStatements.S_mo_249885

/-!
# The obstruction for dense-set filters
Credit: @Cameron-Lyons

Local decisions can be compared by the first test deciding a side.
In the absence of an eventual-complement colouring, a bounded refinement
must therefore exist. Apply this twice, first to a layer index and then
to a code for the resulting countable piece.
-/

namespace OMA.S_mo_249885

variable {X : Type} {B : ℕ → Pred X} {U : Family X}

/-- Adjoin an arbitrary set S whose intersections with filter members
meet every test. Nonemptiness also ensures that S itself meets every test. -/
lemma adjoin (u : Ultra B U) (S : Pred X)
    (h : ∀ A, U A → ∀ i, ∃ x, A x ∧ S x ∧ B i x) : U S := by
  let V : Family X := fun D => ∃ A, U A ∧ ∀ x, A x → S x → D x
  obtain ⟨A,ha⟩ := u.1.inhabited
  have vs : V S := ⟨A,ha,fun _ _ hx => hx⟩
  have hv : PosetFilter B V := by
    refine ⟨⟨S,vs⟩,?_,?_,?_⟩
    · rintro D ⟨F,hf,d⟩ i
      obtain ⟨x,hx,sx,bx⟩ := h F hf i
      exact ⟨x,d x hx sx,bx⟩
    · rintro D E ⟨F,hf,d⟩ _ sub
      exact ⟨F,hf,fun x hx sx => sub x (d x hx sx)⟩
    · rintro D E ⟨F,hf,d⟩ ⟨G,hg,e⟩
      obtain ⟨H,hh,hf',hg'⟩ := u.1.directed _ _ hf hg
      exact ⟨fun x => D x ∧ E x, ⟨H,hh,fun x hx sx =>
        ⟨d x (hf' x hx) sx, e x (hg' x hx) sx⟩⟩,fun _ x => x.1,fun _ x => x.2⟩
  exact u.2 V hv (fun D hd => ⟨D,hd,fun _ hx _ => hx⟩) S vs

def Region (U : Family X) (B : ℕ → Pred X) (F : Pred X) (i j : ℕ)
    (G : Pred X) : Prop :=
  U G ∧ ∀ x, G x → B j x → F x ∧ B i x

def BoundedPart (B : ℕ → Pred X) (U : Family X)
    (r : X → ℕ) (F : Pred X) (i : ℕ) : Prop :=
  ∃ (n j : ℕ) (G : Pred X), U G ∧
    ∀ x, G x → B j x → F x ∧ B i x ∧ r x < n

/-- A local decision, ignoring an initial segment of the natural numbers. -/
def Local (B : ℕ → Pred X) (U : Family X) (r : X → ℕ)
    (F : Pred X) (i : ℕ) (a : Pred ℕ) (j : ℕ) : Prop :=
  ∃ (G : Pred X) (N : ℕ), Region U B F i j G ∧
    ∀ x, G x → B j x → N ≤ r x → a (r x)

def neg (a : Pred ℕ) : Pred ℕ := fun k => ¬ a k

variable {F : Pred X} {r : X → ℕ} {i : ℕ}

lemma localDecision (em : ∀ p : Prop, p ∨ ¬ p) (u : Ultra B U)
    (hf : U F) (r : X → ℕ) (i : ℕ) (a : Pred ℕ) :
    ∃ j, Local B U r F i a j ∨ Local B U r F i (neg a) j := by
  let S : Pred X := fun x => B i x → a (r x)
  rcases em (∃ G, U G ∧ ∃ j, ∀ x, G x → B j x → ¬ S x) with h|no
  · obtain ⟨G,hg,j,out⟩ := h
    obtain ⟨H,hh,sub,sub'⟩ := u.1.directed F G hf hg
    refine ⟨j,Or.inr ⟨H,0,⟨hh,?_⟩,?_⟩⟩
    · intro x hx bx
      refine ⟨sub x hx,?_⟩
      rcases em (B i x) with yes|bad
      · exact yes
      · exact (out x (sub' x hx) bx (fun hix => (bad hix).elim)).elim
    · exact fun x hx bx _ ha => out x (sub' x hx) bx (fun _ => ha)
  · have hs : U S := by
      apply adjoin u
      intro G hg j
      rcases em (∃ x, G x ∧ S x ∧ B j x) with h|bad
      · exact h
      · exact (no ⟨G,hg,j,fun x hx bx sx => bad ⟨x,hx,sx,bx⟩⟩).elim
    obtain ⟨H,hh,sub,sub'⟩ := u.1.directed F S hf hs
    exact ⟨i, Or.inl ⟨H,0,⟨hh,fun x hx bx => ⟨sub x hx,bx⟩⟩,
      fun x hx bx _ => sub' x hx bx⟩⟩

lemma incompatible (u : Ultra B U) (unb : ¬ BoundedPart B U r F i)
    {a : Pred ℕ} {j : ℕ} (h : Local B U r F i a j) (g : Local B U r F i (neg a) j) :
    False := by
  obtain ⟨G,N,⟨hg,reg⟩,pos⟩ := h
  obtain ⟨H,M,⟨hh,_⟩,minus⟩ := g
  obtain ⟨D,hd,sg,sh⟩ := u.1.directed G H hg hh
  apply unb
  refine ⟨max N M,j,D,hd,?_⟩
  intro x dx bx
  obtain ⟨fx,bi⟩ := reg x (sg x dx) bx
  refine ⟨fx,bi,?_⟩
  rcases Nat.lt_or_ge (r x) (max N M) with lt|ge
  · exact lt
  · exact (minus x (sh x dx) bx (Nat.le_trans (Nat.le_max_right _ _) ge)
      (pos x (sg x dx) bx (Nat.le_trans (Nat.le_max_left _ _) ge))).elim

lemma transfer {a b : Pred ℕ} {j : ℕ} {N : ℕ} (hab : ∀ k, N ≤ k → (a k ↔ b k)) :
    Local B U r F i a j ↔ Local B U r F i b j := by
  constructor
  · rintro ⟨G,M,g,h⟩
    refine ⟨G,max N M,g,?_⟩
    intro x gx bx ge
    exact (hab _ (Nat.le_trans (Nat.le_max_left _ _) ge)).mp
      (h x gx bx (Nat.le_trans (Nat.le_max_right _ _) ge))
  · rintro ⟨G,M,g,h⟩
    refine ⟨G,max N M,g,?_⟩
    intro x gx bx ge
    exact (hab _ (Nat.le_trans (Nat.le_max_left _ _) ge)).mpr
      (h x gx bx (Nat.le_trans (Nat.le_max_right _ _) ge))

end OMA.S_mo_249885

namespace OMA.S_mo_249885

/-- Compare the earliest positive and negative decisions. -/
def Wins (H K : Pred ℕ) : Prop := ∃ j, H j ∧ ∀ k, K k → j < k

lemma least (em : ∀ p : Prop, p ∨ ¬ p) (H : Pred ℕ) (n : ℕ) (h : H n) :
    ∃ m, H m ∧ ∀ j, H j → m ≤ j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases em (∃ j, j < n ∧ H j) with smaller|no
    · obtain ⟨j,lt,hj⟩ := smaller
      exact ih j lt hj
    · refine ⟨n,h,?_⟩
      intro j hj
      rcases Nat.lt_or_ge j n with lt|ge
      · exact (no ⟨j,lt,hj⟩).elim
      · exact ge

lemma winner (em : ∀ p : Prop, p ∨ ¬ p) {H K : Pred ℕ}
    (hit : ∃ j, H j ∨ K j) (apart : ∀ j, H j → K j → False) :
    Wins H K ↔ ¬ Wins K H := by
  constructor
  · rintro ⟨i,hi,h⟩ ⟨j,kj,k⟩
    exact (Nat.lt_asymm (h j kj) (k i hi))
  · intro no
    obtain ⟨n,hn⟩ := hit
    obtain ⟨m, hm, minm⟩ := least em (fun j => H j ∨ K j) n hn
    rcases hm with h|k
    · refine ⟨m,h,?_⟩
      intro j kj
      exact Nat.lt_of_le_of_ne (minm j (Or.inr kj)) (fun eq => apart m h (eq.symm ▸ kj))
    · apply False.elim
      apply no
      refine ⟨m,k,?_⟩
      intro j hj
      exact Nat.lt_of_le_of_ne (minm j (Or.inl hj)) (fun eq => apart m (eq.symm ▸ hj) k)

lemma congrWins {H K H' K' : Pred ℕ} (h : ∀ j, H j ↔ H' j)
    (k : ∀ j, K j ↔ K' j) : Wins H K ↔ Wins H' K' := by
  constructor
  · rintro ⟨i,hi,hk⟩
    exact ⟨i,(h i).mp hi,fun j hj => hk j ((k j).mpr hj)⟩
  · rintro ⟨i,hi,hk⟩
    exact ⟨i,(h i).mpr hi,fun j hj => hk j ((k j).mp hj)⟩

variable {X : Type} {B : ℕ → Pred X} {U : Family X}

lemma getBounds (em : ∀ p : Prop, p ∨ ¬ p) (u : Ultra B U) (no : ¬ Colouring) :
    LocalBounds B U := by
  intro r F hf i
  rcases em (BoundedPart B U r F i) with yes|unb
  · exact yes
  apply False.elim
  apply no
  let H := Local B U r F i
  refine ⟨fun a => Wins (H a) (H (neg a)), ?_⟩
  rintro a b ⟨N,op⟩
  have op' : ∀ k, N ≤ k → (neg a k ↔ b k) := by
    intro k hk
    constructor
    · intro na
      rcases em (b k) with hb|nb
      · exact hb
      · exact (na ((op k hk).mpr nb)).elim
    · exact fun hb ha => (op k hk).mp ha hb
  have left : ∀ j, H a j ↔ H (neg b) j := fun _ => transfer op
  have right : ∀ j, H (neg a) j ↔ H b j := fun _ => transfer op'
  exact (congrWins left right).trans
    (winner em (show ∃ j, H (neg b) j ∨ H b j from by
      obtain ⟨j,hj⟩ := localDecision em u hf r i b
      exact ⟨j,hj.symm⟩) (fun _ hn hp => incompatible u unb hp hn))

/-- By repeatedly removing points from the test, every map that is injective
on a dense trace there must take unbounded values on that trace. -/
lemma escape (em : ∀ p : Prop, p ∨ ¬ p) (tests : Tests B)
    {F : Pred X} (e : X → ℕ) (i : ℕ)
    (inj : ∀ x y, F x → B i x → F y → B i y → e x = e y → x = y)
    (n : ℕ) : ∃ j, Sub (B j) (B i) ∧ ∀ x, F x → B j x → n ≤ e x := by
  induction n with
  | zero => exact ⟨i,fun _ h => h,fun x _ _ => Nat.zero_le (e x)⟩
  | succ n ih =>
    obtain ⟨j,sub,ge⟩ := ih
    rcases em (∃ y, F y ∧ B j y ∧ e y = n) with found|none
    · obtain ⟨y,fy,byj,eq⟩ := found
      obtain ⟨k,sub',avoid⟩ := tests.2 j y
      refine ⟨k,fun x hx => sub x (sub' x hx),?_⟩
      intro x fx bx
      have jx := sub' x bx
      apply Nat.lt_of_le_of_ne (ge x fx jx)
      intro same
      have yx := inj y x fy (sub y byj) fx (sub x jx) (eq.trans same)
      exact avoid (yx.symm ▸ bx)
    · refine ⟨j,sub,?_⟩
      intro x fx bx
      exact Nat.lt_of_le_of_ne (ge x fx bx) (fun eq => none ⟨x,fx,bx,eq.symm⟩)

lemma layeredColour (em : ∀ p : Prop, p ∨ ¬ p) (u : Ultra B U)
    (tests : Tests B) (layers : Layered X) : Colouring := by
  rcases em Colouring with yes|no
  · exact yes
  have bound := getBounds em u no
  obtain ⟨r,code⟩ := layers
  obtain ⟨F,hf⟩ := u.1.inhabited
  obtain ⟨N,j,G,hg,g⟩ := bound r F hf 0
  obtain ⟨e,inj⟩ := code N
  obtain ⟨M,k,H,hh,h⟩ := bound e G hg j
  have dense := u.1.members H hh
  have small : ∀ x, H x → B k x → r x < N :=
    fun x hx bx => (g x (h x hx bx).1 (h x hx bx).2.1).2.2
  obtain ⟨m,sub,large⟩ := escape em tests (F := H) e k
    (fun x y hx bx hy byk => inj x y (small x hx bx) (small y hy byk)) M
  obtain ⟨x,hx,bx⟩ := dense m
  exact (Nat.not_lt.mpr (large x hx bx) (h x hx (sub x bx)).2.2).elim

end OMA.S_mo_249885

open OMA.S_mo_249885

theorem OMA.solution : type_of% @OMA.S_mo_249885.main := by
  intro em X B U u
  exact ⟨getBounds em u, layeredColour em u⟩
