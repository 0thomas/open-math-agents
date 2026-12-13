import OMAReductions.R_Erdos595_erdos_595_R3_H1_R1

namespace OMA.R_Erdos595_erdos_595_R3_H1_R1_H1_R1

open SimpleGraph Relation

/-- Seek a Ramsey triple system avoiding a five-path configuration.
The sixth side a,d is the root itself. No auxiliary graph models are needed. -/
def H1 : Prop :=
  ∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (_ : Infinite I)
    (X : Type) (l h : X → I) (T : X → X → X → Prop),
    (∀ f : X → ℕ, ∃ x y z, T x y z ∧ f x = f y ∧ f x = f z) ∧
    (∀ x y z, T x y z → l x < h x ∧ h x < h z ∧
      l y = l x ∧ h y = h z ∧ l z = h x) ∧
    let link := fun (k : I) (u v : X) =>
      k ≤ h u ∧ ((∃ y, T u y v) ∨ ∃ x, T x u v)
    let R := fun (r : X) (i j : I) =>
      ∃ u, l u = i ∧ h u = j ∧ EqvGen (link j) u r
    ∀ (r : X) (b c : I), l r < b → b < c → c < h r →
      R r (l r) b → R r (l r) c →
      R r b c → R r b (h r) →
      R r c (h r) → False

/-- Components merge as the threshold falls. -/
def H2 : Prop :=
  ∀ (I X : Type) [LinearOrder I] (L : I → X → X → Prop),
    (∀ i j, i ≤ j → ∀ x y, L j x y → L i x y) →
    ∀ (i j : I), i ≤ j → ∀ u v, EqvGen (L j) u v → EqvGen (L i) u v

theorem lowering : H2 := by
  intro I X _ L mono i j le u v p
  induction p with
  | rel x y e => exact .rel x y (mono i j le x y e)
  | refl x => exact .refl x
  | symm x y _ ih => exact .symm x y ih
  | trans x y z _ _ a b => exact .trans x y z a b

theorem main : H1 → H2 → OMA.R_Erdos595_erdos_595_R3_H1_R1.H1 := by
  classical
  rintro ⟨I,ord,wf,inf,X,l,h,T,hard,shape,avoid⟩ lower
  let : LinearOrder I := ord
  refine ⟨I,ord,wf,inf,X,l,h,T,hard,shape,?_⟩
  intro S
  let P (i : I) := ∃ w ∈ S, i = l w ∨ i = h w
  let L := fun (k : I) (u v : X) =>
    k ≤ h u ∧ ((∃ y, T u y v) ∨ ∃ x, T x u v)
  let R := fun (r : X) (i j : I) =>
    ∃ u, l u = i ∧ h u = j ∧ EqvGen (L j) u r
  have mono (i j : I) (le : i ≤ j) (x y : X) (e : L j x y) : L i x y :=
    ⟨le.trans e.1,e.2⟩
  let E (r : X) (i j : I) := i < j ∧ R r i j
  let G (r : X) : SimpleGraph I := {
    Adj i j := P i ∧ P j ∧ (E r i j ∨ E r j i)
    symm := ⟨fun _ _ e => ⟨e.2.1,e.1,e.2.2.symm⟩⟩
    loopless := ⟨fun i e => by
      rcases e.2.2 with a | a <;> exact lt_irrefl i a.1⟩ }
  have move (u v : X) (k : I) (p : EqvGen (L k) u v)
      (i j : I) (le : j ≤ k) (e : R u i j) : R v i j := by
    obtain ⟨w,a,b,q⟩ := e
    exact ⟨w,a,b,.trans _ _ _ q (lower I X L mono j k le u v p)⟩
  have agree (u v : X) (p : L (h u) u v) (i : I) (a : i ≤ h u)
      (j : I) (b : j ≤ h u) : (G u).Adj i j ↔ (G v).Adj i j := by
    have q : EqvGen (L (h u)) u v := .rel _ _ p
    have aux (s t : I) (le : t ≤ h u) : E u s t ↔ E v s t :=
      and_congr_right fun _ => ⟨move u v _ q s t le,move v u _ (.symm _ _ q) s t le⟩
    exact and_congr_right fun _ => and_congr_right fun _ => or_congr (aux i j b) (aux j i a)
  refine ⟨G,?_,?_⟩
  · intro r _
    refine ⟨?_,fun _ _ e => ⟨e.1,e.2.1⟩⟩
    intro s cl
    let v := s.orderEmbOfFin cl.card_eq
    have side (i j : Fin 4) (lt : i < j) : R r (v i) (v j) := by
      have ab := v.strictMono lt
      have e : (G r).Adj (v i) (v j) := cl.isClique
        (s.orderEmbOfFin_mem _ i) (s.orderEmbOfFin_mem _ j) ab.ne
      exact (e.2.2.resolve_right fun f => ab.asymm f.1).2
    obtain ⟨u,a,d,p⟩ := side 0 3 (by decide)
    have reroot (i j : Fin 4) (lt : i < j) : R u (v i) (v j) :=
      move r u _ (.symm _ _ p) _ _ (v.monotone (show j ≤ 3 by omega)) (side i j lt)
    apply avoid u (v 1) (v 2)
    · rw [a]; exact v.strictMono (by decide)
    · exact v.strictMono (by decide)
    · rw [d]; exact v.strictMono (by decide)
    · rw [a]; exact reroot 0 1 (by decide)
    · rw [a]; exact reroot 0 2 (by decide)
    · exact reroot 1 2 (by decide)
    · rw [d]; exact reroot 1 3 (by decide)
    · rw [d]; exact reroot 2 3 (by decide)
  · intro x hx y _ z hz t
    obtain ⟨ab,bc,ly,hy,lz⟩ := shape x y z t
    have px : L (h x) x z := ⟨le_rfl,.inl ⟨y,t⟩⟩
    have py : L (h y) y z := ⟨le_rfl,.inr ⟨x,t⟩⟩
    have A : P (l x) := ⟨x,hx,.inl rfl⟩
    have B : P (h x) := ⟨x,hx,.inr rfl⟩
    have C : P (h z) := ⟨z,hz,.inr rfl⟩
    refine ⟨⟨A,B,.inl ⟨ab,x,rfl,rfl,.rel _ _ px⟩⟩,
      ⟨A,C,.inl ⟨ab.trans bc,y,ly,hy,?_⟩⟩,
      ⟨B,C,.inl ⟨bc,z,lz,rfl,.refl _⟩⟩,agree x z px,agree y z py⟩
    rw [← hy]
    exact .rel _ _ py

end OMA.R_Erdos595_erdos_595_R3_H1_R1_H1_R1
