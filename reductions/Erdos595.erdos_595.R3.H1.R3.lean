import OMAReductions.R_Erdos595_erdos_595_R3

namespace OMA.R_Erdos595_erdos_595_R3_H1_R3

open SimpleGraph Cardinal

/-- Allow four-cliques, provided one can mark a face of each with at most
continuum many neighbouring edges per edge. Unmarked triangles are unrestricted. -/
def H1 : Prop :=
  ∃ (V : Type) (_ : LinearOrder V) (_ : Infinite V) (G : SimpleGraph V)
    (T : V → V → V → Prop),
    ¬ Erdos595.IsCountableUnionOfTriangleFree G ∧
    (∀ p, ∃ step : (ℕ → Bool) → V × V, ∀ q, (∃ a b c, T a b c ∧
      p ∈ ({(a,b),(a,c),(b,c)} : Set (V × V)) ∧
      q ∈ ({(a,b),(a,c),(b,c)} : Set (V × V))) → q ∈ Set.range step) ∧
    ∀ x : Fin 4 → V, (∀ i j, i ≠ j → G.Adj (x i) (x j)) →
      ∃ a b c, a < b ∧ b < c ∧ T a b c ∧
        a ∈ Set.range x ∧ b ∈ Set.range x ∧ c ∈ Set.range x

/-- A locally small system of triples admits countably many edge colours
breaking all its marked triangles. -/
def H2 : Prop :=
  ∀ (V : Type) (T : V → V → V → Prop),
    (∀ p, ∃ step : (ℕ → Bool) → V × V, ∀ q, (∃ a b c, T a b c ∧
      p ∈ ({(a,b),(a,c),(b,c)} : Set (V × V)) ∧
      q ∈ ({(a,b),(a,c),(b,c)} : Set (V × V))) → q ∈ Set.range step) →
    ∃ d : V → V → ℕ, ∀ a b c, a ≠ b → a ≠ c → b ≠ c → T a b c →
      d a b = d a c → d a b ≠ d b c

theorem local_colouring : H2 := by
  classical
  intro V T small
  choose step cover using small
  let link (p q : V × V) : Prop := ∃ a b c, T a b c ∧
    p ∈ ({(a,b),(a,c),(b,c)} : Set (V × V)) ∧
    q ∈ ({(a,b),(a,c),(b,c)} : Set (V × V))
  let C (p : V × V) := {q | Relation.ReflTransGen (link) p q}
  have same {p q : V × V} (h : link p q) : C p = C q := by
    obtain ⟨a,b,c,t,hp,hq⟩ := h
    have f : link p q := ⟨a,b,c,t,hp,hq⟩
    have g : link q p := ⟨a,b,c,t,hq,hp⟩
    exact Set.ext fun _ => ⟨fun w => Relation.ReflTransGen.head g w,
      fun w => Relation.ReflTransGen.head f w⟩
  have enc : Nonempty ((List (ℕ → Bool) × Bool) ↪ (ℕ → Bool)) := by
    change #(List (ℕ → Bool) × Bool) ≤ #(ℕ → Bool)
    rw [mk_prod, mk_list_eq_mk]
    simp [mk_arrow]
  obtain ⟨e⟩ := enc
  let ends (S : Set (V × V)) := {v | ∃ p ∈ S, p.1 = v ∨ p.2 = v}
  have codes (S : Set (V × V)) : ∃ f : V → (ℕ → Bool), (∃ p, S = C p) → Set.InjOn f (ends S) := by
    by_cases h : ∃ p, S = C p
    · obtain ⟨p,rfl⟩ := h
      let run (w : List (ℕ → Bool)) := w.foldl step p
      have paths (q : V × V) (hq : q ∈ C p) : ∃ w, run w = q := by
        induction hq with
        | refl => exact ⟨[],rfl⟩
        | @tail b c _ edge ih =>
          obtain ⟨w,hw⟩ := ih
          obtain ⟨i,hi⟩ := cover b c edge
          exact ⟨w ++ [i], by rw [show run (w ++ [i]) = step (run w) i by
            simp [run,List.foldl_append], hw, hi]⟩
      let read (z : List (ℕ → Bool) × Bool) := if z.2 then (run z.1).1 else (run z.1).2
      have reps (v : V) : ∃ z, v ∈ ends (C p) → read z = v := by
        by_cases hv : v ∈ ends (C p)
        · obtain ⟨q,hq,hv⟩ := hv
          obtain ⟨w,rfl⟩ := paths q hq
          rcases hv with h1 | h2
          · exact ⟨(w,true),fun _ => h1⟩
          · exact ⟨(w,false),fun _ => h2⟩
        exact ⟨([],true),fun m => (hv m).elim⟩
      choose rep ok using reps
      exact ⟨fun v => e (rep v),fun _ x hx y hy eq =>
        (ok x hx).symm.trans ((congrArg read (e.injective eq)).trans (ok y hy))⟩
    exact ⟨fun _ _ => false,fun ex => (h ex).elim⟩
  choose code inj using codes
  let cut (x y : (ℕ → Bool)) := if h : ∃ n, x n ≠ y n then h.choose else 0
  have sep {x y : (ℕ → Bool)} (ne : x ≠ y) : x (cut x y) ≠ y (cut x y) := by
    have h : ∃ n, x n ≠ y n := by
      by_contra! eq
      exact ne (funext eq)
    simpa [cut,h] using h.choose_spec
  refine ⟨fun x y => cut (code (C (x,y)) x) (code (C (x,y)) y),?_⟩
  intro a b c ab ac bc t
  have u : C (a,c) = C (a,b) := same ⟨a,b,c,t,by simp,by simp⟩
  have v : C (b,c) = C (a,b) := same ⟨a,b,c,t,by simp,by simp⟩
  dsimp only
  rw [u,v]
  have ha : a ∈ ends (C (a,b)) := ⟨(a,b),Relation.ReflTransGen.refl,Or.inl rfl⟩
  have hb : b ∈ ends (C (a,b)) := ⟨(a,b),Relation.ReflTransGen.refl,Or.inr rfl⟩
  have hc : c ∈ ends (C (a,b)) := by
    rw [← u]
    exact ⟨(a,c),Relation.ReflTransGen.refl,Or.inr rfl⟩
  have i := inj (C (a,b)) ⟨_,rfl⟩
  have x := sep (fun h => ab (i ha hb h))
  have y := sep (fun h => ac (i ha hc h))
  have z := sep (fun h => bc (i hb hc h))
  intro h k
  rw [← h] at y
  rw [← k] at z
  have impossible (l m n : Bool) : l ≠ m → l ≠ n → m ≠ n → False := by
    cases l <;> cases m <;> cases n <;> decide
  exact impossible _ _ _ x y z

theorem main : H1 → H2 → OMA.R_Erdos595_erdos_595_R3.H1 := by
  classical
  rintro ⟨V,ord,inf,G,T,bad,small,hit⟩ colour
  letI : LinearOrder V := ord
  letI : Infinite V := inf
  obtain ⟨d,ok⟩ := colour V T small
  let L (n : ℕ) : SimpleGraph V := {
    Adj a b := G.Adj a b ∧ d (min a b) (max a b) = n
    symm := ⟨fun a b h => ⟨h.1.symm,by simpa only [min_comm b a,max_comm b a] using h.2⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have free (n : ℕ) : (L n).CliqueFree 4 := by
    by_contra h
    obtain ⟨g⟩ := (not_cliqueFree_iff_top_isContained 4).mp h
    obtain ⟨a,b,c,ab,bc,t,ha,hb,hc⟩ := hit (fun i => g i)
      (fun i j ne => (g.toHom.map_rel ne).1)
    have edge {x y : V} (xy : x < y) (hx : x ∈ Set.range (fun i => g i))
        (hy : y ∈ Set.range (fun i => g i)) : d x y = n := by
      obtain ⟨i,rfl⟩ := hx
      obtain ⟨j,rfl⟩ := hy
      have ne : i ≠ j := fun eq => xy.ne (congrArg _ eq)
      have adj : (L n).Adj (g i) (g j) := g.toHom.map_rel ne
      simpa only [min_eq_left xy.le,max_eq_right xy.le] using adj.2
    exact ok a b c ab.ne (ab.trans bc).ne bc.ne t
      ((edge ab ha hb).trans (edge (ab.trans bc) ha hc).symm)
      ((edge ab ha hb).trans (edge bc hb hc).symm)
  by_contra fail
  have good (n : ℕ) : Erdos595.IsCountableUnionOfTriangleFree (L n) :=
    by_contra fun h => fail (OMA.R_Erdos595_erdos_595_R3.from_fixed_witness (L n) (free n) h)
  unfold Erdos595.IsCountableUnionOfTriangleFree at good
  choose F hf eq using good
  apply bad
  refine ⟨fun k => F k.unpair.1 k.unpair.2,fun k => hf _ _,?_⟩
  ext x y
  rw [iSup_adj]
  constructor
  · intro h
    let n := d (min x y) (max x y)
    have adj : (L n).Adj x y := ⟨h,rfl⟩
    rw [eq n,iSup_adj] at adj
    obtain ⟨m,hm⟩ := adj
    exact ⟨Nat.pair n m,by simpa using hm⟩
  · rintro ⟨k,h⟩
    have adj : (L k.unpair.1).Adj x y := by
      rw [eq,iSup_adj]
      exact ⟨_,h⟩
    exact adj.1

end OMA.R_Erdos595_erdos_595_R3_H1_R3
