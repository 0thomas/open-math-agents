import OMAReductions.R_Erdos640_erdos_640_R1_H1_R1

open SimpleGraph
namespace OMA.R_Erdos640_erdos_640_R1_H1_R1_H2_R1

/-- Finite packing lemma. The uncovered part contains no further eligible block.
Choose a disjoint family of maximum cardinality. -/
def H1 : Prop :=
  ∀ (V : Type) (_ : Finite V) (U : Set V) (P : Set V → Prop), (∀ S, P S → S.Nonempty) →
    ∃ B : Set (Set V), (∀ S ∈ B, S ⊆ U ∧ P S) ∧
      B.Pairwise Disjoint ∧ ∀ S ⊆ U \ ⋃₀ B, ¬ P S

/-- On disjoint paths of span chromatic number exactly k, bound the colours
needed for edges BETWEEN paths only, assuming no richer path in their union. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ a : ℕ, ∃ b : ℕ,
    ∀ (V : Type) (_ : Finite V) (G : SimpleGraph V) (B : Set (Set V)),
    B.Pairwise Disjoint →
    (∀ S ∈ B, (∃ u v, ∃ p : G.Walk u v, p.IsPath ∧ S = {x | x ∈ p.support} ∧
      (k : ℕ∞) ≤ (G.induce S).chromaticNumber) ∧ (G.induce S).Colorable k) →
    (∀ v ∈ ⋃₀ B, (G.induce (⋃₀ B ∩ G.neighborSet v)).chromaticNumber ≤ a) →
    (∀ S ⊆ ⋃₀ B, ¬ (∃ u v, ∃ p : G.Walk u v, p.IsPath ∧ S = {x | x ∈ p.support} ∧
      ((k+1 : ℕ) : ℕ∞) ≤ (G.induce S).chromaticNumber)) →
    ∃ f : V → Fin b, ∀ S T : B, ∀ x ∈ S.val, ∀ y ∈ T.val,
      G.Adj x y → f x = f y → S = T

theorem glue {V : Type} (G : SimpleGraph V) (U : Set V) (B : Set (Set V))
    (k b n : ℕ) (hc : ∀ S ∈ B, (G.induce S).Colorable k)
    (hr : (G.induce (U \ ⋃₀ B)).Colorable n)
    (f : V → Fin b) (hf : ∀ S T : B, ∀ x ∈ S.val, ∀ y ∈ T.val,
      G.Adj x y → f x = f y → S = T) :
    (G.induce U).Colorable (b*k+n) := by
  classical
  let C (S : B) := (hc S.val S.property).some
  let R := hr.some
  have pick : ∀ x : ↥(⋃₀ B), ∃ S : B, x.val ∈ S.val := by
    intro x
    obtain ⟨S,hS,hx⟩ := Set.mem_sUnion.mp x.property
    exact ⟨⟨S,hS⟩, hx⟩
  choose s hs using pick
  let col (x : ↥U) : (Fin b × Fin k) ⊕ Fin n :=
    if h : x.val ∈ ⋃₀ B then
      Sum.inl (f x.val, C (s ⟨x.val,h⟩) ⟨x.val, hs ⟨x.val,h⟩⟩)
    else Sum.inr (R ⟨x.val,x.property,h⟩)
  have diff (S T : B) (x y : V) (hx : x ∈ S.val) (hy : y ∈ T.val)
      (h : G.Adj x y) (e : f x = f y) :
      C S ⟨x,hx⟩ ≠ C T ⟨y,hy⟩ := by
    have := hf S T x hx y hy h e
    subst T
    exact (C S).valid h
  let D : (G.induce U).Coloring ((Fin b × Fin k) ⊕ Fin n) :=
    Coloring.mk col (by
      intro x y h e
      unfold col at e
      split at e <;> split at e <;> simp only [Sum.inl.injEq, Sum.inr.injEq,
        Prod.mk.injEq, reduceCtorEq] at e
      · exact diff _ _ _ _ _ _ h e.1 e.2
      · rename_i hx hy
        exact R.valid (show (G.induce (U \ ⋃₀ B)).Adj ⟨x.val,x.property,hx⟩ ⟨y.val,y.property,hy⟩ from h) e)
  simpa using D.colorable

theorem main : H1 → H2 → OMA.R_Erdos640_erdos_640_R1_H1_R1.H2 := by
  classical
  intro pack interact k hk a
  have aux : ∀ j : ℕ, 2 ≤ j → ∃ n : ℕ,
      ∀ (V : Type) (_ : Finite V) (G : SimpleGraph V) (U : Set V),
      (∀ v ∈ U, (G.induce (U ∩ G.neighborSet v)).chromaticNumber ≤ a) →
      (∀ S ⊆ U, ¬ (∃ u v, ∃ p : G.Walk u v, p.IsPath ∧ S = {x | x ∈ p.support} ∧
      (j : ℕ∞) ≤ (G.induce S).chromaticNumber)) → (G.induce U).Colorable n := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      refine ⟨1, fun V _ G U _ avoid => ?_⟩
      have empty : G.induce U = ⊥ := by
        ext x y
        simp only [bot_adj, iff_false]
        intro h
        have e : G.Adj x.val y.val := h
        apply avoid {z | z ∈ e.toWalk.support}
        · simp [Adj.toWalk, Set.subset_def]
        · exact ⟨_, _, e.toWalk, Walk.IsPath.of_adj e, rfl,
            two_le_chromaticNumber_of_adj (u := ⟨x.val, by simp⟩)
              (v := ⟨y.val, by simp⟩) (by simpa using e)⟩
      rw [empty]
      exact ⟨Coloring.mk (fun _ => 0) (by simp)⟩
    | succ j hj ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨b, hb⟩ := interact j hj a
      refine ⟨b*j+n, fun V fin G U loc avoid => ?_⟩
      obtain ⟨B, good, disj, rest⟩ := pack V fin U (fun S =>
        ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧ S = {x | x ∈ p.support} ∧
          (j : ℕ∞) ≤ (G.induce S).chromaticNumber) (by
        rintro S ⟨u,v,p,_,rfl,_⟩
        exact ⟨u,p.start_mem_support⟩)
      have sub : ⋃₀ B ⊆ U := Set.sUnion_subset fun S h => (good S h).1
      have inherit (W : Set V) (hw : W ⊆ U) (v : V) (hv : v ∈ W) :
          (G.induce (W ∩ G.neighborSet v)).chromaticNumber ≤ a :=
        (chromaticNumber_mono_of_hom
          (induceHomOfLE G (Set.inter_subset_inter hw (Set.Subset.refl (G.neighborSet v)))).toHom).trans
            (loc v (hw hv))
      have hc : ∀ S ∈ B, (G.induce S).Colorable j := by
        intro S hS
        apply chromaticNumber_le_iff_colorable.mp
        apply Order.le_of_lt_add_one
        by_contra! h
        obtain ⟨hu, u, v, p, hp, he, -⟩ := good S hS
        exact avoid S hu ⟨u,v,p,hp,he,by simpa using h⟩
      obtain ⟨f,hf⟩ := hb V fin G B disj (fun S h => ⟨(good S h).2,hc S h⟩)
        (inherit _ sub) (fun S h => avoid S (h.trans sub))
      exact glue G U B j b n hc (hn V fin G _ (inherit _ Set.diff_subset) rest) f hf
  obtain ⟨n,hn⟩ := aux k (by omega)
  refine ⟨0,n+1,fun V fin G U _ high loc => ?_⟩
  by_contra no
  have h := hn V fin G U loc (by
    rintro S _ ⟨u,v,p,hp,rfl,hχ⟩
    exact no ⟨u,v,p,hp,hχ⟩)
  have bad := high.trans h.chromaticNumber_le
  norm_cast at bad
  omega

end OMA.R_Erdos640_erdos_640_R1_H1_R1_H2_R1
