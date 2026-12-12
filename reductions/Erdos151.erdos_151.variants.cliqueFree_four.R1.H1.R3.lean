import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R1

/-!
Minimize the edge set while keeping the number of vertices fixed. Call a set
safe if each of its internal edges has a common neighbor and all such neighbors
are outside the set. A safe set contains no big maximal clique.

Deleting one edge gives a witness of Ramsey size in which every triangle uses
the deleted edge. Deleting a whole side of a bipartite component of a link
gives a contradiction, since the edges to the opposite side become maximal.
-/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R3

/-- Ramsey comparison when a triangle-free graph covers the edges
lying in no triangle and at least one edge of every triangle. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G F : SimpleGraph (Fin n)), F.CliqueFree 3 →
    (∀ x y, G.Adj x y → ¬ F.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    (∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
      F.Adj x y ∨ F.Adj x z ∨ F.Adj y z) →
    ∃ S : Finset (Fin n), S.card = Erdos151.H n ∧
      ∀ x ∈ S, ∀ y ∈ S, G.Adj x y →
        (∃ z, G.Adj x z ∧ G.Adj y z) ∧ ∀ z ∈ S, G.Adj x z → ¬ G.Adj y z

/-- The remaining graphs have no triangle-free cover. In each link, any
independent set of nonisolated vertices has a two-step walk leaving the set
at its second step. Each edge has a witness of size H n in which all other
edges have external common neighbors and every triangle uses that edge. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (¬ ∃ F : SimpleGraph (Fin n), F.CliqueFree 3 ∧
      (∀ x y, G.Adj x y → ¬ F.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) ∧
      (∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
        F.Adj x y ∨ F.Adj x z ∨ F.Adj y z)) →
    (∀ (v : Fin n) (D : Finset (Fin n)), D.Nonempty →
      G.IsIndepSet (D : Set (Fin n)) →
      (∀ x ∈ D, G.Adj v x ∧ ∃ y, G.Adj v y ∧ G.Adj x y) →
      ∃ x ∈ D, ∃ y, G.Adj v y ∧ G.Adj x y ∧ ∃ z ∉ D, G.Adj v z ∧ G.Adj y z) →
    (∀ x y, G.Adj x y → ∃ S : Finset (Fin n), S.card = Erdos151.H n ∧
      x ∈ S ∧ y ∈ S ∧
      ((∃ z, G.Adj x z ∧ G.Adj y z) → ∃ z ∈ S, G.Adj x z ∧ G.Adj y z) ∧
      ∀ u ∈ S, ∀ w ∈ S, G.Adj u w → s(u,w) ≠ s(x,y) →
        (∃ z ∉ S, G.Adj u z ∧ G.Adj w z) ∧
        ∀ z ∈ S, G.Adj u z → G.Adj w z → s(u,z) = s(x,y) ∨ s(w,z) = s(x,y)) →
    ∃ S : Finset (Fin n), S.card = Erdos151.H n ∧
      ∀ x ∈ S, ∀ y ∈ S, G.Adj x y →
        (∃ z, G.Adj x z ∧ G.Adj y z) ∧ ∀ z ∈ S, G.Adj x z → ¬ G.Adj y z

section Proof

/-- The Ramsey subgoal follows by taking an independent set in the cover. -/
theorem cover_comparison : H1 := by
  intro n G F hF he ht
  let sizes : Set ℕ :=
    {k | ∀ L : SimpleGraph (Fin n), L.CliqueFree 3 → ∃ S, L.IsNIndepSet k S}
  have hne : sizes.Nonempty := by
    refine ⟨0, fun L _ => ⟨∅, ?_⟩⟩
    simp [SimpleGraph.isNIndepSet_iff]
  have hfin : sizes.Finite := by
    refine (Set.finite_Iic n).subset ?_
    intro k hk
    obtain ⟨S,hS⟩ := hk F hF
    simpa [hS.card_eq] using Finset.card_le_univ S
  have hm : Erdos151.H n ∈ sizes := hne.csSup_mem hfin
  obtain ⟨S,hS⟩ := hm F hF
  have hn {x y : Fin n} (hx : x ∈ S) (hy : y ∈ S) (h : G.Adj x y) : ¬ F.Adj x y :=
    hS.isIndepSet hx hy h.ne
  refine ⟨S,hS.card_eq,?_⟩
  intro x hx y hy hxy
  refine ⟨he x y hxy (hn hx hy hxy),?_⟩
  intro z hz hxz hyz
  rcases ht x y z hxy hxz hyz with h | h | h
  · exact hn hx hy hxy h
  · exact hn hx hz hxz h
  · exact hn hy hz hyz h

/-- Identify a deleted edge responsible for the failure of safety. -/
private theorem lost_edge {n : ℕ} {G F : SimpleGraph (Fin n)} (hFG : F ≤ G)
    {S : Finset (Fin n)}
    (hf : ∀ x ∈ S, ∀ y ∈ S, F.Adj x y →
      (∃ z, F.Adj x z ∧ F.Adj y z) ∧ ∀ z ∈ S, F.Adj x z → ¬ F.Adj y z)
    (hg : ¬ ∀ x ∈ S, ∀ y ∈ S, G.Adj x y →
      (∃ z, G.Adj x z ∧ G.Adj y z) ∧ ∀ z ∈ S, G.Adj x z → ¬ G.Adj y z) :
    ∃ x ∈ S, ∃ y ∈ S, G.Adj x y ∧ ¬ F.Adj x y ∧
      ((∃ z, G.Adj x z ∧ G.Adj y z) → ∃ z ∈ S, G.Adj x z ∧ G.Adj y z) := by
  by_contra h
  apply hg
  intro x hx y hy hxy
  constructor
  · by_cases he : F.Adj x y
    · obtain ⟨z,hxz,hyz⟩ := (hf x hx y hy he).1
      exact ⟨z,hFG hxz,hFG hyz⟩
    by_contra hn
    exact h ⟨x,hx,y,hy,hxy,he,fun hc => (hn hc).elim⟩
  intro z hz hxz hyz
  have keep (a b c : Fin n) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
      (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : F.Adj a b := by
    by_contra hn
    exact h ⟨a,ha,b,hb,hab,hn,fun _ => ⟨c,hc,hac,hbc⟩⟩
  exact (hf x hx y hy (keep x y z hx hy hz hxy hxz hyz)).2 z hz
    (keep x z y hx hz hy hxz hxy hyz.symm) (keep y z x hy hz hx hyz hxy.symm hxz.symm)

private theorem bound {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hc : S.card = Erdos151.H n)
    (hs : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y →
      (∃ z, G.Adj x z ∧ G.Adj y z) ∧ ∀ z ∈ S, G.Adj x z → ¬ G.Adj y z) :
    cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  have hT : G.IsCliqueTransversal Sᶜ := by
    intro t ht
    by_contra! h
    have sub : t ⊆ S := fun x hx => by simpa using h x hx
    obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp ht.2
    obtain ⟨⟨z,hxz,hyz⟩,hno⟩ := hs x (sub hx) y (sub hy) (ht.1.1 hx hy hne)
    have hi : G.IsClique (↑(insert z t) : Set (Fin n)) := by
      rw [coe_insert]
      apply ht.1.1.insert
      intro w hw _
      by_cases hwx : w = x
      · exact hwx.symm ▸ hxz.symm
      by_cases hwy : w = y
      · exact hwy.symm ▸ hyz.symm
      exact (hno w (sub hw) (ht.1.1 hx hw (Ne.symm hwx)) (ht.1.1 hy hw (Ne.symm hwy))).elim
    exact hno z (sub (ht.1.2 hi (subset_insert _ _) (mem_insert_self _ _))) hxz hyz
  apply csInf_le'
  exact ⟨Sᶜ,hT,by rw [card_compl,Fintype.card_fin,hc]⟩

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1.H1 := by
  intro h1 h2 n G h4 hdeg _hcore
  let Safe (L : SimpleGraph (Fin n)) (S : Finset (Fin n)) :=
    ∀ x ∈ S, ∀ y ∈ S, L.Adj x y →
      (∃ z, L.Adj x z ∧ L.Adj y z) ∧ ∀ z ∈ S, L.Adj x z → ¬ L.Adj y z
  let Good (L : SimpleGraph (Fin n)) := ∃ S : Finset (Fin n), S.card = Erdos151.H n ∧ Safe L S
  suffices Good G by
    obtain ⟨S,hc,hs⟩ := this
    exact bound G S hc hs
  by_contra bad
  obtain ⟨L,hLG,hbad,hmin⟩ :=
    exists_minimal_le_of_wellFoundedLT (fun L => ¬ Good L) G bad
  have deleted (E : Set (Sym2 (Fin n))) (p q : Fin n) (hpq : L.Adj p q) (he : s(p,q) ∈ E) :
      ∃ S : Finset (Fin n), S.card = Erdos151.H n ∧ Safe (L.deleteEdges E) S ∧
        ∃ a ∈ S, ∃ b ∈ S, s(a,b) ∈ E ∧
          ((∃ z, L.Adj a z ∧ L.Adj b z) → ∃ z ∈ S, L.Adj a z ∧ L.Adj b z) := by
    have hle : L.deleteEdges E ≤ L := deleteEdges_le E
    have hg : Good (L.deleteEdges E) := by
      by_contra hn
      exact (deleteEdges_adj.mp (hmin hn hle hpq)).2 he
    obtain ⟨S,hc,hs⟩ := hg
    have hn : ¬ Safe L S := fun h => hbad ⟨S,hc,h⟩
    obtain ⟨a,ha,b,hb,hab,hf,ht⟩ := lost_edge hle hs hn
    exact ⟨S,hc,hs,a,ha,b,hb,Classical.byContradiction fun h => hf (deleteEdges_adj.mpr ⟨hab,h⟩),ht⟩
  apply hbad
  apply h2 n L (CliqueFree.anti hLG h4)
  · intro v
    apply lt_of_le_of_lt _ (hdeg v)
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,hLG (mem_filter.mp hx).2⟩
  · rintro ⟨F,hF,he,ht⟩
    exact hbad (h1 n L F hF he ht)
  · intro v D hD hind hlink
    obtain ⟨p,hp⟩ := hD
    let E : Set (Sym2 (Fin n)) := (fun x => s(v,x)) '' (D : Set (Fin n))
    obtain ⟨S,_,hs,a,ha,b,hb,⟨x,hx,he⟩,ht⟩ :=
      deleted E v p (hlink p hp).1 ⟨p,hp,rfl⟩
    have htri : v ∈ S ∧ x ∈ S ∧ ∃ y ∈ S, L.Adj v y ∧ L.Adj x y := by
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨ha,hb,ht (hlink _ hx).2⟩
      · obtain ⟨w,hw,hw'⟩ := (hlink _ hx).2
        obtain ⟨y,hy,hyx,hyv⟩ := ht ⟨w,hw',hw⟩
        exact ⟨hb,ha,y,hy,hyv,hyx⟩
    obtain ⟨hv,_,y,hy,hvy,hxy⟩ := htri
    have hkeep : (L.deleteEdges E).Adj v y := by
      refine deleteEdges_adj.mpr ⟨hvy,?_⟩
      rintro ⟨u,hu,huv⟩
      have huy : u = y := (Sym2.eq_iff.mp huv).elim And.right (fun h => (hvy.ne h.1).elim)
      subst u
      exact hind hx hu hxy.ne hxy
    obtain ⟨z,hvz,hyz⟩ := (hs v hv y hy hkeep).1
    exact ⟨x,hx,y,hvy,hxy,z,fun hz => (deleteEdges_adj.mp hvz).2 ⟨z,hz,rfl⟩,
      (deleteEdges_adj.mp hvz).1,(deleteEdges_adj.mp hyz).1⟩
  · intro x y hxy
    obtain ⟨S,hc,hs,a,ha,b,hb,he,ht⟩ :=
      deleted {s(x,y)} x y hxy (Set.mem_singleton _)
    have hw : x ∈ S ∧ y ∈ S ∧
        ((∃ z, L.Adj x z ∧ L.Adj y z) → ∃ z ∈ S, L.Adj x z ∧ L.Adj y z) := by
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨ha,hb,ht⟩
      · refine ⟨hb,ha,?_⟩
        rintro ⟨z,hz,hz'⟩
        obtain ⟨w,hw,ha',hb'⟩ := ht ⟨z,hz',hz⟩
        exact ⟨w,hw,hb',ha'⟩
    refine ⟨S,hc,hw.1,hw.2.1,hw.2.2,?_⟩
    intro u hu w hw' huw hne
    obtain ⟨⟨z,huz,hwz⟩,hno⟩ := hs u hu w hw' (deleteEdges_adj.mpr ⟨huw,hne⟩)
    refine ⟨⟨z,fun hz => hno z hz huz hwz,(deleteEdges_adj.mp huz).1,
      (deleteEdges_adj.mp hwz).1⟩,?_⟩
    intro t ht' hut hwt
    by_contra! h
    exact hno t ht' (deleteEdges_adj.mpr ⟨hut,h.1⟩) (deleteEdges_adj.mpr ⟨hwt,h.2⟩)

end Proof

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R3
