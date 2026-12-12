import OMAReductions.R_Erdos151_erdos_151_R3

/-! Peel a clique if some pair cannot close a triangle through the other
cliques. In a minimal obstruction, a single triangle-free graph must
simultaneously supply exterior two-edge paths for ALL pairs of the omitted
clique. Both edges of each path must belong to remaining cliques. -/

namespace OMA.R_Erdos151_erdos_151_R3_H2_R1

open Finset SimpleGraph
open scoped Classical

/-- Covering the pairs of a maximal clique by exterior neighborhoods
requires at least three centers, and at least two through each vertex.
Indeed each center misses a vertex by maximality. -/
def H1 : Prop := ∀ (n : ℕ) (G R : SimpleGraph (Fin n)) (q : Finset (Fin n)),
  G.IsBigMaximalClique q → R ≤ G →
  (∀ x ∈ q, ∀ y ∈ q, x ≠ y → ∃ z ∉ q, R.Adj x z ∧ R.Adj y z) →
  3 ≤ (univ.filter fun z => z ∉ q ∧ ∃ x ∈ q, R.Adj x z).card ∧
  ∀ x ∈ q, 2 ≤ (univ.filter fun z => z ∉ q ∧ R.Adj x z).card

/-- The remaining Ramsey problem requires a nonempty family with a
separate supported realization after each single omission. -/
def H2 : Prop := ∀ (m : ℕ) (G : SimpleGraph (Fin (m+1))),
  (∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) →
  (∀ (u v : Fin (m+1)) (C : Finset (Fin (m+1))),
    (∀ x y, G.Adj u x → ¬ G.Adj v x → G.Adj v y → ¬ G.Adj u y →
      G.Adj x y → x ∈ C ∨ y ∈ C) →
    (univ.filter (fun x => (G.Adj u x ∨ G.Adj v x) ∧ x ∉ C)).card < Erdos151.H (m+1)) →
  Erdos151.H (m+1) ≠ 10 → Erdos151.H (m+1) ≠ 11 →
  Erdos151.H m < Erdos151.H (m+1) →
  (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H (m+1)) →
  (∀ A B : Finset (Fin (m+1)), B.Nonempty → A ⊆ B →
    (∀ t, G.IsBigMaximalClique t → (∃ x ∈ t, x ∈ A) → ∃ y ∈ t, y ∈ B \ A) →
    A.card + Erdos151.H (m+1 - B.card) < Erdos151.H (m+1)) →
  (∃ U : Finset (Fin (m+1)), U.Nonempty ∧ ∀ v ∈ U,
    let N := U.filter (G.Adj v)
    8 ≤ (N.filter fun x => ∃ y ∈ N, G.Adj x y).card ∧
    (2 ≤ ∑ x ∈ N, ((N.filter (G.Adj x)).card - 2)) ∧
    ∃ R : SimpleGraph (Fin (m+1)), R ≤ G ∧ R.CliqueFree 3 ∧
      ¬ ∃ A ⊆ N, R.IsIndepSet (A : Set (Fin (m+1))) ∧
        ∀ q : Finset (Fin (m+1)), q.Nonempty →
          Maximal (fun t : Finset (Fin (m+1)) =>
            t ⊆ N ∧ G.IsClique (t : Set (Fin (m+1)))) q →
          (∃ x ∈ q, x ∈ A) ∨ ∃ x ∈ q, ∃ y ∈ q, R.Adj x y) →
  (∃ D : Finset (Finset (Fin (m+1))), D.Nonempty ∧ ∀ q ∈ D,
    G.IsBigMaximalClique q ∧ ∃ R, (R ≤ G ∧ R.CliqueFree 3 ∧
        (∀ ⦃x y⦄, R.Adj x y → ∃ t ∈ D.erase q, x ∈ t ∧ y ∈ t) ∧
        ∀ t ∈ D.erase q, ∃ x ∈ t, ∃ y ∈ t, R.Adj x y) ∧
      (∀ x ∈ q, ∀ y ∈ q, ¬ R.Adj x y) ∧
      (∀ x ∈ q, ∀ y ∈ q, x ≠ y → ∃ z ∉ q, R.Adj x z ∧ R.Adj y z) ∧
      3 ≤ (univ.filter fun z => z ∉ q ∧ ∃ x ∈ q, R.Adj x z).card ∧
      ∀ x ∈ q, 2 ≤ (univ.filter fun z => z ∉ q ∧ R.Adj x z).card) →
  ∃ S : Finset (Fin (m+1)), Erdos151.H (m+1) ≤ S.card ∧
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S

lemma restore {n : ℕ} (G R : SimpleGraph (Fin n)) (D : Finset (Finset (Fin n)))
    (q : Finset (Fin n)) (hq : q ∈ D) (big : G.IsBigMaximalClique q)
    (good : (R ≤ G ∧ R.CliqueFree 3 ∧
      (∀ ⦃x y⦄, R.Adj x y → ∃ t ∈ D.erase q, x ∈ t ∧ y ∈ t) ∧
      ∀ t ∈ D.erase q, ∃ x ∈ t, ∃ y ∈ t, R.Adj x y)) (x y : Fin n) (hx : x ∈ q) (hy : y ∈ q)
    (ne : x ≠ y) (apart : ¬ ∃ z, R.Adj x z ∧ R.Adj y z) :
    ∃ F, (F ≤ G ∧ F.CliqueFree 3 ∧
      (∀ ⦃x y⦄, F.Adj x y → ∃ t ∈ D, x ∈ t ∧ y ∈ t) ∧
      ∀ t ∈ D, ∃ x ∈ t, ∃ y ∈ t, F.Adj x y) := by
  obtain ⟨sub,tf,supp,hit⟩ := good
  have old {a b c : Fin n} (ab : (R ⊔ edge x y).Adj a b)
      (ac : (R ⊔ edge x y).Adj a c) (bc : (R ⊔ edge x y).Adj b c) : R.Adj a b :=
    R_Erdos151_erdos_151_R3.old_triangle_side R x y apart ab ac bc
  refine ⟨R ⊔ edge x y, ?_, ?_, ?_, ?_⟩
  · intro a b e
    rcases e with e | e
    · exact sub e
    rcases (edge_adj ..).mp e with ⟨h | h, _⟩
    · obtain ⟨rfl,rfl⟩ := h
      exact big.1.1 hx hy ne
    · obtain ⟨rfl,rfl⟩ := h
      exact big.1.1 hy hx ne.symm
  · intro t ht
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp ht
    exact tf _ (is3Clique_triple_iff.mpr
      ⟨old ab ac bc, old ac ab bc.symm, old bc ab.symm ac.symm⟩)
  · intro a b e
    rcases e with e | e
    · obtain ⟨t,ht,ha,hb⟩ := supp e
      exact ⟨t,mem_of_mem_erase ht,ha,hb⟩
    rcases (edge_adj ..).mp e with ⟨h | h, _⟩
    · obtain ⟨rfl,rfl⟩ := h
      exact ⟨q,hq,hx,hy⟩
    · obtain ⟨rfl,rfl⟩ := h
      exact ⟨q,hq,hy,hx⟩
  · intro t ht
    by_cases eq : t = q
    · subst t
      exact ⟨x,hx,y,hy,Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,ne⟩)⟩
    obtain ⟨a,ha,b,hb,e⟩ := hit t (mem_erase.mpr ⟨eq,ht⟩)
    exact ⟨a,ha,b,hb,Or.inl e⟩

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_R3.H2 := by
  intro count residual m G diam cover ten eleven jump deg block core
  let Realizes (G : SimpleGraph (Fin (m+1))) (D : Finset (Finset (Fin (m+1))))
      (R : SimpleGraph (Fin (m+1))) : Prop :=
    R ≤ G ∧ R.CliqueFree 3 ∧
    (∀ ⦃x y⦄, R.Adj x y → ∃ t ∈ D, x ∈ t ∧ y ∈ t) ∧
    ∀ t ∈ D, ∃ x ∈ t, ∃ y ∈ t, R.Adj x y

  let C := univ.filter G.IsBigMaximalClique
  by_cases ok : ∃ F, Realizes G C F
  · obtain ⟨F,_,tf,_,hit⟩ := ok
    exact R_Erdos151_erdos_151_R3.bound_of_hitting G F tf
      (fun q hq => hit q (mem_filter.mpr ⟨mem_univ _,hq⟩))
  have ex : ∃ k, ∃ D ⊆ C, D.card = k ∧ ¬ ∃ F, Realizes G D F :=
    ⟨_,C,Subset.rfl,rfl,ok⟩
  obtain ⟨D,sub,size,bad⟩ := Nat.find_spec ex
  have nonempty : D.Nonempty := by
    by_contra! empty
    apply bad
    subst D
    exact ⟨⊥,bot_le,cliqueFree_bot (by norm_num),by simp,by simp⟩
  suffices safe : ∃ S : Finset (Fin (m+1)), Erdos151.H (m+1) ≤ S.card ∧
      ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S by
    obtain ⟨S,large,miss⟩ := safe
    have tr : G.IsCliqueTransversal Sᶜ := by
      intro t ht
      obtain ⟨x,hx,out⟩ := not_subset.mp (miss t ht)
      exact ⟨x,hx,mem_compl.mpr out⟩
    have b : G.cliqueTransversalNumber ≤ Sᶜ.card := csInf_le' ⟨Sᶜ,tr,rfl⟩
    rw [card_compl,Fintype.card_fin] at b
    omega
  apply residual m G diam cover ten eleven jump deg block core
  refine ⟨D,nonempty,?_⟩
  intro q hq
  have big := (mem_filter.mp (sub hq)).2
  have smaller : ∃ R, Realizes G (D.erase q) R := by
    by_contra no
    have lb := Nat.find_min' ex (show ∃ E ⊆ C, E.card = (D.erase q).card ∧
        ¬ ∃ F, Realizes G E F from ⟨_,(erase_subset q D).trans sub,rfl,no⟩)
    have := card_erase_lt_of_mem hq
    omega
  obtain ⟨R,good⟩ := smaller
  have independent : ∀ x ∈ q, ∀ y ∈ q, ¬ R.Adj x y := by
    intro x hx y hy xy
    apply bad
    refine ⟨R,good.1,good.2.1,?_,?_⟩
    · intro a b ab
      obtain ⟨t,ht,ha,hb⟩ := good.2.2.1 ab
      exact ⟨t,mem_of_mem_erase ht,ha,hb⟩
    · intro t ht
      by_cases eq : t = q
      · subst t
        exact ⟨x,hx,y,hy,xy⟩
      exact good.2.2.2 t (mem_erase.mpr ⟨eq,ht⟩)
  have paths : ∀ x ∈ q, ∀ y ∈ q, x ≠ y → ∃ z ∉ q, R.Adj x z ∧ R.Adj y z := by
    intro x hx y hy ne
    have common : ∃ z, R.Adj x z ∧ R.Adj y z := by
      by_contra apart
      exact bad (restore G R D q hq big good x y hx hy ne apart)
    obtain ⟨z,xz,yz⟩ := common
    exact ⟨z,fun hz => independent x hx z hz xz,xz,yz⟩
  exact ⟨big,R,good,independent,paths,count _ G R q big good.1 paths⟩

end OMA.R_Erdos151_erdos_151_R3_H2_R1
