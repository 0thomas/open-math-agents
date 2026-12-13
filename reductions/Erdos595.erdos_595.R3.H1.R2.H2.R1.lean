import OMAReductions.R_Erdos595_erdos_595_R3_H1_R2

namespace OMA.R_Erdos595_erdos_595_R3_H1_R2_H2_R1

open SimpleGraph

/-- Topological ordering of the strongly connected components of a relation.
This follows by linear extension of the reachability order on the quotient. -/
def H1 : Prop :=
  ∀ (X : Type) (E : X → X → Prop),
    ∃ (L : Type) (_ : LinearOrder L) (r : X → L),
      (∀ x y, E x y → r x ≤ r y) ∧
      ∀ x y, r x = r y → Relation.ReflTransGen E x y

/-- If all K₄-free graphs are colourable, can one choose colourings so that
the graph of alternating clashes contains no infinite clique? The walks
may use the whole host and there is no common rim requirement. -/
def H2 : Prop :=
  (∀ (V : Type) (G : SimpleGraph V), G.CliqueFree 4 →
    ∃ c : V → V → ℕ, (∀ x y, c x y = c y x) ∧
      ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → ¬ (c x y = c x z ∧ c x y = c y z)) →
  ∀ (V : Type) (G : SimpleGraph V), G.CliqueFree 4 →
    ∃ c : V → V → ℕ, (∀ x y, c x y = c y x) ∧
      (∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → ¬ (c x y = c x z ∧ c x y = c y z)) ∧
      ∀ P : Set ℕ, P.Infinite → ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ ¬ (let E := (fun p q : V × Bool =>
        G.Adj p.1 q.1 ∧ c p.1 q.1 = (if p.2 then a else b) ∧ q.2 = !p.2);
        ∃ x : V, Relation.ReflTransGen E (x, true) (x, false) ∧
          Relation.ReflTransGen E (x, false) (x, true))

/-- Choose the later of the two states at each vertex. For an edge in the
chosen colour, the two directed implications force incompatible inequalities. -/
theorem safe_pair (order : H1) {V : Type} (G : SimpleGraph V) (c : V → V → ℕ)
    (sym : ∀ x y, c x y = c y x) (a b : ℕ) (ne : a ≠ b) (ok : ¬ (let E := (fun p q : V × Bool =>
        G.Adj p.1 q.1 ∧ c p.1 q.1 = (if p.2 then a else b) ∧ q.2 = !p.2);
        ∃ x : V, Relation.ReflTransGen E (x, true) (x, false) ∧
          Relation.ReflTransGen E (x, false) (x, true))) :
    ∃ d : V → ℕ, (∀ x, d x ∈ ({a,b} : Finset ℕ)) ∧
      ∀ x y, G.Adj x y → ¬ (d x = c x y ∧ d y = c x y) := by
  obtain ⟨L, inst, r, mono, back⟩ := order _ (fun p q : V × Bool =>
        G.Adj p.1 q.1 ∧ c p.1 q.1 = (if p.2 then a else b) ∧ q.2 = !p.2)
  letI : LinearOrder L := inst
  have diff (x : V) : r (x,true) ≠ r (x,false) :=
    fun e => ok ⟨x, back _ _ e, back _ _ e.symm⟩
  let d (x : V) := if r (x,false) < r (x,true) then a else b
  refine ⟨d, fun x => by unfold d; split <;> simp, ?_⟩
  intro x y adj h
  by_cases e : c x y = a
  · have later (z : V) (hz : d z = a) : r (z,false) < r (z,true) := by
      by_contra hn
      exact ne (hz.symm.trans (if_neg hn))
    have f := mono (x,true) (y,false) ⟨adj, e, rfl⟩
    have g := mono (y,true) (x,false) ⟨adj.symm, (sym y x).trans e, rfl⟩
    exact (not_lt_of_ge g) (lt_trans (lt_of_lt_of_le (later x (h.1.trans e)) f)
      (later y (h.2.trans e)))
  · have later (z : V) (hz : d z = c x y) : r (z,true) < r (z,false) := by
      apply lt_of_le_of_ne _ (diff z)
      exact le_of_not_gt fun hn => e (hz.symm.trans (if_pos hn))
    have eb : c x y = b := h.1.symm.trans (if_neg (not_lt_of_ge (later x h.1).le))
    have f := mono (x,false) (y,true) ⟨adj, eb, rfl⟩
    have g := mono (y,false) (x,true) ⟨adj.symm, (sym y x).trans eb, rfl⟩
    exact (not_lt_of_ge g) (lt_trans (lt_of_lt_of_le (later x h.1) f) (later y h.2))

theorem main : H1 → H2 → OMA.R_Erdos595_erdos_595_R3_H1_R2.H2 := by
  classical
  rintro order thin ⟨V, G, free, force⟩
  by_contra fail
  have allGraphs : ∀ (W : Type) (J : SimpleGraph W), J.CliqueFree 4 →
      ∃ c : W → W → ℕ, (∀ x y, c x y = c y x) ∧
        ∀ x y z, J.Adj x y → J.Adj x z → J.Adj y z → ¬ (c x y = c x z ∧ c x y = c y z) := by
    intro W J hj
    by_contra bad
    exact fail ⟨W, J, hj, fun c s t => False.elim (bad ⟨c,s,t⟩)⟩
  obtain ⟨c, sym, tf, sparse⟩ := thin allGraphs V G free
  obtain ⟨R, P, _, inf, block⟩ := force c sym tf
  obtain ⟨a, ha, b, hb, ne, ok⟩ := sparse P inf
  obtain ⟨d, mem, safe⟩ := safe_pair order G c sym a b ne ok
  apply block {a,b} _ ⟨d, fun x _ => mem x, fun x _ y _ => safe x y⟩
  intro n hn
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl
  · exact ha
  · exact hb

end OMA.R_Erdos595_erdos_595_R3_H1_R2_H2_R1
