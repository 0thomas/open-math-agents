import OMAReductions.R_Erdos640_erdos_640_R1

open SimpleGraph

namespace OMA.R_Erdos640_erdos_640_R1_H1_R3

/-- The locally bounded case for targets at least four. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ b : ℕ, ∃ N : ℕ, ∀ (V : Type) (_ : Finite V)
    (G : SimpleGraph V), (N : ℕ∞) ≤ G.chromaticNumber →
    (∀ a : V, (G.induce (G.neighborSet a)).Colorable b) → ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧
      ((k+1 : ℕ) : ℕ∞) ≤ (G.induce {x | x ∈ p.support}).chromaticNumber

/-- Base case obtained by opening an odd cycle at one edge. -/
def H2 : Prop :=
  ∀ (V : Type) (_ : Finite V) (G : SimpleGraph V), ¬ G.Colorable 2 → ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧
      (3 : ℕ∞) ≤ (G.induce {x | x ∈ p.support}).chromaticNumber

theorem extend {V : Type} (G : SimpleGraph V) (a : V) (k : ℕ)
    (h : ∃ u v, ∃ p : (G.induce (G.neighborSet a)).Walk u v, p.IsPath ∧
      (k : ℕ∞) ≤ ((G.induce (G.neighborSet a)).induce {x | x ∈ p.support}).chromaticNumber) : ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧
      ((k+1 : ℕ) : ℕ∞) ≤ (G.induce {x | x ∈ p.support}).chromaticNumber := by
  obtain ⟨u,v,p,hp,hk⟩ := h
  let f : G.induce (G.neighborSet a) →g G := ⟨Subtype.val, fun e => e⟩
  have ha : G.Adj a (f u) := u.property
  let q := (p.map f).cons ha
  refine ⟨a, f v, q, (Walk.cons_isPath_iff _ _).mpr ⟨?_, ?_⟩, ?_⟩
  · exact (Walk.isPath_map_iff_of_injective (f := f) Subtype.val_injective).mpr hp
  · rw [Walk.support_map]
    intro hm
    obtain ⟨w, _, hw⟩ := List.mem_map.mp hm
    exact (show G.Adj a (f w) from w.property).ne hw.symm
  · let S : Set V := {x | x ∈ q.support}
    let T : Set (G.neighborSet a) := {x | x ∈ p.support}
    let i (w : T) : S := ⟨f w.val, List.mem_cons_of_mem _ (by
      rw [Walk.support_map]
      exact List.mem_map.mpr ⟨w.val,w.property,rfl⟩)⟩
    let z : S := ⟨a, List.mem_cons_self⟩
    by_contra! hn
    have hc : (G.induce S).Colorable k := chromaticNumber_le_iff_colorable.mp
      (Order.le_of_lt_add_one (by simpa [S] using hn))
    let C := hc.some
    let D : ((G.induce (G.neighborSet a)).induce T).Coloring (Fin k) :=
      Coloring.mk (fun w => C (i w)) (by
        intro x y e
        exact C.valid (show (G.induce S).Adj (i x) (i y) from e))
    obtain ⟨w,hw⟩ := le_chromaticNumber_iff_forall_surjective.mp hk D (C z)
    exact C.valid (show (G.induce S).Adj z (i w) from w.val.property) hw.symm

theorem main : H1 → H2 → OMA.R_Erdos640_erdos_640_R1.H1 := by
  intro localCase base k hk
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨3, fun V hV G hG => base V hV G ?_⟩
    intro hc
    have h := hG.trans hc.chromaticNumber_le
    norm_cast at h
  | succ k hk ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨N,hN⟩ := localCase k hk b
    refine ⟨N, ?_⟩
    intro V hV G hG
    by_cases h : ∀ a : V, (G.induce (G.neighborSet a)).Colorable b
    · exact hN V hV G hG h
    push Not at h
    obtain ⟨a,ha⟩ := h
    apply extend G a k
    exact hb _ (inferInstance) _ (le_of_not_ge fun hl =>
      ha (chromaticNumber_le_iff_colorable.mp hl))

end OMA.R_Erdos640_erdos_640_R1_H1_R3
