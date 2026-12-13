import OMAReductions.R_Erdos640_erdos_640_R1_H1_R3

open SimpleGraph

private theorem suffixPath {V : Type} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (r : G.Walk v u) (hr : 0 < r.length)
    (ho : Odd (r.length + p.length))
    (hm : ∀ x (w : G.Walk x x), w.length < r.length + p.length → Even w.length) :
    p.IsPath := by
  induction p with
  | nil => simp [Walk.isPath_def]
  | @cons a b c e p ih =>
    rw [Walk.length_cons] at ho hm
    refine (Walk.cons_isPath_iff _ _).mpr ⟨ih (r.concat e) ?_ ?_ ?_, ?_⟩
    · simp
    · rwa [Walk.length_concat, Nat.add_right_comm]
    · rw [Walk.length_concat, Nat.add_right_comm]
      exact hm
    · intro ha
      obtain ⟨s,t,rfl⟩ := Walk.mem_support_iff_exists_append.mp ha
      rw [Walk.length_append] at hm ho
      have h₁ := hm a (s.cons e) (by rw [Walk.length_cons]; omega)
      have h₂ := hm c (r.append t) (by rw [Walk.length_append]; omega)
      rw [Walk.length_cons] at h₁
      rw [Walk.length_append] at h₂
      exact Nat.not_even_iff_odd.mpr ho (by
        rw [show r.length + (s.length + t.length + 1) = s.length + 1 + (r.length + t.length) by omega]
        exact h₁.add h₂)

theorem OMA.solution : OMA.R_Erdos640_erdos_640_R1_H1_R3.H2 := by
  classical
  intro V _ G h
  rw [two_colorable_iff_forall_loop_even] at h
  push Not at h
  obtain ⟨a,w,hw⟩ := h
  have hex : ∃ n, ∃ x, ∃ q : G.Walk x x, q.length = n ∧ Odd n :=
    ⟨_,a,w,rfl,Nat.not_even_iff_odd.mp hw⟩
  obtain ⟨x,q,hq,ho⟩ := Nat.find_spec hex
  rw [← hq] at ho
  have hm : ∀ y (s : G.Walk y y), s.length < q.length → Even s.length := by
    intro y s hs
    apply Nat.not_odd_iff_even.mp
    intro hs'
    exact Nat.find_min hex (hq ▸ hs : s.length < Nat.find hex) ⟨y,s,rfl,hs'⟩
  cases q with
  | nil => simp at ho
  | @cons _ b _ e p =>
    refine ⟨b,x,p,suffixPath p (.cons e .nil) (by simp) ?_ ?_, ?_⟩
    · simpa [Nat.add_comm] using ho
    · simpa [Nat.add_comm] using hm
    · let S : Set V := {z | z ∈ p.support}
      have hs : ∀ z ∈ (p.cons e).support, z ∈ S := by
        simp [S, p.end_mem_support]
      apply ((p.cons e).induce S hs).three_le_chromaticNumber_of_odd_loop
      rw [← Walk.length_map (f := (Embedding.induce S).toHom), Walk.map_induce]
      exact ho
