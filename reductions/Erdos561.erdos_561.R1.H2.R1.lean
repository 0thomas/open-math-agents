import OMAReductions.R_Erdos561_erdos_561_R1

open SimpleGraph Finset

namespace OMA.R_Erdos561_erdos_561_R1_H2_R1

/-- A vertex meets at most one component of a copy. The remaining
components dominate the list obtained by dropping the largest star. -/
def H1 : Prop :=
  let F {a : ℕ} (u : Fin a → ℕ) := fromRel (fun (x y : Σ i, Fin (u i+1)) =>
    x.1 = y.1 ∧ (x.2.val = 0 ∨ y.2.val = 0))
  ∀ (s v : ℕ) (n : Fin (s+1) → ℕ), Antitone n →
    ∀ (A B : SimpleGraph (Fin v)) (z : Fin v),
    (∀ x y, A.Adj x y → x ≠ z → y ≠ z → B.Adj x y) →
    (F n).IsContained A → (F (n ∘ Fin.succ)).IsContained B

/-- The remaining case has an upper bound on every vertex degree.
Even after deleting a vertex the edge budget covers either shorter problem. -/
def H2 : Prop :=
  let D {a b : ℕ} (u : Fin a → ℕ) (w : Fin b → ℕ) :=
    ∑ j ∈ Icc 2 (a+b), (((univ : Finset (Fin a × Fin b)).filter
      (fun p => (p.1.val+1)+(p.2.val+1)=j)).sup (fun p => u p.1+w p.2-1))
  let F {a : ℕ} (u : Fin a → ℕ) := fromRel (fun (x y : Σ i, Fin (u i+1)) =>
    x.1 = y.1 ∧ (x.2.val = 0 ∨ y.2.val = 0))
  ∀ v : ℕ,
  let C (G : SimpleGraph (Fin v)) (z : Fin v) : SimpleGraph (Fin v) :=
    { Adj := fun x y => G.Adj x y ∧ x ≠ z ∧ y ≠ z
      symm := by constructor; rintro x y ⟨h,hx,hy⟩; exact ⟨h.symm,hy,hx⟩
      loopless := by constructor; intro x h; exact h.1.ne rfl }
  ∀ (s t : ℕ) (n : Fin (s+1) → ℕ) (m : Fin (t+1) → ℕ),
    Antitone n → Antitone m → (∀ i, 1 ≤ n i) → (∀ j, 1 ≤ m j) →
    ∀ G : SimpleGraph (Fin v),
    (∀ z, 0 < s → D (n ∘ Fin.succ) m ≤ (C G z).edgeSet.ncard) →
    (∀ z, 0 < t → D n (m ∘ Fin.succ) ≤ (C G z).edgeSet.ncard) →
    (∀ R ≤ G, (F n).IsContained R ∨ (F m).IsContained (G \ R)) →
    D n m ≤ G.edgeSet.ncard

theorem main : H1 → H2 → OMA.R_Erdos561_erdos_561_R1.H2 := by
  classical
  intro drop core
  let D {a b : ℕ} (u : Fin a → ℕ) (w : Fin b → ℕ) :=
    ∑ j ∈ Icc 2 (a+b), (((univ : Finset (Fin a × Fin b)).filter
      (fun p => (p.1.val+1)+(p.2.val+1)=j)).sup (fun p => u p.1+w p.2-1))
  let F {a : ℕ} (u : Fin a → ℕ) := fromRel (fun (x y : Σ i, Fin (u i+1)) =>
    x.1 = y.1 ∧ (x.2.val = 0 ∨ y.2.val = 0))
  have bound (v : ℕ) :
      ∀ (s t : ℕ), 1 ≤ s → 1 ≤ t →
      ∀ (n : Fin s → ℕ) (m : Fin t → ℕ), Antitone n → Antitone m →
      (∀ i, 1 ≤ n i) → (∀ j, 1 ≤ m j) →
      ∀ G : SimpleGraph (Fin v),
      (∀ R ≤ G, (F n).IsContained R ∨ (F m).IsContained (G \ R)) →
      D n m ≤ G.edgeSet.ncard := by
    let C (G : SimpleGraph (Fin v)) (z : Fin v) : SimpleGraph (Fin v) :=
      { Adj := fun x y => G.Adj x y ∧ x ≠ z ∧ y ≠ z
        symm := by constructor; rintro x y ⟨h,hx,hy⟩; exact ⟨h.symm,hy,hx⟩
        loopless := by constructor; intro x h; exact h.1.ne rfl }
    intro s
    induction s with
    | zero => intro t h; omega
    | succ s ih =>
      intro t
      induction t with
      | zero => intro h h'; omega
      | succ t jt =>
        intro hs ht n m hn hm pn pm G force
        apply core v s t n m hn hm pn pm G
        · intro z hz
          apply ih (t+1) hz ht (n ∘ Fin.succ) m
            (hn.comp_monotone (fun _ _ h => Nat.succ_le_succ h)) hm
            (fun i => pn i.succ) pm (C G z)
          intro R hR
          let B := C G z \ R
          rcases force (G \ B) sdiff_le with h | h
          · left
            apply drop s v n hn (G \ B) R z _ h
            intro x y e hx hy
            by_contra hr
            exact e.2 ⟨⟨e.1,hx,hy⟩,hr⟩
          · right
            obtain ⟨f⟩ := h
            have leB : G \ (G \ B) ≤ B := by
              intro x y e
              by_contra hnB
              exact e.2 ⟨e.1,hnB⟩
            exact ⟨(Copy.ofLE _ _ leB).comp f⟩
        · intro z hz
          apply jt hs hz n (m ∘ Fin.succ) hn
            (hm.comp_monotone (fun _ _ h => Nat.succ_le_succ h))
            pn (fun i => pm i.succ) (C G z)
          intro R hR
          rcases force R (fun _ _ e => (hR e).1) with h | h
          · exact Or.inl h
          · right
            apply drop t v m hm (G \ R) (C G z \ R) z _ h
            exact fun x y e hx hy => ⟨⟨e.1,hx,hy⟩,e.2⟩
        · exact force
  intro s t hs ht n m hn hm pn pm
  let i : Fin s := ⟨0,hs⟩
  let j : Fin t := ⟨0,ht⟩
  have pos : 1 ≤ D n m := by
    unfold D
    apply le_trans _ (single_le_sum (f := fun k =>
      ((univ : Finset (Fin s × Fin t)).filter (fun p => (p.1.val+1)+(p.2.val+1)=k)).sup
        (fun p => n p.1+m p.2-1)) (fun _ _ => Nat.zero_le _) (show 2 ∈ Icc 2 (s+t) by
          rw [mem_Icc]; omega))
    apply le_trans _ (Finset.le_sup (f := fun p : Fin s × Fin t => n p.1+m p.2-1)
      (show (i,j) ∈ (univ : Finset (Fin s × Fin t)).filter
        (fun p => (p.1.val+1)+(p.2.val+1)=2) by simp [i,j]))
    change 1 ≤ n i + m j - 1
    have := pn i
    have := pm j
    omega
  intro k A G he
  by_contra! bad
  have low := bound _ s t hs ht n m hn hm pn pm G (by
    intro R hr
    exact or_iff_not_imp_left.mpr (fun h => bad R hr ⟨fun f => h ⟨f⟩⟩))
  change G.edgeSet.ncard = D n m - 1 at he
  omega

end OMA.R_Erdos561_erdos_561_R1_H2_R1
