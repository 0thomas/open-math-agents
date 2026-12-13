import OMAReductions.R_Erdos595_erdos_595_R2_H1_R1

namespace OMA.R_Erdos595_erdos_595_R2_H1_R1_H1_R1

open SimpleGraph

/-- A translated Schur problem. Colours may depend on the starting point,
but reversing a step preserves its colour. -/
def H1 : Prop :=
  ∃ (A : Type) (_ : AddCommGroup A) (D : Set A), (
  0 ∉ D ∧ (∀ a ∈ D, -a ∈ D) ∧
  ∀ a b c : A, a ∈ D → b ∈ D → c ∈ D → a + b ∈ D → b + c ∈ D → a + b + c ∉ D) ∧
    ∀ d : A → A → ℕ, (∀ x a, d x a = d (x+a) (-a)) →
      ∃ x a b, a ∈ D ∧ b ∈ D ∧ a+b ∈ D ∧
        d x a = d (x+a) b ∧ d x a = d x (a+b)

/-- Every finite table of positions, even with repetitions, induces
a four-clique-free difference graph. -/
def H2 : Prop :=
  ∀ (A : Type) [AddCommGroup A] (D : Set A), (
  0 ∉ D ∧ (∀ a ∈ D, -a ∈ D) ∧
  ∀ a b c : A, a ∈ D → b ∈ D → c ∈ D → a + b ∈ D → b + c ∈ D → a + b + c ∉ D) →
    ∀ (n : ℕ) (p : Fin n → A), ∃ G : SimpleGraph (Fin n),
      G.CliqueFree 4 ∧ ∀ i j, G.Adj i j ↔ p j - p i ∈ D

theorem difference_graph : H2 := by
  intro A inst D h n p
  let G : SimpleGraph (Fin n) := {
    Adj := fun i j => p j - p i ∈ D
    symm := ⟨fun i j hij => by simpa using h.2.1 (p j - p i) hij⟩
    loopless := ⟨fun i => by simp [h.1]⟩ }
  refine ⟨G,?_,fun _ _ => Iff.rfl⟩
  rw [cliqueFree_iff, isEmpty_iff]
  intro f
  let q (i : Fin 4) := p (f i)
  have step (i j : Fin 4) (hne : i ≠ j) : q j - q i ∈ D :=
    f.topEmbedding.map_adj_iff.mpr hne
  have join (i j k : Fin 4) : q j - q i + (q k - q j) = q k - q i := by
    rw [add_comm, sub_add_sub_cancel]
  apply h.2.2 _ _ _ (step 0 1 (by decide)) (step 1 2 (by decide)) (step 2 3 (by decide))
  · rw [join]; exact step 0 2 (by decide)
  · rw [join]; exact step 1 3 (by decide)
  · rw [join,join]; exact step 0 3 (by decide)

theorem main : H1 → H2 → OMA.R_Erdos595_erdos_595_R2_H1_R1.H1 := by
  classical
  rintro ⟨A,inst,D,sparse,schur⟩ finiteGraph
  apply OMA.R_Erdos595_erdos_595_R2_H1_R1.from_finite_realizations
  let X := {e : Sym2 A // ∃ x y : A, e = s(x,y) ∧ y - x ∈ D}
  let T (a b c : X) := ∃ x y z : A, a.val = s(x,y) ∧ b.val = s(y,z) ∧ c.val = s(z,x)
  refine ⟨X,T,?_,?_⟩
  · intro colour
    let paint (e : Sym2 A) := if h : ∃ x y : A, e = s(x,y) ∧ y - x ∈ D then
      colour ⟨e,h⟩ else 0
    have read (e : X) : paint e.val = colour e := dif_pos e.property
    obtain ⟨x,a,b,ha,hb,hab,u,v⟩ := schur (fun x a => paint s(x,x+a))
      (fun x a => by rw [add_neg_cancel_right,Sym2.eq_swap])
    let edge (y t : A) (ht : t ∈ D) : X :=
      ⟨s(y,y+t),y,y+t,rfl,by simpa using ht⟩
    refine ⟨edge x a ha,edge (x+a) b hb,edge x (a+b) hab,?_,?_,?_⟩
    · exact ⟨x,x+a,x+a+b,rfl,rfl,by change s(x,x+(a+b)) = s(x+a+b,x); rw [add_assoc,Sym2.eq_swap]⟩
    · rw [← read,← read]; exact u
    · rw [← read,← read]; exact v
  · intro S
    choose l r eq mem using fun e : S => e.val.property
    let P := (Finset.univ.image l) ∪ (Finset.univ.image r)
    let enc := Fintype.equivFin ↥P
    let pos (i : Fin (Fintype.card ↥P)) := (enc.symm i).val
    obtain ⟨G,free,adj⟩ := finiteGraph A D sparse _ pos
    have left (e : S) : l e ∈ P := Finset.mem_union_left _ (Finset.mem_image_of_mem l (Finset.mem_univ e))
    have right (e : S) : r e ∈ P := Finset.mem_union_right _ (Finset.mem_image_of_mem r (Finset.mem_univ e))
    by_cases h : Nonempty S
    · let code (x : A) := if hx : x ∈ P then enc ⟨x,hx⟩ else enc ⟨l h.some,left _⟩
      have decode (x : A) (hx : x ∈ P) : pos (code x) = x := by simp [pos,code,hx]
      have ok (e : S) : Sym2.map code e.val.val ∈ G.edgeSet := by
        rw [eq e]
        change s(code (l e),code (r e)) ∈ G.edgeSet
        rw [mem_edgeSet,adj,decode _ (left e),decode _ (right e)]
        exact mem e
      refine ⟨_,G,free,fun e => ⟨_,ok e⟩,?_⟩
      rintro a b c ⟨x,y,z,u,v,w⟩
      exact ⟨code x,code y,code z,congrArg (Sym2.map code) u,
        congrArg (Sym2.map code) v,congrArg (Sym2.map code) w⟩
    · exact ⟨_,G,free,fun e => (h ⟨e⟩).elim,fun e => (h ⟨e⟩).elim⟩

end OMA.R_Erdos595_erdos_595_R2_H1_R1_H1_R1
