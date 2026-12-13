import OMAReductions.R_Erdos595_erdos_595_R2

namespace OMA.R_Erdos595_erdos_595_R2_H1_R2

open SimpleGraph

/-- Find a family of increasing triples Ramsey for pair colourings. For each
four points, at some point the other three must meet different link components.
Even pairs in no triple are allowed as isolated vertices of each link. -/
def H1 : Prop :=
  ∃ (V : Type) (_ : LinearOrder V) (T : V → V → V → Prop),
    (∀ x y z : V, T x y z → x < y ∧ y < z) ∧
    (∀ c : V → V → ℕ, ∃ x y z : V, T x y z ∧ c x y = c y z ∧ c x y = c x z) ∧
    ∀ f : Fin 4 → V, Function.Injective f →
      ∃ i j k : Fin 4, i ≠ j ∧ i ≠ k ∧ ¬ Relation.EqvGen
        (fun y z => T (f i) y z ∨ T y (f i) z ∨ T y z (f i)) (f j) (f k)

/-- Finite restriction and relabelling. Induce the symmetric relation on
the range of p, then enumerate this finite range. -/
def H2 : Prop :=
  ∀ (W : Type) (R : W → W → Prop), (∀ a b : W, R a b → R b a) →
    (∀ a : W, ¬ R a a) →
    (¬ ∃ f : Fin 4 → W, ∀ i j : Fin 4, i ≠ j → R (f i) (f j)) →
    ∀ (I : Type) [Finite I] (p : I → W), ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.CliqueFree 4 ∧ ∃ q : I → Fin n,
        (∀ i j : I, p i = p j → q i = q j) ∧ ∀ i j : I, R (p i) (p j) → G.Adj (q i) (q j)

theorem main : H1 → H2 → OMA.R_Erdos595_erdos_595_R2.H1 := by
  classical
  rintro ⟨V, ord, T, inc, ram, sep⟩ restrict
  letI : LinearOrder V := ord
  let X := {p : V × V // p.1 < p.2}
  let U := fun a b c : X =>
    a.val.2 = b.val.1 ∧ a.val.1 = c.val.1 ∧ b.val.2 = c.val.2 ∧
      T a.val.1 a.val.2 b.val.2
  refine ⟨X, U, ?_, ?_⟩
  · intro colour
    let d := fun x y : V => if h : x < y then colour ⟨(x,y),h⟩ else 0
    obtain ⟨x,y,z,t,e,g⟩ := ram d
    obtain ⟨h,l⟩ := inc x y z t
    have m := lt_trans h l
    refine ⟨⟨(x,y),h⟩, ⟨(y,z),l⟩, ⟨(x,z),m⟩, ⟨rfl,rfl,rfl,t⟩, ?_⟩
    simpa only [d, dif_pos h, dif_pos l, dif_pos m] using And.intro e g
  intro S
  let Linked := fun x : V => Relation.EqvGen (fun y z => T x y z ∨ T y x z ∨ T y z x)
  let W := V × Set V
  let P := fun x y : V => (x, {z : V | Linked x y z})
  have same (x y z : V) (h : Linked x y z) : P x y = P x z := by
    refine Prod.ext ?_ ?_
    · rfl
    ext w
    exact ⟨fun a => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) a,
      fun a => Relation.EqvGen.trans _ _ _ h a⟩
  let R := fun a b : W => a.1 ≠ b.1 ∧ a = P a.1 b.1 ∧ b = P b.1 a.1
  have free : ¬ ∃ f : Fin 4 → W, ∀ i j : Fin 4, i ≠ j → R (f i) (f j) := by
    rintro ⟨f,h⟩
    have inj : Function.Injective (fun i => (f i).1) :=
      fun i j eq => Classical.byContradiction fun ne => (h i j ne).1 eq
    obtain ⟨i,j,k,ij,ik,bad⟩ := sep _ inj
    have eq := (h i j ij).2.1.symm.trans (h i k ik).2.1
    apply bad
    change (f k).1 ∈ (P (f i).1 (f j).1).2
    rw [eq]
    exact Relation.EqvGen.refl _
  let p := fun i : S × Bool =>
    let a := i.1.val.val
    if i.2 then P a.2 a.1 else P a.1 a.2
  obtain ⟨n,G,g,q,join,adj⟩ := restrict W R (fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩)
    (fun _ h => h.1 rfl) free _ p
  have edge (a : S) : G.Adj (q (a,false)) (q (a,true)) :=
    adj _ _ ⟨a.val.property.ne,rfl,rfl⟩
  refine ⟨n,G,g,fun a => ⟨s(q (a,false),q (a,true)), by rw [mem_edgeSet]; exact edge a⟩, ?_⟩
  rintro a b c ⟨ab,ac,bc,t⟩
  have hx : q (a,false) = q (c,false) := by
    apply join
    change P a.val.val.1 a.val.val.2 = P c.val.val.1 c.val.val.2
    rw [← ac, ← bc]
    exact same _ _ _ (Relation.EqvGen.rel _ _ (Or.inl t))
  have hy : q (a,true) = q (b,false) := by
    apply join
    change P a.val.val.2 a.val.val.1 = P b.val.val.1 b.val.val.2
    rw [← ab]
    exact same _ _ _ (Relation.EqvGen.rel _ _ (Or.inr (Or.inl t)))
  have hz : q (b,true) = q (c,true) := by
    apply join
    change P b.val.val.2 b.val.val.1 = P c.val.val.2 c.val.val.1
    rw [← ab, ← ac, ← bc]
    exact (same _ _ _ (Relation.EqvGen.rel _ _ (Or.inr (Or.inr t)))).symm
  refine ⟨q (a,false), q (a,true), q (b,true), rfl, ?_, ?_⟩
  · rw [hy]
  · rw [hx, hz]
    exact Sym2.eq_swap

end OMA.R_Erdos595_erdos_595_R2_H1_R2
