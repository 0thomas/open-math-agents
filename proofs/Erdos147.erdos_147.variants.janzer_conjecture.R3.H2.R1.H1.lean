import OMAReductions.R_Erdos147_erdos_147_variants_janzer_conjecture_R3_H2_R1
/-! Bipartite almost regularization by minimal dense vertex sets. -/
open SimpleGraph Finset
open scoped Classical

namespace RegularCut
variable {V : Type} [DecidableEq V] (w : V → V → ℕ)

def mass (s t : Finset V) := ∑ x ∈ s, ∑ y ∈ t, w x y

lemma flipMass (hw : ∀ x y, w x y = w y x) (s t : Finset V) :
    mass w s t = mass w t s := by
  unfold mass
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => hw x y

lemma monoMass {s t u v : Finset V} (h : s ⊆ u) (g : t ⊆ v) :
    mass w s t ≤ mass w u v :=
  (sum_le_sum_of_subset h).trans (sum_le_sum fun _ _ => sum_le_sum_of_subset g)

lemma insertMass (hw : ∀ x y, w x y = w y x) (hz : ∀ x, w x x = 0)
    {x : V} {s : Finset V} (hx : x ∉ s) :
    mass w (insert x s) (insert x s) = mass w s s + 2 * ∑ y ∈ s, w x y := by
  unfold mass
  simp only [sum_insert hx, hz, zero_add, sum_add_distrib]
  rw [show (∑ y ∈ s, w y x) = ∑ y ∈ s, w x y from sum_congr rfl fun y _ => hw y x]
  omega

def cut (c : V → Fin 2) (x y : V) := if c x ≠ c y then w x y else 0

lemma cutSymm (hw : ∀ x y, w x y = w y x) (c : V → Fin 2) (x y : V) :
    cut w c x y = cut w c y x := by
  unfold cut
  rw [hw x y]; split_ifs <;> grind

lemma half (hw : ∀ x y, w x y = w y x) (hz : ∀ x, w x x = 0) (s : Finset V) :
    ∃ c, mass w s s ≤ 2 * mass (cut w c) s s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp [mass]⟩
  | @insert x s hx ih =>
    obtain ⟨c,hc⟩ := ih
    let f (i : Fin 2) := Function.update c x i
    have eq (y : V) (hy : y ∈ s) (i : Fin 2) : f i y = c y :=
      Function.update_of_ne (ne_of_mem_of_not_mem hy hx) _ _
    have add : (∑ y ∈ s, cut w (f 0) x y) + (∑ y ∈ s, cut w (f 1) x y) =
        ∑ y ∈ s, w x y := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun y hy => ?_
      unfold cut
      rw [eq y hy, eq y hy]
      have h : c y = 0 ∨ c y = 1 := by omega
      rcases h with h|h <;> simp [h,f]
    have aux (i : Fin 2) : mass (cut w (f i)) s s = mass (cut w c) s s := by
      refine sum_congr rfl fun y hy => sum_congr rfl fun z hzz => ?_
      simp only [cut, eq y hy, eq z hzz]
    have ins (i : Fin 2) := insertMass _ (cutSymm w hw (f i))
      (fun z => by simp [cut]) hx
    rw [insertMass w hw hz hx]
    by_cases h : (∑ y ∈ s, w x y) ≤ 2 * ∑ y ∈ s, cut w (f 0) x y
    · exact ⟨f 0, by rw [ins,aux]; omega⟩
    · exact ⟨f 1, by rw [ins,aux]; omega⟩

lemma smallest (s : Finset V) (P : Finset V → Prop) (h : P s) :
    ∃ t ⊆ s, P t ∧ ∀ u ⊆ s, #u < #t → ¬ P u := by
  obtain ⟨t,ht,hm⟩ := exists_min_image (s.powerset.filter P) card
    ⟨s, by simp [h]⟩
  simp only [mem_filter, mem_powerset] at ht hm
  exact ⟨t,ht.1,ht.2, fun u hu lt pu => lt.not_ge (hm u ⟨hu,pu⟩)⟩

lemma blocks (f : V → ℕ) (b A E l : ℕ) (s : Finset V) (h : #s ≤ l*b)
    (bound : ∀ t ⊆ s, #t ≤ b → A * (∑ x ∈ t, f x) ≤ E) :
    A * (∑ x ∈ s, f x) ≤ l*E := by
  induction l generalizing s with
  | zero =>
    simp at h
    simp [h]
  | succ l ih =>
    by_cases hb : b ≤ #s
    · obtain ⟨t,ht,he⟩ := exists_subset_card_eq hb
      rw [Nat.succ_mul] at h
      have g := ih (s \ t) (by rw [card_sdiff_of_subset ht]; omega)
        (fun u hu => bound u (hu.trans sdiff_subset))
      rw [← sum_sdiff ht, mul_add, Nat.succ_mul]
      exact Nat.add_le_add g (bound t ht he.le)
    · exact (bound s Subset.rfl (by omega)).trans (by rw [Nat.succ_mul]; omega)

lemma smallMass {p a C n e m z D : ℕ} (ha : 0 < a) (hd : D = 16^p)
    (h : C^p * n^(p+a) < e^p) (hm : D*m ≤ n)
    (hz : z^p ≤ C^p * m^(p+a)) (hp : 0 < p) :
    4*(4*D)*z ≤ e := by
  apply (Nat.pow_le_pow_iff_left hp.ne').mp
  have hd1 : 1 ≤ D := by rw [hd]; exact Nat.one_le_pow _ _ (by decide)
  have g : (4*(4*D))^p ≤ D^(p+a) := by
    rw [show 4*(4*D) = D*16 by ring, mul_pow, pow_add]
    exact Nat.mul_le_mul_left _ (by
      calc
        16^p = D^1 := by rw [pow_one,hd]
        _ ≤ D^a := Nat.pow_le_pow_right hd1 ha)
  rw [mul_pow]
  calc
    _ ≤ D^(p+a) * (C^p * m^(p+a)) := Nat.mul_le_mul g hz
    _ = C^p * (D*m)^(p+a) := by rw [mul_pow]; ring
    _ ≤ C^p * n^(p+a) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)
    _ ≤ _ := h.le

lemma prune (hw : ∀ x y, w x y = w y x) (hz : ∀ x, w x x = 0)
    (s : Finset V) (d : ℕ) (h : 2*d*#s < mass w s s) :
    ∃ t ⊆ s, 0 < #t ∧ ∀ x ∈ t, d ≤ ∑ y ∈ t, w x y := by
  obtain ⟨t,ht,he,minimal⟩ := smallest s (fun u => 2*d*#u < mass w u u) h
  refine ⟨t,ht,?_,fun x hx => ?_⟩
  · by_contra! bad
    have : t = ∅ := card_eq_zero.mp (by omega)
    simp [this,mass] at he
  · have g := not_lt.mp (minimal (t.erase x) ((erase_subset _ _).trans ht)
      (card_erase_lt_of_mem hx))
    have e := insertMass w hw hz (notMem_erase x t)
    rw [insert_erase hx] at e
    have q := sum_erase_add _ (fun y => w x y) hx
    rw [hz] at q
    have u : #t = #(t.erase x) + 1 := by rw [card_erase_of_mem hx]; have := card_pos.mpr ⟨x,hx⟩; omega
    rw [u,mul_add,mul_one] at he
    omega

lemma removeHigh (hw : ∀ x y, w x y = w y x) (s : Finset V) (A : Finset V)
    (ha : A ⊆ s) (h : 4 * mass w A s ≤ mass w s s) :
    mass w s s ≤ 2 * mass w (s \ A) (s \ A) := by
  have e (t : Finset V) : mass w (s \ A) t + mass w A t = mass w s t := sum_sdiff ha
  have g := e s
  rw [flipMass w hw (s \ A) s] at g
  have q := e (s \ A)
  have b := monoMass w (Subset.refl A) (sdiff_subset (s := s) (t := A))
  omega

lemma trim (hw : ∀ x y, w x y = w y x) (hz : ∀ x, w x x = 0)
    {p a C D d : ℕ} (hp : 0 < p) (ha : 0 < a) (hd : D = 16^p)
    (s : Finset V) (hs : 4*D ≤ #s)
    (he : C^p * (#s)^(p+a) < (mass w s s)^p)
    (hm : ∀ u ⊆ s, #u < #s → ¬ C^p * (#u)^(p+a) < (mass w u u)^p)
    (lo : 8*d*#s ≤ mass w s s) (hi : mass w s s ≤ 16*d*#s) :
    ∃ t ⊆ s, 0 < #t ∧ ∀ x ∈ t, d ≤ ∑ y ∈ t, w x y ∧
      (∑ y ∈ t, w x y) ≤ (16*(4*D))*d := by
  let L := 4*D
  have hD : 1 < D := by rw [hd]; exact one_lt_pow₀ (by decide) hp.ne'
  have hL : 0 < L := by unfold L; omega
  have hn : 0 < #s := hL.trans_le hs
  let A := s.filter fun x => (16*L)*d < ∑ y ∈ s, w x y
  have sub : A ⊆ s := filter_subset _ _
  have ep : 0 < mass w s s := Nat.pos_of_ne_zero fun z => by
    rw [z,zero_pow hp.ne'] at he; omega
  have dp : 0 < d := Nat.pos_of_ne_zero fun z => by simp [z] at hi; omega
  have size : L * #A ≤ #s := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 16*d by positivity)
    calc
      _ = ∑ _x ∈ A, (16*L)*d := by simp; ring
      _ ≤ mass w A s := sum_le_sum fun x hx => (mem_filter.mp hx).2.le
      _ ≤ mass w s s := monoMass w sub Subset.rfl
      _ ≤ _ := hi
  let b := #s/L + 1
  have hb : #s ≤ L*b := by
    unfold b
    rw [mul_add,mul_one]
    have := Nat.div_add_mod (#s) L
    have := Nat.mod_lt (#s) hL
    omega
  have ub : L*b ≤ 2*#s := by
    unfold b
    rw [mul_add,mul_one]
    have := Nat.div_add_mod (#s) L
    change L ≤ #s at hs
    omega
  have bound : 4 * mass w A s ≤ mass w s s := by
    rw [flipMass w hw A s]
    apply Nat.le_of_mul_le_mul_left _ hL
    rw [← mul_assoc,mul_comm L 4]
    apply blocks (fun x => ∑ y ∈ A, w x y) b _ _ L s hb
    intro t ht ht'
    have small : D * #(t ∪ A) ≤ #s := by
      have q := Nat.mul_le_mul_left L ((card_union_le t A).trans (Nat.add_le_add_right ht' (#A)))
      rw [mul_add] at q
      unfold L at *
      rw [mul_assoc 4 D #(t ∪ A)] at q
      omega
    have lt : #(t ∪ A) < #s := by
      have := Nat.mul_le_mul_right #(t ∪ A) hD
      rw [Nat.succ_mul,one_mul] at this
      omega
    exact (Nat.mul_le_mul_left _ (monoMass w (subset_union_left (s₂ := A) (s₁ := t))
      subset_union_right)).trans (smallMass ha hd he small
        (not_lt.mp (hm _ (union_subset ht sub) lt)) hp)
  have rem := removeHigh w hw s A sub bound
  have g : 2*d*#(s \ A) < mass w (s \ A) (s \ A) := by
    have q := Nat.mul_le_mul_left (2*d) (card_le_card (show s \ A ⊆ s from sdiff_subset))
    rw [mul_assoc] at lo
    rw [mul_assoc 2 d (#s)] at q
    omega
  obtain ⟨t,ht,pt,lower⟩ := prune w hw hz _ d g
  refine ⟨t,ht.trans sdiff_subset,pt,fun x hx => ⟨lower x hx,?_⟩⟩
  have q := mem_sdiff.mp (ht hx)
  exact (sum_le_sum_of_subset (ht.trans sdiff_subset)).trans
    (not_lt.mp fun z => q.2 (mem_filter.mpr ⟨q.1,z⟩))

lemma scale {n e p a H : ℕ} (_hp : 0 < p) (hn : 0 < n) (hh : 1 ≤ H)
    (he : (16*H)^p * n^(p+a) < e^p) :
    ∃ d, H ≤ d ∧ n^a < d^p ∧ 8*d*n ≤ e ∧ e ≤ 16*d*n := by
  have g : 16*H*n < e := by
    by_contra! bad
    apply he.not_ge
    rw [pow_add, ← mul_assoc, ← mul_pow]
    exact (Nat.pow_le_pow_left bad p).trans (Nat.le_mul_of_pos_right _ (by positivity))
  let d := e/(8*n)
  have pos : 0 < 8*n := by positivity
  have hd : H ≤ d := (Nat.le_div_iff_mul_le pos).mpr (by nlinarith)
  have lo : 8*d*n ≤ e := by
    rw [mul_comm 8 d,mul_assoc]
    exact Nat.div_mul_le_self _ _
  have hi : e ≤ 16*d*n := by
    have q : e < (d+1)*(8*n) := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self d)
    nlinarith
  refine ⟨d,hd,?_,lo,hi⟩
  by_contra! bad
  apply he.not_ge
  calc
    _ ≤ (16*d*n)^p := Nat.pow_le_pow_left hi _
    _ = 16^p * (n^p*d^p) := by simp only [mul_pow]; ring
    _ ≤ (16*H)^p * n^(p+a) := by
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.mul_le_mul_left _ bad)

lemma rowBound (h : ∀ x y, w x y ≤ 1) (x : V) (s : Finset V) :
    (∑ y ∈ s, w x y) ≤ #s := by
  simpa using sum_le_sum (s := s) (fun y _ => h x y)

lemma extract (hw : ∀ x y, w x y = w y x) (hz : ∀ x, w x x = 0)
    (h1 : ∀ x y, w x y ≤ 1) {p a M D : ℕ} (hp : 0 < p) (ha : 0 < a)
    (hd : D = 16^p) (u : Finset V)
    (h : (16*(4*D+M+1))^p * (#u)^(p+a) < (mass w u u)^p) :
    ∃ t : Finset V, ∃ d : ℕ, M ≤ #t ∧ (#t)^a < d^p ∧ ∀ x ∈ t,
      d ≤ ∑ y ∈ t, w x y ∧ (∑ y ∈ t, w x y) ≤ (16*(4*D))*d := by
  obtain ⟨s,hs,he,hm⟩ := smallest u
    (fun s => (16*(4*D+M+1))^p * (#s)^(p+a) < (mass w s s)^p) h
  have hn : 0 < #s := by
    by_contra! bad
    have : s = ∅ := card_eq_zero.mp (by omega)
    simp [this,mass,zero_pow hp.ne'] at he
  obtain ⟨d,hd',dense,lo,hi⟩ := scale hp hn (by omega) he
  have large : 4*D ≤ #s := by
    have q : mass w s s ≤ #s * #s := by
      simpa [mass] using sum_le_sum (s := s) (fun x _ => rowBound w h1 x s)
    have := Nat.le_of_mul_le_mul_right (lo.trans q) hn
    omega
  obtain ⟨t,ht,pt,degs⟩ := trim w hw hz hp ha hd s large he
    (fun v hv => hm v (hv.trans hs)) lo hi
  obtain ⟨x,hx⟩ := card_pos.mp pt
  exact ⟨t,d,le_trans (by omega : M ≤ d) ((degs x hx).1.trans (rowBound w h1 x t)),
    lt_of_le_of_lt (Nat.pow_le_pow_left (card_le_card ht) _) dense,degs⟩

noncomputable def wt (G : SimpleGraph V) (x y : V) : ℕ := if G.Adj x y then 1 else 0

lemma rowDegree [Fintype V] (G : SimpleGraph V) (v : V) :
    (∑ y, wt G v y) = G.degree v := by
  rw [← card_neighborFinset_eq_degree,
    show G.neighborFinset v = univ.filter (G.Adj v) by ext; simp, card_filter]
  rfl

lemma realize (G : SimpleGraph V) (c : V → Fin 2) (t : Finset V) :
    ∃ B : SimpleGraph (Fin #t), B.IsContained G ∧ B.IsBipartite ∧
      ∀ v, ∃ x ∈ t, B.degree v = ∑ y ∈ t, cut (wt G) c x y := by
  let e : Fin #t ≃ ↥t := (Fintype.equivFinOfCardEq (by simp)).symm
  let f (v : Fin #t) : V := e v
  let B : SimpleGraph (Fin #t) := {
    Adj := fun i j => G.Adj (f i) (f j) ∧ c (f i) ≠ c (f j)
    symm := ⟨fun i j h => ⟨h.1.symm,h.2.symm⟩⟩
    loopless := ⟨fun i h => h.2 rfl⟩ }
  refine ⟨B,⟨⟨⟨f,fun h => h.1⟩,fun i j h => e.injective (Subtype.ext h)⟩⟩,
    ⟨Coloring.mk (fun i => c (f i)) (fun h => h.2)⟩,fun v => ⟨f v,(e v).property,?_⟩⟩
  rw [← rowDegree, ← sum_attach t (cut (wt G) c (f v))]
  refine sum_equiv e (by simp) fun i _ => ?_
  unfold cut wt
  simp only [B, f]
  split_ifs <;> grind

end RegularCut

open RegularCut

theorem OMA.solution : OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R3_H2_R1.H1 := by
  intro r hr k hk
  let p := r*k
  let a := (r-2)*k+r
  have hp : 0 < p := Nat.mul_pos (by omega) hk
  have ha : 0 < a := by unfold a; omega
  let D := 16^p
  refine ⟨16*(4*D),by unfold D; positivity,fun M => ?_⟩
  let C := 16*(4*D+M+1)
  refine ⟨C,1,fun n hn G h => ?_⟩
  have expo : 2*r*k+r = p+a+2*k := by
    unfold p a
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right k (show 2 ≤ r by omega)
    rw [mul_assoc]
    omega
  rw [expo,pow_add,← mul_assoc] at h
  have base : C^p * n^(p+a) < G.edgeFinset.card^p :=
    lt_of_not_ge fun bad => h.not_ge (Nat.mul_le_mul_right _ bad)
  have symw : ∀ x y, wt G x y = wt G y x := by
    intro x y
    simp only [wt, G.adj_comm x y]
  obtain ⟨c,hc⟩ := half (wt G) symw (fun x => by simp [wt]) univ
  have eq : mass (wt G) univ univ = 2 * G.edgeFinset.card := by
    unfold mass
    simp_rw [rowDegree]
    exact G.sum_degrees_eq_twice_card_edges
  have large : C^p * (#(univ : Finset (Fin n)))^(p+a) < (mass (cut (wt G) c) univ univ)^p := by
    rw [card_univ,Fintype.card_fin]
    exact base.trans_le (Nat.pow_le_pow_left (by omega) _)
  obtain ⟨t,d,ht,hd,degs⟩ := extract _ (cutSymm _ symw c) (fun x => by simp [cut])
    (fun x y => by unfold cut wt; split_ifs <;> decide) (M := M) (D := D) hp ha rfl univ large
  obtain ⟨B,sub,bip,rows⟩ := realize G c t
  refine ⟨#t,d,B,ht,sub,bip,hd,fun v => ?_⟩
  obtain ⟨x,hx,eqx⟩ := rows v
  rw [eqx]
  exact degs x hx
