import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1
import Mathlib

-- Credit: @para1lel
/-
# A small distribution of cuts on the dense residual

Delete the pivot and its independent neighborhood. The resulting graph has
9 or 10 vertices. If it has at most 17 edges the empty cut works. Otherwise
the edge density is at least 2/5. Deleting a minimum-degree vertex does not
decrease density. Thus we can construct a covering family recursively, by
adding one vertex adjacent to an independent set and checking a relabeling.

For each residual graph in this family we give a short list of cuts. Every
vertex outside the residual has an independent neighborhood in it, and the
pivot is on the complement side. For each possible independent neighborhood,
the list has average internal cost plus 12 times that vertex's average cost
strictly below 35 (counting ordered pairs). Summing over the at most 12
outside vertices proves that some cut costs at most 34. No maximality or
forbidden homomorphic image is needed.

The tables were found with nauty geng, graph isomorphisms and small linear
programs. The kernel verifies all extensions, permutations and inequalities.
-/

namespace DenseCuts

open Finset SimpleGraph
open scoped Classical

private def bit (x i : ℕ) := x.testBit i
private def edge (g i j : ℕ) :=
  if i = j then false else bit g (10*max i j + min i j)
private def extend (n g x : ℕ) := g % (1 <<< (10*n)) ||| (x <<< (10*n))

private def masks (g : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | n+1 => (masks g n).flatMap fun x =>
      if (g >>> (10*n)) &&& x = 0 then [x,x ||| (1 <<< n)] else [x]

private def tally (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tally f n + f n

private def size (g n : ℕ) := tally (fun i => tally (fun j =>
    (bit g (10*i+j)).toNat) i) n

private def candidates (n g : ℕ) := (masks g n).filter fun x =>
  decide (n*(n+1) ≤ 5*(size g n + tally (fun i => (bit x i).toNat) n))

private def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && every p n

private def pos (p i : ℕ) := (p >>> (4*i)) % 16
private def matchesGraph (n g h p : ℕ) : Bool :=
  every (fun i => (pos p i < n) && every (fun j =>
    pos p i != pos p j && (edge h i j == edge g (pos p i) (pos p j))) i) n

private def verify {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], _ => true
  | _::_, [] => false
  | a::as, b::bs => f a b && verify f as bs

private def step (n : ℕ) (next : List ℕ) (g : ℕ) (ps : List ℕ) :=
  verify (fun x p => let i := p >>> 40
                     (i < next.length) && matchesGraph (n+1) (extend n g x) (next.getD i 0) p)
    (candidates n g) ps

private def cost (n g c : ℕ) := 2 * tally (fun i => tally (fun j =>
  (bit g (10*i+j) && (bit c i == bit c j)).toNat) i) n

private def penalty (n c x : ℕ) :=
  min (tally (fun i => (bit x i && bit c i).toNat) n)
    (1+tally (fun i => (bit x i && !bit c i).toNat) n)

private def dual (n g : ℕ) (cuts : List ℕ) :=
  (masks g n).all fun x => decide ((cuts.map (cost n g)).sum +
    24*(cuts.map (fun c => penalty n c x)).sum < 35*cuts.length)

private lemma tally_eq (f : ℕ → ℕ) (n : ℕ) : tally f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally,ih,sum_range_succ]

private lemma every_ok {p : ℕ → Bool} {n : ℕ} (h : every p n = true) {i : ℕ} (hi : i < n) :
    p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
    · exact ih h.2 hi
    · exact h.1

private lemma verify_ok {α β : Type} {p : α → β → Bool} {xs : List α} {ys : List β}
    (h : verify p xs ys = true) {a : α} (ha : a ∈ xs) : ∃ b : β, p a b = true := by
  induction xs generalizing ys with
  | nil => simp at ha
  | cons x xs ih =>
    cases ys with
    | nil => simp [verify] at h
    | cons y ys =>
      rw [verify,Bool.and_eq_true] at h
      rcases List.mem_cons.mp ha with rfl|ha
      · exact ⟨y,h.1⟩
      · exact ih h.2 ha

private lemma edge_lt {i j : ℕ} (g : ℕ) (h : j < i) : edge g i j = bit g (10*i+j) := by
  simp [edge,h.ne',max_eq_left h.le,min_eq_right h.le]

private lemma edge_symm (g i j : ℕ) : edge g i j = edge g j i := by
  simp only [edge,eq_comm (a := i) (b := j),max_comm i j,min_comm i j]

private lemma mask_exists (g n : ℕ) (s : ℕ → Prop)
    (h : ∀ i < n, ∀ j < i, s i → s j → edge g i j = false) :
    ∃ x ∈ masks g n, ∀ i, bit x i = true ↔ i < n ∧ s i := by
  induction n with
  | zero => exact ⟨0,by simp [masks],by simp [bit]⟩
  | succ n ih =>
    obtain ⟨x,hx,he⟩ := ih (fun i hi => h i (by omega))
    rw [masks]
    by_cases hn : s n
    · have hz : (g >>> (10*n)) &&& x = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.zero_testBit]
        by_cases hi : bit x i = true
        · obtain ⟨hi,hs⟩ := (he i).mp hi
          have h' := h n (by omega) i hi hn hs
          rw [edge_lt _ hi] at h'
          simp [show g.testBit (10*n+i) = false from h']
        · simp [show x.testBit i = false from Bool.not_eq_true _ ▸ hi]
      refine ⟨x ||| (1 <<< n),List.mem_flatMap.mpr ⟨x,hx,by simp [hz]⟩,?_⟩
      intro i
      rw [bit,Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,
        Bool.or_eq_true,decide_eq_true_eq,show x.testBit i = true ↔ _ from he i]
      rcases lt_trichotomy i n with hi|rfl|hi
      · simp [hi,hi.ne',show i < n+1 by omega]
      · simp [hn]
      · simp [hi.ne,show ¬ i < n by omega,show ¬ i < n+1 by omega]
    · refine ⟨x,List.mem_flatMap.mpr ⟨x,hx,by split <;> simp⟩,?_⟩
      intro i
      rw [he,Nat.lt_succ_iff_lt_or_eq]
      by_cases hi : i = n
      · simp [hi,hn]
      · simp [hi]

private lemma extend_old {n i j : ℕ} (g x : ℕ) (hn : n ≤ 10) (hi : i < n) (hj : j < n) :
    edge (extend n g x) i j = edge g i j := by
  have ht : 10*max i j+min i j < 10*n := by omega
  simp [edge,extend,bit,Nat.shiftLeft_eq 1,Nat.testBit_or,Nat.testBit_mod_two_pow,
    Nat.testBit_shiftLeft,ht,not_le.mpr ht]

private lemma extend_new {n i : ℕ} (g x : ℕ) (hi : i < n) :
    edge (extend n g x) n i = bit x i := by
  rw [edge_lt _ hi]
  simp [extend,bit,Nat.shiftLeft_eq 1,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]

private abbrev V := Fin 25
private abbrev Graph := SimpleGraph V

private structure Lab (K : Graph) (S : Finset V) (n g : ℕ) where
  f : ℕ → V
  inj : Set.InjOn f ↑(range n)
  img : (range n).image f = S
  adj : ∀ i < n, ∀ j < i, edge g i j = true ↔ K.Adj (f i) (f j)

variable {K : Graph} {S : Finset V} {n g h : ℕ}

private lemma Lab.mem (L : Lab K S n g) {i : ℕ} (hi : i < n) : L.f i ∈ S :=
  L.img.subset (mem_image_of_mem L.f (mem_range.mpr hi))

private lemma Lab.card (L : Lab K S n g) : S.card = n :=
  L.img ▸ (card_image_of_injOn L.inj).trans (card_range n)

private lemma Lab.adjacent (L : Lab K S n g) {i j : ℕ} (hi : i < n) (hj : j < n) :
    edge g i j = true ↔ K.Adj (L.f i) (L.f j) := by
  rcases lt_trichotomy i j with hij|rfl|hij
  · rw [edge_symm,L.adj j hj i hij,adj_comm]
  · simp [edge]
  exact L.adj i hi j hij

private lemma Lab.relabel (L : Lab K S n g) {p : ℕ} (hp : matchesGraph n g h p = true) :
    Nonempty (Lab K S n h) := by
  have hpi {i} (hi : i < n) := Bool.and_eq_true_iff.mp (every_ok hp hi)
  have hb {i} (hi : i < n) : pos p i < n := of_decide_eq_true (hpi hi).1
  have hpair {i j} (hi : i < n) (hj : j < i) : pos p i ≠ pos p j ∧
      edge h i j = edge g (pos p i) (pos p j) := by
    simpa using every_ok (hpi hi).2 hj
  let f := fun i => L.f (pos p i)
  have hfi : Set.InjOn f ↑(range n) := by
    intro i hi j hj e
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have he := L.inj (mem_range.mpr (hb hi')) (mem_range.mpr (hb hj')) e
    rcases lt_trichotomy i j with hi|he'|hj
    · exact False.elim ((hpair hj' hi).1 he.symm)
    · exact he'
    · exact False.elim ((hpair hi' hj).1 he)
  refine ⟨⟨f,hfi,?_,?_⟩⟩
  · apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact L.mem (hb (mem_range.mp hi))
    · rw [L.card,card_image_of_injOn hfi,card_range]
  · intro i hi j hj
    rw [(hpair hi hj).2]
    exact L.adjacent (hb hi) (hb (by omega : j < n))

private lemma Lab.adjoin (L : Lab K S n g) (hn : n < 10) {v : V} (hv : v ∉ S)
    {x : ℕ} (hx : ∀ i < n, bit x i = true ↔ K.Adj v (L.f i)) :
    Nonempty (Lab K (insert v S) (n+1) (extend n g x)) := by
  let f := fun i => if i = n then v else L.f i
  have he {i} (hi : i < n) : f i = L.f i := if_neg hi.ne
  have hn' : f n = v := if_pos rfl
  refine ⟨⟨f,?_,?_,?_⟩⟩
  · intro i hi j hj e
    rcases Nat.lt_succ_iff_lt_or_eq.mp (mem_range.mp hi) with hi|rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp (mem_range.mp hj) with hj|rfl
    · rw [he hi,he hj] at e
      exact L.inj (mem_range.mpr hi) (mem_range.mpr hj) e
    · rw [he hi,hn'] at e
      exact False.elim (hv (e ▸ L.mem hi))
    · rw [he hj,hn'] at e
      exact False.elim (hv (e.symm ▸ L.mem hj))
    · rfl
  · rw [range_add_one,image_insert,hn',image_congr (g := L.f) (fun _ h => he (mem_range.mp h)),L.img]
  · intro i hi j hj
    have hj' : j < n := by omega
    rw [he hj']
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
    · rw [he hi,extend_old g x hn.le hi hj']
      exact L.adj i hi _ hj
    rw [hn',extend_new g x hj']
    exact hx j hj'

private def Step (n : ℕ) (as bs : List ℕ) : Prop := ∀ g ∈ as, ∀ x ∈ candidates n g,
  ∃ h ∈ bs, ∃ p, matchesGraph (n+1) (extend n g x) h p = true

private lemma step_ok {as bs : List ℕ} {ps : List (List ℕ)}
    (h : verify (step n bs) as ps = true) : Step n as bs := by
  intro g hg x hx
  obtain ⟨ys,hy⟩ := verify_ok h hg
  obtain ⟨p,hp⟩ := verify_ok hy hx
  have e := Bool.and_eq_true_iff.mp hp
  have hl : p >>> 40 < bs.length := of_decide_eq_true e.1
  refine ⟨bs.getD (p >>> 40) 0,?_,p,e.2⟩
  rw [List.getD_eq_getElem _ _ hl]
  exact List.getElem_mem _

private lemma join_steps {as bs cs : List ℕ} (ha : Step n as cs) (hb : Step n bs cs) :
    Step n (as ++ bs) cs := by
  intro g hg
  exact (List.mem_append.mp hg).elim (ha g) (hb g)

private def Good (n : ℕ) (gs : List ℕ) := ∀ g ∈ gs, ∃ cs, dual n g cs = true

private lemma good_of_verify {gs : List ℕ} {cs : List (List ℕ)}
    (h : verify (dual n) gs cs = true) : Good n gs := fun _ hg => verify_ok h hg

private lemma join_good {as bs : List ℕ} (ha : Good n as) (hb : Good n bs) :
    Good n (as ++ bs) := by
  intro g hg
  exact (List.mem_append.mp hg).elim (ha g) (hb g)

private lemma Lab.sum (L : Lab K S n g) (f : V → ℕ) :
    (∑ v ∈ S, f v) = ∑ i ∈ range n, f (L.f i) :=
  (congrArg (fun t => ∑ v ∈ t, f v) L.img.symm).trans (sum_image L.inj)

private lemma double_sum {α : Type} (f : α → α → ℕ) (hf : ∀ x y, f x y = f y x)
    (h0 : ∀ x, f x x = 0) (a : ℕ → α) (n : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range n, f (a i) (a j)) =
      2 * ∑ i ∈ range n, ∑ j ∈ range i, f (a i) (a j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ (fun i => ∑ j ∈ range i, f (a i) (a j)),
      sum_range_succ (fun j => f (a n) (a j)),h0]
    simp only [sum_range_succ _ n,sum_add_distrib]
    have he := sum_congr (s₁ := range n) rfl (fun i _ => hf (a i) (a n))
    rw [he,ih]
    ring

private noncomputable def indic (K : Graph) (v w : V) : ℕ := if K.Adj v w then 1 else 0
private noncomputable def deg (K : Graph) (S : Finset V) (v : V) := ∑ w ∈ S, indic K v w
private noncomputable def total (K : Graph) (S : Finset V) := ∑ v ∈ S, deg K S v

private lemma isymm (K : Graph) (v w : V) : indic K v w = indic K w v := by
  simp only [indic,adj_comm (u := v) (v := w)]

private lemma total_eq (L : Lab K S n g) : total K S = 2*size g n := by
  unfold total deg
  simp only [L.sum]
  rw [double_sum (indic K) (isymm K) (by simp [indic])]
  simp only [size,tally_eq]
  congr 1
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  have he := L.adj i (mem_range.mp hi) j (mem_range.mp hj)
  rw [edge_lt _ (mem_range.mp hj)] at he
  rw [indic,← he]
  cases bit g (10*i+j) <;> simp

private lemma erase_total {v : V} (hv : v ∈ S) :
    total K S = total K (S.erase v) + 2*deg K S v := by
  have hsum (x : V) : deg K S x = deg K (S.erase v) x + indic K v x := by
    rw [isymm K v x,deg,deg,sum_erase_add _ _ hv]
  have hd : (∑ x ∈ S.erase v, indic K v x) = deg K S v := by
    have := sum_erase_add S (indic K v) hv
    simpa [indic,deg] using this
  rw [total,← sum_erase_add S _ hv]
  rw [sum_congr (s₁ := S.erase v) rfl (fun i _ => hsum i),sum_add_distrib,hd,total]
  ring

private lemma dense_erase (hc : S.card = n+1) (hd : 2*((n+1)*n) ≤ 5 * total K S) :
    ∃ v ∈ S, 2*(n*(n-1)) ≤ 5 * total K (S.erase v) := by
  obtain ⟨v,hv,hmin⟩ := exists_min_image S (deg K S) (card_pos.mp (by omega))
  refine ⟨v,hv,?_⟩
  have h : (n+1)*deg K S v ≤ total K S := by
    simpa only [sum_const,smul_eq_mul,hc,total] using sum_le_sum (fun i hi => hmin i hi)
  rcases n with _|n
  · simp
  simp only [Nat.add_sub_cancel]
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < n+1+1)
  have he := congrArg (fun x => (n+1+1)*x) (erase_total (K := K) hv)
  linarith only [he,h,Nat.mul_le_mul_left n hd]

private lemma no_triangle (hk : K.CliqueFree 3) {u a b : V} (ha : K.Adj u a) (hb : K.Adj u b) :
    ¬ K.Adj a b := by
  intro h
  apply hk {u,a,b}
  rw [isNClique_iff]
  refine ⟨?_,by simp [ha.ne,hb.ne,h.ne]⟩
  intro i hi j hj hij
  simp only [mem_coe,mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    first | exact ha | exact hb | exact h | exact ha.symm | exact hb.symm | exact h.symm |
            exact False.elim (hij rfl)

private lemma Lab.neighbors (L : Lab K S n g) (hk : K.CliqueFree 3) (v : V) :
    ∃ x ∈ masks g n, ∀ i < n, bit x i = true ↔ K.Adj v (L.f i) := by
  have ht (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < i) (ha : K.Adj v (L.f i))
      (hb : K.Adj v (L.f j)) : edge g i j = false := by
    rw [← Bool.not_eq_true,L.adj i hi j hj]
    exact no_triangle hk ha hb
  obtain ⟨x,hx,he⟩ := mask_exists g n (fun i => K.Adj v (L.f i)) ht
  exact ⟨x,hx,fun i hi => by simpa [hi] using he i⟩

private def Cover (n : ℕ) (gs : List ℕ) : Prop :=
  ∀ (K : Graph), K.CliqueFree 3 → ∀ S : Finset V, S.card = n → 2*(n*(n-1)) ≤ 5*total K S →
    ∃ g ∈ gs, Nonempty (Lab K S n g)

private lemma initial : Cover 0 [0] := by
  intro K _ S hc _
  rw [card_eq_zero] at hc
  subst S
  exact ⟨0,by simp,⟨⟨fun _ => 0,by simp,by simp,by simp⟩⟩⟩

private lemma more {as bs : List ℕ} (hn : n < 10) (prev : Cover n as) (links : Step n as bs) :
    Cover (n+1) bs := by
  intro K hk S hc hd
  rw [Nat.add_sub_cancel] at hd
  obtain ⟨v,hv,hD⟩ := dense_erase hc hd
  obtain ⟨g,hg,⟨L⟩⟩ := prev K hk (S.erase v) (by rw [card_erase_of_mem hv,hc]; omega) hD
  obtain ⟨x,hx,he⟩ := L.neighbors hk v
  have hdv : deg K S v = tally (fun i => (bit x i).toNat) n := by
    have h' := sum_erase_add S (indic K v) hv
    rw [show indic K v v = 0 by simp [indic],add_zero,L.sum] at h'
    rw [deg,← h',tally_eq]
    apply sum_congr rfl
    intro i hi
    rw [indic,← he i (mem_range.mp hi)]
    cases bit x i <;> simp
  have hx' : x ∈ candidates n g := by
    apply List.mem_filter.mpr
    refine ⟨hx,decide_eq_true ?_⟩
    rw [erase_total hv,total_eq L,hdv] at hd
    rw [Nat.mul_comm n (n+1)]
    omega
  obtain ⟨h,hh,p,hp⟩ := links g hg x hx'
  obtain ⟨L'⟩ := L.adjoin hn (notMem_erase _ _) he
  have hnew := L'.relabel hp
  rw [insert_erase hv] at hnew
  exact ⟨h,hh,hnew⟩

private noncomputable def inside (K : Graph) (A : Finset V) (u v : V) :=
  if K.Adj u v ∧ (u ∈ A ↔ v ∈ A) then (1 : ℕ) else 0

private noncomputable def outside (K : Graph) (R A : Finset V) (w : V) :=
  min (R.filter (fun j => K.Adj w j ∧ j ∈ A)).card
    (R.filter (fun j => K.Adj w j ∧ j ∉ A)).card

private noncomputable def loss (K : Graph) (N R A : Finset V) :=
  (∑ u ∈ R, ∑ w ∈ R, inside K A u w) + 2 * ∑ w ∈ N, outside K R A w

private lemma inside_sum {v : V} (hv : v ∉ S) (hi : ∀ w ∈ S, ¬ K.Adj v w) (A : Finset V) :
    (∑ u ∈ insert v S, ∑ w ∈ insert v S, inside K A u w) =
      ∑ u ∈ S, ∑ w ∈ S, inside K A u w := by
  have hz : (∑ w ∈ insert v S, inside K A v w) = 0 := by
    rw [sum_insert hv,show inside K A v v = 0 by simp [inside],zero_add]
    exact sum_eq_zero fun w hw => by simp [inside,hi w hw]
  rw [sum_insert hv,hz,zero_add]
  apply sum_congr rfl
  intro u hu
  have h : ¬ K.Adj u v := fun h => hi u hu h.symm
  rw [sum_insert hv,show inside K A u v = 0 by simp [inside,h],zero_add]

private def Lab.cut (L : Lab K S n g) (c : ℕ) :=
  ((range n).filter (fun i => bit c i)).image L.f

private lemma Lab.cut_sub (L : Lab K S n g) (c : ℕ) : L.cut c ⊆ S := by
  intro u hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  exact L.mem (mem_range.mp (mem_filter.mp hi).1)

private lemma Lab.cut_iff (L : Lab K S n g) (c : ℕ) {i} (hi : i < n) :
    L.f i ∈ L.cut c ↔ bit c i = true := by
  constructor
  · intro h
    obtain ⟨j,hj,e⟩ := mem_image.mp h
    have he := L.inj (mem_filter.mp hj).1 (mem_range.mpr hi) e
    exact he ▸ (mem_filter.mp hj).2
  exact fun h => mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr hi,h⟩)

private lemma Lab.cost_eq (L : Lab K S n g) (c : ℕ) :
    (∑ u ∈ S, ∑ w ∈ S, inside K (L.cut c) u w) = cost n g c := by
  have hs (u w : V) : inside K (L.cut c) u w = inside K (L.cut c) w u := by
    unfold inside
    simp only [adj_comm (u := u) (v := w),iff_comm (a := u ∈ L.cut c) (b := w ∈ L.cut c)]
  simp only [L.sum]
  rw [double_sum _ hs (by simp [inside])]
  simp only [cost,tally_eq]
  congr 1
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have he := L.adj i hi' j hj'
  rw [edge_lt _ hj'] at he
  simp only [inside,← he,L.cut_iff c hi',L.cut_iff c (hj'.trans hi')]
  cases bit g (10*i+j) <;> cases bit c i <;> cases bit c j <;> simp

private lemma Lab.filter_count (L : Lab K S n g) (p : V → Prop) [DecidablePred p]
    (f : ℕ → Bool) (h : ∀ i < n, p (L.f i) ↔ f i = true) :
    (S.filter p).card = tally (fun i => (f i).toNat) n := by
  rw [card_eq_sum_ones,sum_filter,L.sum,tally_eq]
  refine sum_congr rfl fun i hi => ?_
  simp only [h i (mem_range.mp hi)]
  cases f i <;> simp

private lemma Lab.penalty_eq (L : Lab K S n g) {w v : V} (hw : K.Adj w v) (hv : v ∉ S)
    {x : ℕ} (he : ∀ i < n, bit x i = true ↔ K.Adj w (L.f i)) (c : ℕ) :
    outside K (insert v S) (L.cut c) w = penalty n c x := by
  have hvc : v ∉ L.cut c := fun h => hv (L.cut_sub c h)
  have hv' : v ∉ S.filter (fun j => K.Adj w j ∧ j ∉ L.cut c) := fun h => hv (mem_filter.mp h).1
  unfold outside penalty
  rw [filter_insert,filter_insert,if_neg (fun h => hvc h.2),if_pos ⟨hw,hvc⟩,
      card_insert_of_notMem hv',add_comm _ 1]
  congr 1
  · refine L.filter_count _ (fun i => bit x i && bit c i) ?_
    intro i hi
    simp only [Bool.and_eq_true,he i hi,L.cut_iff c hi]
  · congr 1
    refine L.filter_count _ (fun i => bit x i && !bit c i) ?_
    intro i hi
    simp [he i hi,L.cut_iff c hi]

private lemma exchange (cs : List ℕ) (N : Finset V) (p : ℕ → V → ℕ) :
    (cs.map (fun c => ∑ w ∈ N, p c w)).sum = ∑ w ∈ N, (cs.map (fun c => p c w)).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp only [List.map_cons,List.sum_cons,sum_add_distrib,ih]

private lemma average (N : Finset V) (hn : N.Nonempty) (hs : N.card ≤ 12)
    (cs : List ℕ) (b : ℕ → ℕ) (p : ℕ → V → ℕ)
    (h : ∀ w ∈ N, (cs.map b).sum + 24*(cs.map (fun c => p c w)).sum < 35*cs.length) :
    ∃ c : ℕ, b c + 2*(∑ w ∈ N, p c w) ≤ 34 := by
  by_contra! hbad
  have hl := List.sum_le_sum (l := cs) (f := fun _ => 35)
    (g := fun c => b c + 2*(∑ w ∈ N, p c w)) (fun c _ => hbad c)
  have he : (cs.map (fun _ => (35:ℕ))).sum = 35*cs.length := by
    rw [List.map_const',List.sum_replicate,smul_eq_mul,Nat.mul_comm]
  rw [he,List.sum_map_add,List.sum_map_mul_left,exchange] at hl
  have hu := sum_lt_sum_of_nonempty hn h
  rw [sum_add_distrib,sum_const,sum_const,← mul_sum,smul_eq_mul,smul_eq_mul] at hu
  have hb := Nat.mul_le_mul_right
    (∑ w ∈ N, (cs.map (fun c => p c w)).sum) hs
  linarith only [hu,Nat.mul_le_mul_left N.card hl,hb]

private lemma apply_dual (L : Lab K S n g) (hk : K.CliqueFree 3) {v : V} (hv : v ∉ S)
    (hi : ∀ w ∈ S, ¬ K.Adj v w) (N : Finset V) (hn : N.Nonempty) (hs : N.card ≤ 12)
    (ha : ∀ w ∈ N, K.Adj w v) (cs : List ℕ) (hc : dual n g cs = true) :
    ∃ A ⊆ insert v S, loss K N (insert v S) A ≤ 34 := by
  let p := fun c w => outside K (insert v S) (L.cut c) w
  have h (w : V) (hw : w ∈ N) :
      (cs.map (cost n g)).sum + 24*(cs.map (fun c => p c w)).sum < 35*cs.length := by
    obtain ⟨x,hx,he⟩ := L.neighbors hk w
    have h' := of_decide_eq_true (List.all_eq_true.mp hc x hx)
    have ep : (fun c => p c w) = (fun c => penalty n c x) := funext (L.penalty_eq (ha w hw) hv he)
    rw [ep]
    exact h'
  obtain ⟨c,hl⟩ := average N hn hs cs (cost n g) p h
  refine ⟨L.cut c, (L.cut_sub c).trans (subset_insert _ _),?_⟩
  rw [loss,inside_sum hv hi,L.cost_eq]
  exact hl

private lemma from_tables {gs : List ℕ} (hc : Cover n gs) (hg : Good n gs)
    (hk : K.CliqueFree 3) {v : V} (hv : v ∉ S) (hi : ∀ w ∈ S, ¬ K.Adj v w)
    (N : Finset V) (hn : N.Nonempty) (hs : N.card ≤ 12) (ha : ∀ w ∈ N, K.Adj w v)
    (hS : S.card = n) (hd : 2*(n*(n-1)) ≤ 5*total K S) :
    ∃ A ⊆ insert v S, loss K N (insert v S) A ≤ 34 := by
  obtain ⟨g,hg',⟨L⟩⟩ := hc K hk S hS hd
  obtain ⟨cs,hcs⟩ := hg g hg'
  exact apply_dual L hk hv hi N hn hs ha cs hcs

private lemma parity (K : Graph) (S : Finset V) : Even (total K S) := by
  induction S using Finset.induction_on with
  | empty => simp [total]
  | @insert v S hv ih =>
    rw [erase_total (mem_insert_self v S),erase_insert hv]
    exact ih.add (even_two_mul _)

private lemma finish (c9 c10 : List ℕ) (hc9 : Cover 9 c9) (hg9 : Good 9 c9)
    (hc10 : Cover 10 c10) (hg10 : Good 10 c10)
    (hk : K.CliqueFree 3) (W : Finset V) (hw : W.card = 22) (v : V) (hv : v ∈ W)
    (hl : 11 ≤ (W.filter (K.Adj v)).card) (hu : (W.filter (K.Adj v)).card ≤ 12) :
    let N := W.filter (K.Adj v)
    let R := W \ N
    ∃ A ⊆ R, loss K N R A ≤ 34 := by
  intro N R
  have hv' : v ∈ R := mem_sdiff.mpr ⟨hv,fun h => (mem_filter.mp h).2.ne rfl⟩
  let U := R.erase v
  have hR : R = insert v U := (insert_erase hv').symm
  have hn : N.Nonempty := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 11) hl)
  have ha : ∀ w ∈ N, K.Adj w v := fun w h => (mem_filter.mp h).2.symm
  have hi : ∀ w ∈ U, ¬ K.Adj v w := by
    intro w h hw'
    obtain ⟨hw1,hw2⟩ := mem_sdiff.mp (mem_erase.mp h).2
    exact hw2 (mem_filter.mpr ⟨hw1,hw'⟩)
  have hc : U.card = 9 ∨ U.card = 10 := by
    have eq : U.card = (W.card - N.card) - 1 := by
      rw [show U = R.erase v from rfl,card_erase_of_mem hv',show R = W \ N from rfl,
        card_sdiff_of_subset (filter_subset (K.Adj v) W)]
    change 11 ≤ N.card at hl
    change N.card ≤ 12 at hu
    omega
  rw [hR]
  have hvU : v ∉ U := notMem_erase _ _
  by_cases hb : total K U ≤ 34
  · refine ⟨∅,empty_subset _,?_⟩
    rw [loss,inside_sum hvU hi]
    simpa [inside,outside,total,deg,indic] using hb
  obtain ⟨m,hm⟩ := parity K U
  rcases hc with hc|hc
  · exact from_tables hc9 hg9 hk hvU hi N hn hu ha hc (by omega)
  · exact from_tables hc10 hg10 hk hvU hi N hn hu ha hc (by omega)

private def family0 : List ℕ := [
  0]

private def family1 : List ℕ := [
  0]

private def family2 : List ℕ := [
  0x400]

private def family3 : List ℕ := [
  0x300000]

private def family4 : List ℕ := [
  0x1c0000000,0xc0100000,0xc0300000]

private def family5 : List ℕ := [
  0xf0000000000,0x70040000000,0x300c0000000,0x700c0000000,
  0x701c0000000,0x30080100000,0x600c0100000]

private def family6 : List ℕ := [
  0x3c030000000000,0x1c070000000000,0x2c070000000000,0x3c070000000000,
  0x3c0f0000000000,0x1c030040000000,0x38030040000000,0x1c060040000000,
  0x38070040000000,0x1c0300c0000000,0x180500c0000000,0x1c0500c0000000,
  0x1c0700c0000000,0x1c0701c0000000]

private def family7 : List ℕ := [
  0x1f03c000000000000,0x1f07c000000000000,0xf03c010000000000,0x1e03c010000000000,
  0xf01c030000000000,0xf034030000000000,0xf03c030000000000,0xf070030000000000,
  0x701c070000000000,0xf01c070000000000,0xf02c070000000000,0xf03c070000000000,
  0xf03c0f0000000000,0x7038030040000000,0x701c060040000000,0xe01c060040000000,
  0x7038070040000000,0x70180500c0000000]

private def family8 : List ℕ := [
  0xfc3f000000000000000,0x7c1f00c000000000000,0x7c0f01c000000000000,0x7c1b01c000000000000,
  0x7c1f01c000000000000,0x3c0f03c000000000000,0x5c0f03c000000000000,0x7c0f03c000000000000,
  0x6c1703c000000000000,0x7c1703c000000000000,0x7c1f03c000000000000,0x7c1f07c000000000000,
  0x780f01c010000000000,0x781e01c010000000000,0x3c0f038010000000000,0x780f038010000000000,
  0x780f03c010000000000,0x3c0f00c030000000000,0xf00f00c030000000000,0x3c0701c030000000000,
  0x3c0b01c030000000000,0x3c0f01c030000000000,0x3c0f030030000000000,0x3c07034030000000000,
  0x3c0d034030000000000,0x3c0e034030000000000,0x3c07070030000000000,0x3c0f070030000000000,
  0x3c0701c070000000000,0x3c0b01c070000000000,0x3c0f01c070000000000,0x380d02c070000000000,
  0x3c0d02c070000000000,0x3c0f02c070000000000,0x3c0f03c070000000000,0x3c0f03c0f0000000000,
  0x700e01c030040000000]

private def family9 : List ℕ := [
  0x3f0fc07000000000000000,0x3f07c0f000000000000000,0x3f0dc0f000000000000000,0x3f0fc0f000000000000000,
  0x1f07c1f000000000000000,0x2f07c1f000000000000000,0x3f07c1f000000000000000,0x370bc1f000000000000000,
  0x3f0bc1f000000000000000,0x3f0fc1f000000000000000,0x3f0fc3f000000000000000,0x1f07c0f004000000000000,
  0x3e07c0f004000000000000,0x3e0f80f004000000000000,0x1f07c1e004000000000000,0x3e07c1e004000000000000,
  0x1f07c1f004000000000000,0x3e07c1f004000000000000,0x1f07c0700c000000000000,0x1f07c0d00c000000000000,
  0x1f03c0f00c000000000000,0x1f05c0f00c000000000000,0x1f07c0f00c000000000000,0x1f07c1c00c000000000000,
  0x1f03c1d00c000000000000,0x1f0741d00c000000000000,0x1f0781d00c000000000000,0x1f07c1d00c000000000000,
  0x1f07c1f00c000000000000,0x1f07c2c00c000000000000,0x1f03c3c00c000000000000,0x1f0743c00c000000000000,
  0x1f07c3c00c000000000000,0x1f0f03c00c000000000000,0x1f03c0701c000000000000,0x1f06c0701c000000000000,
  0x1f07c0701c000000000000,0x1f03c0b01c000000000000,0x1f05c0b01c000000000000,0x1f0740b01c000000000000,
  0x1f07c0b01c000000000000,0xf03c0f01c000000000000,0x1703c0f01c000000000000,0x1f03c0f01c000000000000,
  0x1f05c0f01c000000000000,0x1f07c0f01c000000000000,0x1f03c1901c000000000000,0x1f0781901c000000000000,
  0x1f07c1901c000000000000,0x1f03c1b01c000000000000,0x1f06c1b01c000000000000,0x1e0741b01c000000000000,
  0x1f0741b01c000000000000,0x1f07c1b01c000000000000,0x1f07c1f01c000000000000,0xf03c0f03c000000000000,
  0x1f03c0f03c000000000000,0x1f05c0f03c000000000000,0x1f07c0f03c000000000000,0x1f06c1703c000000000000,
  0x1f07c1703c000000000000,0x1f07c1f03c000000000000,0x1f07c1f07c000000000000,0x1e0f00f00c010000000000,
  0xf0780701c010000000000,0x780780701c010000000000,0xf0780b01c010000000000,0xf0780f01c010000000000,
  0xf03c1601c010000000000,0xf03c07038010000000000,0x1e03c07038010000000000,0x1e07807038010000000000,
  0xf03c0e038010000000000,0x1e03c0e038010000000000,0xf03c0f038010000000000,0x1e03c0f038010000000000,
  0xf0780f03c010000000000,0xf0f00f00c030000000000,0xf03c0e014030000000000,0xf03c1c014030000000000,
  0xf0700b01c030000000000,0xf03c07030030000000000,0xf03c0f030030000000000,0xf03c1c030030000000000,
  0x6303c1c030030000000000,0xf03807034030000000000,0xf0380d034030000000000,0xf03c0e034030000000000,
  0xf01c07070030000000000,0xf03407070030000000000,0xf03c07070030000000000,0xf03c0f070030000000000,
  0xf0380d02c070000000000]

private def family10 : List ℕ := [
  0x1fc7f03c00000000000000000,0x1fc3f07c00000000000000000,0x1fc6f07c00000000000000000,0x1fc7f07c00000000000000000,
  0xfc3f0fc00000000000000000,0x17c3f0fc00000000000000000,0x1fc3f0fc00000000000000000,0x1bc5f0fc00000000000000000,
  0x1fc5f0fc00000000000000000,0x1fc7f0fc00000000000000000,0x1fc7f1fc00000000000000000,0xfc3f07c01000000000000000,
  0x1f83f07c01000000000000000,0x1f87e07c01000000000000000,0xfc3f0f801000000000000000,0x1f83f0f801000000000000000,
  0xfc3f0fc01000000000000000,0x1f83f0fc01000000000000000,0xfc3f03c03000000000000000,0xfc3f07403000000000000000,
  0xfc1f07c03000000000000000,0xfc2f07c03000000000000000,0xfc3f07c03000000000000000,0xfc3f0f003000000000000000,
  0xfc1f0f403000000000000000,0xfc3d0f403000000000000000,0xfc3e0f403000000000000000,0xfc3f0f403000000000000000,
  0xfc3f0fc03000000000000000,0xfc3f17003000000000000000,0xfc1f1f003000000000000000,0xfc3d1f003000000000000000,
  0xfc3f1f003000000000000000,0xfc7c1f003000000000000000,0xfc3f01c07000000000000000,0xfc3f02c07000000000000000,
  0xfc1f03c07000000000000000,0xfc3703c07000000000000000,0xfc3b03c07000000000000000,0xfc3f03c07000000000000000,
  0xfc3f06407000000000000000,0xfc1f06c07000000000000000,0xfc2f06c07000000000000000,0xfc3b06c07000000000000000,
  0xfc3d06c07000000000000000,0xfc3f06c07000000000000000,0x7c1f07c07000000000000000,0xbc1f07c07000000000000000,
  0xfc1f07c07000000000000000,0xdc2f07c07000000000000000,0xfc2f07c07000000000000000,0xfc3f07c07000000000000000,
  0xfc3f0e007000000000000000,0xfc1f0e407000000000000000,0xfc3b0e407000000000000000,0xfc3e0e407000000000000000,
  0xfc3f0e407000000000000000,0x7c1f0ec07000000000000000,0xbc1f0ec07000000000000000,0xfc1f0ec07000000000000000,
  0x7c3b0ec07000000000000000,0xec3b0ec07000000000000000,0xf43b0ec07000000000000000,0xfc3b0ec07000000000000000,
  0x7c3d0ec07000000000000000,0xf83d0ec07000000000000000,0xfc3d0ec07000000000000000,0xfc3f0ec07000000000000000,
  0xfc3f0fc07000000000000000,0xfc1f1e007000000000000000,0xfc3f1e007000000000000000,0xfc0f03c0f000000000000000,
  0x7c1f03c0f000000000000000,0xbc1f03c0f000000000000000,0xfc1f03c0f000000000000000,0x7c3703c0f000000000000000,
  0xdc3703c0f000000000000000,0xec3703c0f000000000000000,0xfc3703c0f000000000000000,0xfc3f03c0f000000000000000,
  0xfc0f05c0f000000000000000,0xfc1b05c0f000000000000000,0x7c1f05c0f000000000000000,0xfc1f05c0f000000000000000,
  0xfc2705c0f000000000000000,0x7c2f05c0f000000000000000,0xbc2f05c0f000000000000000,0xdc2f05c0f000000000000000,
  0xec2f05c0f000000000000000,0xfc2f05c0f000000000000000,0x7c3b05c0f000000000000000,0xec3b05c0f000000000000000,
  0xf43b05c0f000000000000000,0xfc3b05c0f000000000000000,0xfc3f05c0f000000000000000,0x7c1f07c0f000000000000000,
  0xbc1f07c0f000000000000000,0xfc1f07c0f000000000000000,0xfc2f07c0f000000000000000,0xfc3f07c0f000000000000000,
  0xfc0f0cc0f000000000000000,0xfc170cc0f000000000000000,0xfc1d0cc0f000000000000000,0x7c1f0cc0f000000000000000,
  0xbc1f0cc0f000000000000000,0xdc1f0cc0f000000000000000,0xfc1f0cc0f000000000000000,0xfc3c0cc0f000000000000000,
  0x7c3d0cc0f000000000000000,0xf43d0cc0f000000000000000,0xf83d0cc0f000000000000000,0xfc3d0cc0f000000000000000,
  0xfc3f0cc0f000000000000000,0x7c1f0dc0f000000000000000,0xbc1f0dc0f000000000000000,0xfc1f0dc0f000000000000000,
  0x7c370dc0f000000000000000,0xdc370dc0f000000000000000,0xec370dc0f000000000000000,0xfc370dc0f000000000000000,
  0x7c3b0dc0f000000000000000,0xf43b0dc0f000000000000000,0xfc3b0dc0f000000000000000,0xfc3f0dc0f000000000000000,
  0xfc3f0fc0f000000000000000,0x7c1f07c1f000000000000000,0xbc1f07c1f000000000000000,0xfc1f07c1f000000000000000,
  0xbc2f07c1f000000000000000,0xfc2f07c1f000000000000000,0xfc3f07c1f000000000000000,0x7c370bc1f000000000000000,
  0xec370bc1f000000000000000,0xfc370bc1f000000000000000,0xfc3f0bc1f000000000000000,0xfc3f0fc1f000000000000000,
  0xfc3f0fc3f000000000000000,0xf81f07c03004000000000000,0x1f01f07c03004000000000000,0xf83e07c03004000000000000,
  0xf87c07c03004000000000000,0xf83e0f803004000000000000,0x7c1f07c06004000000000000,0xf81f07c06004000000000000,
  0xf81f03c07004000000000000,0xf83e03c07004000000000000,0xf81f06c07004000000000000,0xf83e06c07004000000000000,
  0x7c1f07807004000000000000,0x7c3e07807004000000000000,0xf83e07807004000000000000,0xf81f07c07004000000000000,
  0xf83e07c07004000000000000,0x7c1f0b807004000000000000,0x7c3e0b807004000000000000,0xf83e0b807004000000000000,
  0x7c1f0e807004000000000000,0x7c3e0e807004000000000000,0xf83e0e807004000000000000,0xf83e0f807004000000000000,
  0x7c1f1e007004000000000000,0xf81f1e007004000000000000,0x7c1f03c0e004000000000000,0x7c3e03c0e004000000000000,
  0xf83e03c0e004000000000000,0x7c1f05c0e004000000000000,0x7c3e05c0e004000000000000,0xf83e05c0e004000000000000,
  0x7c1f0780e004000000000000,0xf81f0780e004000000000000,0x7c1f07c0e004000000000000,0xf81f07c0e004000000000000,
  0x7c0f03c0f004000000000000,0xf80f03c0f004000000000000,0x7c00f03c0f004000000000000,0xf81703c0f004000000000000,
  0x7c2e03c0f004000000000000,0xf82e03c0f004000000000000,0x7c3603c0f004000000000000,0xf83603c0f004000000000000,
  0x7c3e03c0f004000000000000,0xf83e03c0f004000000000000,0x7c1b05c0f004000000000000,0xf81b05c0f004000000000000,
  0xf81f05c0f004000000000000,0x7c3a05c0f004000000000000,0xf83a05c0f004000000000000,0xf83e05c0f004000000000000,
  0xf81f07c0f004000000000000,0xf83e07c0f004000000000000,0x7c170b80f004000000000000,0xf8170b80f004000000000000,
  0x7c1f0b80f004000000000000,0xf81f0b80f004000000000000,0x7c1f0d80f004000000000000,0xf81f0d80f004000000000000,
  0xf83e0f80f004000000000000,0x7c0f03c1e004000000000000,0xf80f03c1e004000000000000,0x7c1703c1e004000000000000,
  0xf81703c1e004000000000000,0x7c1f03c1e004000000000000,0x7c2e03c1e004000000000000,0x7c3603c1e004000000000000,
  0x7c3e03c1e004000000000000,0xf83e03c1e004000000000000,0x7c0f0781e004000000000000,0xf80f0781e004000000000000,
  0x7c1e0781e004000000000000,0x7c1f0781e004000000000000,0xf81f0781e004000000000000,0x7c1f07c1e004000000000000,
  0xf81f07c1e004000000000000,0xf81f07c1f004000000000000,0xf83e07c1f004000000000000,0x7c1f03c0300c000000000000,
  0x1f01f03c0300c000000000000,0x1f07c03c0300c000000000000,0x1f01f0740300c000000000000,0x1f07c0740300c000000000000,
  0x7c7c07c0300c000000000000,0x7c1f0780500c000000000000,0x7c1f0f00500c000000000000,0x7c1f1e00500c000000000000,
  0x3e01f01c0700c000000000000,0x7c1f02c0700c000000000000,0x7c0f03c0700c000000000000,0x7c1703c0700c000000000000,
  0x7c1f03c0700c000000000000,0x7c0f06c0700c000000000000,0x7c1d06c0700c000000000000,0x7c1f06c0700c000000000000,
  0x7c0f0740700c000000000000,0x7c1d0740700c000000000000,0x7c1e0740700c000000000000,0x7c0f0f00700c000000000000,
  0x7c1b0f00700c000000000000,0x7c1d0f00700c000000000000,0x7c1f0f00700c000000000000,0x7c3c0f00700c000000000000,
  0x7c1f03c0c00c000000000000,0x7c1f05c0c00c000000000000,0x7c1f07c0c00c000000000000,0x7c1f0f00c00c000000000000,
  0x7c1f0380d00c000000000000,0x7c0f03c0d00c000000000000,0x7c00f03c0d00c000000000000,0x7c1e03c0d00c000000000000,
  0x7c1f0580d00c000000000000,0x7c0f05c0d00c000000000000,0x7c1b05c0d00c000000000000,0x7c1e05c0d00c000000000000,
  0x7c3c05c0d00c000000000000,0x7c0f0740d00c000000000000,0x7c170740d00c000000000000,0x7c1d0740d00c000000000000,
  0x7c1e0740d00c000000000000,0x7c3c0740d00c000000000000,0x7c1e0780d00c000000000000,0x7c1f0780d00c000000000000,
  0x7c0f0f00d00c000000000000,0x7c1e0f00d00c000000000000,0x7c1f0f00d00c000000000000,0x7c3c0f00d00c000000000000,
  0x7c0f03c0f00c000000000000,0x7c00f03c0f00c000000000000,0x7c1703c0f00c000000000000,0x7c1f03c0f00c000000000000,
  0x7c1b05c0f00c000000000000,0x7c1f05c0f00c000000000000,0x7c1f01c1c00c000000000000,0x7c1f0341c00c000000000000,
  0x7c0f03c1c00c000000000000,0x7c1703c1c00c000000000000,0x7c1d03c1c00c000000000000,0x7c1f03c1c00c000000000000,
  0x7c1f0701c00c000000000000,0x7c1d0741c00c000000000000,0x7c1e0741c00c000000000000,0x7c1f0741c00c000000000000,
  0x7c1f07c1c00c000000000000,0x7c0f0f01c00c000000000000,0x7c1d0f01c00c000000000000,0x7c1f0f01c00c000000000000,
  0x7c3c0f01c00c000000000000,0x70c3c0f01c00c000000000000,0x7c0f03c1d00c000000000000,0x7c1703c1d00c000000000000,
  0x7c0f0741d00c000000000000,0x7c1d0741d00c000000000000,0x741e0741d00c000000000000,0x7c1e0741d00c000000000000,
  0x3c0f0781d00c000000000000,0x7c0f0781d00c000000000000,0x7c1f0781d00c000000000000,0x7c1f01c2c00c000000000000,
  0x7c0f03c2c00c000000000000,0x7c1f03c2c00c000000000000,0x7c1f04c2c00c000000000000,0x7c1f0542c00c000000000000,
  0x7c0f05c2c00c000000000000,0x7c1705c2c00c000000000000,0x7c1b05c2c00c000000000000,0x7c1d05c2c00c000000000000,
  0x7c1f05c2c00c000000000000,0x7c1f07c2c00c000000000000,0x7c0f0f02c00c000000000000,0x7c170f02c00c000000000000,
  0x7c1d0f02c00c000000000000,0x7c1f0f02c00c000000000000,0x7c530f02c00c000000000000,0x3c0f03c3c00c000000000000,
  0x7c0f03c3c00c000000000000,0x7c1703c3c00c000000000000,0x7c1f03c3c00c000000000000,0x7c0f0743c00c000000000000,
  0x741d0743c00c000000000000,0x7c1d0743c00c000000000000,0x7c1e0743c00c000000000000,0x7c1f0743c00c000000000000,
  0x7c1f07c3c00c000000000000,0x7c0f0f03c00c000000000000,0x7c1d0f03c00c000000000000,0x7c1f0f03c00c000000000000,
  0x7c1f01c0701c000000000000,0x3e01f01c0701c000000000000,0x7c1f03c0701c000000000000,0x781d06c0701c000000000000,
  0x7c1d06c0701c000000000000,0x7c1f06c0701c000000000000,0x7c1f07c0701c000000000000,0x7c1e0340b01c000000000000,
  0x7c0f03c0b01c000000000000,0x7c1f04c0b01c000000000000,0x7c0f05c0b01c000000000000,0x7c1d05c0b01c000000000000,
  0x7c1f05c0b01c000000000000,0x3c1e0740b01c000000000000,0x5c1e0740b01c000000000000,0x7c1e0740b01c000000000000,
  0x7c0f03c0f01c000000000000,0x7c1703c0f01c000000000000,0x7c1f03c0f01c000000000000,0x7c1f05c0f01c000000000000,
  0x7c1f07c0f01c000000000000,0x7c1e01c1901c000000000000,0x7c1e02c1901c000000000000,0x7c0f0381901c000000000000,
  0x7c170381901c000000000000,0x7c1b0381901c000000000000,0x7c1f0381901c000000000000,0x7c1703c1901c000000000000,
  0x7c1b03c1901c000000000000,0x3c1e03c1901c000000000000,0x5c1e03c1901c000000000000,0x6c1e03c1901c000000000000,
  0x7c1e03c1901c000000000000,0x3c1e0781901c000000000000,0x781e0781901c000000000000,0x7c1e0781901c000000000000,
  0x7c1f0781901c000000000000,0x7c0f03c1b01c000000000000,0x7c1703c1b01c000000000000,0x7c1f03c1b01c000000000000,
  0x7c0f06c1b01c000000000000,0x7c1b06c1b01c000000000000,0x7c1d06c1b01c000000000000,0x7c1f06c1b01c000000000000,
  0x7c0f0741b01c000000000000,0x3c1e0741b01c000000000000,0x6c1e0741b01c000000000000,0x7c1e0741b01c000000000000,
  0x7c0f03c0f03c000000000000,0x7c1703c0f03c000000000000,0x7c1f03c0f03c000000000000,0x7c1705c0f03c000000000000,
  0x7c1f05c0f03c000000000000,0x7c1f07c0f03c000000000000,0x7c0f06c1703c000000000000,0x781d06c1703c000000000000,
  0x7c1d06c1703c000000000000,0x7c1f06c1703c000000000000,0x7c1f07c1703c000000000000,0x7c1f07c1f03c000000000000,
  0x7c1f07c1f07c000000000000,0x7c00f03c0d008010000000000,0x7c00f03c0f008010000000000,0x3c0f0f00f008010000000000,
  0x781e0f00f008010000000000,0x3c3c0780700c010000000000,0x7c00f03c0c00c010000000000,0x7c00f03c0e00c010000000000,
  0x783c0780e00c010000000000,0xf03c0780e00c010000000000,0x3c0f0f00e00c010000000000,0x780f0f00e00c010000000000,
  0xf00f0f00e00c010000000000,0x3c1e0f00f00c010000000000,0x781e0f00f00c010000000000,0x783c03c1600c010000000000,
  0x7c00f03c06018010000000000,0x7c00f03c0a018010000000000,0x7c00f03c0e018010000000000,0x3c1e03c29018010000000000,
  0x1581e03c29018010000000000,0x3c1e07829018010000000000,0x781e07829018010000000000,0x1581e07829018010000000000,
  0x3c0f15829018010000000000,0x3c1e0700b01c010000000000,0x781e0700b01c010000000000,0x7c00f0340c00c030000000000,
  0x7c00f03c0c00c030000000000,0x3c3c03c0c00c030000000000,0xf03c03c0f00c030000000000,0x3c7803c06014030000000000,
  0x7c00f0340a014030000000000,0x7c00f03c0a014030000000000,0x3c0f0a81c014030000000000,0x18c0f01c1c030030000000000,
  0x3c0f08c1c030030000000000,0x18c0f08c1c030030000000000,0x3c0f18c1c030030000000000,0x61c780e007010020040000000]

private lemma link0_0 : Step 0 family0 family1 := by
  apply step_ok (ps := [
  [0]])
  decide +kernel

private lemma link0 : Step 0 family0 family1 :=
  link0_0

private lemma link1_0 : Step 1 family1 family2 := by
  apply step_ok (ps := [
  [16]])
  decide +kernel

private lemma link1 : Step 1 family1 family2 :=
  link1_0

private lemma link2_0 : Step 2 family2 family3 := by
  apply step_ok (ps := [
  [288,33]])
  decide +kernel

private lemma link2 : Step 2 family2 family3 :=
  link2_0

private lemma link3_0 : Step 3 family3 family4 := by
  apply step_ok (ps := [
  [0x2310,0x10000002301,0x10000002310,0x20000003210]])
  decide +kernel

private lemma link3 : Step 3 family3 family4 :=
  link3_0

private lemma link4_0 : Step 4 family4 family5 := by
  apply step_ok (ps := [
  [0x34210,0x10000034102,0x10000034201,0x30000034021,0x10000034210,0x30000034120,0x30000034210,0x40000043210],
  [0x10000032410,0x50000001432,0x30000032140,0x50000034210,0x60000043210,0x10000001423,0x30000001243],
  [0x20000032410,0x30000032410,0x30000023410,0x40000032410,0x30000010432,0x30000001432,0x40000010432]])
  decide +kernel

private lemma link4 : Step 4 family4 family5 :=
  link4_0

private lemma link5_0 : Step 5 family5 family6 := by
  apply step_ok (ps := [
  [0x451032,0x452031,0x453021,0x30000450321,0x452130,0x453120,0x30000451320,0x453210,0x30000452310,0x30000453210,0x40000543210],
  [0x432150,0x60000432105,0x60000431205,0x70000453210,0x80000543210,0x50000453120,0x50000453210,0x90000021354],
  [0x10000432510,0x70000432105,0x70000342105,0x90000510243,0x70000102435,0x70000012435,0x10000102543,0x90000543210],
  [0x435210,0x20000432510,0x30000432510,0x70000435102,0x80000432105,0x50000435201,0xb0000453201,0x50000435210,0xb0000453210,0x90000453210,0xc0000543210],
  [0x10000435210,0x30000435210,0x30000345210,0x40000435210,0x90000210543,0x90000120543,0xc0000435021,0x90000021543,0xc0000435120,0xc0000435210,0xd0000543210],
  [0x70000432510,0x70000423501,0xa0000342150,0xb0000432105,0x60000124350,0x60000015243,0x20000103254],
  [0x60000432510,0x60000321504,0x80000432510,0x60000234501,0x80000321504,0x60000123540,0x80000123540,0x60000043521,0x80000401523,0x80000104532]])
  decide +kernel

private lemma link5 : Step 5 family5 family6 :=
  link5_0

private lemma link6_0 : Step 6 [
  0x3c030000000000,0x1c070000000000,0x2c070000000000,0x3c070000000000,
  0x3c0f0000000000,0x1c030040000000,0x38030040000000,0x1c060040000000,
  0x38070040000000] family7 := by
  apply step_ok (ps := [
  [0x70005643210,0x50005643201,0x50005643210,0x40005642310,0x40005643210,0x60006543210],
  [0x20005432106,0xe0002103546,0xe0002013546,0xe0001023546,0x80006543210,0x90006543210],
  [0x110001320654,0x110000321654,0xe0001032654,0xe0001023645,0xa0006543210],
  [0x5436210,0x30005432106,0x50005461032,0x50005462031,0x40005463021,0xa0005643021,0x50005462130,0x40005463120,0xa0005643120,0x40005463210,0xa0005643210,0x90005643210,0xb0006543210],
  [0x5463210,0x4563210,0x10005463210,0x20005462103,0x20005463102,0x60005461032,0x20005463201,0x60005462031,0x60005463021,0xb0005460321,0x20005463210,0x60005462130,0x60005463120,0xb0005461320,0x60005463210,0xb0005462310,0xb0005463210,0xc0006543210],
  [0x40005432160,0xd0004532106,0xd0005643210,0x40000123465],
  [0xd0003421065,0xf0001324650,0xd0006543210],
  [0x50005432106,0xf0006543210,0xe0006543210],
  [0x30005436210,0x70004532160,0xd0005460123,0xd0005460213,0xf0005463210,0x100006450213,0x70005402163,0xd0004563120,0xd0004563210,0x100006543210]])
  decide +kernel

private lemma link6_1 : Step 6 [
  0x1c0300c0000000,0x180500c0000000,0x1c0500c0000000,0x1c0700c0000000,
  0x1c0701c0000000] family7 := by
  apply step_ok (ps := [
  [0x40005432610,0x40005342610,0xe0001062435,0x90005432610,0xf0005432106,0xf0005342106,0x100004532106,0x50001024365,0x50000124365,0x20001026435,0x60001024365],
  [0x110006210543,0x110006543210],
  [0x50005436210,0x50005346120,0x110000261453,0xa0005432160,0xd0005346102,0xd0005436201,0x110005643210,0x50000216435,0x50000126345,0xa0000214365],
  [0x40005436210,0x40004536210,0x60005436210,0xe0001026543,0xa0005432610,0xa0004532610,0xb0005432610,0xe0005436102,0x100005346102,0x40001026354,0xa0001206354,0x40000126354,0xa0000216354,0x60001026354,0xb0001023654],
  [0x80005436210,0x90005436210,0x90004536210,0xb0005436210,0x90003546210,0xb0005346210,0xb0004356210,0xc0005436210,0x90002106543,0x90001206543,0xb0002106543,0x90000216543,0xb0002016543,0xb0001026543,0xc0002106543]])
  decide +kernel

private lemma link6 : Step 6 family6 family7 :=
  (join_steps link6_0 link6_1)

private lemma link7_0 : Step 7 [
  0x1f03c000000000000,0x1f07c000000000000,0xf03c010000000000,0x1e03c010000000000,
  0xf01c030000000000,0xf034030000000000,0xf03c030000000000,0xf070030000000000,
  0x701c070000000000] family8 := by
  apply step_ok (ps := [
  [0x30065710432,0x30065720431,0x30065730421,0x20065740321,0x90067540321,0x30065721430,0x30065731420,0x20065741320,0x90067541320,0x30065732410,0x20065742310,0x90067542310,0x20065743210,0x90067543210,0x70067543210,0xa0076543210],
  [0x65743210,0x10065721043,0x10065731042,0x10065741032,0x40065710432,0x10065732041,0x10065742031,0x40065720431,0x10065743021,0x40065730421,0x40065740321,0xa0065704321,0x10065732140,0x10065742130,0x40065721430,0x10065743120,0x40065731420,0x40065741320,0xa0065714320,0x10065743210,0x40065732410,0x40065742310,0xa0065724310,0x40065743210,0xa0065734210,0xa0065743210,0xb0076543210],
  [0x10065432170,0xd0065701324,0xd0065702314,0xd0065703214,0xe0065743210,0x100076543210,0x130003214765,0x130003124765,0x130002134765,0x1c0003214765],
  [0xc0056701324,0xc0056702314,0xc0056703214,0xf0065743210,0x100057603214,0xc0065741320,0xc0065742310,0xc0065743210,0x100067543210],
  [0x20065432710,0xc0065432107,0x1a0065743210,0x170065743201,0x170065743210,0x140067543210,0x130067543210,0x150076543210],
  [0x30065432170,0x1a0065471032,0x190067543210,0x180067543210,0x170067542310,0x170067543210,0x1d0001324576],
  [0x10065473210,0x30065432710,0x30056432710,0x40065432710,0xd0065432107,0xd0065423107,0x160065743210,0x1b0065743210,0x140013027465,0x140012037465,0x1d0010324765,0x140003127465,0x140002137465,0x1d0001324765,0x110065743210,0x150065742310,0x150065743210,0x1e0010324765],
  [0x120064321075,0x1a0067450132,0x1a0067451032,0x120056743210,0x1a0067542310,0x1a0067543210,0x1b0076543210],
  [0x50065437210,0xe0065432107,0xe0064532107,0xe0054632107,0x1c0072103654,0xe0021036547,0xe0020136547,0xe0010236547,0x50021037654,0x1c0076543210]])
  decide +kernel

private lemma link7_1 : Step 7 [
  0xf01c070000000000,0xf02c070000000000,0xf03c070000000000,0xf03c0f0000000000,
  0x7038030040000000,0x701c060040000000,0xe01c060040000000,0x7038070040000000,
  0x70180500c0000000] family8 := by
  apply step_ok (ps := [
  [0x20065437210,0x20064537210,0x60065437210,0x70065437210,0xf0065432107,0xf0064532107,0x100065432107,0x180065471032,0x180065472031,0x130065473021,0x1d0067543021,0x180065472130,0x130065473120,0x1d0067543120,0x130065473210,0x1d0067543210,0x1c0067543210,0x1e0076543210],
  [0x30065473210,0x30064572310,0x80056437210,0x90065432710,0xc0046572103,0xc0056473102,0x190065471032,0x170065472031,0x170064573021,0x200067543201,0x170065472130,0x170064573120,0x200067543210,0x140065473210,0x1d0064752310,0x1d0065743210,0x210076543210],
  [0x20065473210,0x20056473210,0x40065473210,0x60046573210,0x90065437210,0x90056437210,0xa0065437210,0xe0065472103,0x100046572103,0x130021037465,0x1d0023107465,0x130012037465,0x1d0013207465,0x150065473021,0x210065743021,0x130002137465,0x1d0003217465,0x150065473120,0x210065743120,0x150065473210,0x210065743210,0x1e0065743210,0x220076543210],
  [0x50065473210,0x70065473210,0x70056473210,0xa0065473210,0x70046573210,0xa0064573210,0xa0054673210,0xb0065473210,0x1c0032107654,0x1c0023107654,0x1e0032107654,0x1c0013207654,0x1e0031207654,0x1e0021307654,0x220065470321,0x1c0003217654,0x1e0030217654,0x1e0020317654,0x220065471320,0x1e0010327654,0x220065472310,0x220065473210,0x230076543210],
  [0xc0056432710,0x1a0064532170,0x240075643210,0x1a0012034675,0xc0001234765],
  [0xe0065437210,0x160065432170,0x190064532170,0x190054632170,0x1d0070213465,0xd0021074653,0x60002134765],
  [0xf0065437210,0x1a0054360721,0xd0021354760,0x1a0064053721,0xd0021064753],
  [0xc0056437210,0xd0064507213,0xc0054637210,0x100056437210,0x1a0064357021,0x1a0046357021,0x1b0064532170,0x1a0021307564,0x1a0012307564,0xd0021057643,0x1b0021307564,0x120050217364,0xc0002137645,0xc0001237645,0x100002137645],
  [0x190065437210,0x190065347120,0x190064357021,0x1f0054632710,0x200065432107,0x80021054376]])
  decide +kernel

private lemma link7 : Step 7 family7 family8 :=
  (join_steps link7_0 link7_1)

private lemma link8_0 : Step 8 [
  0xfc3f000000000000000,0x7c1f00c000000000000,0x7c0f01c000000000000,0x7c1b01c000000000000,
  0x7c1f01c000000000000,0x3c0f03c000000000000,0x5c0f03c000000000000,0x7c0f03c000000000000,
  0x6c1703c000000000000] family9 := by
  apply step_ok (ps := [
  [0x768210543,0x768310542,0x768410532,0x768510432,0x30768105432,0x768320541,0x768420531,0x768520431,0x30768205431,0x768430521,0x768530421,0x30768305421,0x768540321,0x30768405321,0x30768504321,0x90768054321,0x768321540,0x768421530,0x768521430,0x30768215430,0x768431520,0x768531420,0x30768315420,0x768541320,0x30768415320,0x30768514320,0x90768154320,0x768432510,0x768532410,0x30768325410,0x768542310,0x30768425310,0x30768524310,0x90768254310,0x768543210,0x30768435210,0x30768534210,0x90768354210,0x30768543210,0x90768453210,0x90768543210,0xa0876543210],
  [0x765432810,0x1d0768524310,0x1d0768534210,0x1d0768543210,0x170768543210,0x200768543210,0x130768524301,0x130768534201,0x130768543201,0x1b0768543201,0x130768524310,0x130768534210,0x130768543210,0x1b0768543210,0x120768532410,0x120768542310,0x160768524310,0x120768543210,0x160768534210,0x160768543210,0x1c0876543210],
  [0x10765438210,0xc0765432108,0x1f0765821043,0x2e0768543102,0x2e0768543201,0x260768534021,0x250768543021,0x310768543021,0x2e0768543210,0x260768534120,0x250768543120,0x310768543120,0x260768534210,0x250768543210,0x310768543210,0x220768543210,0x2c0786543210,0x2b0786543210,0x2d0876543210],
  [0x20765432810,0x1e0765821043,0x2f0768543102,0x2e0765820431,0x270768534021,0x270768543021,0x340786543201,0x2e0765821430,0x270768534120,0x270768543120,0x340786543210,0x260765832410,0x260765842310,0x320786543210,0x230768543210,0x310786534210,0x310786543210,0x350876543210],
  [0x765843210,0x20765438210,0x20675438210,0x30765438210,0xd0765432108,0xd0765342108,0x170765821043,0x200765821043,0x130765831042,0x130765841032,0x300768543102,0x130765832041,0x130765842031,0x300768543201,0x120765843021,0x280768534021,0x280768543021,0x350768543021,0x130765832140,0x130765842130,0x300768543210,0x120765843120,0x280768534120,0x280768543120,0x350768543120,0x120765843210,0x280768534210,0x280768543210,0x350768543210,0x240768543210,0x2d0768534210,0x2d0768543210,0x360876543210],
  [0x40765483210,0xe0765432108,0xe0756432108,0xe0657432108,0x100765432108,0x480321047658,0x480312047658,0x480213047658,0x290765840321,0x4a0321047658,0x480302147658,0x480203147658,0x290765841320,0x4a0320147658,0x480103247658,0x290765842310,0x4a0310247658,0x290765843210,0x4a0210347658,0x370876543210,0x380876543210],
  [0x50765438210,0xd0657832104,0x560231046587,0x560132046587,0x510210438765,0x450210348657,0x570213046587,0x560032146587,0x510201438765,0x450201348657,0x570203146587,0x510102438765,0x450102348657,0x570103246587,0x2a0765843210,0x520210438765,0x4a0210348657,0x390876543210],
  [0x10765483210,0x10756483210,0x50765483210,0x60765483210,0xf0765432108,0xf0756432108,0x110765432108,0x190765821043,0x190765831042,0x140765841032,0x320765810432,0x190765832041,0x140765842031,0x320765820431,0x140765843021,0x320765830421,0x2b0765840321,0x390786540321,0x190765832140,0x140765842130,0x320765821430,0x140765843120,0x320765831420,0x2b0765841320,0x390786541320,0x140765843210,0x320765832410,0x2b0765842310,0x390786542310,0x2b0765843210,0x390786543210,0x380786543210,0x3a0876543210],
  [0x70765432810,0x330765810432,0x550140328765,0x550140238675,0x550130248576,0x5c0143208765,0x550041328765,0x550041238675,0x550031248576,0x5c0043218765,0x4e0104328765,0x4e0103428756,0x570104328765,0x4e0102438657,0x570104238675,0x570103248576,0x3b0876543210]])
  decide +kernel

private lemma link8_1 : Step 8 [
  0x7c1703c000000000000,0x7c1f03c000000000000,0x7c1f07c000000000000,0x780f01c010000000000,
  0x781e01c010000000000,0x3c0f038010000000000,0x780f038010000000000,0x780f03c010000000000,
  0x3c0f00c030000000000] family9 := by
  apply step_ok (ps := [
  [0x20765843210,0x20756834210,0x70675483210,0x80765438210,0xc0576832104,0xc0675842103,0x1a0765821043,0x180765831042,0x180756841032,0x340765810432,0x180765832041,0x180756842031,0x340765820431,0x150765843021,0x310765830421,0x310756840321,0x3b0786543021,0x180765832140,0x180756842130,0x340765821430,0x150765843120,0x310765831420,0x310756841320,0x3b0786543120,0x150765843210,0x310765832410,0x310756842310,0x3b0786543210,0x2c0765843210,0x390758634210,0x390768543210,0x3c0876543210],
  [0x10765843210,0x10675843210,0x30765843210,0x50576843210,0x80765483210,0x80675483210,0x90765483210,0xe0765832104,0x110576832104,0xb0765842103,0x1b0765821043,0xb0765843102,0x1b0765831042,0x160765841032,0x350765810432,0xb0765843201,0x1b0765832041,0x160765842031,0x350765820431,0x160765843021,0x350765830421,0x2d0765840321,0x3c0768540321,0xb0765843210,0x1b0765832140,0x160765842130,0x350765821430,0x160765843120,0x350765831420,0x2d0765841320,0x3c0768541320,0x160765843210,0x350765832410,0x2d0765842310,0x3c0768542310,0x2d0765843210,0x3c0768543210,0x3a0768543210,0x3d0876543210],
  [0x40765843210,0x60765843210,0x60675843210,0x90765843210,0x60576843210,0x90756843210,0x90657843210,0xa0765843210,0x100765832104,0x100765842103,0x1c0765821043,0x100765843102,0x1c0765831042,0x1c0765841032,0x360765810432,0x100765843201,0x1c0765832041,0x1c0765842031,0x360765820431,0x1c0765843021,0x360765830421,0x360765840321,0x3d0765804321,0x100765843210,0x1c0765832140,0x1c0765842130,0x360765821430,0x1c0765843120,0x360765831420,0x360765841320,0x3d0765814320,0x1c0765843210,0x360765832410,0x360765842310,0x3d0765824310,0x360765843210,0x3d0765834210,0x3d0765843210,0x3e0876543210],
  [0xc0765438210,0x1e0657432180,0x3f0675432108,0x590231408756,0x590132408756,0x4f0214308756,0x460765843210,0x5a0213045687,0x420678543120,0x420678543210,0x400678543210,0x430876543210],
  [0xd0765438210,0x410457680213,0x460421308765,0x460412308765,0x440765803214,0x470765843210,0x4b0421308765,0x1d0765032184,0x500203148576,0x500103248576,0x530214307685,0x5a0213045876],
  [0xe0765483210,0x170765432180,0x1a0756432180,0x1a0657432180,0x1b0765432108,0x470768501324,0x470768502314,0x470768503214,0x480768543210,0x4b0876543210,0x450768541320,0x450768542310,0x450768543210,0x4a0876543210],
  [0xf0765483210,0x1f0657432108,0x460678501324,0x460678502314,0x460678503214,0x490768543210,0x4b0687503214,0x1f0756032148,0x460768541320,0x460768542310,0x460768543210,0x4b0786543210],
  [0xc0765483210,0xc0756483210,0xd0657083214,0x110765483210,0x1f0657432180,0x1f0567432180,0x200657432180,0x580321408765,0x580231408765,0x440320148657,0x5a0321408765,0x580132408765,0x440310248657,0x5a0312408765,0x440210348657,0x5a0213408765,0x4b0765843210,0x5b0321408765,0x210765032184,0x400302148657,0x400203148657,0x430675841320,0x400103248657,0x430675842310,0x430675843210,0x4c0876543210],
  [0x120765432810,0x120764532810,0x230765432810,0x230675432810,0x240765432810,0x530103287654,0x530102387654,0x530765481032,0x530764581032,0x4d0786543210,0x230103254876,0x230013254876,0x120103254876,0x120102354876,0x240103254876]])
  decide +kernel

private lemma link8_2 : Step 8 [
  0xf00f00c030000000000,0x3c0701c030000000000,0x3c0b01c030000000000,0x3c0f01c030000000000,
  0x3c0f030030000000000,0x3c07034030000000000,0x3c0d034030000000000,0x3c0e034030000000000,
  0x3c07070030000000000] family9 := by
  apply step_ok (ps := [
  [0x210654781032,0x410765432108,0x410765423108,0x540567843210,0x540467853210,0x4d0564321087,0x540176803254,0x540670185432,0x210710685432,0x410671032548,0x410671023548,0x4d0876543210],
  [0x140765438210,0x250765432810,0x250756432810,0x450102834657,0x2b0765432810,0x440108234657,0x460764532108,0x460754632108,0x430675432108,0x580765843210,0x180120346587,0x180021346587,0x130102346587,0xb0102348657,0x160102346587],
  [0x150765432810,0x260765432810,0x260756423810,0x4e0108324657,0x2c0765432810,0x4f0103286745,0x4f0102385746,0x500786543210,0x270103246587,0x270013246587,0x130103248657,0x130102348567,0x280103246587],
  [0x120765483210,0x150765438210,0x150675438210,0x160765438210,0x260764538210,0x260674538210,0x280765432810,0x510102834576,0x310756432810,0x310657432810,0x2d0765432810,0x440103284765,0x470764532108,0x5a0102834576,0x440764583102,0x510765843210,0x5a0765843210,0x260103248576,0x150120384576,0x310120345876,0x260013248576,0x150021384576,0x310021345876,0x120102384576,0x280103248576,0x160102348576,0x2d0102345876],
  [0x170765483210,0x170764581032,0x2f0765432108,0x2f0675432108,0x300765432108,0x530768543210,0x510768450132,0x510768451032,0x530768451032,0x510768542310,0x510768543210,0x520876543210],
  [0x180765438210,0x2e0765432810,0x270756432810,0x550082134657,0x310765432180,0x590021385746,0x590756843210,0x550786543210,0x2e0021346857,0x270013248657,0x180021348657,0x310021346587],
  [0x190765483210,0x2e0764518320,0x2e0754618320,0x560083216547,0x320765432180,0x580765481032,0x580032184765,0x560786543210,0x190032186547,0x2e0031248657,0x2e0021348657,0x320032165487],
  [0x1a0765483210,0x2f0765432810,0x2f0756432801,0x330657432810,0x340765432108,0x500746581032,0x560758643201,0x560768543210,0x550768542310,0x550768543210,0x570876543210],
  [0x1e0765438210,0x1f0764581032,0x3f0674321085,0x540742368510,0x590786543201,0x590786543210,0x410751023846,0x500758643210,0x580786543210,0x5a0876543210]])
  decide +kernel

private lemma link8_3 : Step 8 [
  0x3c0f070030000000000,0x3c0701c070000000000,0x3c0b01c070000000000,0x3c0f01c070000000000,
  0x380d02c070000000000,0x3c0d02c070000000000,0x3c0f02c070000000000,0x3c0f03c070000000000,
  0x3c0f03c0f0000000000] family9 := by
  apply step_ok (ps := [
  [0x1d0765483210,0x1e0765483210,0x1e0675483210,0x200765483210,0x1e0764581032,0x1e0674581032,0x200764581032,0x410347658102,0x410247658103,0x530765843210,0x4d0746851032,0x410157648320,0x4f0765842301,0x4f0765843201,0x5a0768450132,0x410057648321,0x4f0765842310,0x4f0765843210,0x5a0768451032,0x530764851032,0x4d0756843210,0x5a0768542310,0x5a0768543210,0x5b0876543210],
  [0x220765438210,0x220756438210,0x2a0765438210,0x2b0765438210,0x220746538210,0x2a0764538210,0x2b0764538210,0x2a0754638210,0x2b0754638210,0x4a0210836547,0x380765438210,0x490765432108,0x490756432108,0x4b0765432108,0x490746532108,0x4b0764532108,0x4b0754632108,0x4c0675432108,0x190210365487,0x190120365487,0xb0210386547,0x1b0210365487,0x190021365487,0xb0201386547,0x1b0201365487,0xb0102386547,0x1b0102365487,0x100210386547,0x1c0210365487],
  [0x230765483210,0x260756483210,0x4e0102384756,0x310756438210,0x260746583210,0x4e0102385746,0x310746538210,0x510102386754,0x320754682310,0x570108235467,0x390765432810,0x460576482103,0x460476582103,0x5a0102386754,0x400765483102,0x560765481032,0x2e0103286547,0x180102385467,0x340120354867,0x2e0013286547,0x180012385467,0x340021354867,0x130102385467,0x300103286547,0x1b0102385467,0x350102354687],
  [0x220765483210,0x220675483210,0x240765483210,0x2a0576483210,0x2c0765438210,0x2c0675438210,0x2d0765438210,0x2a0476583210,0x2c0764538210,0x2c0674538210,0x2d0764538210,0x520210387654,0x390765438210,0x390675438210,0x3a0765438210,0x480765482103,0x4b0576482103,0x4b0476582103,0x5b0210387654,0x140210385476,0x320210354876,0x140120385476,0x320120354876,0x160210385476,0x350210354876,0x140021385476,0x320021354876,0x160201385476,0x350201354876,0x160102385476,0x350102354876,0x1c0210385476,0x360210354876],
  [0x330765483210,0x330764582310,0x330754681320,0x330654780321,0x5c0832107654,0x330321087654,0x330320186754,0x330310285764,0x330210384765,0x5c0876543210],
  [0x270765483210,0x270756483120,0x550023184765,0x340765483210,0x270746582130,0x550032185764,0x340764582310,0x550031286754,0x340754681320,0x5c0038216574,0x3b0765432180,0x420746582103,0x420756483102,0x550756481032,0x420765483201,0x550765482031,0x550764583021,0x5c0786543210,0x270032186547,0x270023186457,0x340032186547,0x270013285467,0x340031285647,0x340021384657,0x3b0032165487],
  [0x250765483210,0x250675483210,0x280765483210,0x450103284765,0x310765483210,0x310675483210,0x350765483210,0x450102385764,0x310764582310,0x310674582310,0x350764582310,0x570103287654,0x3b0756438210,0x3b0657438210,0x3c0765432810,0x450765482103,0x430746582103,0x450764583102,0x430756483102,0x570765481032,0x250103285476,0x310103285476,0x310102384576,0x3b0132085476,0x250013285476,0x310013285476,0x310012384576,0x3b0032185476,0x280103285476,0x350103285476,0x350102384576,0x3c0103254876],
  [0x290765483210,0x2b0765483210,0x2b0675483210,0x2d0765483210,0x2b0576483210,0x2d0756483210,0x2d0657483210,0x360765483210,0x4a0210387654,0x390746583210,0x390647583210,0x3c0765438210,0x390547683210,0x3c0756438210,0x3c0657438210,0x3d0765438210,0x4a0765482103,0x4c0746582103,0x2b0210384765,0x390231084765,0x2b0120384765,0x390132084765,0x2d0210384765,0x3c0213084765,0x2b0021384765,0x390032184765,0x2d0201384765,0x3c0203184765,0x2d0102384765,0x3c0103284765,0x360210384765,0x3d0210348765],
  [0x370765483210,0x380765483210,0x380675483210,0x3a0765483210,0x380576483210,0x3a0756483210,0x3a0657483210,0x3d0765483210,0x380476583210,0x3a0746583210,0x3a0647583210,0x3d0764583210,0x3a0547683210,0x3d0754683210,0x3d0654783210,0x3e0765483210,0x380321087654,0x380231087654,0x3a0321087654,0x380132087654,0x3a0312087654,0x3a0213087654,0x3d0321087654,0x380032187654,0x3a0302187654,0x3a0203187654,0x3d0320187654,0x3a0103287654,0x3d0310287654,0x3d0210387654,0x3e0321087654]])
  decide +kernel

private lemma link8_4 : Step 8 [
  0x700e01c030040000000] family9 := by
  apply step_ok (ps := [
  [0x3f0675438210,0x3f0564328107,0x3f0453218076,0x3f0324568701,0x3f0213458670,0x3f0760128345,0x3f0017658432,0x3f0120768543]])
  decide +kernel

private lemma link8 : Step 8 family8 family9 :=
  (join_steps link8_0 (join_steps link8_1 (join_steps link8_2 (join_steps link8_3 link8_4))))

private lemma link9_0 : Step 9 [
  0x3f0fc07000000000000000,0x3f07c0f000000000000000,0x3f0dc0f000000000000000,0x3f0fc0f000000000000000,
  0x1f07c1f000000000000000,0x2f07c1f000000000000000,0x3f07c1f000000000000000,0x370bc1f000000000000000,
  0x3f0bc1f000000000000000] family10 := by
  apply step_ok (ps := [
  [0x8765439210,0x1d8769321054,0x1d8769421053,0x1d8769521043,0x348796543210,0x468796543210,0x288796354102,0x288796453102,0x288796543102,0x388796543102,0x288796354201,0x288796453201,0x288796543201,0x388796543201,0x238796435021,0x238796534021,0x2d8796354021,0x238796543021,0x2d8796453021,0x2d8796543021,0x438796543021,0x288796354210,0x288796453210,0x288796543210,0x388796543210,0x238796435120,0x238796534120,0x2d8796354120,0x238796543120,0x2d8796453120,0x2d8796543120,0x438796543120,0x238796435210,0x238796534210,0x2d8796354210,0x238796543210,0x2d8796453210,0x2d8796543210,0x438796543210,0x228796543210,0x278796435210,0x278796534210,0x338796354210,0x278796543210,0x338796453210,0x338796543210,0x449876543210],
  [0x18765493210,0xc8765432109,0x1f8769321054,0x368769210543,0x368769310542,0x2b8769410532,0x298769510432,0x6a8796541032,0x368769320541,0x2b8769420531,0x298769520431,0x6a8796542031,0x2b8769430521,0x298769530421,0x6a8796543021,0x248769540321,0x598796450321,0x538796540321,0x738796540321,0x368769321540,0x2b8769421530,0x298769521430,0x6a8796542130,0x2b8769431520,0x298769531420,0x6a8796543120,0x248769541320,0x598796451320,0x538796541320,0x738796541320,0x2b8769432510,0x298769532410,0x6a8796543210,0x248769542310,0x598796452310,0x538796542310,0x738796542310,0x248769543210,0x598796453210,0x538796543210,0x738796543210,0x4a8796543210,0x628976543210,0x618976543210,0x639876543210],
  [0x28765439210,0x1e8769321054,0x378769210543,0x358769310542,0x2c8769410532,0x2c8769510432,0x6f8796541032,0x358769320541,0x2c8769420531,0x2c8769520431,0x6f8796542031,0x2a8769430521,0x2a8769530421,0x6a8769305421,0x268769540321,0x5d8796450321,0x5d8796540321,0x7a8976543021,0x358769321540,0x2c8769421530,0x2c8769521430,0x6f8796542130,0x2a8769431520,0x2a8769531420,0x6a8769315420,0x268769541320,0x5d8796451320,0x5d8796541320,0x7a8976543120,0x2a8769432510,0x2a8769532410,0x6a8769325410,0x268769542310,0x5d8796452310,0x5d8796542310,0x7a8976543210,0x258769543210,0x598769435210,0x598769534210,0x778976543210,0x4e8796543210,0x738976453210,0x738976543210,0x7b9876543210],
  [0x8769543210,0x28765493210,0x27865493210,0x38765493210,0xd8765432109,0xd8764532109,0x178769321054,0x208769321054,0x138769421053,0x138769521043,0x388769210543,0x138769431052,0x138769531042,0x388769310542,0x128769541032,0x2d8769410532,0x2d8769510432,0x708796541032,0x138769432051,0x138769532041,0x388769320541,0x128769542031,0x2d8769420531,0x2d8769520431,0x708796542031,0x128769543021,0x2d8769430521,0x2d8769530421,0x708796543021,0x278769540321,0x5e8796450321,0x5e8796540321,0x7b8796540321,0x138769432150,0x138769532140,0x388769321540,0x128769542130,0x2d8769421530,0x2d8769521430,0x708796542130,0x128769543120,0x2d8769431520,0x2d8769531420,0x708796543120,0x278769541320,0x5e8796451320,0x5e8796541320,0x7b8796541320,0x128769543210,0x2d8769432510,0x2d8769532410,0x708796543210,0x278769542310,0x5e8796452310,0x5e8796542310,0x7b8796542310,0x278769543210,0x5e8796453210,0x5e8796543210,0x7b8796543210,0x4f8796543210,0x638796453210,0x638796543210,0x7c9876543210],
  [0x48765943210,0xe8765432109,0xe8675432109,0xe7685432109,0x108765432109,0x3d8769210543,0x3d8769310542,0x3d8769410532,0x2e8769510432,0x758769105432,0x3d8769320541,0x3d8769420531,0x2e8769520431,0x758769205431,0x3d8769430521,0x2e8769530421,0x758769305421,0x2e8769540321,0x758769405321,0x5f8769504321,0x7e9876504321,0x3d8769321540,0x3d8769421530,0x2e8769521430,0x758769215430,0x3d8769431520,0x2e8769531420,0x758769315420,0x2e8769541320,0x758769415320,0x5f8769514320,0x7e9876514320,0x3d8769432510,0x2e8769532410,0x758769325410,0x2e8769542310,0x758769425310,0x5f8769524310,0x7e9876524310,0x2e8769543210,0x758769435210,0x5f8769534210,0x7e9876534210,0x5f8769543210,0x7e9876543210,0x7d9876543210,0x7f9876543210],
  [0x58765493210,0xd7689432105,0x3e8769210543,0x3e8769310542,0x3c8769410532,0x397689510432,0x768769105432,0x3e8769320541,0x3c8769420531,0x397689520431,0x768769205431,0x3c8769430521,0x397689530421,0x768769305421,0x2f8769540321,0x748769405321,0x717689504321,0x837986540321,0x3e8769321540,0x3c8769421530,0x397689521430,0x768769215430,0x3c8769431520,0x397689531420,0x768769315420,0x2f8769541320,0x748769415320,0x717689514320,0x837986541320,0x3c8769432510,0x397689532410,0x768769325410,0x2f8769542310,0x748769425310,0x717689524310,0x837986542310,0x2f8769543210,0x748769435210,0x717689534210,0x837986543210,0x608769543210,0x809876543210,0x7e8976543210,0x819876543210],
  [0x18765943210,0x18675943210,0x58765943210,0x68765943210,0xf8765432109,0xf8675432109,0x118765432109,0x198769321054,0x198769421053,0x148769521043,0x3f8769210543,0x198769431052,0x148769531042,0x3f8769310542,0x148769541032,0x3f8769410532,0x308769510432,0x778769105432,0x198769432051,0x148769532041,0x3f8769320541,0x148769542031,0x3f8769420531,0x308769520431,0x778769205431,0x148769543021,0x3f8769430521,0x308769530421,0x778769305421,0x308769540321,0x778769405321,0x618769504321,0x818976504321,0x198769432150,0x148769532140,0x3f8769321540,0x148769542130,0x3f8769421530,0x308769521430,0x778769215430,0x148769543120,0x3f8769431520,0x308769531420,0x778769315420,0x308769541320,0x778769415320,0x618769514320,0x818976514320,0x148769543210,0x3f8769432510,0x308769532410,0x778769325410,0x308769542310,0x778769425310,0x618769524310,0x818976524310,0x308769543210,0x778769435210,0x618769534210,0x818976534210,0x618769543210,0x818976543210,0x7f8976543210,0x829876543210],
  [0x78765439210,0x418769210543,0x408769310542,0x407869410532,0x406879510432,0x798769105432,0x408769320541,0x407869420531,0x406879520431,0x798769205431,0x3a8769430521,0x3a8679530421,0x788769305421,0x3a7689540321,0x787869405321,0x786879504321,0x849876543021,0x408769321540,0x407869421530,0x406879521430,0x798769215430,0x3a8769431520,0x3a8679531420,0x788769315420,0x3a7689541320,0x787869415320,0x786879514320,0x849876543120,0x3a8769432510,0x3a8679532410,0x788769325410,0x3a7689542310,0x787869425310,0x786879524310,0x849876543210,0x318769543210,0x728769435210,0x728679534210,0x839768354210,0x727689543210,0x839867453210,0x839876543210,0x859876543210],
  [0x28769543210,0x28679453210,0x77865943210,0x88765493210,0xc6879432105,0xc7869532104,0x1a8769321054,0x188769421053,0x188679521043,0x428769210543,0x188769431052,0x188679531042,0x428769310542,0x158769541032,0x3b8769410532,0x3b8679510432,0x7a8769105432,0x188769432051,0x188679532041,0x428769320541,0x158769542031,0x3b8769420531,0x3b8679520431,0x7a8769205431,0x158769543021,0x3b8769430521,0x3b8679530421,0x7a8769305421,0x328769540321,0x738769405321,0x738679504321,0x858976540321,0x188769432150,0x188679532140,0x428769321540,0x158769542130,0x3b8769421530,0x3b8679521430,0x7a8769215430,0x158769543120,0x3b8769431520,0x3b8679531420,0x7a8769315420,0x328769541320,0x738769415320,0x738679514320,0x858976541320,0x158769543210,0x3b8769432510,0x3b8679532410,0x7a8769325410,0x328769542310,0x738769425310,0x738679524310,0x858976542310,0x328769543210,0x738769435210,0x738679534210,0x858976543210,0x628769543210,0x818697453210,0x818796543210,0x869876543210]])
  decide +kernel

private lemma link9_1 : Step 9 [
  0x3f0fc1f000000000000000,0x3f0fc3f000000000000000,0x1f07c0f004000000000000,0x3e07c0f004000000000000,
  0x3e0f80f004000000000000,0x1f07c1e004000000000000,0x3e07c1e004000000000000,0x1f07c1f004000000000000,
  0x3e07c1f004000000000000] family10 := by
  apply step_ok (ps := [
  [0x18769543210,0x17869543210,0x38769543210,0x56879543210,0x88765943210,0x87865943210,0x98765943210,0xe8769432105,0x116879432105,0xb8769532104,0x1b8769321054,0xb8769542103,0x1b8769421053,0x168769521043,0x438769210543,0xb8769543102,0x1b8769431052,0x168769531042,0x438769310542,0x168769541032,0x438769410532,0x338769510432,0x7b8769105432,0xb8769543201,0x1b8769432051,0x168769532041,0x438769320541,0x168769542031,0x438769420531,0x338769520431,0x7b8769205431,0x168769543021,0x438769430521,0x338769530421,0x7b8769305421,0x338769540321,0x7b8769405321,0x638769504321,0x868796504321,0xb8769543210,0x1b8769432150,0x168769532140,0x438769321540,0x168769542130,0x438769421530,0x338769521430,0x7b8769215430,0x168769543120,0x438769431520,0x338769531420,0x7b8769315420,0x338769541320,0x7b8769415320,0x638769514320,0x868796514320,0x168769543210,0x438769432510,0x338769532410,0x7b8769325410,0x338769542310,0x7b8769425310,0x638769524310,0x868796524310,0x338769543210,0x7b8769435210,0x638769534210,0x868796534210,0x638769543210,0x868796543210,0x828796543210,0x879876543210],
  [0x48769543210,0x68769543210,0x67869543210,0x98769543210,0x66879543210,0x98679543210,0x97689543210,0xa8769543210,0x108769432105,0x108769532104,0x1c8769321054,0x108769542103,0x1c8769421053,0x1c8769521043,0x448769210543,0x108769543102,0x1c8769431052,0x1c8769531042,0x448769310542,0x1c8769541032,0x448769410532,0x448769510432,0x7c8769105432,0x108769543201,0x1c8769432051,0x1c8769532041,0x448769320541,0x1c8769542031,0x448769420531,0x448769520431,0x7c8769205431,0x1c8769543021,0x448769430521,0x448769530421,0x7c8769305421,0x448769540321,0x7c8769405321,0x7c8769504321,0x878769054321,0x108769543210,0x1c8769432150,0x1c8769532140,0x448769321540,0x1c8769542130,0x448769421530,0x448769521430,0x7c8769215430,0x1c8769543120,0x448769431520,0x448769531420,0x7c8769315420,0x448769541320,0x7c8769415320,0x7c8769514320,0x878769154320,0x1c8769543210,0x448769432510,0x448769532410,0x7c8769325410,0x448769542310,0x7c8769425310,0x7c8769524310,0x878769254310,0x448769543210,0x7c8769435210,0x7c8769534210,0x878769354210,0x7c8769543210,0x878769453210,0x878769543210,0x889876543210],
  [0xb8765493210,0x138765432190,0x188675432190,0x187685432190,0x168765432190,0x8b8765432109,0x9e8769021435,0x9e8769031425,0x9b8769041325,0xa58769514320,0xc28796541320,0x9e8769032415,0x9b8769042315,0xa58769524310,0xc28796542310,0x9b8769043215,0xa58769534210,0xc28796543210,0xa28769543210,0xc08796543210,0xc98769543210,0xbc9876543210,0xf60876952143,0xf60876953142,0xe20321459687,0x14c0324159687,0xf60876953241,0xe20312459687,0x14c0314259687,0xe20213459687,0x14c0214359687,0x1080321459687,0x1540321456987],
  [0xc8765493210,0x1e7685432190,0x8c7865432109,0x9d8769021435,0x9d8769031425,0x9a8769041325,0xa67869514320,0xc38796541320,0x9d8769032415,0x9a8769042315,0xa67869524310,0xc38796542310,0x9a8769043215,0xa67869534210,0xc38796543210,0xa37869543210,0xc18796543210,0xcc7869543210,0xbd9876543210,0x928769521430,0x928769531420,0x908769541320,0xb88796541320,0x928769532410,0x908769542310,0xb88796542310,0x908769543210,0xb88796543210,0xb47896543210,0xbc8976543210],
  [0xd8765493210,0x8a6879032145,0x9c8769021435,0x9c8769031425,0x998769041325,0xa78769514320,0xc28769014325,0x9c8769032415,0x998769042315,0xa78769524310,0xc28769024315,0x998769043215,0xa78769534210,0xc28769034215,0xa48769543210,0xc08769043215,0xcd8769543210,0xc49876543210,0x1d8760432195,0x938769521430,0x938769531420,0x918769541320,0xbb8796541320,0x938769532410,0x918769542310,0xbb8796542310,0x918769543210,0xbb8796543210,0xb58796543210,0xbd8796543210],
  [0xe8765943210,0x178765432190,0x1a8675432190,0x1a7685432190,0x1b8765432109,0x968769021435,0x968769031425,0x968769041325,0xa88769514320,0xcd8796014325,0x968769032415,0x968769042315,0xa88769524310,0xcd8796024315,0x968769043215,0xa88769534210,0xcd8796034215,0xa88769543210,0xcd8796043215,0xd18796543210,0xd49876543210,0x948769521430,0x948769531420,0x948769541320,0xc98796514320,0x948769532410,0x948769542310,0xc98796524310,0x948769543210,0xc98796534210,0xc98796543210,0xd39876543210],
  [0xf8765943210,0x1f7685432109,0x958769021435,0x958769031425,0x958769041325,0xa98769514320,0xcc8796014325,0x958769032415,0x958769042315,0xa98769524310,0xcc8796024315,0x958769043215,0xa98769534210,0xcc8796034215,0xa98769543210,0xcc8796043215,0xd28796543210,0xd47986043215,0x1f8670432159,0x957869521430,0x957869531420,0x957869541320,0xcc7896514320,0x957869532410,0x957869542310,0xcc7896524310,0x957869543210,0xcc7896534210,0xcc7896543210,0xd48976543210],
  [0xb8765943210,0xb8675943210,0xb7685943210,0x108765943210,0x198765432190,0x197865432190,0x1b8765432190,0x196875432190,0x1b8675432190,0x1b7685432190,0x1c8765432190,0x8d8765432109,0x8d8765342109,0x8e8769521430,0x9f8769021435,0x8d8765243109,0x8e8769531420,0x9f8769031425,0x8e8769541320,0x9f8769041325,0xaa8769514320,0xc48769014325,0x8d8765143209,0x8e8769532410,0x9f8769032415,0x8e8769542310,0x9f8769042315,0xaa8769524310,0xc48769024315,0x8e8769543210,0x9f8769043215,0xaa8769534210,0xc48769034215,0xaa8769543210,0xc48769043215,0xd38769543210,0xd59876543210,0xae0876953214,0xae0876954213,0x1090876952143,0xae0876954312,0x1090876953142,0x1090876954132,0x1540432159876,0xae0876954321,0x1090876953241,0x1090876954231,0x1540431259876,0x1090876954321,0x1540421359876,0x1540321459876,0x1740432159876],
  [0xc8765943210,0xc8675943210,0xd7680943215,0x118765943210,0x1f7685432190,0x1f6785432190,0x207685432190,0x8b7689032145,0x8b7689042135,0x8f8769521430,0x987689021435,0x8b7689043125,0x8f8769531420,0x987689031425,0x8f8769541320,0x987689041325,0xab8769514320,0xbd7689014325,0x8b7689043215,0x8f8769532410,0x987689032415,0x8f8769542310,0x987689042315,0xab8769524310,0xbd7689024315,0x8f8769543210,0x987689043215,0xab8769534210,0xbd7689034215,0xab8769543210,0xbd7689043215,0xd48769543210,0xd69876543210,0x218760432195,0x898769532140,0x898769542130,0x978769521430,0x898769543120,0x978769531420,0x978769541320,0xbc8769514320,0x898769543210,0x978769532410,0x978769542310,0xbc8769524310,0x978769543210,0xbc8769534210,0xbc8769543210,0xd58976543210]])
  decide +kernel

private lemma link9_2 : Step 9 [
  0x1f07c0700c000000000000,0x1f07c0d00c000000000000,0x1f03c0f00c000000000000,0x1f05c0f00c000000000000,
  0x1f07c0f00c000000000000,0x1f07c1c00c000000000000,0x1f03c1d00c000000000000,0x1f0741d00c000000000000,
  0x1f0781d00c000000000000] family10 := by
  apply step_ok (ps := [
  [0x128765439210,0x238765432910,0x268765432910,0x267865432910,0x278765432910,0x918765432109,0x918765342109,0xf38765921043,0x12a8769524310,0x1358765921043,0x1278769534210,0x1278769543210,0x10e8769543210,0xee8796543210,0x1861879654320,0xe51204356987,0xe51203456987,0x1871879654320,0x1860879654321,0xe50214356987,0xe50213456987,0x1870879654321,0xe18796534210,0xe18796543210,0xe78796543210,0xd71024359687,0xe48796534210,0xe48796543210,0x1461024356987],
  [0x138765493210,0x288765432910,0x2c8765432190,0x2c7865432190,0x2d8765432190,0x938765432109,0x12b8769524310,0x12b8769534210,0x1278765941032,0x10f8769543210,0x1068796543210,0xde8765932041,0xf88796542310,0xf88796543210,0xf48796543210,0x1038796543210,0x1910879654231,0x1910879654321,0x1900879654321,0x1920879654321,0x1860876953241,0xe50312459687,0x14e0312456987,0xe50213459687,0x14e0213456987,0x10a0132456987,0x1550132456987],
  [0x148765493210,0x298765432910,0x298675432910,0x397685432910,0x308765432910,0x8f8765432109,0x957865432109,0x956875432109,0x978765432109,0x12d8769524310,0x12d8769534210,0x1288769543210,0x1108769543210,0x1388769543210,0xfd1302457698,0xfd1203457698,0xf58769543201,0x11e8769543201,0xfd0312457698,0xfd0213457698,0xf58769543210,0x11e8769543210,0x1908103245769,0xe28769542310,0x10a8976542310,0xe28769543210,0x10a8976543210,0x1088976543210,0x10b9876543210],
  [0x158765439210,0x2a8765432910,0x2a8675342910,0x3a7685432910,0x328765432910,0x9a6875432109,0x9a7865342109,0x12e8769524310,0x12c8769534210,0x12c8679543210,0x1118769543210,0x1398769543210,0xfa8769524301,0xf98769534201,0xf98679543201,0x11f8769543201,0xfa8769524310,0xf98769534210,0xf98679543210,0x11f8769543210,0xe58769532410,0xe58679542310,0x10c8976543210,0xe38769543210,0x10a8697534210,0x10a8796543210,0x10d9876543210],
  [0x128765943210,0x158765493210,0x157865493210,0x168765493210,0x2b8765432910,0x2b7865432910,0x2d8765432910,0x3c6875432910,0x3b8675432910,0x3b7685432910,0x338765432910,0x8f6875932104,0x968765432109,0x988765432109,0x9b8765342109,0xf18769524310,0x1308769524310,0x9b8765243109,0xf18769534210,0x1308769534210,0xf08769543210,0x1298769543210,0x1138769543210,0x13a8769543210,0x1811876953240,0xe31302495687,0x14e1304259687,0xe31203495687,0x14e1204359687,0x10a1032459687,0x1691320456987,0x1810876953241,0xe30312495687,0x14e0314259687,0xe30213495687,0x14e0214359687,0x10a0132459687,0x1690321456987,0xd78769543210,0xe78769532410,0xe48769542310,0x10d8796542310,0xe48769543210,0x10d8796543210,0x10b8796543210,0x1561032456987],
  [0x178765943210,0x348765432910,0x378765432109,0x377865432109,0x388765432109,0x12a8765921043,0x12a8765931042,0x12a8765941032,0x1148796543210,0x11b8796543210,0x10f8796524301,0x10f8796534201,0x10f8796543201,0x1178796543201,0x10f8796524310,0x10f8796534210,0x10f8796543210,0x1178796543210,0xdb8761043259,0x10e8796532410,0x10e8796542310,0x1138796524310,0x10e8796543210,0x1138796534210,0x1138796543210,0x1189876543210],
  [0x188765493210,0x358765432910,0x2c8675432910,0x407685432910,0x3b8765432190,0x9d7865432109,0x12f8679524310,0x12f8679534210,0x12c8765941032,0x1128679543210,0x13b8769543210,0xfb8679524301,0xfb8679534201,0xf78679543201,0x1258796543210,0xfe8769524310,0xfe8769534210,0xfd8769543210,0x1208796543210,0xe68679532410,0xe88769542310,0x11f8976542310,0xe88769543210,0x11f8976543210,0x11e8976543210,0x1690321457698],
  [0x198765943210,0x368765432190,0x368675432190,0x3e8765432190,0x3f8765432190,0x12d8765921043,0x12d8765931042,0x12d8765941032,0x1158769543210,0x13d8769543210,0x8b7685943201,0x1028769524301,0x1028769534201,0x1028769543201,0x1238976543210,0xff8769524310,0xff8769534210,0xff8769543210,0x1218976543210,0xe98769532410,0xe98769542310,0x1208976524310,0xe98769543210,0x1208976534210,0x1208976543210,0x16d0432176598],
  [0x1a8765943210,0x378765432910,0x378675432901,0x417685432910,0x428765432109,0x12e8765921043,0x12e8765931042,0x12e8765941032,0x1168769543210,0x13e8769543210,0x1008679524301,0x1008679534201,0x1008679543201,0x1238697543201,0x1008769524310,0x1008769534210,0x1008769543210,0x1238796543210,0xea8769532410,0xea8769542310,0x1258976524310,0xea8769543210,0x1258976534210,0x1258976543210,0x1269876543210]])
  decide +kernel

private lemma link9_3 : Step 9 [
  0x1f07c1d00c000000000000,0x1f07c1f00c000000000000,0x1f07c2c00c000000000000,0x1f03c3c00c000000000000,
  0x1f0743c00c000000000000,0x1f07c3c00c000000000000,0x1f0f03c00c000000000000,0x1f03c0701c000000000000,
  0x1f06c0701c000000000000] family10 := by
  apply step_ok (ps := [
  [0x138765943210,0x188765943210,0x187865943210,0x1b8765943210,0x368765432910,0x367865432910,0x388765432910,0x3e6875432910,0x428675432910,0x427685432910,0x438765432190,0x9e8765432109,0x9e8765342109,0xf18765921043,0x1308765921043,0x9e8765243109,0xf18765931042,0x1308765931042,0xf18765941032,0x1308765941032,0x1178769543210,0x13f8769543210,0x896875943201,0xdd8769532401,0xdd8769542301,0x1038769524301,0xdd8769543201,0x1038769534201,0x1038769543201,0x1268796543210,0x1810876593214,0x1810876594213,0x1920876952431,0x1810876594312,0x1920876953421,0x1920876954321,0x16d0432196587,0x11d0876143295,0x1870876953241,0x1870876954231,0x1690431259687,0x1870876954321,0x1690421359687,0x1690321459687,0x1750143256987],
  [0x148765943210,0x147865943210,0x168765943210,0x146875943210,0x168675943210,0x167685943210,0x1c8765943210,0x3d8765432910,0x3f8765432910,0x3f7865432910,0x438765432910,0x3f6875432910,0x438675432910,0x437685432910,0x448765432910,0x8e8765932104,0x9f8765432109,0x8e8765942103,0x9f8765342109,0xf28769524310,0x1318769524310,0x8e8765943102,0x9f8765243109,0xf28769534210,0x1318769534210,0xf28769543210,0x1318769543210,0x1188769543210,0x1408769543210,0xae1876594320,0x1821876953240,0x1821876954230,0x1551043259876,0x1821876954320,0x1551042359876,0x1551032459876,0x1751043259876,0xae0876594321,0x1820876953241,0x1820876954231,0x1550143259876,0x1820876954321,0x1550142359876,0x1550132459876,0x1750143259876,0x1441043295876,0x1461043259876,0x1461034259876,0x1561043259876,0x1461024359876,0x1561042359876,0x1561032459876,0x1761043259876],
  [0x1d8765493210,0x1d8756491032,0xdf8759610423,0xdf8759610432,0xd98753241096,0x12a8795641032,0x1358796543210,0xdf8769532401,0x12b8796542301,0x12b8796543201,0x1278795640132,0x1308795640132,0xdf8769532410,0x12b8796542310,0x12b8796543210,0x1278795641032,0x1308795641032,0xd98761043295,0x12a8796543210,0x1358795641032,0x1278796542310,0x1308796542310,0x1278796543210,0x1308796543210,0x1298796543210,0x1319876543210],
  [0x1e8765493210,0x458765432910,0xa18765432109,0x1338769524310,0x1338769534210,0x1328769543210,0x1198769543210,0x1418796543210,0xfc8679524301,0xfc8679534201,0x1048769543201,0x13b8796543201,0xfc8679524310,0xfc8679534210,0x1048769543210,0x13b8796543210,0xd86879543210,0xec8769532410,0xeb8769542310,0x1398976542310,0xeb8769543210,0x1398976543210,0x1388976543210,0x13a9876543210],
  [0x1f8765943210,0x458756190432,0x1348769524310,0x1348769534210,0x1348769543210,0x11a8769543210,0x1428796543210,0x8c7685943201,0x1058769524301,0x1058769534201,0x1058769543201,0x13e8976543210,0x1018679524310,0x1018679534210,0x1018679543210,0x13d8976543210,0xda6879543210,0xed8769532410,0xed8769542310,0x13b8976524310,0xed8769543210,0x13b8976534210,0x13b8976543210,0x13f9876543210],
  [0x1d8765943210,0x1e8765943210,0x1e7865943210,0x208765943210,0x458756910432,0x457856910432,0x468765432910,0xa08756910324,0xa08756910423,0xf38769524310,0x1358769524310,0xa08756910432,0xf38769534210,0x1358769534210,0xf38769543210,0x1358769543210,0x11b8769543210,0x1438796543210,0x8a6875943201,0xde8769532401,0xde8769542301,0x1068769524301,0xde8769543201,0x1068769534201,0x1068769543201,0x13f8796543201,0x8a6875943210,0xde8769532410,0xde8769542310,0x1068769524310,0xde8769543210,0x1068769534210,0x1068769543210,0x13f8796543210,0xdb8761043295,0xdc8679543210,0xee8769532410,0xee8769542310,0x13a8796524310,0xee8769543210,0x13a8796534210,0x13a8796543210,0x1409876543210],
  [0x218765943210,0xe08543210976,0xe08542310976,0xe08532410976,0x11c8769543210,0x1458543210976,0x8a8761043295,0x1078769524301,0x1078769534201,0x1078769543201,0x1428976543201,0x8a8760143295,0x1078769524310,0x1078769534210,0x1078769543210,0x1428976543210,0xda8761043295,0xda8671043295,0xdc7861043295,0xef8769532410,0xef8769542310,0x1418976524310,0xef8769543210,0x1418976534210,0x1418976543210,0x1439876543210],
  [0x248765439210,0x248756439210,0x508675439210,0x4b7865439210,0x4a8765439210,0xa37865432109,0xa37856432109,0xc68657432109,0xb47865432109,0xb18765342109,0x11a8765921043,0x11a8756921043,0x1428765921043,0xe92103465798,0xe91203465798,0x1818210436597,0xf68210346597,0x1878210346579,0xe90213465798,0x1818201436597,0xf68201346597,0x1878201346579,0x1818102436597,0xf68102346597,0x1878102346579,0xae8210349657,0x1828210436597,0x1098210346597,0x1469876543210],
  [0x268765439210,0x268756439210,0x648675439210,0x4d7865439210,0x4e8765432910,0xb38765432109,0xb38765342109,0x1198765921043,0x1198756921043,0x1418765921043,0x1598769543102,0x19b1879654320,0xe61204365978,0xe61203465978,0x1488976543201,0x19b8012436597,0xe60214365978,0xe60213465978,0x1488976543210,0x1868102436597,0x1868102346597,0x19c8102436597,0x11d8102796543,0x1878102436597,0x1878102346597,0x1499876543210]])
  decide +kernel

private lemma link9_4 : Step 9 [
  0x1f07c0701c000000000000,0x1f03c0b01c000000000000,0x1f05c0b01c000000000000,0x1f0740b01c000000000000,
  0x1f07c0b01c000000000000,0xf03c0f01c000000000000,0x1703c0f01c000000000000,0x1f03c0f01c000000000000,
  0x1f05c0f01c000000000000] family10 := by
  apply step_ok (ps := [
  [0x228765943210,0x258765439210,0x257865439210,0x278765439210,0x258756439210,0x257856439210,0x278756439210,0x4c8765439210,0x4e8765439210,0x4e7865439210,0x4f8765439210,0xa48765432109,0xa48756432109,0xb58765432109,0xa48765342109,0xa48756342109,0xb58765342109,0x1148765921043,0x11b8765921043,0x11b8756921043,0x1438765921043,0x1902876593104,0x1902876594103,0x19c2879654310,0x1901876593204,0x1901876594203,0x19c1879654320,0xd72104396587,0xe72104365987,0xe72103465987,0x1498796543021,0x1900876593214,0x1900876594213,0x19c0879654321,0xd72014396587,0xe72014365987,0xe72013465987,0x1498796543120,0xd71024396587,0xe71024365987,0xe71023465987,0x1498796543210,0x1448796543210,0x1468796534210,0x1468796543210,0x14a9876543210],
  [0x298765493210,0x298756492310,0x518675439210,0x5a7865432910,0x538765432910,0xa67865432109,0xa67856423109,0xc88657432109,0xb88765432109,0x1018576921043,0x1018675931042,0x15b8769543102,0xfe1302465798,0xfe1203456798,0xb61320496578,0x11f1320465798,0xfe0312465798,0xfe0213456798,0xb60321496578,0x11f0321465798,0x1918103246579,0xf68103249657,0x14e8795642310,0xf68102349567,0x14e8796543210,0x14c8976543210,0x10d1032465798],
  [0x2a8765439210,0x2b8756492310,0x658567394210,0x588765432910,0x598765432910,0xbf8675432109,0x9a8756942103,0x1058756921043,0x1048765931042,0x15c8769543102,0x1a01879564230,0xfe1024359768,0xfa1203459678,0x14f8976543201,0x1a08013246597,0xfe0124359768,0xfa0213459678,0x14f8976543210,0x1918104239576,0x1868103249657,0x1a18103246597,0x1818102349567,0x1928102435976,0x14e8976543210,0x1509876543210],
  [0x2c8765493210,0x2c8756492310,0x668675439120,0x5c7865432910,0x5d8765432190,0xba8765432109,0xfc8576921043,0xfc8675931042,0x15d8769543102,0x15a8769543201,0x15a8759642301,0x14b8796543201,0x1538976543210,0x1a08031426957,0x1a08021435967,0xfa0321496578,0x15f0321465978,0x1a78017965432,0xe60132496578,0x14f8795642310,0xe60123495678,0x14f8796543210,0x11f0321465978,0x16a0321465798],
  [0x238765943210,0x2a8765493210,0x2a7865493210,0x2d8765493210,0x2a8756492310,0x2a7856492310,0x2d8756492310,0x5b8765432910,0x5d8765432910,0x5d7865432910,0x5e8765432910,0xa78765432109,0xa78756423109,0xbb8765432109,0x998756942103,0x10f8765921043,0x1068756921043,0x998765943102,0x10f8756931042,0x1068765931042,0xf48765941032,0x15e8769543102,0x1911876593204,0xe51032496587,0x1a11879564230,0xe51023495687,0x1a11879654320,0x10c1320496587,0x16a1320465987,0x1910876593214,0xe50132496587,0x1a10879564231,0xe50123495687,0x1a10879654321,0x10c0321496587,0x16a0321465987,0xe18765943210,0x14d8796543210,0xe71032496587,0x1508795642310,0xe71023495687,0x1508796543210,0x10d1032465987,0x1571032465987],
  [0x2e8765493210,0x528765439210,0x528675439210,0x527685439210,0x5f8765439210,0xa88765432109,0xa88675432109,0xa87685432109,0xaa8765432109,0xce8576432109,0xce7586432109,0xc98756432109,0xce6587432109,0xc98657432109,0xc97658432109,0x1549210345876,0x13c8765921043,0xce2310458769,0xce1320458769,0xa82103458769,0x522130495876,0xc92130458769,0xce0321458769,0xa82013458769,0x522031495876,0xc92031458769,0xa81023458769,0x521032495876,0xc91032458769,0x2e2103495876,0xaa2103458769,0x5f2103459876,0x1549876543210],
  [0x2f8765439210,0x557865439210,0x556875439210,0x567685349210,0x608765439210,0xa47685932104,0xca7856432109,0xca6857432109,0xc07685432109,0xb18576942103,0x1962109385764,0x1022103457689,0x1021203457689,0xf12104359876,0xa52103459768,0x1032103457689,0x1020213457689,0xf12014359876,0xa52013459768,0x1032013457689,0xf11024359876,0xa51023459768,0x1031023457689,0x8e2103495768,0xf22104359876,0xaa2103459768,0x1559876543210],
  [0x248765493210,0x248675493210,0x2f8765493210,0x308765493210,0x508756493210,0x557856493210,0x538765439210,0x556857493210,0x538675439210,0x717685439210,0x618765439210,0xa98765432109,0xa98675432109,0xab8765432109,0xcf8576432109,0xcc7856432109,0xcc6857432109,0xbc8765432109,0xb08576942103,0x1158765921043,0x13d8765921043,0xff8765931042,0xf58765941032,0x1202310457698,0xff8765932041,0xf58765942031,0x1201320457698,0xe28765943021,0x1928210345769,0x14c8769543021,0x1698769543021,0xff8765932140,0xf58765942130,0x1200321457698,0xe28765943120,0x1928201345769,0x14c8769543120,0x1698769543120,0xe28765943210,0x1928102345769,0x14c8769543210,0x1698769543210,0x1098210349576,0x1558976543210,0x1548976543210,0x1569876543210],
  [0x258765943210,0x258675934210,0x317865493210,0x328765439210,0x548765439210,0x578765439210,0x598765439210,0x578675349210,0x598675349210,0x727685439210,0x628765439210,0xa38675932104,0xca8576932104,0xc18675432109,0xa38765942103,0xca8567942103,0xc18765342109,0x1168765921043,0x13e8765921043,0xfd8765931042,0xfd8675941032,0x15f8769543102,0xfd8765932041,0xfd8675942031,0x15f8769543201,0xe38765943021,0x14e8769534021,0x14e8679543021,0x16a8769543021,0xfd8765932140,0xfd8675942130,0x15f8769543210,0xe38765943120,0x14e8769534120,0x14e8679543120,0x16a8769543120,0xe38765943210,0x14e8769534210,0x14e8679543210,0x16a8769543210,0x1828210439576,0x1558697534210,0x1558796543210,0x1579876543210]])
  decide +kernel

private lemma link9_5 : Step 9 [
  0x1f07c0f01c000000000000,0x1f03c1901c000000000000,0x1f0781901c000000000000,0x1f07c1901c000000000000,
  0x1f03c1b01c000000000000,0x1f06c1b01c000000000000,0x1e0741b01c000000000000,0x1f0741b01c000000000000,
  0x1f07c1b01c000000000000] family10 := by
  apply step_ok (ps := [
  [0x248765943210,0x247865943210,0x278765943210,0x2f6875943210,0x328765493210,0x327865493210,0x338765493210,0x568756493210,0x598756493210,0x597856493210,0x5e8765439210,0x746875439210,0x738675439210,0x737685439210,0x638765439210,0xa88765932104,0xab6875932104,0xcd8756432109,0xbd8765432109,0xa28765942103,0xc08756942103,0x1178765921043,0x13f8765921043,0xe22103495687,0x1922876593104,0x10a2310495687,0x16c2310456987,0xe21203495687,0x1921876593204,0x10a1320495687,0x16c1320456987,0xe48765943021,0x1508769534021,0x10d2130495687,0x16b8769543021,0xe20213495687,0x1920876593214,0x10a0321495687,0x16c0321456987,0xe48765943120,0x1508769534120,0x10d2031495687,0x16b8769543120,0xe48765943210,0x1508769534210,0x10d1032495687,0x16b8769543210,0x1468769543210,0x1578796543210,0x1568796543210,0x1589876543210],
  [0x358765493210,0x368756921430,0x668765432190,0x6c7865432190,0x6a8765432190,0x9d8756921304,0xed8756921043,0x15d8795612430,0x15d8795621430,0xeb8765943021,0x15c8796534210,0x15b8796543210,0x1648976543210,0x19b8034219657,0x1a08024139567,0xfe0321495768,0x1608976543120,0x1a08014239567,0xfe0312495768,0x1608976543210,0xe90213495768,0x15f8976543210,0x1200321459768,0x16c0321457698],
  [0x378765943210,0x378756921430,0x6b8765432190,0x6e7865432190,0x6f8765432109,0xec8756921043,0x15c8765910432,0x15c8765920431,0xec8765943021,0x15c8756930214,0x15c8756940213,0x1678976543210,0x1598795621430,0x15a8796534120,0x15a8796543120,0x1648795612430,0x15a8796534210,0x15a8796543210,0x1648795621430,0x1598796543210,0x1648796534210,0x1648796543210,0x1689876543210],
  [0x288765943210,0x358765943210,0x357865943210,0x388765943210,0x358756921430,0x357856921430,0x388756921430,0x6d8765432190,0x6f8765432190,0x6f7865432190,0x708765432190,0x9c8756921304,0x9c8756921403,0x10e8765921043,0xee8756921043,0x9c8765943102,0xf88765931042,0xf88765941032,0x15e8795612430,0x9c8765943201,0xf88765932041,0xf88765942031,0x15e8795621430,0x10e8756943021,0xee8765943021,0x15e8796534210,0x15e8796543210,0x1688796543210,0x1860875692134,0x1860875692143,0x19c0875962143,0x1860876594312,0x1a10876593142,0x1a10876594132,0x16c0243169587,0x1860876594321,0x1a10876593241,0x1a10876594231,0x16c0143269587,0x19c0876954321,0x16c0421359687,0x16c0321459687,0x1770432165987],
  [0x2a8765943210,0x268675943210,0x3a7865943210,0x3b8765493210,0x658765439210,0x698765439210,0x6a8765439210,0x586857493210,0x5d8675439210,0x787685439210,0x738765432910,0xa68765932104,0xcb8567923104,0xc38765432109,0xbe8657942103,0x1128765921043,0x13b8675921043,0x906875943102,0x1008675931042,0xf78675941032,0x1648679543102,0xfe8675932041,0xf98765942031,0x1608679543201,0xe88765943021,0x14f8679534021,0x11f1302495768,0x1708796543201,0xfe8675932140,0xf98765942130,0x1608679543210,0xe88765943120,0x14f8679534120,0x11f0312495768,0x1708796543210,0xe58765943210,0x1a18104239567,0x14e8765942310,0x16c8796543210,0x1878102349576,0x16a8976543210,0x1698976543210,0x16b9876543210],
  [0x2b8765943210,0x2b8675943210,0x3c8765943210,0x3f8765943210,0x648756924310,0x687856924310,0x6a8756294310,0x686857924310,0x6a8657294310,0x768765432910,0x778765432910,0xb28576923104,0xb28576924103,0x1108765921043,0x1388765921043,0x958765943102,0x958675943102,0x987685943102,0x1028765931042,0x1028765941032,0x1678769543102,0xfd1043297658,0xfd1034297658,0x1201043297658,0xe98765943021,0x15f1402395768,0x15f1302495768,0x16e8976543201,0xfd0143297658,0xfd0134297658,0x1200143297658,0xe98765943120,0x15f0412395768,0x15f0312495768,0x16e8976543210,0x1908104329765,0x1928104329765,0x1928103429765,0x16d8976543210,0x19c8102439576,0x16c8976534210,0x16c8976543210,0x16f9876543210],
  [0x418765943210,0x6e8765439210,0x6e8675439120,0x6e7685439021,0x798765432109,0x19f4532109876,0x1628675910432,0x1628765920431,0x1528765930421,0x1528765940321,0x1729768543021,0x1627865921430,0x1527865931420,0x1527865941320,0x1729867543120,0x1526875932410,0x1526875942310,0x1729876543210,0x1478769543210,0x1719876534210,0x1719876543210,0x1739876543210],
  [0x2c8765943210,0x2c8675943120,0x408765943210,0x428765943210,0x668756924310,0x6c8756924310,0x6f8765439210,0x6c8657914320,0x6f8675439120,0x797685439210,0x7a8765432190,0xb98576921304,0xb98576921403,0x1118765921043,0x1398765921043,0x926875943102,0xfb8675931042,0xfb8675941032,0x1648675910432,0x927865943201,0xfb8765932041,0xfb8765942031,0x1648765920431,0xea8765943021,0x1538769534021,0x1538769543021,0x1738976543210,0xfa8765932140,0xfa8765942130,0x15f8765921430,0xe68675943120,0x14f8675931420,0x14f8675941320,0x16e8697543120,0xe68765943210,0x14f8765932410,0x14f8765942310,0x16e8796543210,0x1488769543210,0x1708976534210,0x1708976543210,0x17a0421357698],
  [0x298765943210,0x297865943210,0x2d8765943210,0x398765943210,0x3b8765943210,0x3b7865943210,0x438765943210,0x678756924310,0x6a8756924310,0x6a7856924310,0x708765439210,0x766875439210,0x7a8675439210,0x7a7685439210,0x7b8765432910,0xa58765932104,0xc28756923104,0xa58765942103,0xc28756924103,0x1138765921043,0x13a8765921043,0x948765943102,0x976875943102,0x1038765931042,0x1038765941032,0x1688769543102,0xf61876594320,0x14e1042395687,0x14e1032495687,0x16c1043296587,0x1871876594302,0x16a1402395687,0x16a1302495687,0x17a1420359687,0xf60876594321,0x14e0142395687,0x14e0132495687,0x16c0143296587,0x1870876594312,0x16a0412395687,0x16a0312495687,0x17a0421359687,0xe78765943210,0x1508765932410,0x1508765942310,0x16f8796543210,0x1498769543210,0x16b8796534210,0x16b8796543210,0x1781024356987]])
  decide +kernel

private lemma link9_6 : Step 9 [
  0x1f07c1f01c000000000000,0xf03c0f03c000000000000,0x1f03c0f03c000000000000,0x1f05c0f03c000000000000,
  0x1f07c0f03c000000000000,0x1f06c1703c000000000000,0x1f07c1703c000000000000,0x1f07c1f03c000000000000,
  0x1f07c1f07c000000000000] family10 := by
  apply step_ok (ps := [
  [0x2e8765943210,0x308765943210,0x307865943210,0x338765943210,0x306875943210,0x338675943210,0x337685943210,0x448765943210,0x758765439210,0x778765439210,0x777865439210,0x7b8765439210,0x776875439210,0x7b8675439210,0x7b7685439210,0x7c8765439210,0xaa8765932104,0xc48765432109,0xaa8765942103,0xc48765342109,0x1188765921043,0x1408765921043,0x1092876594310,0x1552410395876,0x1552310495876,0x1772431095876,0x1091876594320,0x1551420395876,0x1551320495876,0x1771432095876,0x1462104395876,0x1572140395876,0x1572130495876,0x1782104359876,0x1090876594321,0x1550421395876,0x1550321495876,0x1770432195876,0x1462014395876,0x1572041395876,0x1572031495876,0x1782014359876,0x1461024395876,0x1571042395876,0x1571032495876,0x1781024359876,0x14a8769543210,0x1588769534210,0x1588769543210,0x1792104359876],
  [0x488765493210,0x488675493210,0x487685493210,0x5f8765493210,0x488576493210,0x487586493210,0x5f8756493210,0x486587493210,0x5f8657493210,0x5f7658493210,0x7d8765493210,0xd08765432109,0xd07865432109,0xd18765432109,0xd06875432109,0xd18675432109,0xd17685432109,0xd38765432109,0xd05876432109,0xd18576432109,0xd17586432109,0xd38756432109,0xd16587432109,0xd38657432109,0xd37658432109,0x1749321048765,0xd03210487659,0xd02310487659,0x483210498765,0xd13210487659,0xd01320487659,0x483120498765,0xd13120487659,0x482130498765,0xd12130487659,0x5f3210498765,0xd33210487659,0xd00321487659,0x483021498765,0xd13021487659,0x482031498765,0xd12031487659,0x5f3201498765,0xd33201487659,0x481032498765,0xd11032487659,0x5f3102498765,0xd33102487659,0x5f2103498765,0xd32103487659,0x7d3210498765,0x1749876543210],
  [0x478765943210,0x498765493210,0x4a8765493210,0x498675493210,0x4a8675493210,0x608765493210,0x618765493210,0x498576493210,0x4a8576493210,0x608756493210,0x618756493210,0x608657493210,0x618657493210,0x7e8765493210,0x7f8765493210,0xd08765932104,0xd28765432109,0xd28675432109,0xd48765432109,0xd28576432109,0xd48756432109,0xd48657432109,0xd58765432109,0xac8765942103,0x1218765921043,0xac8765943102,0x1218765931042,0x1088765941032,0x16d8765910432,0xac8765943201,0x1218765932041,0x1088765942031,0x16d8765920431,0x1088765943021,0x16d8765930421,0x1548765940321,0x1758976540321,0xac8765943210,0x1218765932140,0x1088765942130,0x16d8765921430,0x1088765943120,0x16d8765931420,0x1548765941320,0x1758976541320,0x1088765943210,0x16d8765932410,0x1548765942310,0x1758976542310,0x1548765943210,0x1758976543210,0x1748976543210,0x1769876543210],
  [0x508675943210,0x4b8765943210,0x4e8765943210,0x558675943210,0x598675943210,0x728675493210,0x738675493210,0x558576943210,0x598576943210,0x728576493210,0x738576493210,0x748657934210,0x778657934210,0x836785493210,0x818765439210,0xce8765932104,0xcc8675932104,0xcc8576932104,0xbd6587932104,0xc58657942103,0xb48765942103,0x1238765921043,0xf52103496578,0x1208765931042,0x11e8657941032,0x16e8765910432,0xf51203496578,0x1208765932041,0x11e8657942031,0x16e8765920431,0x10a8765943021,0x16c8765930421,0x1698657940321,0x17a8697543021,0xf50213496578,0x1208765932140,0x11e8657942130,0x16e8765921430,0x10a8765943120,0x16c8765931420,0x1698657941320,0x17a8697543120,0x10a8765943210,0x16c8765932410,0x1698657942310,0x17a8697543210,0x1558765943210,0x1778976543210,0x1758796543210,0x1789876543210],
  [0x488765943210,0x4a8765943210,0x4a7865943210,0x4f8765943210,0x606875943210,0x628765493210,0x627865493210,0x638765493210,0x605876943210,0x628756493210,0x627856493210,0x638756493210,0x808765493210,0x818765493210,0x817865493210,0x828765493210,0xd18765932104,0xd46875932104,0xd45876932104,0xd68765432109,0x1083210496587,0x16d3210465987,0x1082310496587,0x16d2310465987,0x10b8765941032,0x16f8765910432,0x1081320496587,0x16d1320465987,0x10b8765942031,0x16f8765920431,0x10b8765943021,0x16f8765930421,0x1568765940321,0x1788796540321,0x1080321496587,0x16d0321465987,0x10b8765942130,0x16f8765921430,0x10b8765943120,0x16f8765931420,0x1568765941320,0x1788796541320,0x10b8765943210,0x16f8765932410,0x1568765942310,0x1788796542310,0x1568765943210,0x1788796543210,0x1768796543210,0x1799876543210],
  [0x518765943210,0x5a8765943210,0x5d8765943210,0x5a8675942310,0x5d8675942310,0x788765943210,0x7a8765943210,0x5a8576932410,0x5d8576932410,0x788756934210,0x7a8756934210,0x788657924310,0x7a8657924310,0x847685493210,0x858765432910,0xc78765932104,0xb85876932104,0xc78756942103,0xb86875942103,0x1258765921043,0xc78657943102,0xb87865943102,0x1258675931042,0x1258576941032,0x1738765910432,0xb68765943201,0x11f8765932041,0x11f8756942031,0x1708765920431,0x11f8657943021,0x1708675930421,0x1708576940321,0x17c8976543201,0xb68765943210,0x11f8765932140,0x11f8756942130,0x1708765921430,0x11f8657943120,0x1708675931420,0x1708576941320,0x17c8976543210,0x10c8765943210,0x16a8765932410,0x16a8756942310,0x17a8965724310,0x16a8657943210,0x17a8975634210,0x17a8976543210,0x17d9876543210],
  [0x528765943210,0x538765943210,0x537865943210,0x5e8765943210,0x718765943210,0x738765943210,0x737865943210,0x7b8765943210,0x718756934210,0x738756934210,0x737856934210,0x7b8756934210,0x838657943210,0x858675493210,0x857685493210,0x868765439210,0xc98765932104,0xbc5876932104,0xc98756942103,0xbc6875942103,0x1268765921043,0x14c2104396587,0x1692104396587,0x1692103495687,0x17a2143096587,0x14c1204396587,0x1691204396587,0x1691203495687,0x17a1243096587,0x10d8765943021,0x16b8765930421,0x16b8756940321,0x17d8796543021,0x14c0214396587,0x1690214396587,0x1690213495687,0x17a0243196587,0x10d8765943120,0x16b8765931420,0x16b8756941320,0x17d8796543120,0x10d8765943210,0x16b8765932410,0x16b8756942310,0x17d8796543210,0x1578765943210,0x1788759634210,0x1788769543210,0x17e9876543210],
  [0x5f8765943210,0x618765943210,0x617865943210,0x638765943210,0x616875943210,0x638675943210,0x637685943210,0x7c8765943210,0x7e5876943210,0x818576943210,0x817586943210,0x868765493210,0x816587943210,0x868675493210,0x867685493210,0x878765493210,0xd38765932104,0xd55876932104,0x1543210495876,0x1753421095876,0x1542310495876,0x1752431095876,0x1563210495876,0x1783241095876,0x1541320495876,0x1751432095876,0x1563120495876,0x1783142095876,0x1562130495876,0x1782143095876,0x1588765940321,0x17e8769540321,0x1540321495876,0x1750432195876,0x1563021495876,0x1783042195876,0x1562031495876,0x1782043195876,0x1588765941320,0x17e8769541320,0x1561032495876,0x1781043295876,0x1588765942310,0x17e8769542310,0x1588765943210,0x17e8769543210,0x1798769543210,0x17f9876543210],
  [0x7d8765943210,0x7f8765943210,0x7f7865943210,0x828765943210,0x7f6875943210,0x828675943210,0x827685943210,0x878765943210,0x7f5876943210,0x828576943210,0x827586943210,0x878756943210,0x826587943210,0x878657943210,0x877658943210,0x888765943210,0x1744321098765,0x1743421098765,0x1764321098765,0x1742431098765,0x1764231098765,0x1763241098765,0x1794321098765,0x1741432098765,0x1764132098765,0x1763142098765,0x1794312098765,0x1762143098765,0x1794213098765,0x1793214098765,0x17f8765904321,0x1740432198765,0x1764032198765,0x1763042198765,0x1794302198765,0x1762043198765,0x1794203198765,0x1793204198765,0x17f8765914320,0x1761043298765,0x1794103298765,0x1793104298765,0x17f8765924310,0x1792104398765,0x17f8765934210,0x17f8765943210,0x1809876543210]])
  decide +kernel

private lemma link9_7 : Step 9 [
  0x1e0f00f00c010000000000,0xf0780701c010000000000,0x780780701c010000000000,0xf0780b01c010000000000,
  0xf0780f01c010000000000,0xf03c1601c010000000000,0xf03c07038010000000000,0x1e03c07038010000000000,
  0x1e07807038010000000000] family10 := by
  apply step_ok (ps := [
  [0x8c8765493210,0xa18675432910,0x1366587413290,0x1853542109786,0x1852543109786,0x1947865941320,0x18b8769013245,0x18d3452109786,0x18f8769542310,0x18f8769543210,0x18b8679543210,0x18e9876543210,0xa18760132945,0x1946870914325,0x1367801649532,0x1856789542310,0x1856789543210,0x18d9876543210],
  [0x907865439210,0x907856439210,0xb28765439210,0xaf7865439210,0xb48765439210,0x1048675432190,0x1048576432190,0x1892109786543,0x1388657432190,0x1932013948657,0x18b8675432109,0x18b8576432109,0x18d6875432109,0xed2103465897,0xed1203465897,0xde2103465897,0x9c2103465987,0xee2103465897,0x920213465987,0x920123465987,0x890213496587,0x970213465987],
  [0x8a7654392108,0xa06574321908,0xdf6573421908,0x1336543709821,0x1335643709821,0x1356543709821,0x1a38214309765,0x1a38124309765,0x1078210796534,0x1986574930218,0x18c6759802134,0x1a62184309765,0xd87802139465,0x1348021796534,0x1942087194653,0x1348012796534,0x1941087294653,0x18a6579432108,0x1428021796534,0x18d6975432108],
  [0x927865493210,0x927856492310,0xb98765432910,0xb77685439210,0xb87865432910,0xfc8765432190,0xfc8756423190,0x1991093246587,0x1398657432190,0x18f8756432109,0x18f8765423109,0x1998796543210,0xfc1032465897,0xfc1023456897,0xb91032465987,0x1391320465897,0xb70321496587,0x920132496587,0x920123495687,0xb80132465987],
  [0x907865493210,0x998675493210,0x907685493210,0x977865493210,0xbe8576493210,0xaf7586493210,0xb87865439210,0xbe6578493210,0xc28675439210,0xb87685439210,0xbc7865439210,0x1018765432190,0x1016785432190,0x1068675432190,0x1882013458679,0x13b8567432190,0x13b6587432190,0x13a8657432190,0x1848675432109,0x1888765432109,0x18e8675432109,0x1012013458697,0xbe2301495867,0x13b2310458697,0x1011023458697,0xbe1302495867,0x13b1320458697,0x992103495867,0x1062103458697,0xc22103459867,0x13a2130458697,0xe07021394586,0xaf0321495867,0x900213495867,0xb80231495867,0x900123495867,0xb80132495867,0x970213495867,0xbc0213459867],
  [0x998765439210,0x9b8756039214,0xbe8765439210,0xbe7865439210,0xc08765439210,0x1278754639021,0x12c8574639021,0x12c7584639021,0x1298756432190,0x1932019345876,0x1955874630219,0x1052103458769,0x1051203458769,0xf32103458796,0xa72103659874,0x1062103458769,0x1070213658749,0xa62013459876,0xa61023459876,0x8f0213495876,0xab0213459876],
  [0xa58765493210,0x948756493210,0xc78765439210,0xc77865439210,0xc98765439210,0x10f8765432190,0x1128765432190,0x1127865432190,0x1138765432190,0x1008576432190,0x1007586432190,0x1038756432190,0x1612019346875,0x1258657432190,0x1257658432190,0x1699210346587,0x1888675902134,0xcb2031465879,0xcb1032465879,0xa72103965874,0x672103469587,0xc22103465879,0x5a2031496587,0x5a1032496587,0x392103496587,0x712103465987],
  [0xa67865493210,0x957856493210,0xc88765439210,0xcb7865439210,0xcc7865439210,0x1197685432190,0x1057586432190,0x19a2139085764,0x13b7658432109,0x18b7865902134,0x12f2314059867,0x12f1324059867,0x12b2134059867,0x9e2130895674,0x1302130456798,0x1348576032149,0xb92031496578,0xb91032496578,0x9c2103496578,0xc22103465978],
  [0xa78765493210,0x968756493210,0xcb8675093214,0xcb7685093214,0xcd8765439210,0x18a2143908756,0x18a8765902134,0xcb2413095876,0xcb1423095876,0xa72143695870,0x962134695870,0xcd2143659870,0x12a8750639421,0x12e8570639421,0x12e7580639421,0x1308750634921,0x12e2310459687,0x12e1320459687,0x12a2130459687,0x1302130456987]])
  decide +kernel

private lemma link9_8 : Step 9 [
  0xf03c0e038010000000000,0x1e03c0e038010000000000,0xf03c0f038010000000000,0x1e03c0f038010000000000,
  0xf0780f03c010000000000,0xf0f00f00c030000000000,0xf03c0e014030000000000,0xf03c1c014030000000000,
  0xf0700b01c030000000000] family10 := by
  apply step_ok (ps := [
  [0xa88765493210,0xa88756493210,0xce8765493210,0xce7865493210,0xd18765493210,0x1148765432190,0x1168675432190,0x1167685432190,0x1178765432109,0x1168576432190,0x1167586432190,0x1178756432109,0x1663219065874,0x1238765432109,0x1237865432109,0x16d9321065487,0x963210965874,0x963120965874,0x962130965874,0x3d3210965487,0x9f3210965874,0x1373210948765,0x673201496587,0x673102496587,0x672103496587,0x753210654987],
  [0xa98765493210,0xa98756493210,0xcf8765493210,0xcf7865093214,0xd28765493210,0x11a7685432109,0x11a7586432109,0x1963214978650,0x13d7658432109,0x9e3214765980,0x9e3124765980,0x9e2134765980,0x8d3214796580,0x9f3214765980,0x11a8675032149,0x11a8576032149,0x1963210987654,0x13d8657032149,0x9e3210865974,0x9e3120865974,0x9e2130865974,0x9f3210865974],
  [0xa28765493210,0xa28675493210,0xa27685493210,0xaa8765493210,0xc58765493210,0xc57865493210,0xc98765493210,0xc56875493210,0xc98675493210,0xc97685493210,0xd38765493210,0x1158765432190,0x1157865432190,0x1178765432190,0x1156875432190,0x1178675432190,0x1177685432190,0x1188765432190,0x1228576432190,0x1238576432190,0x1237586432190,0x1268756432190,0x1236587432190,0x1268657432190,0x1267658432190,0x1759032145876,0xcf3021958764,0xcf2031958764,0x563201945876,0xcd3201958764,0xcf1032958764,0x563102945876,0xcd3102958764,0x562103945876,0xcd2103958764,0x753210954876,0xc43210958764,0xad0321948765,0x4b3021495876,0x4b2031495876,0x713201495876,0x4b1032495876,0x713102495876,0x712103495876,0x7e0321459876],
  [0xa37865493210,0xa36875493210,0xa47685093214,0xab8765493210,0xc68765493210,0xca7865493210,0xcc7865493210,0xca6875493210,0xcc6875493210,0xcd7685093214,0xd48765493210,0x11a7685432190,0x11a6785432190,0x11b7685432190,0x1963214058769,0x13e7568432190,0x13e6578432190,0x13f7658432109,0x12d3214059876,0x12d2314059876,0x9b3210895764,0x1303214059876,0x12d1324059876,0x9b3120895764,0x1303124059876,0x9b2130895764,0x1302134059876,0x9f3210895764,0x1313214059876,0x11c8765032194,0x1833201947658,0x1428576032149,0xb23021495768,0xb22031495768,0xc23201495768,0xb21032495768,0xc23102495768,0xc22103495768,0xc43210859764],
  [0xb08765493210,0xad7865493210,0xb48765493210,0xb06785493210,0xc08675493210,0xb46785493210,0xbc7865493210,0xb05786493210,0xc08576493210,0xb45786493210,0xbc7856493210,0xc06578493210,0xc48657093214,0xbc7658493210,0xd57865493210,0x13c8657432190,0x13d8657432190,0x13d6857432190,0x13f8657432190,0x13d5867432190,0x13f8567432190,0x13f6587432190,0x1408657432190,0xb03021498657,0x13d3210486597,0xb02031498657,0x13d2310486597,0xc03201498657,0x13f3210486597,0xb01032498657,0x13d1320486597,0xc03102498657,0x13f3120486597,0xc02103498657,0x13f2130486597,0xc43210798654,0x1403210486597,0xad0321498657,0x1457032194865,0xb43021498657,0xb42031498657,0xbc0321498657,0xb41032498657,0xbc0312498657,0xbc0213498657,0xd50321498657],
  [0xd87865493210,0xd98671093254,0xd87685493210,0xdc8765493210,0x1328654791032,0x1326854791032,0x1358654791032,0x1328645791032,0x1326845791032,0x1358645791032,0x19d1709325486,0x1418654791032,0x1416854791032,0x1438654791032,0x1988657492103,0x1988647592103,0x1a61073298654,0x1988657493102,0x1988647593102,0x1a61072398654,0x19d8769543210,0x1a68657943210,0x1a68647953210,0x19e9786543210,0xd87103295486,0x1321032798654,0x1321023798654,0x1411032798654,0xd87013295486,0x1320132798654,0x1320123798654,0x1410132798654,0xd91078695432,0xdc1703295486,0x1351032798654,0x1351023798654,0x1431032798654],
  [0xdd8765493210,0xf88765439210,0xfb8675439210,0xfb7685439210,0x1038765439210,0xf88764539120,0xfb8674539120,0xfb7684539120,0x1038764539120,0x15d8756432901,0x15d7856432901,0x15e8756432901,0x1622019354876,0x1538675432190,0x1537685432190,0x16a9210354687,0x19a8765432109,0xbf2031956874,0xbf1032946875,0x682103549687,0x580213549687,0x580123459687,0x3a2103549687,0x722103546987],
  [0xde8765493210,0x12b8756493210,0xfc8675439210,0xfc7685439210,0x1068765439210,0xde8745691032,0xfc8475619032,0xfc7485619032,0x1068745619032,0x1940234156879,0x1322301458796,0x1942016354879,0x1a28796543210,0xbf2031659874,0x9a0231659874,0x1320123658794,0xbf0213459876,0x9a2013459876,0xc12031659874],
  [0xec8675493210,0xec8576492310,0x12e8657493210,0x19f1703924685,0x1398657432910,0x1058645791032,0x1058546791023,0x19a1093246587,0x13e8654791032,0x1948543629107,0x1948642539107,0x1a58462359710,0xba1032465987,0xba0132465987,0xdf1073294658,0x931032496587,0x931023495687,0xbb1032465987]])
  decide +kernel

private lemma link9_9 : Step 9 [
  0xf03c07030030000000000,0xf03c0f030030000000000,0xf03c1c030030000000000,0x6303c1c030030000000000,
  0xf03807034030000000000,0xf0380d034030000000000,0xf03c0e034030000000000,0xf01c07070030000000000,
  0xf03407070030000000000] family10 := by
  apply step_ok (ps := [
  [0xf18765493210,0x10e8765493210,0x1118765439210,0x1117865439210,0x1138765439210,0x10f8764591032,0x1128674591032,0x1127684591032,0x1178764591032,0x15c8745639102,0x15c7845639102,0x15e8765432109,0x1656875432109,0x1648765432109,0x1647865432109,0x16c9210346587,0x1898764321095,0xb32310956874,0x692130594687,0x692031594687,0x911023946875,0x5b1032496587,0x3c2103496587,0x742103465987],
  [0xf08765493210,0xf08675493210,0xf07685493210,0xf28765493210,0x1108765493210,0x1107865493210,0x1138765493210,0x1106875493210,0x1138675493210,0x1137685493210,0x1188765493210,0x1108764591032,0x1107864591032,0x1138764591032,0x1106874591032,0x1138674591032,0x1137684591032,0x1188764591032,0x1668765432109,0x1678765432109,0x1677865432109,0x1688765432109,0x1676875432109,0x1688675432109,0x1687685432109,0x1779321054876,0xc63102958764,0xc62103958764,0x4c3210954876,0xb53210958764,0xc61320948765,0x573120954876,0x572130954876,0x741320594876,0xc60321948765,0x573021954876,0x572031954876,0x740321594876,0x4c1032945876,0xb51032948765,0x743102495876,0x742103495876,0x803210549876],
  [0xf38765493210,0x12a8754691032,0x1198765493210,0x1197865493210,0x11b8765493210,0xdb8743291056,0xec8745610932,0xec7845610932,0xee8745610932,0xd93248759610,0x18c8675103294,0x913210659874,0x18c8675013294,0x913201659874,0x19d8675943210,0x1a48796543210,0x1a68796543210,0xb33210659874,0xb32310659874,0xb53210659874],
  [0xda7651093248,0xda7843291056,0x1367456893210,0x1338432795610,0x1338423795610,0xef8324795610,0x1a56798451032,0x1418432759610,0x1336510794832,0x1a36798450132,0x1336501794832,0x1a36798451032,0xef6105794832,0x1a58796543210,0x1416510749832,0x1a38796542310,0x1a38796543210,0x1a69786543210],
  [0xfb8765493210,0xea8756493210,0xfb8567493201,0x1512109346875,0x1258675439210,0x15a8765432910,0x15d8674591320,0x1638765432910,0x1648765432910,0x15a8567432901,0x1528754639210,0x1538756432910,0x1638567432901,0x1648567432901,0x1716758432910,0x1708675432109,0x1998647591023,0xba2310975684,0x6c2103469758,0x6c2013469578,0x5c1032496758,0x402103496758,0x782103467598],
  [0x1008765493210,0x1008756493210,0x1028657493201,0x1613021948657,0x1238765493210,0x1598764591320,0x15c8674591320,0x1626784591320,0x1648764519320,0x15c8574691320,0x1625784691320,0x1648754619320,0x1658654790321,0x1678657432901,0x1726785432190,0x16e8765432109,0x933201965784,0x1978651709324,0x6d3210976548,0x3e0321965478,0x6c3012496578,0x6c2013496578,0x760321654798],
  [0xf48765493210,0xf78675493210,0xf77685493210,0x1038765493210,0xf78576493201,0xf77586493201,0x1038756493201,0x1248765493210,0x1258765493210,0x1257865493210,0x1268765493210,0x15b8764591320,0x15b7864591320,0x15e8764591320,0x1618674591320,0x1648674591320,0x1647684591320,0x1688765432910,0x1618574690321,0x1648574690321,0x1647584690321,0x1688756432901,0x1728657432910,0x1738657432910,0x1737658432910,0x17a9310246587,0xc83102965874,0xc82103965874,0x5b3210965487,0xbb3210965874,0xaf1032946875,0x581302946587,0x581203946587,0x761320964587,0xaf0132945876,0x580312945687,0x580213945687,0x760321954687,0x4d1032946587,0x783102496587,0x782103496587,0x833102465987],
  [0x12d8765493210,0xeb8756439210,0xeb8657439210,0x1972105984763,0x1388765439210,0x1018476591032,0x1018467591032,0x1881209587643,0x13d8764591032,0x1958765492103,0x18b7846591023,0x18b6847591023,0x18e7684321095,0xef2103476895,0x9d2103476985,0x9d2013476985,0xa01052394768,0x931023476985,0x8b1023497685,0x981023476985],
  [0x12f8765493210,0xed8756493210,0xfc8567493210,0x1992019346875,0x13b8675439210,0xfc8476591032,0xed8647591032,0x1990239157864,0x13b8764519032,0x1858467591023,0x1332301476895,0x1858576493201,0xba2310597684,0x9d0231597684,0x1330123567894,0xba0132496785,0x9d2013496785,0xc32031576984]])
  decide +kernel

private lemma link9_10 : Step 9 [
  0xf03c07070030000000000,0xf03c0f070030000000000,0xf0380d02c070000000000] family10 := by
  apply step_ok (ps := [
  [0x1278765493210,0x12c8765493210,0x12c7865493210,0x1308765493210,0xeb8756493210,0xeb7856493210,0xee8756493210,0x1972105364879,0x1398675493210,0x1397685493210,0x13a8765439210,0x1048746591032,0x1047846591032,0x1068746591032,0x1891023468759,0x13b8764591032,0x13b7864591032,0x13f8764591032,0x1938675492103,0x18a8746591023,0x18d8647591023,0x1072103468795,0xb32310596874,0x1412310468795,0x1341023568794,0xbf1302496875,0x9a2103496875,0xc32130596874,0x1340123568794,0xbf0312496875,0x9a2013496875,0xc32031596874,0x911023496875,0x1351023568794,0xbb1032496875,0x981023496875,0xbd1023469875],
  [0x1288765493210,0x1287865493210,0x1298765493210,0x1286875493210,0x1298675493210,0x1297685493210,0x1318765493210,0x1378765493210,0x1388765493210,0x1387865493210,0x13a8765493210,0x1386875493210,0x13a8675493210,0x13a7685493210,0x1408765493210,0x1378764591032,0x1388764591032,0x1387864591032,0x13a8764591032,0x1386874591032,0x13a8674591032,0x13a7684591032,0x1408764591032,0xb13210598764,0x1423210487695,0xb12310598764,0x1422310487695,0xb53210598764,0x1433210487695,0xb11032498765,0x1421032587694,0xc13120598764,0xc12130598764,0xbd3210598764,0xb10132498765,0x1420132587694,0xc13021598764,0xc12031598764,0xbd3201598764,0xb51032498765,0x1431032587694,0xbd1032498765,0xbd1023498765,0xd63210598764],
  [0x14b8765493210,0x14b8675493201,0x1518765493210,0x1538765493210,0x14b8576493102,0x1518756493120,0x1538756493120,0x1518657493021,0x1538657493021,0x1718765493210,0x1738765493210,0x14b8476592103,0x1518746592130,0x1538746592130,0x1518647592031,0x1538647592031,0x1718764592310,0x1738764592310,0x1518547691032,0x1538547691032,0x1718754691320,0x1738754691320,0x1718654790321,0x1738654790321,0x17b7658439210,0x17c8765432109,0xb73210976584,0xb72310976485,0x5c3210976548,0xb71320975486,0x5c3120975648,0x5c2130974658,0x793210976548,0xb70321965487,0x5c3021965748,0x5c2031964758,0x793201967548,0x5c1032954768,0x793102957648,0x792103947658,0x843210765498]])
  decide +kernel

private lemma link9 : Step 9 family9 family10 :=
  (join_steps link9_0 (join_steps link9_1 (join_steps link9_2 (join_steps link9_3 (join_steps link9_4 (join_steps link9_5 (join_steps link9_6 (join_steps link9_7 (join_steps link9_8 (join_steps link9_9 link9_10))))))))))

private lemma cut9_0 : Good 9 [
  0x3f0fc07000000000000000,0x3f07c0f000000000000000,0x3f0dc0f000000000000000,0x3f0fc0f000000000000000,
  0x1f07c1f000000000000000,0x2f07c1f000000000000000,0x3f07c1f000000000000000,0x370bc1f000000000000000,
  0x3f0bc1f000000000000000,0x3f0fc1f000000000000000,0x3f0fc3f000000000000000,0x1f07c0f004000000000000,
  0x3e07c0f004000000000000,0x3e0f80f004000000000000,0x1f07c1e004000000000000] := by
  apply good_of_verify (cs := [
  [448],
  [448,31],
  [448],
  [448],
  [63],
  [63],
  [63],
  [448],
  [448],
  [448],
  [448],
  [448,31],
  [448,31],
  [385,31],
  [480]])
  decide +kernel

private lemma cut9_1 : Good 9 [
  0x3e07c1e004000000000000,0x1f07c1f004000000000000,0x3e07c1f004000000000000,0x1f07c0700c000000000000,
  0x1f07c0d00c000000000000,0x1f03c0f00c000000000000,0x1f05c0f00c000000000000,0x1f07c0f00c000000000000,
  0x1f07c1c00c000000000000,0x1f03c1d00c000000000000,0x1f0741d00c000000000000,0x1f0781d00c000000000000,
  0x1f07c1d00c000000000000,0x1f07c1f00c000000000000,0x1f07c2c00c000000000000] := by
  apply good_of_verify (cs := [
  [448,30],
  [480],
  [448,31],
  [384,31],
  [384,31],
  [448,15],
  [448,31],
  [448,31],
  [480],
  [448,31],
  [448,29],
  [480],
  [480],
  [480],
  [384,31]])
  decide +kernel

private lemma cut9_2 : Good 9 [
  0x1f03c3c00c000000000000,0x1f0743c00c000000000000,0x1f07c3c00c000000000000,0x1f0f03c00c000000000000,
  0x1f03c0701c000000000000,0x1f06c0701c000000000000,0x1f07c0701c000000000000,0x1f03c0b01c000000000000,
  0x1f05c0b01c000000000000,0x1f0740b01c000000000000,0x1f07c0b01c000000000000,0xf03c0f01c000000000000,
  0x1703c0f01c000000000000,0x1f03c0f01c000000000000,0x1f05c0f01c000000000000] := by
  apply good_of_verify (cs := [
  [448,67],
  [448,29],
  [448,67],
  [288,448],
  [384,31],
  [384,31],
  [384,31],
  [480,15],
  [416,23],
  [384,31],
  [384,31],
  [0],
  [192,15],
  [480,15],
  [320,31]])
  decide +kernel

private lemma cut9_3 : Good 9 [
  0x1f07c0f01c000000000000,0x1f03c1901c000000000000,0x1f0781901c000000000000,0x1f07c1901c000000000000,
  0x1f03c1b01c000000000000,0x1f06c1b01c000000000000,0x1e0741b01c000000000000,0x1f0741b01c000000000000,
  0x1f07c1b01c000000000000,0x1f07c1f01c000000000000,0xf03c0f03c000000000000,0x1f03c0f03c000000000000,
  0x1f05c0f03c000000000000,0x1f07c0f03c000000000000,0x1f06c1703c000000000000] := by
  apply good_of_verify (cs := [
  [480,15],
  [416,15],
  [480],
  [480],
  [480,15],
  [448,27],
  [480],
  [480],
  [480],
  [480],
  [31],
  [31],
  [31],
  [31],
  [480]])
  decide +kernel

private lemma cut9_4 : Good 9 [
  0x1f07c1703c000000000000,0x1f07c1f03c000000000000,0x1f07c1f07c000000000000,0x1e0f00f00c010000000000,
  0xf0780701c010000000000,0x780780701c010000000000,0xf0780b01c010000000000,0xf0780f01c010000000000,
  0xf03c1601c010000000000,0xf03c07038010000000000,0x1e03c07038010000000000,0x1e07807038010000000000,
  0xf03c0e038010000000000,0x1e03c0e038010000000000,0xf03c0f038010000000000] := by
  apply good_of_verify (cs := [
  [480],
  [480],
  [480],
  [448,30],
  [480,7],
  [224,385],
  [480,15],
  [480,15],
  [480,7],
  [480,15],
  [480,14],
  [417,15],
  [30,496],
  [480,14],
  [496]])
  decide +kernel

private lemma cut9_5 : Good 9 [
  0x1e03c0f038010000000000,0xf0780f03c010000000000,0xf0f00f00c030000000000,0xf03c0e014030000000000,
  0xf03c1c014030000000000,0xf0700b01c030000000000,0xf03c07030030000000000,0xf03c0f030030000000000,
  0xf03c1c030030000000000,0x6303c1c030030000000000,0xf03807034030000000000,0xf0380d034030000000000,
  0xf03c0e034030000000000,0xf01c07070030000000000,0xf03407070030000000000] := by
  apply good_of_verify (cs := [
  [480,14],
  [480,15],
  [448,131],
  [3,496],
  [432,5],
  [131,480],
  [464,7],
  [496],
  [28,432],
  [400,67],
  [480,15],
  [480,13],
  [496],
  [464,7],
  [464,7]])
  decide +kernel

private lemma cut9_6 : Good 9 [
  0xf03c07070030000000000,0xf03c0f070030000000000,0xf0380d02c070000000000] := by
  apply good_of_verify (cs := [
  [464,7],
  [464,28],
  [15]])
  decide +kernel

private lemma cut9 : Good 9 family9 :=
  (join_good cut9_0 (join_good cut9_1 (join_good cut9_2 (join_good cut9_3 (join_good cut9_4 (join_good cut9_5 cut9_6))))))

private lemma cut10_0 : Good 10 [
  0x1fc7f03c00000000000000000,0x1fc3f07c00000000000000000,0x1fc6f07c00000000000000000,0x1fc7f07c00000000000000000,
  0xfc3f0fc00000000000000000,0x17c3f0fc00000000000000000,0x1fc3f0fc00000000000000000,0x1bc5f0fc00000000000000000,
  0x1fc5f0fc00000000000000000,0x1fc7f0fc00000000000000000,0x1fc7f1fc00000000000000000,0xfc3f07c01000000000000000,
  0x1f83f07c01000000000000000,0x1f87e07c01000000000000000,0xfc3f0f801000000000000000] := by
  apply good_of_verify (cs := [
  [896],
  [896,63],
  [896],
  [896],
  [127],
  [127],
  [127],
  [896],
  [896],
  [896],
  [896],
  [896,63],
  [896,63],
  [769,63],
  [960]])
  decide +kernel

private lemma cut10_1 : Good 10 [
  0x1f83f0f801000000000000000,0xfc3f0fc01000000000000000,0x1f83f0fc01000000000000000,0xfc3f03c03000000000000000,
  0xfc3f07403000000000000000,0xfc1f07c03000000000000000,0xfc2f07c03000000000000000,0xfc3f07c03000000000000000,
  0xfc3f0f003000000000000000,0xfc1f0f403000000000000000,0xfc3d0f403000000000000000,0xfc3e0f403000000000000000,
  0xfc3f0f403000000000000000,0xfc3f0fc03000000000000000,0xfc3f17003000000000000000] := by
  apply good_of_verify (cs := [
  [896,62],
  [960],
  [896,63],
  [768,63],
  [768,63],
  [960,3],
  [896,63],
  [896,63],
  [960],
  [896,63],
  [896,61],
  [960],
  [960],
  [960],
  [768,63]])
  decide +kernel

private lemma cut10_2 : Good 10 [
  0xfc1f1f003000000000000000,0xfc3d1f003000000000000000,0xfc3f1f003000000000000000,0xfc7c1f003000000000000000,
  0xfc3f01c07000000000000000,0xfc3f02c07000000000000000,0xfc1f03c07000000000000000,0xfc3703c07000000000000000,
  0xfc3b03c07000000000000000,0xfc3f03c07000000000000000,0xfc3f06407000000000000000,0xfc1f06c07000000000000000,
  0xfc2f06c07000000000000000,0xfc3b06c07000000000000000,0xfc3d06c07000000000000000] := by
  apply good_of_verify (cs := [
  [896,131],
  [896,61],
  [896,131],
  [576,896],
  [960,768,7],
  [768,63],
  [896,31],
  [768,63],
  [768,63],
  [768,63],
  [768,63],
  [896,31],
  [768,63],
  [896,59],
  [768,63]])
  decide +kernel

private lemma cut10_3 : Good 10 [
  0xfc3f06c07000000000000000,0x7c1f07c07000000000000000,0xbc1f07c07000000000000000,0xfc1f07c07000000000000000,
  0xdc2f07c07000000000000000,0xfc2f07c07000000000000000,0xfc3f07c07000000000000000,0xfc3f0e007000000000000000,
  0xfc1f0e407000000000000000,0xfc3b0e407000000000000000,0xfc3e0e407000000000000000,0xfc3f0e407000000000000000,
  0x7c1f0ec07000000000000000,0xbc1f0ec07000000000000000,0xfc1f0ec07000000000000000] := by
  apply good_of_verify (cs := [
  [768,63],
  [960,960,31],
  [896,31],
  [896,31],
  [384,63],
  [896,63],
  [896,63],
  [960],
  [960,134],
  [896,59],
  [960],
  [960],
  [896,31],
  [896,63],
  [896,63]])
  decide +kernel

private lemma cut10_4 : Good 10 [
  0x7c3b0ec07000000000000000,0xec3b0ec07000000000000000,0xf43b0ec07000000000000000,0xfc3b0ec07000000000000000,
  0x7c3d0ec07000000000000000,0xf83d0ec07000000000000000,0xfc3d0ec07000000000000000,0xfc3f0ec07000000000000000,
  0xfc3f0fc07000000000000000,0xfc1f1e007000000000000000,0xfc3f1e007000000000000000,0xfc0f03c0f000000000000000,
  0x7c1f03c0f000000000000000,0xbc1f03c0f000000000000000,0xfc1f03c0f000000000000000] := by
  apply good_of_verify (cs := [
  [896,59],
  [63,900],
  [896,59],
  [896,59],
  [896,63],
  [960],
  [960],
  [960],
  [960],
  [832,896,31],
  [832,896,63],
  [512,512,63],
  [768,31],
  [960,960,15],
  [768,63]])
  decide +kernel

private lemma cut10_5 : Good 10 [
  0x7c3703c0f000000000000000,0xdc3703c0f000000000000000,0xec3703c0f000000000000000,0xfc3703c0f000000000000000,
  0xfc3f03c0f000000000000000,0xfc0f05c0f000000000000000,0xfc1b05c0f000000000000000,0x7c1f05c0f000000000000000,
  0xfc1f05c0f000000000000000,0xfc2705c0f000000000000000,0x7c2f05c0f000000000000000,0xbc2f05c0f000000000000000,
  0xdc2f05c0f000000000000000,0xec2f05c0f000000000000000,0xfc2f05c0f000000000000000] := by
  apply good_of_verify (cs := [
  [768,63],
  [63,776],
  [768,63],
  [768,63],
  [768,63],
  [960,640,15],
  [960,512,63],
  [960,31],
  [960,31],
  [960,576,15],
  [640,31],
  [832,47],
  [768,63],
  [832,47],
  [832,47]])
  decide +kernel

private lemma cut10_6 : Good 10 [
  0x7c3b05c0f000000000000000,0xec3b05c0f000000000000000,0xf43b05c0f000000000000000,0xfc3b05c0f000000000000000,
  0xfc3f05c0f000000000000000,0x7c1f07c0f000000000000000,0xbc1f07c0f000000000000000,0xfc1f07c0f000000000000000,
  0xfc2f07c0f000000000000000,0xfc3f07c0f000000000000000,0xfc0f0cc0f000000000000000,0xfc170cc0f000000000000000,
  0xfc1d0cc0f000000000000000,0x7c1f0cc0f000000000000000,0xbc1f0cc0f000000000000000] := by
  apply good_of_verify (cs := [
  [960,31],
  [63,772],
  [768,63],
  [768,63],
  [768,63],
  [960,31],
  [384,31],
  [960,31],
  [640,63],
  [960,31],
  [960,140],
  [960,576,23],
  [960,140],
  [832,31],
  [960,140]])
  decide +kernel

private lemma cut10_7 : Good 10 [
  0xdc1f0cc0f000000000000000,0xfc1f0cc0f000000000000000,0xfc3c0cc0f000000000000000,0x7c3d0cc0f000000000000000,
  0xf43d0cc0f000000000000000,0xf83d0cc0f000000000000000,0xfc3d0cc0f000000000000000,0xfc3f0cc0f000000000000000,
  0x7c1f0dc0f000000000000000,0xbc1f0dc0f000000000000000,0xfc1f0dc0f000000000000000,0x7c370dc0f000000000000000,
  0xdc370dc0f000000000000000,0xec370dc0f000000000000000,0xfc370dc0f000000000000000] := by
  apply good_of_verify (cs := [
  [832,31],
  [832,31],
  [960],
  [832,31],
  [63,770],
  [960],
  [960],
  [960],
  [960,31],
  [384,63],
  [960,31],
  [896,55],
  [63,904],
  [896,55],
  [896,55]])
  decide +kernel

private lemma cut10_8 : Good 10 [
  0x7c3b0dc0f000000000000000,0xf43b0dc0f000000000000000,0xfc3b0dc0f000000000000000,0xfc3f0dc0f000000000000000,
  0xfc3f0fc0f000000000000000,0x7c1f07c1f000000000000000,0xbc1f07c1f000000000000000,0xfc1f07c1f000000000000000,
  0xbc2f07c1f000000000000000,0xfc2f07c1f000000000000000,0xfc3f07c1f000000000000000,0x7c370bc1f000000000000000,
  0xec370bc1f000000000000000,0xfc370bc1f000000000000000,0xfc3f0bc1f000000000000000] := by
  apply good_of_verify (cs := [
  [960,31],
  [960],
  [960],
  [960],
  [960],
  [63],
  [63],
  [63],
  [63],
  [63],
  [63],
  [63],
  [960],
  [960],
  [960]])
  decide +kernel

private lemma cut10_9 : Good 10 [
  0xfc3f0fc1f000000000000000,0xfc3f0fc3f000000000000000,0xf81f07c03004000000000000,0x1f01f07c03004000000000000,
  0xf83e07c03004000000000000,0xf87c07c03004000000000000,0xf83e0f803004000000000000,0x7c1f07c06004000000000000,
  0xf81f07c06004000000000000,0xf81f03c07004000000000000,0xf83e03c07004000000000000,0xf81f06c07004000000000000,
  0xf83e06c07004000000000000,0x7c1f07807004000000000000,0x7c3e07807004000000000000] := by
  apply good_of_verify (cs := [
  [960],
  [960],
  [960,513],
  [896,515],
  [896,62],
  [896,62],
  [896,62],
  [960,6,992],
  [896,31],
  [896,31],
  [769,31],
  [896,31],
  [769,31],
  [31,129],
  [31,385]])
  decide +kernel

private lemma cut10_10 : Good 10 [
  0xf83e07807004000000000000,0xf81f07c07004000000000000,0xf83e07c07004000000000000,0x7c1f0b807004000000000000,
  0x7c3e0b807004000000000000,0xf83e0b807004000000000000,0x7c1f0e807004000000000000,0x7c3e0e807004000000000000,
  0xf83e0e807004000000000000,0xf83e0f807004000000000000,0x7c1f1e007004000000000000,0xf81f1e007004000000000000,
  0x7c1f03c0e004000000000000,0x7c3e03c0e004000000000000,0xf83e03c0e004000000000000] := by
  apply good_of_verify (cs := [
  [897,31],
  [896,31],
  [896,62],
  [768,31],
  [896,62],
  [896,62],
  [960,133],
  [896,62],
  [896,62],
  [896,62],
  [159,896],
  [63,768],
  [768,31],
  [768,31],
  [768,62]])
  decide +kernel

private lemma cut10_11 : Good 10 [
  0x7c1f05c0e004000000000000,0x7c3e05c0e004000000000000,0xf83e05c0e004000000000000,0x7c1f0780e004000000000000,
  0xf81f0780e004000000000000,0x7c1f07c0e004000000000000,0xf81f07c0e004000000000000,0x7c0f03c0f004000000000000,
  0xf80f03c0f004000000000000,0x7c00f03c0f004000000000000,0xf81703c0f004000000000000,0x7c2e03c0f004000000000000,
  0xf82e03c0f004000000000000,0x7c3603c0f004000000000000,0xf83603c0f004000000000000] := by
  apply good_of_verify (cs := [
  [960,31,992],
  [896,31],
  [960,62,31],
  [960,30],
  [960,30],
  [960,31,992],
  [896,31],
  [992,512,31],
  [513,31],
  [513,496],
  [960,513],
  [960,512,31],
  [512,512,62],
  [960,265],
  [30,832]])
  decide +kernel

private lemma cut10_12 : Good 10 [
  0x7c3e03c0f004000000000000,0xf83e03c0f004000000000000,0x7c1b05c0f004000000000000,0xf81b05c0f004000000000000,
  0xf81f05c0f004000000000000,0x7c3a05c0f004000000000000,0xf83a05c0f004000000000000,0xf83e05c0f004000000000000,
  0xf81f07c0f004000000000000,0xf83e07c0f004000000000000,0x7c170b80f004000000000000,0xf8170b80f004000000000000,
  0x7c1f0b80f004000000000000,0xf81f0b80f004000000000000,0x7c1f0d80f004000000000000] := by
  apply good_of_verify (cs := [
  [768,31],
  [769,31],
  [960,31],
  [960,31],
  [960,31],
  [704,31],
  [704,31],
  [769,31],
  [960,31],
  [896,62],
  [768,31],
  [31,832],
  [768,31],
  [768,31,62],
  [832,31]])
  decide +kernel

private lemma cut10_13 : Good 10 [
  0xf81f0d80f004000000000000,0xf83e0f80f004000000000000,0x7c0f03c1e004000000000000,0xf80f03c1e004000000000000,
  0x7c1703c1e004000000000000,0xf81703c1e004000000000000,0x7c1f03c1e004000000000000,0x7c2e03c1e004000000000000,
  0x7c3603c1e004000000000000,0x7c3e03c1e004000000000000,0xf83e03c1e004000000000000,0x7c0f0781e004000000000000,
  0xf80f0781e004000000000000,0x7c1e0781e004000000000000,0x7c1f0781e004000000000000] := by
  apply good_of_verify (cs := [
  [832,31],
  [896,62],
  [576,31],
  [577,31],
  [960,31],
  [960,30],
  [960,31],
  [576,31],
  [960,30],
  [960,30],
  [960,30],
  [960,30],
  [960,30],
  [62,992],
  [62,992]])
  decide +kernel

private lemma cut10_14 : Good 10 [
  0xf81f0781e004000000000000,0x7c1f07c1e004000000000000,0xf81f07c1e004000000000000,0xf81f07c1f004000000000000,
  0xf83e07c1f004000000000000,0x7c1f03c0300c000000000000,0x1f01f03c0300c000000000000,0x1f07c03c0300c000000000000,
  0x1f01f0740300c000000000000,0x1f07c0740300c000000000000,0x7c7c07c0300c000000000000,0x7c1f0780500c000000000000,
  0x7c1f0f00500c000000000000,0x7c1f1e00500c000000000000,0x3e01f01c0700c000000000000] := by
  apply good_of_verify (cs := [
  [960,30],
  [992],
  [960,30],
  [960,31],
  [224,62],
  [992,3],
  [896,515],
  [244,896],
  [31,125,480,480,515,898,898],
  [224,898],
  [896,259],
  [3,992],
  [800,131,31],
  [159,896],
  [448,515]])
  decide +kernel

private lemma cut10_15 : Good 10 [
  0x7c1f02c0700c000000000000,0x7c0f03c0700c000000000000,0x7c1703c0700c000000000000,0x7c1f03c0700c000000000000,
  0x7c0f06c0700c000000000000,0x7c1d06c0700c000000000000,0x7c1f06c0700c000000000000,0x7c0f0740700c000000000000,
  0x7c1d0740700c000000000000,0x7c1e0740700c000000000000,0x7c0f0f00700c000000000000,0x7c1b0f00700c000000000000,
  0x7c1d0f00700c000000000000,0x7c1f0f00700c000000000000,0x7c3c0f00700c000000000000] := by
  apply good_of_verify (cs := [
  [992,3],
  [992,3],
  [992,3],
  [960,15],
  [992,3],
  [992,3],
  [992,3],
  [960,15],
  [31,386],
  [3,992],
  [960,131],
  [131,960],
  [896,29],
  [960,131],
  [36,387,960]])
  decide +kernel

private lemma cut10_16 : Good 10 [
  0x7c1f03c0c00c000000000000,0x7c1f05c0c00c000000000000,0x7c1f07c0c00c000000000000,0x7c1f0f00c00c000000000000,
  0x7c1f0380d00c000000000000,0x7c0f03c0d00c000000000000,0x7c00f03c0d00c000000000000,0x7c1e03c0d00c000000000000,
  0x7c1f0580d00c000000000000,0x7c0f05c0d00c000000000000,0x7c1b05c0d00c000000000000,0x7c1e05c0d00c000000000000,
  0x7c3c05c0d00c000000000000,0x7c0f0740d00c000000000000,0x7c170740d00c000000000000] := by
  apply good_of_verify (cs := [
  [768,31],
  [960,31,992],
  [928,3,992],
  [960,12,864],
  [768,31],
  [992,3],
  [480,480,527],
  [960,15],
  [3,992],
  [960,15],
  [992,3],
  [3,992],
  [672,259,31],
  [640,31],
  [960,29]])
  decide +kernel

private lemma cut10_17 : Good 10 [
  0x7c1d0740d00c000000000000,0x7c1e0740d00c000000000000,0x7c3c0740d00c000000000000,0x7c1e0780d00c000000000000,
  0x7c1f0780d00c000000000000,0x7c0f0f00d00c000000000000,0x7c1e0f00d00c000000000000,0x7c1f0f00d00c000000000000,
  0x7c3c0f00d00c000000000000,0x7c0f03c0f00c000000000000,0x7c00f03c0f00c000000000000,0x7c1703c0f00c000000000000,
  0x7c1f03c0f00c000000000000,0x7c1b05c0f00c000000000000,0x7c1f05c0f00c000000000000] := by
  apply good_of_verify (cs := [
  [960,29],
  [960,29],
  [960,29],
  [31,385],
  [960,13,992],
  [800,131,31],
  [896,30],
  [864,960,13],
  [608,960,13],
  [992,3],
  [480,515,496],
  [960,15],
  [960,15],
  [992,3],
  [960,31]])
  decide +kernel

private lemma cut10_18 : Good 10 [
  0x7c1f01c1c00c000000000000,0x7c1f0341c00c000000000000,0x7c0f03c1c00c000000000000,0x7c1703c1c00c000000000000,
  0x7c1d03c1c00c000000000000,0x7c1f03c1c00c000000000000,0x7c1f0701c00c000000000000,0x7c1d0741c00c000000000000,
  0x7c1e0741c00c000000000000,0x7c1f0741c00c000000000000,0x7c1f07c1c00c000000000000,0x7c0f0f01c00c000000000000,
  0x7c1d0f01c00c000000000000,0x7c1f0f01c00c000000000000,0x7c3c0f01c00c000000000000] := by
  apply good_of_verify (cs := [
  [67,992],
  [29,960],
  [992,67],
  [67,992],
  [960,29],
  [67,992],
  [31,60,992],
  [960,29],
  [31,60,992],
  [960,29],
  [992],
  [29,896],
  [61,864],
  [960,28,864],
  [544,31,451]])
  decide +kernel

private lemma cut10_19 : Good 10 [
  0x70c3c0f01c00c000000000000,0x7c0f03c1d00c000000000000,0x7c1703c1d00c000000000000,0x7c0f0741d00c000000000000,
  0x7c1d0741d00c000000000000,0x741e0741d00c000000000000,0x7c1e0741d00c000000000000,0x3c0f0781d00c000000000000,
  0x7c0f0781d00c000000000000,0x7c1f0781d00c000000000000,0x7c1f01c2c00c000000000000,0x7c0f03c2c00c000000000000,
  0x7c1f03c2c00c000000000000,0x7c1f04c2c00c000000000000,0x7c1f0542c00c000000000000] := by
  apply good_of_verify (cs := [
  [544,451],
  [960,15],
  [960,31],
  [960,29],
  [960,29],
  [960,29],
  [960,29],
  [960,15],
  [960,31],
  [992],
  [768,31],
  [512,512,31],
  [768,31],
  [928,19,960],
  [928,960,21]])
  decide +kernel

private lemma cut10_20 : Good 10 [
  0x7c0f05c2c00c000000000000,0x7c1705c2c00c000000000000,0x7c1b05c2c00c000000000000,0x7c1d05c2c00c000000000000,
  0x7c1f05c2c00c000000000000,0x7c1f07c2c00c000000000000,0x7c0f0f02c00c000000000000,0x7c170f02c00c000000000000,
  0x7c1d0f02c00c000000000000,0x7c1f0f02c00c000000000000,0x7c530f02c00c000000000000,0x3c0f03c3c00c000000000000,
  0x7c0f03c3c00c000000000000,0x7c1703c3c00c000000000000,0x7c1f03c3c00c000000000000] := by
  apply good_of_verify (cs := [
  [640,31],
  [896,23],
  [896,31],
  [896,31],
  [896,31],
  [896,31],
  [29,896],
  [29,896],
  [896,29],
  [61,928],
  [31,195,195,300,800,960,960],
  [928,67,31],
  [960,67],
  [960,67],
  [960,67]])
  decide +kernel

private lemma cut10_21 : Good 10 [
  0x7c0f0743c00c000000000000,0x741d0743c00c000000000000,0x7c1d0743c00c000000000000,0x7c1e0743c00c000000000000,
  0x7c1f0743c00c000000000000,0x7c1f07c3c00c000000000000,0x7c0f0f03c00c000000000000,0x7c1d0f03c00c000000000000,
  0x7c1f0f03c00c000000000000,0x7c1f01c0701c000000000000,0x3e01f01c0701c000000000000,0x7c1f03c0701c000000000000,
  0x781d06c0701c000000000000,0x7c1d06c0701c000000000000,0x7c1f06c0701c000000000000] := by
  apply good_of_verify (cs := [
  [960,29],
  [960,29],
  [960,29],
  [63,928],
  [960,29],
  [928,960,31],
  [31,60,816,960,960],
  [800,960,29],
  [61,864],
  [768,31],
  [480,768,519],
  [768,31],
  [258,992],
  [15,928],
  [15,928]])
  decide +kernel

private lemma cut10_22 : Good 10 [
  0x7c1f07c0701c000000000000,0x7c1e0340b01c000000000000,0x7c0f03c0b01c000000000000,0x7c1f04c0b01c000000000000,
  0x7c0f05c0b01c000000000000,0x7c1d05c0b01c000000000000,0x7c1f05c0b01c000000000000,0x3c1e0740b01c000000000000,
  0x5c1e0740b01c000000000000,0x7c1e0740b01c000000000000,0x7c0f03c0f01c000000000000,0x7c1703c0f01c000000000000,
  0x7c1f03c0f01c000000000000,0x7c1f05c0f01c000000000000,0x7c1f07c0f01c000000000000] := by
  apply good_of_verify (cs := [
  [15,928],
  [768,31],
  [992,15],
  [15,864],
  [640,31],
  [928,23],
  [928,23],
  [15,992],
  [928,23],
  [928,7,992],
  [992,15],
  [704,15,31],
  [992,15],
  [832,15,31],
  [992,15]])
  decide +kernel

private lemma cut10_23 : Good 10 [
  0x7c1e01c1901c000000000000,0x7c1e02c1901c000000000000,0x7c0f0381901c000000000000,0x7c170381901c000000000000,
  0x7c1b0381901c000000000000,0x7c1f0381901c000000000000,0x7c1703c1901c000000000000,0x7c1b03c1901c000000000000,
  0x3c1e03c1901c000000000000,0x5c1e03c1901c000000000000,0x6c1e03c1901c000000000000,0x7c1e03c1901c000000000000,
  0x3c1e0781901c000000000000,0x781e0781901c000000000000,0x7c1e0781901c000000000000] := by
  apply good_of_verify (cs := [
  [992,70],
  [31,257],
  [928,15],
  [992,70],
  [15,928],
  [992,70],
  [992,70],
  [928,15],
  [928,15],
  [992,70],
  [928,15],
  [928,15],
  [385,31],
  [56,992],
  [31,385]])
  decide +kernel

private lemma cut10_24 : Good 10 [
  0x7c1f0781901c000000000000,0x7c0f03c1b01c000000000000,0x7c1703c1b01c000000000000,0x7c1f03c1b01c000000000000,
  0x7c0f06c1b01c000000000000,0x7c1b06c1b01c000000000000,0x7c1d06c1b01c000000000000,0x7c1f06c1b01c000000000000,
  0x7c0f0741b01c000000000000,0x3c1e0741b01c000000000000,0x6c1e0741b01c000000000000,0x7c1e0741b01c000000000000,
  0x7c0f03c0f03c000000000000,0x7c1703c0f03c000000000000,0x7c1f03c0f03c000000000000] := by
  apply good_of_verify (cs := [
  [992],
  [992,15],
  [704,15,31],
  [992,15],
  [960,27],
  [960,27],
  [960,27],
  [960,27],
  [992,15],
  [960,31],
  [960,27],
  [992],
  [31],
  [31],
  [31]])
  decide +kernel

private lemma cut10_25 : Good 10 [
  0x7c1705c0f03c000000000000,0x7c1f05c0f03c000000000000,0x7c1f07c0f03c000000000000,0x7c0f06c1703c000000000000,
  0x781d06c1703c000000000000,0x7c1d06c1703c000000000000,0x7c1f06c1703c000000000000,0x7c1f07c1703c000000000000,
  0x7c1f07c1f03c000000000000,0x7c1f07c1f07c000000000000,0x7c00f03c0d008010000000000,0x7c00f03c0f008010000000000,
  0x3c0f0f00f008010000000000,0x781e0f00f008010000000000,0x3c3c0780700c010000000000] := by
  apply good_of_verify (cs := [
  [31],
  [31],
  [31],
  [31],
  [31],
  [992],
  [992],
  [992],
  [992],
  [992],
  [513,496],
  [513,496],
  [131,976],
  [960,30],
  [736,7]])
  decide +kernel

private lemma cut10_26 : Good 10 [
  0x7c00f03c0c00c010000000000,0x7c00f03c0e00c010000000000,0x783c0780e00c010000000000,0xf03c0780e00c010000000000,
  0x3c0f0f00e00c010000000000,0x780f0f00e00c010000000000,0xf00f0f00e00c010000000000,0x3c1e0f00f00c010000000000,
  0x781e0f00f00c010000000000,0x783c03c1600c010000000000,0x7c00f03c06018010000000000,0x7c00f03c0a018010000000000,
  0x7c00f03c0e018010000000000,0x3c1e03c29018010000000000,0x1581e03c29018010000000000] := by
  apply good_of_verify (cs := [
  [513,496],
  [513,496],
  [960,30],
  [224,14,961],
  [7,864],
  [960,14],
  [15,62,368,368,643,961],
  [14,960],
  [960,30],
  [960,30],
  [384,527],
  [400,513,527],
  [480,526],
  [15,896],
  [30,896]])
  decide +kernel

private lemma cut10_27 : Good 10 [
  0x3c1e07829018010000000000,0x781e07829018010000000000,0x1581e07829018010000000000,0x3c0f15829018010000000000,
  0x3c1e0700b01c010000000000,0x781e0700b01c010000000000,0x7c00f0340c00c030000000000,0x7c00f03c0c00c030000000000,
  0x3c3c03c0c00c030000000000,0xf03c03c0f00c030000000000,0x3c7803c06014030000000000,0x7c00f0340a014030000000000,
  0x7c00f03c0a014030000000000,0x3c0f0a81c014030000000000,0x18c0f01c1c030030000000000] := by
  apply good_of_verify (cs := [
  [14,928],
  [86,992],
  [448,86],
  [15,70,169,832,928],
  [864,15],
  [14,992],
  [496,769],
  [496,67],
  [15,15,60,323,752,896],
  [15,60,240,771,960],
  [896,263],
  [464,523],
  [432,519],
  [7,816],
  [15,99,768]])
  decide +kernel

private lemma cut10_28 : Good 10 [
  0x3c0f08c1c030030000000000,0x18c0f08c1c030030000000000,0x3c0f18c1c030030000000000,0x61c780e007010020040000000] := by
  apply good_of_verify (cs := [
  [15,15,99,156,816,864,912,960],
  [15,99,99,352,668,668,816,816],
  [15,99,99,156,156,864,944,944],
  [632,192]])
  decide +kernel

private lemma cut10 : Good 10 family10 :=
  (join_good cut10_0 (join_good cut10_1 (join_good cut10_2 (join_good cut10_3 (join_good cut10_4 (join_good cut10_5 (join_good cut10_6 (join_good cut10_7 (join_good cut10_8 (join_good cut10_9 (join_good cut10_10 (join_good cut10_11 (join_good cut10_12 (join_good cut10_13 (join_good cut10_14 (join_good cut10_15 (join_good cut10_16 (join_good cut10_17 (join_good cut10_18 (join_good cut10_19 (join_good cut10_20 (join_good cut10_21 (join_good cut10_22 (join_good cut10_23 (join_good cut10_24 (join_good cut10_25 (join_good cut10_26 (join_good cut10_27 cut10_28))))))))))))))))))))))))))))

private lemma cover0 : Cover 0 family0 := initial
private lemma cover1 : Cover 1 family1 := more (by decide) cover0 link0
private lemma cover2 : Cover 2 family2 := more (by decide) cover1 link1
private lemma cover3 : Cover 3 family3 := more (by decide) cover2 link2
private lemma cover4 : Cover 4 family4 := more (by decide) cover3 link3
private lemma cover5 : Cover 5 family5 := more (by decide) cover4 link4
private lemma cover6 : Cover 6 family6 := more (by decide) cover5 link5
private lemma cover7 : Cover 7 family7 := more (by decide) cover6 link6
private lemma cover8 : Cover 8 family8 := more (by decide) cover7 link7
private lemma cover9 : Cover 9 family9 := more (by decide) cover8 link8
private lemma cover10 : Cover 10 family10 := more (by decide) cover9 link9

end DenseCuts

open DenseCuts in
theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1.H2 := by
  intro W hw K hk _ _ _ _ v hv _ hl hu N R loss _
  exact finish family9 family10 cover9 cut9 cover10 cut10 hk W hw v hv hl hu
