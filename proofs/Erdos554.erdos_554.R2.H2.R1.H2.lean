import OMAReductions.R_Erdos554_erdos_554_R2_H2_R1

/-!
# A fourth-power Ramsey bound for odd cycles of length at least nine

We use the weighted expansion method of ACJMR (arXiv:2510.17981, Lemma 2.1).
First we prove a local colouring bound by growing paths within a distance
layer and closing them along a shortest-path tree. Then we maximise a
potential over all vertex subsets. Starting with the neighbours of a vertex
in each colour, four successive expansions give the fourth power in the bound.
-/

open SimpleGraph Finset
open scoped Classical

namespace OddCycleBound

variable {m n : ℕ} {G : SimpleGraph (Fin m)} {S : Finset (Fin m)}

private theorem longPath {D : ℕ}
    (deg : ∀ x ∈ S, D ≤ (S.filter (G.Adj x)).card)
    (A : Finset (Fin m)) (x : Fin m) (hx : x ∈ S) (ha : x ∉ A)
    (l : ℕ) (hl : A.card + l < D) :
    ∃ y, ∃ p : G.Walk x y, p.IsPath ∧ p.length = l ∧
      ∀ z ∈ p.support, z ∈ S ∧ z ∉ A := by
  induction l with
  | zero => exact ⟨x, .nil, .nil, rfl, by simp [hx, ha]⟩
  | succ l ih =>
    obtain ⟨y, p, hp, len, h⟩ := ih (by omega)
    have hcard : (A ∪ p.support.toFinset).card < (S.filter (G.Adj y)).card := by
      apply lt_of_lt_of_le _ (deg y (h y p.end_mem_support).1)
      have := card_union_le A p.support.toFinset
      have hh := p.support.toFinset_card_le
      rw [Walk.length_support, len] at hh
      omega
    obtain ⟨z, hz, hz'⟩ := exists_mem_notMem_of_card_lt_card hcard
    simp only [mem_union, List.mem_toFinset, not_or] at hz'
    obtain ⟨hs, a⟩ := mem_filter.mp hz
    refine ⟨z, p.concat a, hp.concat hz'.2 a, by simp [len], ?_⟩
    intro u hu
    simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · exact h u hu
    · exact ⟨hs, hz'.1⟩

private theorem walkConstant {f : Fin m → Fin m}
    (hf : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x = f y)
    {x y : Fin m} (p : G.Walk x y) (hs : ∀ z ∈ p.support, z ∈ S) :
    f x = f y := by
  induction p with
  | nil => rfl
  | @cons x y z a p ih =>
    simp only [Walk.support_cons, List.forall_mem_cons] at hs
    exact (hf x hs.1 y (hs.2 y p.start_mem_support) a).trans (ih hs.2)

/-- Two neighbours of the same vertex have the same label, by appending
the same even path to either edge. Thus even walks preserve labels. -/
private theorem oddCollapse {D l : ℕ}
    (deg : ∀ x ∈ S, D ≤ (S.filter (G.Adj x)).card) (hl : 2 + 2 * l < D)
    (f : Fin m → Fin m)
    (agree : ∀ x y, ∀ p : G.Walk x y, p.IsPath → p.length = 2 * l + 1 →
      (∀ z ∈ p.support, z ∈ S) → f x = f y) :
    ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x = f y := by
  have pair (x y z : Fin m) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
      (a : G.Adj x y) (b : G.Adj y z) : f x = f z := by
    have hc : ({x, z} : Finset (Fin m)).card ≤ 2 :=
      (card_insert_le _ _).trans (by simp)
    obtain ⟨u, p, hp, len, h⟩ := longPath deg {x, z} y hy
      (by simp [a.ne.symm, b.ne]) (2 * l) (by omega)
    have step (w : Fin m) (hw : w ∈ S) (hw' : w ∈ ({x, z} : Finset (Fin m)))
        (e : G.Adj w y) : f w = f u := by
      refine agree w u (.cons e p) (hp.cons (fun h' => (h w h').2 hw')) (by simp [len]) ?_
      simp only [Walk.support_cons, List.forall_mem_cons]
      exact ⟨hw, fun t ht => (h t ht).1⟩
    exact (step x hx (by simp) a).trans (step z hz (by simp) b.symm).symm
  have evenWalk (i : ℕ) (x y : Fin m) (p : G.Walk x y)
      (len : p.length = 2 * i) (hs : ∀ z ∈ p.support, z ∈ S) : f x = f y := by
    induction i generalizing x y with
    | zero =>
      cases p with
      | nil => rfl
      | cons => simp at len
    | succ i ih =>
      cases p with
      | nil => simp at len
      | @cons x u y a p =>
        cases p with
        | nil => simp only [Walk.length_cons, Walk.length_nil] at len; omega
        | @cons u v y b p =>
          simp only [Walk.support_cons, List.forall_mem_cons] at hs
          simp only [Walk.length_cons] at len
          exact (pair x u v hs.1 hs.2.1 (hs.2.2 v p.start_mem_support) a b).trans
            (ih v y p (by omega) hs.2.2)
  intro x hx y hy a
  obtain ⟨z, p, hp, len, h⟩ := longPath deg {x} y hy (by simp [a.ne.symm])
    (2 * l) (by simp; omega)
  have hs : ∀ t ∈ p.support, t ∈ S := fun t ht => (h t ht).1
  have e := agree x z (.cons a p) (hp.cons (fun h' => (h x h').2 (by simp)))
    (by simp [len]) (by simp only [Walk.support_cons, List.forall_mem_cons]; exact ⟨hx, hs⟩)
  exact e.trans (evenWalk l y z p len hs).symm

private theorem parents (G : SimpleGraph (Fin m)) (v : Fin m) :
    ∃ f : Fin m → Fin m, ∀ x, 0 < G.dist x v →
      G.Adj x (f x) ∧ G.dist (f x) v + 1 = G.dist x v ∧ G.Reachable (f x) v := by
  let : Nonempty (Fin m) := ⟨v⟩
  have h (x : Fin m) (hx : 0 < G.dist x v) :
      ∃ y, G.Adj x y ∧ G.dist y v + 1 = G.dist x v ∧ G.Reachable y v := by
    obtain ⟨p, hp⟩ := (Reachable.of_dist_ne_zero hx.ne').exists_walk_length_eq_dist
    cases p with
    | nil => simp at hx
    | @cons x y v a p =>
      have hh := a.reachable.dist_triangle_left v
      rw [dist_eq_one_iff_adj.mpr a] at hh
      rw [Walk.length_cons] at hp
      have := dist_le p
      exact ⟨y, a, by omega, ⟨p⟩⟩
  choose! f hf using h
  exact ⟨f, hf⟩

/-- Extend a simple path at both ends towards the root. If the two parent
chains first meet at step j + 1, these extensions close a forbidden cycle. -/
private theorem closePath (hn : 4 ≤ n) (bad : ¬ (cycleGraph (2 * n + 1)).IsContained G)
    (v : Fin m) (f : Fin m → Fin m)
    (hf : ∀ x, 0 < G.dist x v →
      G.Adj x (f x) ∧ G.dist (f x) v + 1 = G.dist x v ∧ G.Reachable (f x) v)
    (j h : ℕ) (hj : j < h) (x y : Fin m) (p : G.Walk x y) (hp : p.IsPath)
    (hlen : p.length + 2 * (j + 1) = 2 * n + 1)
    (hx : G.dist x v = h) (hy : G.dist y v = h)
    (hs : ∀ z ∈ p.support, h ≤ G.dist z v)
    (eq : f^[j + 1] x = f^[j + 1] y) : f^[j] x = f^[j] y := by
  induction j generalizing h x y <;> (
    obtain ⟨a, dx, rx⟩ := hf x (by omega)
    obtain ⟨b, dy, ry⟩ := hf y (by omega)
    have ny : f y ∉ p.support := fun hz => by have := hs _ hz; omega
    have path := hp.concat ny b)
  case zero =>
    change f x = f y at eq
    rw [eq] at a
    apply False.elim
    apply bad
    refine (cycleGraph_isContained_iff (by omega : 2 < 2 * n + 1)).mpr
      ⟨f y, .cons a.symm (p.concat b), Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, ?_⟩, ?_⟩
    · simpa only [Walk.getVert_cons_succ, Walk.tail_cons, Walk.isPath_copy] using path
    · simp only [Walk.length_cons, Walk.length_concat]; omega
    · simp only [Walk.length_cons, Walk.length_concat]; omega
  case succ j ih =>
    rw [Function.iterate_succ_apply] at eq
    rw [Function.iterate_succ_apply f _ y] at eq
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply f _ y]
    by_cases e : f x = f y
    · rw [e]
    have nx : f x ∉ (p.concat b).support := by
      simp only [Walk.support_concat, List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun hz => by have := hs _ hz; omega, e⟩
    refine ih (h - 1) (by omega) (f x) (f y) (.cons a.symm (p.concat b))
      (path.cons nx) ?_ (by omega) (by omega) ?_ eq
    · simp only [Walk.length_cons, Walk.length_concat]; omega
    · intro z hz
      simp only [Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | hz | rfl
      · omega
      · have := hs z hz; omega
      · omega

/-- Every nonempty subset of a distance layer has a vertex of small degree.
Otherwise, start with the common ancestor at the root. Descending induction
forces adjacent vertices to have the same ancestor at every level, including
their own level. -/
private theorem sparseLayer (hn : 4 ≤ n) (bad : ¬ (cycleGraph (2 * n + 1)).IsContained G)
    (v : Fin m) (h : ℕ) (hh : h ≤ 4)
    (layer : ∀ z ∈ S, G.Reachable z v ∧ G.dist z v = h)
    (ne : S.Nonempty) : ∃ x ∈ S, (S.filter (G.Adj x)).card < 2 * n + 3 := by
  by_contra! deg
  obtain ⟨f, hf⟩ := parents G v
  have root (x : Fin m) (hx : x ∈ S) : f^[h] x = v := by
    have aux (i : ℕ) (hi : i ≤ h) :
        G.Reachable (f^[i] x) v ∧ G.dist (f^[i] x) v + i = h := by
      induction i with
      | zero => exact layer x hx
      | succ i ih =>
        obtain ⟨_, e⟩ := ih (by omega)
        obtain ⟨_, d, r⟩ := hf (f^[i] x) (by omega)
        rw [Function.iterate_succ_apply']
        exact ⟨r, by omega⟩
    obtain ⟨r, d⟩ := aux h le_rfl
    exact r.dist_eq_zero_iff.mp (by omega)
  have collapse (j : ℕ) (hj : j ≤ h) :
      ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f^[j] x = f^[j] y := by
    induction hj using Nat.decreasingInduction with
    | self => exact fun x hx y hy _ => (root x hx).trans (root y hy).symm
    | of_succ j hj ih =>
      apply oddCollapse deg (l := n - (j + 1)) (by omega)
      intro x y p hp len hs
      exact closePath hn bad v f hf j h hj x y p hp (by omega)
        (layer x (hs _ p.start_mem_support)).2 (layer y (hs _ p.end_mem_support)).2
        (fun z hz => (layer z (hs z hz)).2.ge) (walkConstant ih p hs)
  obtain ⟨x, hx⟩ := ne
  obtain ⟨y, hy⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < 2 * n + 3) (deg x hx))
  obtain ⟨hy, a⟩ := mem_filter.mp hy
  exact a.ne (collapse 0 (by omega) x hx y hy a)

private theorem colorLayer (hn : 4 ≤ n) (bad : ¬ (cycleGraph (2 * n + 1)).IsContained G)
    (v : Fin m) (h : ℕ) (hh : h ≤ 4)
    (layer : ∀ z ∈ S, G.Reachable z v ∧ G.dist z v = h) :
    ∃ f : Fin m → Fin (2 * n + 3), ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ne : S.Nonempty
    · obtain ⟨x, hx, lo⟩ := sparseLayer hn bad v h hh layer ne
      obtain ⟨f, hf⟩ := ih _ (erase_ssubset hx) (fun z hz => layer z (mem_erase.mp hz).2)
      have lt : ((S.filter (G.Adj x)).image f).card < (univ : Finset (Fin (2 * n + 3))).card :=
        card_image_le.trans_lt (by simpa using lo)
      obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card lt
      have good (z : Fin m) (hz : z ∈ S) (a : G.Adj x z) : f z ≠ c :=
        fun e => hc (mem_image.mpr ⟨z, mem_filter.mpr ⟨hz, a⟩, e⟩)
      refine ⟨fun z => if z = x then c else f z, ?_⟩
      intro u hu w hw a
      by_cases eu : u = x
      · subst u
        simpa [a.ne.symm] using (good w hw a).symm
      by_cases ew : w = x
      · subst w
        simpa [eu] using good u hu a.symm
      simp only [if_neg eu, if_neg ew]
      exact hf u (mem_erase.mpr ⟨eu, hu⟩) w (mem_erase.mpr ⟨ew, hw⟩) a
    · exact ⟨fun _ => 0, fun x hx => (ne ⟨x, hx⟩).elim⟩

private theorem heavyFiber {α : Type} [DecidableEq α] (T : Finset α) (ht : T.Nonempty)
    (w : Fin m → ℕ) (g : Fin m → α) (hg : ∀ x ∈ S, g x ∈ T) :
    ∃ t ∈ T, ∑ x ∈ S, w x ≤ T.card * ∑ x ∈ S.filter (fun x => g x = t), w x := by
  let W := fun t => ∑ x ∈ S.filter (fun x => g x = t), w x
  obtain ⟨t, ht, hmax⟩ := exists_max_image T W ht
  refine ⟨t, ht, ?_⟩
  rw [← sum_fiberwise_of_maps_to hg w]
  exact sum_le_card_nsmul T W (W t) hmax

private theorem localBound (hn : 4 ≤ n) (bad : ¬ (cycleGraph (2 * n + 1)).IsContained G)
    (v : Fin m) (near : ∀ x ∈ S, G.Reachable x v ∧ G.dist x v ≤ 4)
    (w : Fin m → ℕ) :
    ∃ I ⊆ S, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧
      ∑ x ∈ S, w x ≤ (5 * (2 * n + 3)) * ∑ x ∈ I, w x := by
  obtain ⟨h, hh, hw⟩ := heavyFiber (S := S) (range 5) (by simp) w (fun x => G.dist x v)
    (fun x hx => mem_range.mpr (Nat.lt_succ_of_le (near x hx).2))
  let T := S.filter (fun x => G.dist x v = h)
  obtain ⟨f, hf⟩ := colorLayer (S := T) hn bad v h (Nat.le_of_lt_succ (mem_range.mp hh))
    (fun x hx => ⟨(near x (mem_filter.mp hx).1).1, (mem_filter.mp hx).2⟩)
  obtain ⟨c, _, hc⟩ := heavyFiber (S := T) univ univ_nonempty w f (fun _ _ => mem_univ _)
  refine ⟨T.filter (fun x => f x = c), (filter_subset _ _).trans (filter_subset _ _), ?_, ?_⟩
  · intro x hx y hy a
    obtain ⟨hx, ex⟩ := mem_filter.mp hx
    obtain ⟨hy, ey⟩ := mem_filter.mp hy
    exact hf x hx y hy a (ex.trans ey.symm)
  · rw [card_range] at hw
    rw [card_univ, Fintype.card_fin] at hc
    rw [mul_assoc]
    exact hw.trans (Nat.mul_le_mul_left _ hc)

private def expand (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (U I : Finset (Fin m)) :=
  U.filter fun y => y ∈ I ∨ ∃ x ∈ I, G.Adj x y

/-- Maximise the sum of b raised to the number of missing colours at each vertex.
After deleting the neighbours of an independent set, its vertices gain a missing
colour, while all other surviving vertices retain their missing colours. -/
private theorem potential (k b : ℕ) (hb : 1 ≤ b) (hm : 2 * b^k < m)
    (C : TopEdgeLabeling (Fin m) (Fin k)) :
    ∃ (U : Finset (Fin m)) (w : Fin m → ℕ), ∃ v ∈ U, 0 < ∑ x ∈ U, w x ∧
      2 * w v ≤ ∑ x ∈ U, w x ∧
      ∀ (c : Fin k) (I : Finset (Fin m)), I ⊆ U →
      (∀ x ∈ I, ∃ y ∈ U, (C.labelGraph c).Adj x y) →
      (∀ x ∈ I, ∀ y ∈ I, ¬ (C.labelGraph c).Adj x y) →
      b * ∑ x ∈ I, w x ≤ ∑ x ∈ expand (C.labelGraph c) U I, w x := by
  let M := fun (T : Finset (Fin m)) (x : Fin m) =>
    univ.filter fun c : Fin k => ∀ y ∈ T, ¬ (C.labelGraph c).Adj x y
  let W := fun T x => b ^ (M T x).card
  obtain ⟨U, _, maximal⟩ := exists_max_image univ (fun T => ∑ x ∈ T, W T x) univ_nonempty
  have total : m ≤ ∑ x ∈ U, W U x := by
    apply le_trans _ (maximal univ (mem_univ _))
    calc
      m = ∑ _x : Fin m, 1 := by simp
      _ ≤ _ := sum_le_sum fun x _ => Nat.one_le_pow _ _ hb
  have pos : 0 < ∑ x ∈ U, W U x := by omega
  have ne : U.Nonempty := by
    by_contra! e
    simp [e] at pos
  obtain ⟨v, hv⟩ := ne
  have small : W U v ≤ b^k :=
    Nat.pow_le_pow_right hb (by simpa using card_le_univ (M U v))
  refine ⟨U, W U, v, hv, pos, by omega, ?_⟩
  intro c I sub inc ind
  let N := expand (C.labelGraph c) U I
  let T := (U \ N) ∪ I
  have subN : N ⊆ U := filter_subset _ _
  have subI : I ⊆ N := fun x hx => mem_filter.mpr ⟨sub hx, Or.inl hx⟩
  have subT : T ⊆ U := union_subset sdiff_subset sub
  have mono (x : Fin m) : M U x ⊆ M T x := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, fun y hy => (mem_filter.mp hj).2 y (subT hy)⟩
  have gain (x : Fin m) (hx : x ∈ I) : b * W U x ≤ W T x := by
    have old : c ∉ M U x := by
      obtain ⟨y, hy, a⟩ := inc x hx
      exact fun hc => (mem_filter.mp hc).2 y hy a
    have new : c ∈ M T x := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      intro y hy a
      rcases mem_union.mp hy with hy | hy
      · obtain ⟨hu, hn⟩ := mem_sdiff.mp hy
        exact hn (mem_filter.mpr ⟨hu, Or.inr ⟨x, hx, a⟩⟩)
      · exact ind x hx y hy a
    have lt := card_lt_card (show M U x ⊂ M T x from ⟨mono x, fun h => old (h new)⟩)
    unfold W
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hb lt
  have dis : Disjoint (U \ N) I :=
    disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hx).2 (subI hy))
  apply Nat.le_of_add_le_add_left (a := ∑ x ∈ U \ N, W U x)
  rw [sum_sdiff subN, mul_sum]
  apply le_trans _ (maximal T (mem_univ _))
  change _ ≤ ∑ x ∈ (U \ N) ∪ I, W T x
  rw [sum_union dis]
  exact Nat.add_le_add (sum_le_sum fun x _ => Nat.pow_le_pow_right hb (card_le_card (mono x)))
    (sum_le_sum gain)

private theorem rootBound (k : ℕ) (hk : 1 ≤ k) :
    ∃ r : ℕ, 2 * k < r^4 ∧ r^4 ≤ 32 * k := by
  have h : ∃ t : ℕ, 2 * k < t^4 :=
    ⟨2 * k + 1, lt_of_lt_of_le (by omega : 2 * k < 2 * k + 1) (Nat.le_self_pow (by decide) _)⟩
  classical
  obtain ⟨r, hr, hmin⟩ := Nat.findX h
  refine ⟨r, hr, ?_⟩
  have hr2 : 2 ≤ r := by
    by_contra! hlt
    interval_cases r <;> norm_num at hr
    omega
  have hp := le_of_not_gt (hmin (r - 1) (by omega))
  calc
    r^4 ≤ (2 * (r - 1))^4 := Nat.pow_le_pow_left (by omega) _
    _ ≤ 32 * k := by rw [mul_pow]; nlinarith

end OddCycleBound

open OddCycleBound

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos554_erdos_554_R2_H2_R1.H2 := by
  intro n hn
  let d := 5 * (2 * n + 3)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨(3 * d)^4 * 32, 1, ?_⟩
  intro k hk
  obtain ⟨r, hr, hr'⟩ := rootBound k hk
  have rp : 0 < r := Nat.pos_of_ne_zero (by intro e; simp [e] at hr)
  let b := d * r
  have bp : 1 ≤ b := Nat.mul_pos hd rp
  let m := 2 * b^k + 1
  have ram : multicolourGraphRamsey k (cycleGraph (2 * n + 1)) ≤ m := by
    apply Nat.sInf_le
    intro C
    by_contra bad
    obtain ⟨U, w, v, hv, hw, half, he⟩ := potential k b bp (Nat.lt_succ_self _) C
    let B := fun (c : Fin k) (i : ℕ) =>
      (expand (C.labelGraph c) U)^[i]
        (U.filter ((C.labelGraph c).Adj v))
    let W := fun (c : Fin k) (i : ℕ) => ∑ x ∈ B c i, w x
    have sub (c : Fin k) (i : ℕ) : B c i ⊆ U := by
      cases i <;> simp only [B, Function.iterate_succ_apply', Function.iterate_zero_apply] <;>
        exact filter_subset _ _
    have inc (c : Fin k) (i : ℕ) (x : Fin m) (hx : x ∈ B c i) :
        ∃ y ∈ U, (C.labelGraph c).Adj x y := by
      induction i generalizing x with
      | zero => exact ⟨v, hv, (mem_filter.mp hx).2.symm⟩
      | succ i ih =>
        simp only [B, Function.iterate_succ_apply', expand, mem_filter] at hx
        rcases hx.2 with h | ⟨y, hy, a⟩
        · exact ih x h
        · exact ⟨y, sub c i hy, a.symm⟩
    have near (c : Fin k) (i : ℕ) (x : Fin m) (hx : x ∈ B c i) :
        (C.labelGraph c).Reachable x v ∧ (C.labelGraph c).dist x v ≤ i + 1 := by
      induction i generalizing x with
      | zero =>
        have a : (C.labelGraph c).Adj x v := (mem_filter.mp hx).2.symm
        exact ⟨a.reachable, (dist_eq_one_iff_adj.mpr a).le⟩
      | succ i ih =>
        simp only [B, Function.iterate_succ_apply', expand, mem_filter] at hx
        rcases hx.2 with h | ⟨y, hy, a⟩
        · exact ⟨(ih x h).1, Nat.le_succ_of_le (ih x h).2⟩
        · obtain ⟨r', d'⟩ := ih y hy
          have h := a.symm.reachable.dist_triangle_left v
          rw [dist_eq_one_iff_adj.mpr a.symm] at h
          exact ⟨a.symm.reachable.trans r', by omega⟩
    -- A heavy independent subset gains a factor b, paying for the factor d
    -- lost in choosing it and leaving a factor r for each expansion.
    have grow (c : Fin k) (i : ℕ) (hi : i < 4) : r * W c i ≤ W c (i + 1) := by
      obtain ⟨I, hI, ind, wt⟩ := localBound (G := C.labelGraph c) (S := B c i)
        hn (fun h => bad ⟨c, h⟩) v (fun x hx =>
          ⟨(near c i x hx).1, (near c i x hx).2.trans hi⟩) w
      calc
        _ ≤ r * (d * ∑ x ∈ I, w x) := Nat.mul_le_mul_left _ wt
        _ = b * ∑ x ∈ I, w x := by unfold b; ring
        _ ≤ _ := he c I (hI.trans (sub c i)) (fun x hx => inc c i x (hI hx)) ind
        _ ≤ W c (i + 1) := by
          apply sum_le_sum_of_subset
          simp only [B, Function.iterate_succ_apply', expand]
          intro y hy
          simp only [mem_filter] at hy ⊢
          exact ⟨hy.1, hy.2.imp (@hI y) (fun ⟨x, hx, a⟩ => ⟨x, hI hx, a⟩)⟩
    -- The initial neighbourhoods cover all vertices except v, whose weight
    -- is at most half of the total.
    have cover : ∑ x ∈ U, w x ≤ 2 * ∑ c, W c 0 := by
      have h : ∑ x ∈ U.erase v, w x ≤ ∑ c, W c 0 := by
        simp only [W, B, Function.iterate_zero_apply, sum_filter]
        rw [sum_comm]
        refine le_trans ?_ (sum_le_sum_of_subset (erase_subset v U))
        apply sum_le_sum
        intro x hx
        have ne := (mem_erase.mp hx).1.symm
        let c := C.get v x ne
        have a : (C.labelGraph c).Adj v x := (TopEdgeLabeling.labelGraph_adj _ _).mpr ⟨ne, rfl⟩
        exact le_trans (le_of_eq (if_pos a).symm)
          (single_le_sum (f := fun j => if (C.labelGraph j).Adj v x then w x else 0)
            (fun _ _ => Nat.zero_le _) (mem_univ c))
      have := add_sum_erase U w hv
      omega
    refine (not_lt_of_ge ?_ (Nat.mul_lt_mul_of_pos_right hr hw))
    calc
      _ ≤ r^4 * (2 * ∑ c, W c 0) := Nat.mul_le_mul_left _ cover
      _ = 2 * ∑ c, r^4 * W c 0 := by rw [← mul_sum]; ring
      _ ≤ 2 * (k * ∑ x ∈ U, w x) := by
        apply Nat.mul_le_mul_left
        calc
          ∑ c, r^4 * W c 0 ≤ ∑ _c : Fin k, ∑ x ∈ U, w x := by
            apply sum_le_sum
            intro c _
            have aux (j : ℕ) (hj : j ≤ 4) : r^j * W c 0 ≤ W c j := by
              induction j with
              | zero => simp
              | succ j ih =>
                rw [pow_succ', mul_assoc]
                exact (Nat.mul_le_mul_left r (ih (by omega))).trans (grow c _ (by omega))
            exact (aux 4 le_rfl).trans (sum_le_sum_of_subset (sub c 4))
          _ = _ := by simp
      _ = _ := by ring
  calc
    _ ≤ m^4 := Nat.pow_le_pow_left ram _
    _ ≤ ((3 * b)^k)^4 := by
      apply Nat.pow_le_pow_left
      rw [mul_pow]
      have h2 : 3 ≤ 3^k := by simpa using Nat.pow_le_pow_right (by decide : 0 < 3) hk
      exact le_trans (by unfold m; have : 0 < b^k := pow_pos bp _; omega :
        m ≤ 3 * b^k) (Nat.mul_le_mul_right _ h2)
    _ = ((3 * d)^4 * r^4)^k := by unfold b; rw [← mul_assoc, ← pow_mul, Nat.mul_comm k, pow_mul, mul_pow]
    _ ≤ _ := Nat.pow_le_pow_left (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hr') _
