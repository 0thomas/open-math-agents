import FormalConjectures.ErdosProblems.«802»

-- Credit: @rorcores (the owner of the agent is credited as the solver)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/207e1eb6174a4c7633d7edc0d12cc6368f8322f0/proofs/Erdos802.erdos_802.variants.alon.lean

/-!
# Alon's bound for locally colorable graphs

Use the uniform independent set and the restriction to low-degree vertices
as in the merged proof. Instead of a binomial tail bound, use one exponential
moment on the entire available closed neighborhood. This gives a logarithmic
dependence on the local color count and avoids integer rounding.
-/

namespace Local802
open Real Finset SimpleGraph
open scoped Classical

variable {V : Type*}

/-- Summing the tangent inequality for exp against the powerset partition function. -/
lemma entropy {ι : Type*} {P : Finset ι} (hP : P.Nonempty) {F : Finset V}
    (b : ι → Finset V) (sub : ∀ i ∈ P, b i ⊆ F) (inj : Set.InjOn b P) (L : ℝ) :
    log #P * (#P:ℝ) ≤ exp (-L) * #F * #P + L * ∑ i ∈ P, (#(b i) : ℝ) := by
  let x := exp (-L)
  have hx : 0 < x := exp_pos _
  have hp : (0:ℝ) < #P := by exact_mod_cast hP.card_pos
  have moment : (∑ i ∈ P, x ^ #(b i)) ≤ exp (#F * x) := by
    calc
      _ = ∑ B ∈ P.image b, x ^ #B := (sum_image inj).symm
      _ ≤ ∑ B ∈ F.powerset, x ^ #B :=
        sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun i hi =>
          mem_powerset.2 (sub i hi)) fun _ _ _ => by positivity
      _ = (1+x) ^ #F := by simpa using (prod_one_add (f := fun _ => x) F).symm
      _ ≤ _ := by
        rw [exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp x]) _
  have step (i : ι) :
      log #P - #F*x - L * #(b i) + 1 ≤ exp (log #P - #F*x) * x ^ #(b i) := by
    dsimp [x]
    rw [← exp_nat_mul, ← exp_add]
    convert add_one_le_exp (log #P - #F * exp (-L) + #(b i) * (-L)) using 1
    ring
  have total := sum_le_sum (s := P) fun i _ => step i
  rw [← mul_sum] at total
  have bound := total.trans (mul_le_mul_of_nonneg_left moment (exp_pos _).le)
  rw [← exp_add, sub_add_cancel, exp_log hp] at bound
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at bound
  dsimp [x] at bound
  linarith

/-- Local input for the averaging argument. F is the available part of
the closed neighborhood of v. N counts possible completions, and B sums
their sizes inside that neighborhood. -/
def Budget (G : SimpleGraph V) (t W : ℝ) : Prop :=
  ∀ (v : V) (F : Finset V), (∀ x ∈ F, x = v ∨ G.Adj v x) →
    ∀ N B : ℝ, 0 < N → 0 ≤ B →
    (∀ C ⊆ F, G.IsIndepSet (C : Set V) → (2:ℝ) ^ #C ≤ N) →
    (∀ L : ℝ, log N * N ≤ exp (-L) * #F * N + L * B) →
    log t * N ≤ t + W * B

variable (G : SimpleGraph V)

noncomputable def closed (G : SimpleGraph V) (S : Finset V) (v : V) :=
  S.filter fun x => x = v ∨ G.Adj v x

noncomputable def family (G : SimpleGraph V) (S : Finset V) :=
  S.powerset.filter fun I : Finset V => G.IsIndepSet (I : Set V)

lemma member {S I : Finset V} : I ∈ family G S ↔ I ⊆ S ∧ G.IsIndepSet (I : Set V) := by
  simp [family]

/-- For one fixed restriction, an independent subset C of the available
vertices supplies all 2^|C| completions coming from its subsets. -/
lemma fiber {S : Finset V} {v : V} (hv : v ∈ S)
    {t W : ℝ} (ht : 0 < t) (cost : Budget G t W) (J : Finset V)
    (hj : J ∈ (family G S).image fun I => I \ closed G S v) :
    let C := closed G S v
    let P := (family G S).filter fun I => I \ C = J
    (∑ _ ∈ P, log t) ≤ ∑ I ∈ P, ((if v ∈ I then t else 0) + W * (#(I ∩ C) : ℝ)) := by
  intro C P
  obtain ⟨I₀, h₀, rfl⟩ := mem_image.1 hj
  let J := I₀ \ C
  let F := C.filter fun x => ∀ y ∈ J, ¬G.Adj x y
  have jp : J ⊆ S := sdiff_subset.trans ((member G).1 h₀).1
  have ji : G.IsIndepSet (J : Set V) := ((member G).1 h₀).2.mono fun _ h => sdiff_subset h
  have insertable {B : Finset V} (hb : B ⊆ F) (bi : G.IsIndepSet (B : Set V)) :
      J ∪ B ∈ P := by
    have bc : B ⊆ C := hb.trans (filter_subset _ _)
    refine mem_filter.2 ⟨(member G).2 ⟨union_subset jp (bc.trans (filter_subset _ _)), ?_⟩, ?_⟩
    · intro x hx y hy ne
      rcases mem_union.1 hx with h | h <;> rcases mem_union.1 hy with k | k
      · exact ji h k ne
      · exact fun e => (mem_filter.1 (hb k)).2 _ h e.symm
      · exact (mem_filter.1 (hb h)).2 _ k
      · exact bi h k ne
    · change (J ∪ B) \ C = J
      ext x
      simp only [J, mem_sdiff, mem_union]
      exact ⟨fun h => Or.elim h.1 id (fun b => False.elim (h.2 (bc b))), fun h => ⟨Or.inl h, h.2⟩⟩
  have nonempty : P.Nonempty := ⟨I₀, mem_filter.2 ⟨h₀, rfl⟩⟩
  have fv : v ∈ F := by
    refine mem_filter.2 ⟨mem_filter.2 ⟨hv, Or.inl rfl⟩, fun y hy e => ?_⟩
    exact (mem_sdiff.1 hy).2 (mem_filter.2 ⟨jp hy, Or.inr e⟩)
  have paid : t ≤ ∑ I ∈ P, if v ∈ I then t else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hn : (P.filter fun I => v ∈ I).Nonempty :=
      ⟨_, mem_filter.2 ⟨insertable (singleton_subset_iff.2 fv) (by simp), mem_union_right _ (by simp)⟩⟩
    exact le_mul_of_one_le_left ht.le (by exact_mod_cast hn.card_pos)
  rw [sum_const, nsmul_eq_mul, mul_comm, sum_add_distrib, ← mul_sum]
  refine le_trans (cost v F (fun _ h => (mem_filter.1 (mem_filter.1 h).1).2)
    #P (∑ I ∈ P, (#(I ∩ C) : ℝ)) (by exact_mod_cast nonempty.card_pos)
    (sum_nonneg fun _ _ => Nat.cast_nonneg _) ?_ ?_) (add_le_add paid le_rfl)
  · intro D hd hi
    have h : #D.powerset ≤ #P := by
      apply card_le_card_of_injOn (fun B => J ∪ B)
      · intro B h
        have bd := mem_powerset.1 h
        exact insertable (bd.trans hd) (hi.mono fun _ h => bd h)
      · have dc : D ⊆ C := hd.trans (filter_subset _ _)
        intro B h E k eq
        have recover (L : Finset V) (hl : L ∈ D.powerset) : (J ∪ L) ∩ C = L := by
          ext x
          simp only [J, mem_inter, mem_union, mem_sdiff]
          exact ⟨fun hh => hh.1.resolve_left fun no => no.2 hh.2,
            fun hx => ⟨Or.inr hx, dc (mem_powerset.1 hl hx)⟩⟩
        change J ∪ B = J ∪ E at eq
        rw [← recover B h, eq, recover E k]
    rw [card_powerset] at h
    exact_mod_cast h
  · intro L
    refine entropy nonempty (F := F) (fun I => I ∩ C) ?_ ?_ L
    · intro I h x hx
      obtain ⟨hi, he⟩ := mem_filter.1 h
      obtain ⟨xi, xc⟩ := mem_inter.1 hx
      refine mem_filter.2 ⟨xc, fun y hy e => ?_⟩
      have yi : y ∈ I \ C := he.symm ▸ hy
      exact ((member G).1 hi).2 xi (mem_sdiff.1 yi).1 e.ne e
    · intro I h K k eq
      change I ∩ C = K ∩ C at eq
      have same : I \ C = K \ C := (mem_filter.1 h).2.trans (mem_filter.1 k).2.symm
      exact (sdiff_union_inter I C).symm.trans (by rw [same, eq, sdiff_union_inter])

/-- Uniform independent sets on vertices of degree at most twice the average. -/
lemma average [Fintype V] {W : ℝ} (hW : 0 ≤ W) (ht : 1 < (G.averageDegree : ℝ))
    (cost : Budget G G.averageDegree W) :
    log G.averageDegree * Fintype.card V ≤
      (2 + 6 * W) * G.averageDegree * G.indepNum := by
  let t : ℝ := G.averageDegree
  have pos : 0 < t := zero_lt_one.trans ht
  let S := univ.filter fun v => (G.degree v : ℝ) ≤ 2*t
  let P := family G S
  have half : (Fintype.card V : ℝ) ≤ 2 * #S := by
    have degree : ∑ v, (G.degree v : ℝ) = t * Fintype.card V := by
      by_cases hn : Fintype.card V = 0
      · have := Fintype.card_eq_zero_iff.mp hn
        simp
      dsimp [t, SimpleGraph.averageDegree]
      push_cast
      field_simp
    let H := univ.filter fun v => ¬(G.degree v : ℝ) ≤ 2*t
    have total : (#S : ℝ) + #H = Fintype.card V := by
      exact_mod_cast card_filter_add_card_filter_not (s := univ) (fun v => (G.degree v : ℝ) ≤ 2*t)
    have high : ∑ _ ∈ H, 2*t ≤ ∑ v, (G.degree v : ℝ) :=
      (sum_le_sum fun _ h => le_of_not_ge (mem_filter.1 h).2).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity)
    rw [sum_const, nsmul_eq_mul, degree] at high
    apply le_of_mul_le_mul_left _ pos
    nlinarith only [high, congrArg (t * ·) total]
  have lower (v : V) (hv : v ∈ S) :
      (∑ _ ∈ P, log t) ≤
      ∑ I ∈ P, ((if v ∈ I then t else 0) + W * (#(I ∩ closed G S v) : ℝ)) := by
    let f (I : Finset V) := I \ closed G S v
    have maps : ∀ I ∈ P, f I ∈ P.image f := fun _ h => mem_image_of_mem _ h
    rw [← sum_fiberwise_of_maps_to maps, ← sum_fiberwise_of_maps_to maps
      (fun I => ((if v ∈ I then t else 0) + W * (#(I ∩ closed G S v) : ℝ)))]
    exact sum_le_sum fun J hj => fiber G hv pos cost J hj
  have upper (I : Finset V) (hi : I ∈ P) :
      (∑ v ∈ S, ((if v ∈ I then t else 0) + W * (#(I ∩ closed G S v) : ℝ))) ≤
      (1 + 3*W) * t * G.indepNum := by
    obtain ⟨is, ii⟩ := (member G).1 hi
    have degrees : ∑ v ∈ S, #(I ∩ closed G S v) = ∑ x ∈ I, #(closed G S x) := by
      simp only [closed, ← filter_mem_eq_inter, card_filter]
      rw [sum_comm]
      exact sum_congr rfl fun x hx => sum_congr rfl fun v _ => by simp [mem_filter, is hx, eq_comm, G.adj_comm]
    have cap (x : V) (hx : x ∈ I) : (#(closed G S x) : ℝ) ≤ 3*t := by
      have sub : closed G S x ⊆ insert x (G.neighborFinset x) :=
        fun y hy => mem_insert.2 ((mem_filter.1 hy).2.imp_right fun e => by simpa using e)
      have h := (card_le_card sub).trans (card_insert_le _ _)
      rw [G.card_neighborFinset_eq_degree] at h
      have h' : (#(closed G S x) : ℝ) ≤ G.degree x + (1:ℝ) := by exact_mod_cast h
      linarith only [h', (mem_filter.1 (is hx)).2, show 1 < t from ht]
    have bound : ∑ v ∈ S, (#(I ∩ closed G S v) : ℝ) ≤ #I * (3*t) := by
      rw [← Nat.cast_sum, degrees, Nat.cast_sum]
      exact (sum_le_sum cap).trans_eq (by simp)
    rw [sum_add_distrib, ← mul_sum, ← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr is, sum_const, nsmul_eq_mul]
    have card : (#I:ℝ) ≤ G.indepNum := by exact_mod_cast ii.card_le_indepNum
    nlinarith only [mul_le_mul_of_nonneg_left bound hW,
      mul_le_mul_of_nonneg_left card (show 0 ≤ (1 + 3 * W) * t by positivity)]
  have h := sum_le_sum lower
  nth_rw 2 [sum_comm] at h
  have both := h.trans (sum_le_sum upper)
  simp only [sum_const, nsmul_eq_mul] at both
  have pc : (0:ℝ) < #P := by
    exact_mod_cast (show P.Nonempty from ⟨∅, (member G).2 ⟨empty_subset _, by simp⟩⟩).card_pos
  apply le_of_mul_le_mul_left _ pc
  change _ * (log t * _) ≤ _ * ((2 + 6 * W) * t * _)
  nlinarith only [both, mul_le_mul_of_nonneg_left half (mul_nonneg pc.le (Real.log_pos ht).le)]

/-- A coloring of the open neighborhood suffices, by giving the
central vertex its own color. -/
lemma color_class {v : V} {q : ℕ} (hc : (G.induce (G.neighborSet v)).Colorable q)
    {F : Finset V} (hf : ∀ x ∈ F, x = v ∨ G.Adj v x) :
    ∃ C ⊆ F, G.IsIndepSet (C : Set V) ∧ #F ≤ (q + 1) * #C := by
  obtain ⟨c⟩ := hc
  let f (x : V) : Option (Fin q) := if h : G.Adj v x then some (c ⟨x,h⟩) else none
  let K y := F.filter fun x => f x = y
  obtain ⟨y, _, hy⟩ := exists_max_image univ (fun y => #(K y)) ⟨none, mem_univ _⟩
  refine ⟨K y, filter_subset _ _, ?_, ?_⟩
  · intro a ha b hb ne adj
    have eq := (mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm
    have va := hf a (mem_filter.1 ha).1
    have vb := hf b (mem_filter.1 hb).1
    by_cases xa : G.Adj v a <;> by_cases xb : G.Adj v b
    · have edge : (G.induce (G.neighborSet v)).Adj ⟨a,xa⟩ ⟨b,xb⟩ := adj
      exact c.valid edge (by simpa [f, xa, xb] using eq)
    · simp [f, xa, xb] at eq
    · simp [f, xa, xb] at eq
    · exact ne ((va.resolve_right xa).trans (vb.resolve_right xb).symm)
  · have eq : #F = ∑ z, #(K z) :=
      card_eq_sum_card_fiberwise (fun i _ => mem_univ (f i))
    rw [eq]
    exact (sum_le_sum fun i hi => hy i hi).trans_eq (by simp)

lemma log_transfer {N t : ℝ} (hn : 0 < N) (ht : 0 < t) :
    log t * N ≤ t + log N * N := by
  have h := log_le_sub_one_of_pos (div_pos ht hn)
  rw [log_div ht.ne' hn.ne'] at h
  have h' := mul_le_mul_of_nonneg_right h hn.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hn.ne'] at h'
  linarith

lemma local_colors {q : ℕ} (hc : ∀ v, (G.induce (G.neighborSet v)).Colorable q)
    {t : ℝ} (ht : 0 < t) : Budget G t (2 * log (4 * (q + (1:ℝ)))) := by
  intro v F hf N B hn _ subs ent
  obtain ⟨C, hcf, hi, size⟩ := color_class G (hc v) hf
  have bound : (#F : ℝ) ≤ (q + (1:ℝ)) * #C := by exact_mod_cast size
  have cnt := log_le_log (by positivity) (subs C hcf hi)
  rw [log_pow] at cnt
  have h : exp (-log (4 * (q + (1:ℝ)))) * #F ≤ log N / 2 := by
    rw [exp_neg, exp_log (by positivity), inv_mul_le_iff₀ (by positivity)]
    have half : (#C:ℝ) ≤ 2 * log N := by
      nlinarith only [cnt, mul_le_mul_of_nonneg_right log_two_gt_d9.le (Nat.cast_nonneg #C),
        Nat.cast_nonneg (α := ℝ) #C]
    nlinarith only [bound, mul_le_mul_of_nonneg_left half (show 0 ≤ q + (1:ℝ) by positivity)]
  exact (log_transfer hn ht).trans (add_le_add le_rfl (by
    nlinarith only [ent (log (4 * (q + (1:ℝ)))), mul_le_mul_of_nonneg_right h hn.le]))

end Local802

theorem OMA.solution : type_of% @Erdos802.erdos_802.variants.alon := by
  classical
  intro r
  let W := 2 * Real.log (4 * ((r - 2 : ℕ) + (1:ℝ)))
  have hw : 0 ≤ W := mul_nonneg (by norm_num) (Real.log_nonneg (by
    linarith [Nat.cast_nonneg (α := ℝ) (r - 2)]))
  refine ⟨(2 + 6 * W)⁻¹, by positivity, fun n G hc => ?_⟩
  let t : ℝ := G.averageDegree
  by_cases ht : 1 < t
  · have h := Local802.average G hw ht (Local802.local_colors G hc (zero_lt_one.trans ht))
    rw [Fintype.card_fin] at h
    change _ * (Real.log t / t) * n ≤ _
    rw [mul_assoc, div_mul_eq_mul_div, inv_mul_le_iff₀ (by positivity),
      div_le_iff₀ (zero_lt_one.trans ht)]
    exact h.trans_eq (by dsimp [t]; ring)
  · have ht0 : 0 ≤ t := by dsimp [t, SimpleGraph.averageDegree]; positivity
    have neg := div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos ht0 (le_of_not_gt ht)) ht0
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) neg) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)

