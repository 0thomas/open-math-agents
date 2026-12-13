import OMAStatements.S_mo_364121

namespace OMA.S_mo_364121

open Filter Topology Finset
open scoped Classical ENat

noncomputable section
variable {n : ℕ}

private lemma prob_nonneg {μ : Graph n → ℝ} {p : ℝ} (h : IsGnp μ p)
    (A : Graph n → Prop) : 0 ≤ prob μ A := by
  unfold prob
  apply Finset.sum_nonneg
  intro G _
  split
  · exact h.1 G
  · exact le_rfl

private lemma prob_le_one {μ : Graph n → ℝ} {p : ℝ} (h : IsGnp μ p)
    (A : Graph n → Prop) : prob μ A ≤ 1 := by
  rw [← h.2.1]
  apply Finset.sum_le_sum
  intro G _
  split
  · exact le_rfl
  · exact h.1 G

private lemma prob_mono {μ : Graph n → ℝ} {p : ℝ} (h : IsGnp μ p)
    {A B : Graph n → Prop} (hAB : ∀ G, A G → B G) : prob μ A ≤ prob μ B := by
  unfold prob
  apply Finset.sum_le_sum
  intro G _
  by_cases hG : A G
  · simp [hG, hAB G hG]
  · rw [if_neg hG]
    split
    · exact h.1 G
    · exact le_rfl

private lemma scale_nonneg {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    {n : ℕ} (hn : 1 ≤ n) : 0 ≤ scale p n := by
  let r := (1 - p)^2
  have hq : 1 - 2 * p * (1 - p)^2 * (2 - p) = r ^ 2 + (1 - r)^2 := by
    dsimp [r]
    ring
  have hq0 : 0 < 1 - 2 * p * (1 - p)^2 * (2 - p) := by
    rw [hq]
    nlinarith [sq_nonneg (2 * r - 1)]
  have hp2 : 0 < 2 - p := by linarith
  have hq1 : 1 - 2 * p * (1 - p)^2 * (2 - p) ≤ 1 :=
    sub_le_self _ (by positivity)
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  exact div_nonneg (mul_nonneg (by norm_num) hlog)
    (Real.log_nonneg ((le_div_iff₀ hq0).mpr (by simpa using hq1)))

/-- Choose the smallest slack among 1, 1/2, ..., 1/(n+1) which gives
success probability at least one minus that slack. -/
private lemma diagonal_slack {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    {μ : ∀ n, Graph n → ℝ} (hμ : ∀ n, IsGnp (μ n) p) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => success p μ n ε) atTop (𝓝 1)) ↔
      ∃ δ : ℕ → ℝ, (∀ n, 0 ≤ δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
        Tendsto (fun n => success p μ n (δ n)) atTop (𝓝 1) := by
  constructor
  · intro h
    let u : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    have hu : ∀ k, 0 < u k := fun k => by dsimp [u]; positivity
    let good := fun (n k : ℕ) => 1 - u k ≤ success p μ n (u k)
    let idx : ℕ → ℕ := fun n => Nat.findGreatest (good n) n
    have hidx : Tendsto idx atTop atTop := by
      refine tendsto_atTop.mpr fun k => ?_
      filter_upwards [eventually_ge_atTop k,
        (h (u k) (hu k)).eventually_const_le (sub_lt_self 1 (hu k))] with n hn hn'
      exact Nat.le_findGreatest (P := good n) hn hn'
    have hδ : Tendsto (fun n => u (idx n)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hidx
    refine ⟨_, fun n => (hu _).le, hδ, ?_⟩
    have hl : Tendsto (fun n => 1 - u (idx n)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hδ
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    · intro n
      apply Nat.findGreatest_spec (P := good n) (Nat.zero_le n)
      have hs : 0 ≤ success p μ n (u 0) := prob_nonneg (hμ n) _
      simpa [good, u] using hs
    · exact fun n => prob_le_one (hμ n) _
  · rintro ⟨δ, _, hδ, hs⟩ ε hε
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hs tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 1, hδ.eventually_le_const hε] with n hn hd
      apply prob_mono (hμ n)
      rintro G ⟨W, hw, hres⟩
      exact ⟨W, hw.trans (mul_le_mul_of_nonneg_right (by gcongr)
        (scale_nonneg hp hp' hn)), hres⟩
    · exact Filter.Eventually.of_forall fun n => prob_le_one (hμ n) _

/-- If there is no resolving k-set then every sample occurs in at least
one of the bad sets indexed by the ordered pairs of edges. -/
private lemma many_edges {p : ℝ} (hp : 0 < p) {G : Graph n}
    (hG : exceptional p G) : (n : ℝ)^2 * p ≤ (G.edgeFinset.card : ℝ) := by
  obtain ⟨k, _, hkn, ht, hno⟩ := hG
  let S := samples n k
  let P := G.edgeFinset ×ˢ G.edgeFinset
  let bad := fun a : Edge n × Edge n => S.filter (miss G a.1 a.2)
  have hs : 0 < (S.card : ℝ) := by
    have hh : S.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using hkn)
    exact_mod_cast Finset.card_pos.mpr hh
  have cover : S ⊆ P.biUnion bad := by
    intro W hw
    by_contra h
    apply hno
    refine ⟨W, ?_, ?_⟩
    · have hc : W.card = k := (Finset.mem_powersetCard.mp hw).2
      exact_mod_cast hc.le
    · intro e he f hf hef
      exact h (Finset.mem_biUnion.mpr ⟨(e, f),
        Finset.mem_product.mpr ⟨he, hf⟩, Finset.mem_filter.mpr ⟨hw, hef⟩⟩)
  have hcnt : (S.card : ℝ) ≤ ∑ a ∈ P, ((bad a).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card cover).trans Finset.card_biUnion_le
  have hb : (S.card : ℝ) * ((n : ℝ)^4 * p^2) ≤
      (S.card : ℝ) * (G.edgeFinset.card : ℝ)^2 := by
    calc
      _ ≤ (∑ a ∈ P, ((bad a).card : ℝ)) * ((n : ℝ)^4 * p^2) :=
        mul_le_mul_of_nonneg_right hcnt (by positivity)
      _ = ∑ a ∈ P, ((bad a).card : ℝ) * ((n : ℝ)^4 * p^2) := Finset.sum_mul _ _ _
      _ ≤ ∑ _ ∈ P, (S.card : ℝ) := by
        apply Finset.sum_le_sum
        intro a ha
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp ha
        exact ht _ h1 _ h2
      _ = _ := by simp [P, sq, mul_assoc, mul_comm]
  have hc := (mul_le_mul_iff_right₀ hs).mp hb
  by_contra! h
  have hh := pow_lt_pow_left₀ h (Nat.cast_nonneg _) (by decide : 2 ≠ 0)
  nlinarith

private def allEdges (n : ℕ) : Finset (Edge n) := (⊤ : Graph n).edgeFinset

private def occ (e : Edge n) (G : Graph n) : ℝ :=
  if e ∈ G.edgeFinset then 1 else 0

private lemma occ_mean {p : ℝ} {μ : Graph n → ℝ} (h : IsGnp μ p)
    {e : Edge n} (he : e ∈ allEdges n) :
    (∑ G, μ G * occ e G) = p := by
  have hm := h.2.2 {e} (Finset.singleton_subset_iff.mpr he)
  simpa [prob, occ, mul_ite] using hm

private lemma occ_moment {p : ℝ} {μ : Graph n → ℝ} (h : IsGnp μ p)
    {e f : Edge n} (he : e ∈ allEdges n) (hf : f ∈ allEdges n) :
    (∑ G, μ G * (occ e G * occ f G)) = if e = f then p else p ^ 2 := by
  by_cases hef : e = f
  · subst f
    rw [if_pos rfl, ← occ_mean h he]
    apply Finset.sum_congr rfl
    intro G _
    unfold occ
    split <;> simp
  · have hm := h.2.2 {f, e}
      (Finset.insert_subset hf (Finset.singleton_subset_iff.mpr he))
    rw [if_neg hef]
    simpa [prob, occ, Ne.symm hef, Finset.insert_subset_iff, ite_and, mul_ite, ite_mul] using hm

private lemma occ_cov {p : ℝ} {μ : Graph n → ℝ} (h : IsGnp μ p)
    {e f : Edge n} (he : e ∈ allEdges n) (hf : f ∈ allEdges n) :
    (∑ G, μ G * (occ e G - p) * (occ f G - p)) =
      if e = f then p * (1 - p) else 0 := by
  calc
    _ = ∑ G, (μ G * (occ e G * occ f G) - μ G * occ e G * p -
        μ G * occ f G * p + μ G * p^2) := by
      apply Finset.sum_congr rfl
      intro G _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, occ_moment h he hf,
        occ_mean h he, occ_mean h hf, h.2.1]
      split <;> ring

private lemma centered (p : ℝ) (G : Graph n) :
    (G.edgeFinset.card : ℝ) - ((allEdges n).card : ℝ) * p =
      ∑ e ∈ allEdges n, (occ e G - p) := by
  have he : (allEdges n).filter (fun e => e ∈ G.edgeFinset) = G.edgeFinset := by
    ext e
    rw [Finset.mem_filter]
    exact and_iff_right_of_imp fun h => SimpleGraph.edgeFinset_mono le_top h
  unfold occ
  rw [Finset.sum_sub_distrib, Finset.sum_boole, he, Finset.sum_const, nsmul_eq_mul]

/-- Only the first two orders of the joint inclusion probabilities are needed. -/
private lemma edge_variance {p : ℝ} {μ : Graph n → ℝ} (h : IsGnp μ p) :
    (∑ G, μ G * ((G.edgeFinset.card : ℝ) - ((allEdges n).card : ℝ) * p)^2) =
    ((allEdges n).card : ℝ) * (p * (1 - p)) := by
  calc
    _ = ∑ G, ∑ e ∈ allEdges n, ∑ f ∈ allEdges n,
        μ G * (occ e G - p) * (occ f G - p) := by
      apply Finset.sum_congr rfl
      intro G _
      rw [centered, sq, ← mul_assoc, Finset.mul_sum _ _ (μ G), Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    _ = ∑ e ∈ allEdges n, ∑ f ∈ allEdges n, ∑ G,
        μ G * (occ e G - p) * (occ f G - p) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ _ ∈ allEdges n, p * (1 - p) := by
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.sum_congr rfl (fun f hf => occ_cov h he hf)]
      simp [he]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma complete_dist (u v : Fin 3) :
    (⊤ : Graph 3).edist u v = if u = v then 0 else 1 := by
  split
  · next h => exact SimpleGraph.edist_eq_zero_iff.mpr h
  · next h => exact SimpleGraph.edist_eq_one_iff_adj.mpr ((SimpleGraph.top_adj u v).mpr h)

private lemma triangle_edges :
    (⊤ : Graph 3).edgeFinset = {s(0,1), s(0,2), s(1,2)} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · simp [Finset.insert_subset_iff]
  · rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide

private lemma triangle_samples :
    samples 3 1 = {{0}, {1}, {2}} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · simp [samples, Finset.insert_subset_iff, Finset.mem_powersetCard]
  · rw [samples, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide

/-- Although each pair is missed by just one of the three singletons,
every singleton misses some pair. The threshold is 4/9, strictly below one. -/
private lemma triangle_pair_test : pairTest (⊤ : Graph 3) (1/6) 1 := by
  unfold pairTest
  rw [triangle_samples]
  intro e he f hf
  have hc : ∀ e : Edge 3, e ∈ (⊤ : Graph 3).edgeSet →
      e ∈ ({s(0,1), s(0,2), s(1,2)} : Finset (Edge 3)) := by
    rw [← triangle_edges]
    exact fun _ hh => SimpleGraph.mem_edgeFinset.mpr hh
  simp only [SimpleGraph.mem_edgeFinset] at he hf
  replace he := hc e he
  replace hf := hc f hf
  simp only [Finset.mem_insert, Finset.mem_singleton] at he hf
  have hcard : ({{0}, {1}, {2}} : Finset (Finset (Fin 3))).card = 3 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  rw [hcard]
  rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl <;>
    norm_num [Finset.filter_insert, Finset.filter_singleton, miss, edgeDist,
      Sym2.lift_mk, complete_dist, h12, h02, h01, Ne.symm h12, Ne.symm h02, Ne.symm h01]

private lemma triangle_not_resolved : ¬ edimLE (⊤ : Graph 3) 1 := by
  rintro ⟨W, hw, h⟩
  obtain ⟨x, hx⟩ := Finset.card_le_one_iff_subset_singleton.mp
    (show W.card ≤ 1 by exact_mod_cast hw)
  have aux : ∀ y z : Fin 3, x ≠ y → x ≠ z → y ≠ z → False := by
    intro y z hy hz hyz
    apply h s(x,y) (by simp [hy]) s(x,z) (by simp [hz])
    refine ⟨by simp [hz, hyz], ?_⟩
    intro w hw
    have hwe : w = x := Finset.mem_singleton.mp (hx hw)
    simp [hwe, edgeDist, Sym2.lift_mk, complete_dist]
  fin_cases x
  · exact aux 1 2 (by decide) (by decide) (by decide)
  · exact aux 0 2 (by decide) (by decide) (by decide)
  · exact aux 0 1 (by decide) (by decide) (by decide)

/-- The triangle is a genuine positive-probability outcome of the stated model. -/
private lemma triangle_probability {μ : Graph 3 → ℝ} (h : IsGnp μ (1 / 6)) :
    (1 / 6 : ℝ) ^ 3 ≤ prob μ (exceptional (1 / 6)) := by
  have hm := h.2.2 (allEdges 3) (Finset.Subset.refl _)
  have hc : (allEdges 3).card = 3 := by
    unfold allEdges
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  rw [hc] at hm
  rw [← hm]
  apply prob_mono h
  intro G hG
  have htop : G = ⊤ := by
    apply SimpleGraph.edgeFinset_inj.mp
    exact Finset.Subset.antisymm (SimpleGraph.edgeFinset_mono le_top) hG
  subst G
  exact ⟨1, le_rfl, by decide, triangle_pair_test, by simpa using triangle_not_resolved⟩

private lemma allEdges_card (n : ℕ) :
    ((allEdges n).card : ℝ) ≤ (n : ℝ)^2 / 2 := by
  have h : (allEdges n).card * 2 ≤ n^2 := by
    unfold allEdges
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin,
      Nat.choose_two_right, sq]
    exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  exact_mod_cast h

/-- A simultaneous bound for all choices of the sample size, by Chebyshev's inequality. -/
private lemma exceptional_bound {p : ℝ} (hp : 0 < p)
    {μ : Graph n → ℝ} (h : IsGnp μ p) (hn : 0 < n) :
    prob μ (exceptional p) ≤ 2 / ((n : ℝ)^2 * p) := by
  let X := (n : ℝ)^2 * p
  let m := ((allEdges n).card : ℝ) * p
  have hx : 0 < X := by unfold X; positivity
  have hm : m ≤ X / 2 := by
    unfold m X
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (allEdges_card n) hp.le
  have htail : prob μ (exceptional p) * (X / 2)^2 ≤ X / 2 := by
    calc
      _ ≤ ∑ G, μ G * ((G.edgeFinset.card : ℝ) - m)^2 := by
        unfold prob
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro G _
        split
        · next he =>
            have hz : X ≤ (G.edgeFinset.card : ℝ) := many_edges hp he
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (by linarith) _) (h.1 G)
        · rw [zero_mul]
          exact mul_nonneg (h.1 G) (sq_nonneg _)
      _ = m * (1 - p) := by
        unfold m
        rw [edge_variance h, mul_assoc]
      _ ≤ m := mul_le_of_le_one_right (by unfold m; positivity) (by linarith)
      _ ≤ _ := hm
  change prob μ (exceptional p) ≤ 2 / X
  rw [le_div_iff₀ hx]
  apply (mul_le_mul_iff_left₀ hx).mp
  nlinarith

private lemma exceptional_limit {p : ℝ} (hp : 0 < p)
    {μ : ∀ n, Graph n → ℝ} (hμ : ∀ n, IsGnp (μ n) p) :
    Tendsto (fun n => prob (μ n) (exceptional p)) atTop (𝓝 0) := by
  have htop : Tendsto (fun n : ℕ => (n : ℝ)^2 * p) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      tendsto_natCast_atTop_atTop).atTop_mul_const hp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop htop)
  · exact Filter.Eventually.of_forall fun n => prob_nonneg (hμ n) _
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact exceptional_bound hp (hμ n) hn
end
end OMA.S_mo_364121
open OMA.S_mo_364121
theorem OMA.solution : type_of% @OMA.S_mo_364121.main := by
  refine ⟨?_, ⟨triangle_pair_test, triangle_not_resolved⟩, fun _ h => triangle_probability h⟩
  intro p hp hp' μ hμ
  exact ⟨diagonal_slack hp hp' hμ, fun n hn => exceptional_bound hp (hμ n) hn,
    exceptional_limit hp hμ⟩
