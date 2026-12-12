import OMAReductions.R_Erdos1152_erdos_1152_R2_H2_R1

open ContinuousMap
open scoped Polynomial

theorem OMA.solution : OMA.R_Erdos1152_erdos_1152_R2_H2_R1.H1 := by
  classical
  intro f r hr
  let I := Set.Icc (-1 : ℝ) 1
  let δ := r / 3
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap _ _ f δ hd
  let P := p.toContinuousMapOn I
  refine ⟨p.natDegree + 1, δ, ‖P‖ + 1, hd, by positivity, ?_⟩
  intro rows s hs d small
  let w := Lagrange.interpolate (rows.biUnion s) id d
  let u : C(I, ℝ) := ⟨fun x => max (-δ) (min δ (w.eval x.val)), by fun_prop⟩
  have hu : ‖u‖ ≤ δ := by
    apply (ContinuousMap.norm_le _ hd.le).2
    intro x
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  let c := P + u
  have hc : c ∈ Metric.ball f r := by
    rw [Metric.mem_ball, dist_eq_norm, show c - f = P - f + u by unfold c; abel]
    change ‖P - f‖ < δ at hp
    exact (norm_add_le _ _).trans_lt (by unfold δ at *; linarith)
  let a (g : C(I, ℝ)) (x : ℝ) := if h : x ∈ I then g ⟨x,h⟩ - c ⟨x,h⟩ else 0
  let b (n : ℕ) (g : C(I, ℝ)) := Lagrange.interpolate (s n) id (a g)
  let T := Polynomial.toContinuousMapOnAlgHom (R := ℝ) I
  have cont (n : ℕ) : Continuous (fun g => T (b n g)) := by
    simp only [b, Lagrange.interpolate_apply, map_sum, map_mul]
    apply continuous_finsetSum
    intro i _
    have ha : Continuous (fun g => a g i) := by
      unfold a
      split <;> fun_prop
    simp_rw [← Polynomial.algebraMap_eq, T.commutes, Algebra.algebraMap_eq_smul_one]
    exact (ha.smul continuous_const).mul continuous_const
  let V (n : ℕ) := {g | ‖T (b n g)‖ < 1}
  refine ⟨Metric.ball f r ∩ ⋂ n ∈ rows, V n,
    Metric.isOpen_ball.inter (isOpen_biInter_finset fun n _ =>
      isOpen_lt (cont n).norm continuous_const), ⟨c, hc, ?_⟩, Set.inter_subset_left, ?_⟩
  · apply Set.mem_iInter₂.mpr
    intro n _
    have az : a c = 0 := by ext x; simp [a]
    change ‖T (Lagrange.interpolate (s n) id (a c))‖ < 1
    rw [az, map_zero, map_zero, norm_zero]
    exact zero_lt_one
  intro g hg n hn
  obtain ⟨late, card, inside⟩ := hs n hn
  have hb : ‖T (b n g)‖ < 1 := Set.mem_iInter₂.mp hg.2 n hn
  refine ⟨p + b n g, Polynomial.natDegree_add_le _ _ |>.trans_lt
    (max_lt late ?_), ?_, ?_⟩
  · by_cases h : b n g = 0
    · rw [h, Polynomial.natDegree_zero]; omega
    apply (Polynomial.natDegree_lt_iff_degree_lt h).mpr
    conv_rhs => rw [← card]
    exact Lagrange.degree_interpolate_lt (a g) (v := id) (Set.injOn_id _)
  · intro t ht
    rw [Polynomial.eval_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (Real.norm_eq_abs _).ge.trans (P.norm_coe_le_norm ⟨t,ht⟩)
    · exact (Real.norm_eq_abs _).ge.trans
        (((T (b n g)).norm_coe_le_norm ⟨t,ht⟩).trans hb.le)
  intro x hx h
  have wx : w.eval x = d x :=
    Lagrange.eval_interpolate_at_node d (v := id) (Set.injOn_id _)
      (Finset.mem_biUnion.mpr ⟨n, hn, hx⟩)
  have ux : u ⟨x,h⟩ = d x := by
    change max (-δ) (min δ (w.eval x)) = _
    rw [wx, min_eq_right (abs_le.mp (small x)).2, max_eq_right (abs_le.mp (small x)).1]
  have bx : (b n g).eval x = a g x :=
    Lagrange.eval_interpolate_at_node (a g) (v := id) (Set.injOn_id _) hx
  rw [Polynomial.eval_add, bx, show a g x = g ⟨x,h⟩ - c ⟨x,h⟩ from dif_pos h]
  change P ⟨x,h⟩ + (g ⟨x,h⟩ - (P ⟨x,h⟩ + u ⟨x,h⟩)) = _
  rw [ux]
  ring
