import OMAReductions.R_Erdos1152_erdos_1152_R2

/-!
Reduce divergence to a finite obstruction for simultaneous interpolation.
The data are shared at repeated nodes, even across different rows.
-/

namespace OMA.R_Erdos1152_erdos_1152_R2_H2_R1

open Filter MeasureTheory ContinuousMap
open scoped Topology Polynomial


/-- Local realization of small finite data modulo bounded low degree polynomials.
Approximate f within r/4 by a polynomial and take N larger than its degree.
Extend d on the finite union of nodes by linear interpolation with constant ends.
Add this extension to the approximant. In a sufficiently small ball around the sum,
each row's Lagrange interpolant of the perturbation has norm at most one, since
only finitely many fixed Lagrange basis polynomials are involved. Adding this
correction to the approximant gives q. -/
def H1 : Prop := ∀ (f : C((Set.Icc (-1 : ℝ) 1), ℝ)) (r : ℝ), 0 < r →
  ∃ (N : ℕ) (δ A : ℝ), 0 < δ ∧ 0 < A ∧
    ∀ (rows : Finset ℕ) (s : ℕ → Finset ℝ),
      (∀ n ∈ rows, N ≤ n ∧ (s n).card = n ∧ ∀ x ∈ s n, x ∈ (Set.Icc (-1 : ℝ) 1)) →
      ∀ d : ℝ → ℝ, (∀ x, |d x| ≤ δ) →
        ∃ U : Set C((Set.Icc (-1 : ℝ) 1), ℝ), IsOpen U ∧ U.Nonempty ∧ U ⊆ Metric.ball f r ∧
          ∀ g ∈ U, ∀ n ∈ rows, ∃ q : ℝ[X], q.natDegree < n ∧
            (∀ t ∈ (Set.Icc (-1 : ℝ) 1), |q.eval t| ≤ A) ∧
            ∀ x ∈ s n, ∀ hx : x ∈ (Set.Icc (-1 : ℝ) 1), q.eval x = g ⟨x, hx⟩ - d x

/-- Finite obstruction. For any amplitude and threshold, force every simultaneous
choice of interpolants to exceed the threshold somewhere in the block at all
but a prescribed small measure of points. Only values on a finite union matter. -/
def H2 : Prop := ∀ nodes : ℕ → Finset ℝ, (∀ n, (nodes n).card = n) →
  (∀ n, ∀ x ∈ nodes n, x ∈ (Set.Icc (-1 : ℝ) 1)) →
  (∃ C > (0 : ℝ), ∀ n, 1 ≤ n → ∀ x ∈ nodes n,
    |(∏ y ∈ (nodes n).erase x, (x - y))⁻¹| ≤ C ^ n) →
  ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
  ∀ N : ℕ, ∀ δ B : ℝ, 0 < δ → 0 < B → ∀ η : ENNReal, 0 < η →
    ∃ (rows : Finset ℕ) (d : ℝ → ℝ), (∀ n ∈ rows, N ≤ n) ∧ (∀ x, |d x| ≤ δ) ∧
      ∀ K : Set ℝ, K ⊆ (Set.Icc (-1 : ℝ) 1) → η ≤ volume K →
        ∃ n ∈ rows, ∀ p : ℝ[X], (p.natDegree : ℝ) < (1 + ε n) * n →
          (∀ x ∈ nodes n, p.eval x = d x) → ∃ t ∈ K, B < |p.eval t|

theorem main : H1 → H2 → OMA.R_Erdos1152_erdos_1152_R2.H2 := by
  intro lift block nodes card inside weights ε pos lim
  let η (k : ℕ) := ENNReal.ofReal (1 / ((k : ℝ) + 1))
  let G (k : ℕ) : Set C((Set.Icc (-1 : ℝ) 1), ℝ) := {g | ∀ p : ℕ → ℝ[X],
    (∀ n : ℕ, 1 ≤ n → ((p n).natDegree : ℝ) < (1 + ε n) * n) →
    (∀ n, ∀ x, ∀ hx : x ∈ nodes n, (p n).eval x = g ⟨x, inside n x hx⟩) →
    volume {t ∈ (Set.Icc (-1 : ℝ) 1) | ∀ n, |(p n).eval t| ≤ (k : ℝ)} < η k}
  have hd (k : ℕ) : Dense (interior (G k)) := by
    intro f
    rw [Metric.mem_closure_iff]
    intro r hr
    obtain ⟨N, δ, A, hδ, hA, realize⟩ := lift f r hr
    obtain ⟨rows, d, late, small, bad⟩ :=
      block nodes card inside weights ε pos lim (max N 1) δ (k + A) hδ
        (by positivity) (η k) (ENNReal.ofReal_pos.mpr (by positivity))
    obtain ⟨U, ho, ⟨g, hg⟩, sub, corr⟩ := realize rows nodes
      (fun n hn => ⟨(le_max_left _ _).trans (late n hn), card n, inside n⟩) d small
    refine ⟨g, interior_maximal ?_ ho hg, by rw [dist_comm]; exact Metric.mem_ball.mp (sub hg)⟩
    intro u hu p deg interp
    by_contra! h
    obtain ⟨n, hn, force⟩ := bad _ (fun _ ht => ht.1) h
    obtain ⟨q, dq, bq, eq⟩ := corr u hu n hn
    have hn1 : 1 ≤ n := (le_max_right _ _).trans (late n hn)
    have dn : (n : ℝ) ≤ (1 + ε n) * n := by
      nlinarith [mul_nonneg (pos n).le (Nat.cast_nonneg (α := ℝ) n)]
    have dp : ((p n - q).natDegree : ℝ) < (1 + ε n) * n := by
      have a := Polynomial.natDegree_sub_le (p n) q
      exact lt_of_le_of_lt (Nat.cast_le.mpr a) (by
        rw [Nat.cast_max]
        exact max_lt (deg n hn1) ((Nat.cast_lt.mpr dq).trans_le dn))
    obtain ⟨t, ht, big⟩ := force (p n - q) dp (fun x hx => by
      rw [Polynomial.eval_sub, interp n x hx, eq x hx (inside n x hx)]
      ring)
    rw [Polynomial.eval_sub] at big
    exact big.not_ge ((abs_sub _ _).trans (add_le_add (ht.2 n) (bq t ht.1)))
  obtain ⟨g, hg⟩ := (dense_iInter_of_isOpen (fun k => isOpen_interior) hd).nonempty
  let f (x : ℝ) := if hx : x ∈ (Set.Icc (-1 : ℝ) 1) then g ⟨x, hx⟩ else 0
  have fe (x : ℝ) (hx : x ∈ (Set.Icc (-1 : ℝ) 1)) : f x = g ⟨x, hx⟩ := dif_pos hx
  refine ⟨f, continuousOn_iff_continuous_restrict.mpr ?_, ?_⟩
  · have e : ((Set.Icc (-1 : ℝ) 1)).domRestrict f = g := funext fun x => fe x x.property
    rw [e]
    exact g.continuous
  intro p deg interp
  let E (b : ℕ) := {t : ℝ | ∀ n, |(p n).eval t| ≤ (b : ℝ)}
  have null (b : ℕ) : volume.restrict (Set.Icc (-1 : ℝ) 1) (E b) = 0 := by
    rw [Measure.restrict_apply' measurableSet_Icc, Set.inter_comm]
    have ht : Tendsto η atTop (𝓝 0) := by
      simpa [η, Function.comp_def] using
        (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp
          (tendsto_one_div_add_atTop_nhds_zero_nat)
    apply le_bot_iff.mp
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop b] with k hk
    have good : g ∈ G k := interior_subset (Set.mem_iInter.mp hg k)
    refine (measure_mono ?_).trans (good p deg (fun n x hx =>
      (interp n x hx).trans (fe x (inside n x hx)))).le
    exact fun t ht => ⟨ht.1, fun n => (ht.2 n).trans (Nat.cast_le.mpr hk)⟩
  have avoid (b : ℕ) : ∀ᵐ t ∂volume.restrict (Set.Icc (-1 : ℝ) 1), t ∉ E b := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using null b
  filter_upwards [ae_all_iff.mpr avoid] with t ht hlim
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto (fun n => (p n).eval t) hlim).exists_norm_le
  obtain ⟨b, hb⟩ := exists_nat_gt M
  apply ht b
  intro n
  exact (show |(p n).eval t| ≤ M by
    simpa only [Real.norm_eq_abs] using hM _ (Set.mem_range_self n)).trans hb.le

end OMA.R_Erdos1152_erdos_1152_R2_H2_R1
