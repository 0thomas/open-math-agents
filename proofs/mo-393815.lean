import OMAStatements.S_mo_393815

/-!
# A zero-temperature replica calculation for quadratic loss

For fixed y, take the Boltzmann partition sum over finite subsets W of
the closed ball. A state's payoff is 1 − loss/n. At inverse temperature
m |W| the entropy error in the free energy is at most 1/m. The joint
limit as W increases by inclusion and m tends to infinity is a = 1 − E/n.

Write Z = exp(a) for the corresponding normalized weight. For positive
integer t, Z^t is the partition weight of t replicas in the same matrix
realization. We control the second difference of its disorder moments
(E[Z^(2t)] − 2 E[Z^t] + 1) / t² at every real t > 0. Passing to zero
gives the second moment of log Z.

The resulting tail bound 4r²/(n ε²) uses only the second moments of
the independent centered entries of X and the identity ‖y‖² = n.
It holds for every fixed y, so averaging over signs gives the joint law.

Source: https://mathoverflow.net/questions/393815
-/

namespace OMA.S_mo_393815

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal

/-- h = Xᵀy. -/
private noncomputable def field {n d : ℕ} (X : DataMatrix n d) (y : Fin n → Bool)
    (j : Fin d) : ℝ :=
  ∑ i, spin (y i) * X (i,j)

private noncomputable def fieldSq {n d : ℕ} (X : DataMatrix n d) (y : Fin n → Bool) : ℝ :=
  ∑ j, (field X y j) ^ 2

private noncomputable def deficit {n d : ℕ} (r : ℝ) (X : DataMatrix n d)
    (y : Fin n → Bool) : ℝ :=
  1 - energy r X y / (n : ℝ)

private lemma spin_sq (b : Bool) : (spin b)^2 = 1 := by
  cases b <;> norm_num [spin]

private lemma fieldSq_nonneg {n d : ℕ} (X : DataMatrix n d) (y : Fin n → Bool) :
    0 ≤ fieldSq X y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma energy_bounds {n d : ℕ} (r : ℝ) (X : DataMatrix n d) (y : Fin n → Bool) :
    0 ≤ energy r X y ∧ energy r X y ≤ (n : ℝ) := by
  let w₀ : Fin d → ℝ := fun _ => 0
  have hw₀ : w₀ ∈ {w : Fin d → ℝ | ∑ j, w j ^ 2 ≤ r ^ 2} := by
    simpa [w₀] using (sq_nonneg r)
  have hzero : loss X y w₀ = (n : ℝ) := by simp [loss, w₀, spin_sq]
  have hnonneg (b : ℝ) (hb : b ∈ loss X y '' {w : Fin d → ℝ | ∑ j, w j ^ 2 ≤ r ^ 2}) :
      0 ≤ b := by
    obtain ⟨w, _, rfl⟩ := hb
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmem := Set.mem_image_of_mem (loss X y) hw₀
  rw [hzero] at hmem
  exact ⟨le_csInf ⟨_, hmem⟩ hnonneg, csInf_le ⟨0, fun _ hb => hnonneg _ hb⟩ hmem⟩

private lemma linear_bound {n d : ℕ} (X : DataMatrix n d) (y : Fin n → Bool)
    (w : Fin d → ℝ) :
    (n : ℝ) - loss X y w ≤ 2 * ∑ j, w j * field X y j := by
  have heq : ∑ j, w j * field X y j = ∑ i, spin (y i) * ∑ j, X (i,j) * w j := by
    simp only [field, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [heq, Finset.mul_sum]
  have hn : (n : ℝ) = ∑ _ : Fin n, (1 : ℝ) := by simp
  rw [hn, loss, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  nlinarith [spin_sq (y i), sq_nonneg (∑ j, X (i,j) * w j)]

private lemma field_bound {n d : ℕ} {r : ℝ} (hr : 0 ≤ r) (X : DataMatrix n d)
    (y : Fin n → Bool) :
    (n : ℝ) - 2 * r * Real.sqrt (fieldSq X y) ≤ energy r X y := by
  unfold energy
  apply le_csInf
  · exact ⟨_, Set.mem_image_of_mem (x := fun _ : Fin d => (0 : ℝ)) (loss X y)
      (show (fun _ : Fin d => (0 : ℝ)) ∈ {w | ∑ j, w j ^ 2 ≤ r ^ 2} by
        simpa using sq_nonneg r)⟩
  rintro _ ⟨w, hw, rfl⟩
  have hs : (∑ j, w j * field X y j) ^ 2 ≤ (r * Real.sqrt (fieldSq X y)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (fieldSq_nonneg _ _)]
    exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (field X y)).trans
      (mul_le_mul_of_nonneg_right hw (fieldSq_nonneg X y))
  have hl := le_of_sq_le_sq hs (mul_nonneg hr (Real.sqrt_nonneg _))
  linarith [linear_bound X y w]

private lemma deficit_mem {n d : ℕ} (hn : 0 < n) (r : ℝ)
    (X : DataMatrix n d) (y : Fin n → Bool) :
    0 ≤ deficit r X y ∧ deficit r X y ≤ 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he := energy_bounds r X y
  unfold deficit
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ hn').mpr (by simpa using he.2)),
    sub_le_self _ (div_nonneg he.1 hn'.le)⟩

private lemma deficit_sq {n d : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r)
    (X : DataMatrix n d) (y : Fin n → Bool) :
    (deficit r X y)^2 ≤ (4 * r ^ 2 / (n : ℝ)^2) * fieldSq X y := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hbound : deficit r X y ≤ 2 * r * Real.sqrt (fieldSq X y) / (n : ℝ) := by
    rw [deficit, sub_le_iff_le_add, ← add_div, le_div_iff₀ hn']
    linarith [field_bound hr X y]
  refine (pow_le_pow_left₀ (deficit_mem hn r X y).1 hbound 2).trans_eq ?_
  rw [div_pow, mul_pow, Real.sq_sqrt (fieldSq_nonneg _ _)]
  ring

/-! ### The zero-temperature limit of finite partition functions -/

/-- On a finite set of admissible states W, use inverse temperature m |W|.
This choice makes the entropy error at most 1/m, regardless of the size
of the finite approximation. -/
private noncomputable def freeEnergy {α : Type} (u : α → ℝ) (W : Finset α) (m : ℕ) : ℝ :=
  Real.log (∑ w ∈ W, Real.exp (((m : ℝ) * W.card) * u w)) / ((m : ℝ) * W.card)

private lemma partition_squeeze {α : Type} {u : α → ℝ} {a : ℝ}
    (hu : ∀ i, u i ≤ a) {W : Finset α} {i : α} (hi : i ∈ W) {m : ℕ} (hm : 0 < m) :
    u i ≤ freeEnergy u W m ∧ freeEnergy u W m ≤ a + 1 / (m : ℝ) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hW : 0 < (W.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨i, hi⟩
  let β := (m : ℝ) * W.card
  have hβ : 0 < β := mul_pos hm' hW
  let Z := ∑ w ∈ W, Real.exp (β * u w)
  have hl : Real.exp (β * u i) ≤ Z :=
    Finset.single_le_sum (f := fun w => Real.exp (β * u w))
      (fun w _ => (Real.exp_pos _).le) hi
  have hz : 0 < Z := (Real.exp_pos _).trans_le hl
  change u i ≤ Real.log Z / β ∧ Real.log Z / β ≤ a + 1 / (m : ℝ)
  constructor
  · rw [le_div_iff₀ hβ, mul_comm, ← Real.exp_le_exp, Real.exp_log hz]
    exact hl
  · rw [div_le_iff₀ hβ, Real.log_le_iff_le_exp hz]
    calc
      Z ≤ ∑ _ ∈ W, Real.exp (β * a) :=
        Finset.sum_le_sum fun w _ => Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (hu w) hβ.le)
      _ = (W.card : ℝ) * Real.exp (β * a) := by simp
      _ ≤ Real.exp W.card * Real.exp (β * a) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        linarith [Real.add_one_le_exp (W.card : ℝ)]
      _ = _ := by
        rw [← Real.exp_add]
        congr 1
        unfold β
        field_simp
        ring

/-- The joint limit allows an arbitrary refinement of the finite state space.
Every specified admissible state belongs to all sufficiently large W. -/
private lemma partition_limit {α : Type} {u : α → ℝ} {a : ℝ}
    (hu : ∀ i, u i ≤ a) (hl : ∀ b < a, ∃ i, b < u i) :
    Tendsto (fun p : Finset α × ℕ => freeEnergy u p.1 p.2)
      (atTop ×ˢ atTop) (nhds a) := by
  classical
  have hmem (i : α) : ∀ᶠ p : Finset α × ℕ in atTop ×ˢ atTop, i ∈ p.1 ∧ 0 < p.2 := by
    have hw : ∀ᶠ W : Finset α in atTop, i ∈ W :=
      (eventually_ge_atTop ({i} : Finset α)).mono fun _ hs => hs (Finset.mem_singleton_self _)
    exact (tendsto_fst.eventually hw).and (tendsto_snd.eventually (eventually_gt_atTop 0))
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨i, hi⟩ := hl b hb
    exact (hmem i).mono fun _ hp => hi.trans_le (partition_squeeze hu hp.1 hp.2).1
  · intro b hb
    obtain ⟨i, -⟩ := hl (a-1) (by linarith)
    have hlim : Tendsto (fun m : ℕ => a + 1 / (m : ℝ)) atTop (nhds a) := by
      simpa using (tendsto_const_nhds (x := a)).add
        (tendsto_natCast_atTop_atTop.const_div_atTop (1 : ℝ))
    have hk := hlim.eventually (gt_mem_nhds hb)
    exact ((hmem i).and (tendsto_snd.eventually hk)).mono fun _ hp =>
      (partition_squeeze hu hp.1.1 hp.1.2).2.trans_lt hp.2

private abbrev State (r : ℝ) (d : ℕ) :=
  {w : Fin d → ℝ // ∑ j, w j ^ 2 ≤ r ^ 2}

/-- The relative free energy at zero temperature. A state's payoff is
the improvement in normalized loss compared to w = 0. -/
private noncomputable def ground {n d : ℕ} (r : ℝ) (X : DataMatrix n d)
    (y : Fin n → Bool) : ℝ :=
  limUnder (atTop ×ˢ atTop) fun p : Finset (State r d) × ℕ =>
    freeEnergy (fun w => 1 - loss X y w.val / (n : ℝ)) p.1 p.2

private lemma ground_eq_deficit {n d : ℕ} (hn : 0 < n) (r : ℝ) (X : DataMatrix n d)
    (y : Fin n → Bool) : ground r X y = deficit r X y := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let ball := {w : Fin d → ℝ | ∑ j, w j ^ 2 ≤ r ^ 2}
  have hzero : (fun _ : Fin d => (0 : ℝ)) ∈ ball := by simpa [ball] using sq_nonneg r
  have hb : BddBelow (loss X y '' ball) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, -, rfl⟩
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold ground
  apply Tendsto.limUnder_eq
  apply partition_limit
  · intro i
    exact sub_le_sub_left
      (div_le_div_of_nonneg_right (csInf_le hb
        (Set.mem_image_of_mem (x := i.val) (loss X y) i.property)) hn'.le) _
  · intro b h
    rw [deficit, lt_sub_comm, div_lt_iff₀ hn'] at h
    obtain ⟨_, ⟨w, hw, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt ⟨_, Set.mem_image_of_mem (loss X y) hzero⟩ h
    exact ⟨⟨w, hw⟩, lt_sub_comm.mpr ((div_lt_iff₀ hn').mpr hlt)⟩

/-- The excess partition function is exp(a), with a = 1 − E/n. This is
the normalized zero-temperature weight divided by the weight of w = 0.
For integer t, exp(t a) takes t replicas in the same disorder. -/
private noncomputable def increment (t a : ℝ) : ℝ :=
  (Real.exp (t * a) - 1) / t

/-- Control all positive replica parameters directly. This permits passage to
zero without guessing an analytic continuation from positive integers. -/
private lemma replica_increment {a t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (ht : 0 < t) :
    a ≤ increment t a ∧ increment t a ≤ Real.exp t * a := by
  unfold increment
  constructor
  · rw [le_div_iff₀ ht]
    nlinarith [Real.add_one_le_exp (t * a)]
  · rw [div_le_iff₀ ht]
    have hupper := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(t * a)))
      (Real.exp_pos (t * a)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hupper
    have hexp : Real.exp (t * a) ≤ Real.exp t :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right ht.le ha')
    nlinarith [mul_le_mul_of_nonneg_left hexp (mul_nonneg ht.le ha)]

/-- The second replica difference at zero. If Z = exp(a), its numerator
is the two-replica partition function Z^(2t) minus 2 Z^t plus 1. -/
private noncomputable def replicaPair (t a : ℝ) : ℝ :=
  (Real.exp (2 * t * a) - 2 * Real.exp (t * a) + 1) / t^2

private lemma replicaPair_eq (t a : ℝ) : replicaPair t a = (increment t a)^2 := by
  unfold replicaPair increment
  rw [show 2 * t * a = t * a + t * a by ring, Real.exp_add, div_pow]
  ring

private lemma replicaPair_bounds {a t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (ht : 0 < t) :
    a^2 ≤ replicaPair t a ∧ replicaPair t a ≤ (Real.exp t)^2 * a^2 := by
  obtain ⟨hl, hu⟩ := replica_increment ha ha' ht
  rw [replicaPair_eq, ← mul_pow]
  exact ⟨pow_le_pow_left₀ ha hl 2, pow_le_pow_left₀ (ha.trans hl) hu 2⟩

private lemma replicated_field_bound {n d : ℕ} (hn : 0 < n) {r t : ℝ}
    (hr : 0 ≤ r) (ht : 0 < t) (X : DataMatrix n d) (y : Fin n → Bool) :
    replicaPair t (deficit r X y) ≤
      ((Real.exp t)^2 * (4 * r ^ 2 / (n : ℝ)^2)) * fieldSq X y := by
  obtain ⟨ha, ha'⟩ := deficit_mem hn r X y
  refine (replicaPair_bounds ha ha' ht).2.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (deficit_sq hn hr X y) (sq_nonneg _)

private lemma tail_subset {n d : ℕ} (hn : 0 < n) (r : ℝ) {ε : ℝ}
    (he : 0 < ε) (y : Fin n → Bool) :
    {X : DataMatrix n d | ε ≤ |energy r X y / (n : ℝ) - 1|} ⊆
    {X | ε^2 ≤ (deficit r X y)^2} := by
  intro X hX
  change ε ≤ |energy r X y / (n : ℝ) - 1| at hX
  rw [abs_sub_comm, ← deficit, abs_of_nonneg (deficit_mem hn r X y).1] at hX
  exact pow_le_pow_left₀ he.le hX 2

private lemma average_tail_le {n : ℕ} (a : (Fin n → Bool) → ℝ) (c : ℝ)
    (ha : ∀ y, a y ≤ c) :
    (∑ y, a y) / (Fintype.card (Fin n → Bool) : ℝ) ≤ c := by
  have hpos : (0 : ℝ) < Fintype.card (Fin n → Bool) := by
    exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hpos]
  calc
    _ ≤ ∑ _ : Fin n → Bool, c := Finset.sum_le_sum fun y _ => ha y
    _ = _ := by simp [mul_comm]

private lemma tendsto_zero_of_tail_bound (p : ℕ → ℝ) (n : ℕ → ℕ) (c : ℝ)
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hl : ∀ k, 0 ≤ p k) (hu : ∀ k, p k ≤ c / (n k : ℝ)) :
    Filter.Tendsto p Filter.atTop (nhds 0) := by
  have hn' : Filter.Tendsto (fun k => (n k : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hn'.const_div_atTop c) hl hu

private lemma replica_tail_algebra {r ε p : ℝ} {n : ℕ}
    (hn : 0 < n) (he : 0 < ε)
    (h : ε^2 * p ≤ (4 * r ^ 2 / (n : ℝ)^2) * (n : ℝ)) :
    p ≤ (4*r^2 / ε^2) / (n : ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [div_right_comm]
  rw [le_div_iff₀ (sq_pos_of_pos he), mul_comm]
  refine h.trans_eq ?_
  field_simp

private lemma open_sublevel {n d : ℕ} (r : ℝ) (y : Fin n → Bool) (a : ℝ) :
    IsOpen ((fun X : DataMatrix n d => energy r X y) ⁻¹' Set.Iio a) := by
  let ball := {w : Fin d → ℝ | ∑ j, w j ^ 2 ≤ r ^ 2}
  have hzero : (fun _ : Fin d => (0 : ℝ)) ∈ ball := by simpa [ball] using sq_nonneg r
  rw [isOpen_iff_mem_nhds]
  intro X hX
  change sInf (loss X y '' ball) < a at hX
  obtain ⟨_, ⟨w, hw, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt ⟨_, Set.mem_image_of_mem (loss X y) hzero⟩ hX
  have hc : Continuous (fun Z : DataMatrix n d => loss Z y w) := by
    unfold loss
    fun_prop
  have hs : IsOpen {Z : DataMatrix n d | loss Z y w < a} :=
    isOpen_lt hc continuous_const
  apply Filter.mem_of_superset (hs.mem_nhds hlt)
  intro Z hz
  have hb : BddBelow (loss Z y '' ball) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, -, rfl⟩
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact lt_of_le_of_lt (csInf_le hb (Set.mem_image_of_mem (loss Z y) hw)) hz

private lemma replicated_limit (c : ℝ) :
    Filter.Tendsto (fun t : ℝ => (Real.exp t)^2 * c)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds c) := by
  have hc : Continuous (fun t : ℝ => (Real.exp t)^2 * c) :=
    (Real.continuous_exp.pow 2).mul continuous_const
  have hlim : Filter.Tendsto (fun t : ℝ => (Real.exp t)^2 * c)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Real.exp 0)^2 * c)) :=
    hc.continuousWithinAt
  simpa using hlim

section Replication

variable {n d : ℕ} {μ : Measure (DataMatrix n d)} [IsProbabilityMeasure μ]

private lemma measurable_deficit (r : ℝ) (y : Fin n → Bool) :
    Measurable (fun X : DataMatrix n d => deficit r X y) := by
  have hm : Measurable (fun X : DataMatrix n d => energy r X y) :=
    measurable_of_Iio fun a => (open_sublevel r y a).measurableSet
  exact measurable_const.sub (hm.div_const _)

/-- The moment of order t in the same disorder. -/
private noncomputable def moment (μ : Measure (DataMatrix n d)) (r : ℝ) (y : Fin n → Bool)
    (t : ℝ) : ℝ :=
  ∫ X, Real.exp (t * ground r X y) ∂μ

private noncomputable def secondDifference (μ : Measure (DataMatrix n d))
    (r : ℝ) (y : Fin n → Bool) (t : ℝ) : ℝ :=
  (moment μ r y (2*t) - 2 * moment μ r y t + 1) / t^2

private lemma weight_integrable (hn : 0 < n) (r : ℝ) (y : Fin n → Bool)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun X : DataMatrix n d => Real.exp (t * deficit r X y)) μ := by
  have hm : Measurable (fun X : DataMatrix n d => Real.exp (t * deficit r X y)) := by
    exact Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_deficit r y))
  refine (integrable_const (Real.exp t)).mono_nonneg hm.aestronglyMeasurable
    (.of_forall fun _ => (Real.exp_pos _).le) (.of_forall fun X => ?_)
  exact Real.exp_le_exp.mpr (mul_le_of_le_one_right ht.le (deficit_mem hn r X y).2)

private lemma pair_integral (hn : 0 < n) (r : ℝ) (y : Fin n → Bool)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun X : DataMatrix n d => replicaPair t (deficit r X y)) μ ∧
    (∫ X, replicaPair t (deficit r X y) ∂μ) = secondDifference μ r y t := by
  have ht₂ := weight_integrable (μ := μ) hn r y (mul_pos zero_lt_two ht)
  have ht₁ := (weight_integrable (μ := μ) hn r y ht).const_mul 2
  have hone : Integrable (fun _ : DataMatrix n d => (1 : ℝ)) μ := integrable_const _
  unfold replicaPair
  refine ⟨((ht₂.sub ht₁).add hone).div_const _, ?_⟩
  rw [integral_div, integral_add (ht₂.sub' ht₁) hone, integral_sub ht₂ ht₁,
      integral_const_mul, integral_const]
  simp [moment, secondDifference, ground_eq_deficit hn]

/-- Finite-volume replica formula. The positive second difference tends to
the second moment of log Z. The squeeze is uniform over all realizations. -/
private lemma replica_formula (hn : 0 < n) (r : ℝ) (y : Fin n → Bool) :
    Integrable (fun X : DataMatrix n d => (deficit r X y)^2) μ ∧
      Tendsto (secondDifference μ r y) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∫ X, (deficit r X y)^2 ∂μ)) := by
  have hi : Integrable (fun X : DataMatrix n d => (deficit r X y)^2) μ := by
    refine (integrable_const (1 : ℝ)).mono_nonneg
      ((measurable_deficit r y).pow_const 2).aestronglyMeasurable
      (.of_forall fun X => sq_nonneg _) (.of_forall fun X => ?_)
    obtain ⟨ha, ha'⟩ := deficit_mem hn r X y
    simpa using pow_le_pow_left₀ ha ha' 2
  refine ⟨hi, ?_⟩
  have bound (t : ℝ) (ht : 0 < t) :
      (∫ X, (deficit r X y)^2 ∂μ) ≤ secondDifference μ r y t ∧
        secondDifference μ r y t ≤ (Real.exp t)^2 * (∫ X, (deficit r X y)^2 ∂μ) := by
    obtain ⟨hp, heq⟩ := pair_integral (μ := μ) hn r y ht
    have hb (X : DataMatrix n d) := replicaPair_bounds (deficit_mem hn r X y).1
      (deficit_mem hn r X y).2 ht
    rw [← heq, ← integral_const_mul]
    exact ⟨integral_mono hi hp (fun X => (hb X).1),
      integral_mono hp (hi.const_mul _) (fun X => (hb X).2)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (replicated_limit _)
    (Filter.mem_of_superset self_mem_nhdsWithin fun t ht => (bound t ht).1)
    (Filter.mem_of_superset self_mem_nhdsWithin fun t ht => (bound t ht).2)

end Replication

/-- For every fixed sign vector the j-th coordinate of the random field
has mean zero and second moment n/d. Use the product law on all entries
with a zero coefficient outside column j. -/
private lemma field_column {n d : ℕ} (y : Fin n → Bool) (j : Fin d) :
    Integrable (fun X : DataMatrix n d => (field X y j)^2) (matrixLaw n d) ∧
    (∫ X, (field X y j)^2 ∂matrixLaw n d) = (n : ℝ) * (d : ℝ)⁻¹ := by
  let μ := fun _ : Fin n × Fin d => gaussianReal 0 (d : ℝ≥0)⁻¹
  let c := fun p : Fin n × Fin d => if p.2 = j then spin (y p.1) else (0 : ℝ)
  let f := fun p : Fin n × Fin d => fun x : ℝ => c p * x
  have hm (p : Fin n × Fin d) : MemLp (f p) 2 (μ p) :=
    (memLp_id_gaussianReal' 2 (by simp)).const_mul (c p)
  have hp (p : Fin n × Fin d) :
      MemLp (fun X : DataMatrix n d => f p (X p)) 2 (Measure.pi μ) :=
    (hm p).comp_measurePreserving (measurePreserving_eval μ p)
  have hzero (p : Fin n × Fin d) :
      (∫ X, f p (X p) ∂Measure.pi μ) = 0 := by
    have he := measurePreserving_eval μ p
    have hf : AEStronglyMeasurable (f p) (Measure.map (Function.eval p) (Measure.pi μ)) := by
      rw [he.map_eq]
      exact (hm p).aestronglyMeasurable
    rw [← integral_map he.aemeasurable hf, he.map_eq]
    change (∫ x : ℝ, c p * x ∂gaussianReal 0 (d : ℝ≥0)⁻¹) = 0
    rw [integral_const_mul (c p) (fun x : ℝ => x), integral_id_gaussianReal, mul_zero]
  have hfield : (fun X : DataMatrix n d => field X y j) =
      ∑ p, (fun X : DataMatrix n d => f p (X p)) := by
    funext X
    simp [Finset.sum_apply, Fintype.sum_prod_type, field, f, c, ite_mul]
  have hint : MemLp (fun X : DataMatrix n d => field X y j) 2 (Measure.pi μ) := by
    rw [hfield]
    exact memLp_finsetSum' Finset.univ (fun p _ => hp p)
  have hmean : (∫ X, field X y j ∂Measure.pi μ) = 0 := by
    have heq (X : DataMatrix n d) : field X y j = ∑ p, f p (X p) := by
      simpa only [Finset.sum_apply] using congrFun hfield X
    simp_rw [heq]
    rw [integral_finsetSum Finset.univ (fun p _ => (hp p).integrable (by norm_num))]
    simp only [hzero, Finset.sum_const_zero]
  refine ⟨hint.integrable_sq, ?_⟩
  have hv := variance_eq_integral hint.aemeasurable
  rw [hmean] at hv
  simp only [sub_zero] at hv
  change (∫ X, (field X y j)^2 ∂Measure.pi μ) = _
  rw [← hv, hfield, variance_sum_pi hm]
  have hc (p : Fin n × Fin d) : variance (f p) (μ p) = c p ^ 2 * (d : ℝ)⁻¹ := by
    refine (variance_const_mul (c p) (fun x : ℝ => x) (μ p)).trans ?_
    simp [μ, variance_fun_id_gaussianReal]
  simp [Fintype.sum_prod_type, hc, c, spin_sq, ite_pow, ite_mul]

private lemma field_second_moment {n d : ℕ} (hd : 0 < d) (y : Fin n → Bool) :
    Integrable (fun X : DataMatrix n d => fieldSq X y) (matrixLaw n d) ∧
    (∫ X, fieldSq X y ∂matrixLaw n d) = (n : ℝ) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold fieldSq
  refine ⟨integrable_finsetSum _ (fun j _ => (field_column y j).1), ?_⟩
  rw [integral_finsetSum _ (fun j _ => (field_column y j).1)]
  simp only [fun j : Fin d => (field_column y j).2, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Bound the second replica difference at every positive parameter, then
pass to zero at fixed n,d before taking the high-dimensional limit. -/
private lemma second_moment_bound {n d : ℕ} {r : ℝ} (hn : 0 < n) (hd : 0 < d)
    (hr : 0 ≤ r) (y : Fin n → Bool) :
    Integrable (fun X => (deficit r X y)^2) (matrixLaw n d) ∧
    (∫ X, (deficit r X y)^2 ∂matrixLaw n d) ≤ (4 * r^2 / (n : ℝ)^2) * (n : ℝ) := by
  let : IsProbabilityMeasure (matrixLaw n d) := by unfold matrixLaw; infer_instance
  obtain ⟨hi, hlim⟩ := replica_formula (μ := matrixLaw n d) hn r y
  obtain ⟨hint, hmean⟩ := field_second_moment (n := n) hd y
  refine ⟨hi, le_of_tendsto_of_tendsto hlim (replicated_limit _) ?_⟩
  apply Filter.mem_of_superset self_mem_nhdsWithin
  intro t ht
  obtain ⟨hp, heq⟩ := pair_integral (μ := matrixLaw n d) hn r y (show 0 < t from ht)
  simp only [Set.mem_ofPred_eq]
  rw [← heq, ← mul_assoc]
  exact (integral_mono hp (hint.const_mul _) (fun X =>
    replicated_field_bound hn hr ht X y)).trans_eq (by rw [integral_const_mul, hmean])

private lemma probability_bound {n d : ℕ} {r ε : ℝ} (hn : 0 < n) (hd : 0 < d)
    (hr : 0 ≤ r) (he : 0 < ε) :
    errorProbability r ε n d ≤ (4*r^2 / ε^2) / (n : ℝ) := by
  let : IsProbabilityMeasure (matrixLaw n d) := by unfold matrixLaw; infer_instance
  apply average_tail_le
  intro y
  apply replica_tail_algebra hn he
  obtain ⟨hi, hu⟩ := second_moment_bound hn hd hr y
  calc
    _ ≤ ε^2 * (matrixLaw n d).real {X | ε^2 ≤ (deficit r X y)^2} :=
      mul_le_mul_of_nonneg_left (measureReal_mono (tail_subset hn r he y)) (sq_nonneg _)
    _ ≤ ∫ X, (deficit r X y)^2 ∂matrixLaw n d :=
      mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => sq_nonneg _) hi _
    _ ≤ _ := hu

private lemma asymptotic_error {r ε : ℝ} (hr : 0 ≤ r) (he : 0 < ε)
    (n d : ℕ → ℕ) (hn : ∀ k, 0 < n k) (hd : ∀ k, 0 < d k)
    (hn_lim : Tendsto n atTop atTop) :
    Tendsto (fun k => errorProbability r ε (n k) (d k)) atTop (nhds 0) := by
  apply tendsto_zero_of_tail_bound _ n (4*r^2 / ε^2) hn_lim
  · intro k
    exact div_nonneg (Finset.sum_nonneg fun _ _ => measureReal_nonneg) (Nat.cast_nonneg _)
  · exact fun k => probability_bound (hn k) (hd k) hr he

end OMA.S_mo_393815

theorem OMA.solution : type_of% @OMA.S_mo_393815.main := by
  intro r _ hr _ n d hn hd hn_lim _ _ ε he
  exact OMA.S_mo_393815.asymptotic_error hr he n d hn hd hn_lim
