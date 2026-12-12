import OMAReductions.R_Erdos352_erdos_352_R1

/-!
# Shifted lines and vertical Fourier energy

The analytic strategy is inspired by Ziyang Qin's Erdős 352 development
(humanfia/math, erdos/erdos_352, commit 439eca295b9a8da3349bdc804287835b93d629f2).
We use a redundant cover instead of an exact partition of pairs. At scale
2^j the only strip offsets needed are 2, 3 and 4. Each strip therefore
contributes at most twelve times including both orders of a pair.

H1 is a change of variables. H2 estimates an integral over lines missing a
compact set, with no triangle hypothesis. H3 is a square function bound.
Only the proof that the shifted lines miss the set uses area avoidance.
-/

open MeasureTheory Set Affine EuclideanGeometry
open scoped ENNReal ProbabilityTheory FourierTransform

namespace OMA.R_Erdos352_erdos_352_R1_H1_R2

/-- At fixed abscissas the map from slope and intercept to two ordinates
has absolute Jacobian equal to the horizontal gap, even after the shift. -/
def H1 : Prop :=
  ∀ S T : Set (ℝ × ℝ), MeasurableSet S → MeasurableSet T →
    (∀ p ∈ S, ∀ q ∈ T, p.1 < q.1) →
    let pt := fun (l u : ℝ × ℝ) (x : ℝ) => (x, l.2 + l.1*x - 2/(u.2-u.1))
    volume S * volume T =
      ∫⁻ l : ℝ × ℝ, ∫⁻ u : ℝ × ℝ in {u | pt l u u.1 ∈ S ∧ pt l u u.2 ∈ T},
        ENNReal.ofReal (u.2-u.1)

/-- The single-scale analytic estimate. On the lines in this integral the
unshifted indicators vanish, allowing both factors to be differenced. -/
def H2 : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ K : Set (ℝ × ℝ), IsCompact K →
    ∀ j i d : ℤ, 2 ≤ d → d ≤ 4 →
    let W := fun k : ℤ => {p : ℝ × ℝ | ⌊p.1 / (2:ℝ)^j⌋ = k}
    let pt := fun (l u : ℝ × ℝ) (x : ℝ) => (x, l.2 + l.1*x - 2/(u.2-u.1))
    let w := fun t : ℝ => min (t ^ (1/100 : ℝ)) (t ^ (-1/100 : ℝ))
    let F := fun p : ℝ × ℝ =>
      𝓕 (fun y : ℝ => K.indicator (fun _ => (1 : ℂ)) (p.1,y)) p.2
    let E := fun k : ℤ => ∫⁻ p in W k,
      ENNReal.ofReal (w (2 * |p.2| / (2:ℝ)^j) * ‖F p‖^2)
    (∫⁻ l : ℝ × ℝ in {l | ∀ x : ℝ, (x,l.2 + l.1*x) ∉ K},
      ∫⁻ u : ℝ × ℝ in {u | pt l u u.1 ∈ K ∩ W i ∧ pt l u u.2 ∈ K ∩ W (i+d)},
        ENNReal.ofReal (u.2-u.1)) ≤ C * (E i + E (i+d))

/-- Plancherel in the vertical variable and the summable tails of the weight. -/
def H3 : Prop :=
  ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ K : Set (ℝ × ℝ), IsCompact K →
    let w := fun t : ℝ => min (t ^ (1/100 : ℝ)) (t ^ (-1/100 : ℝ))
    let F := fun p : ℝ × ℝ =>
      𝓕 (fun y : ℝ => K.indicator (fun _ => (1 : ℂ)) (p.1,y)) p.2
    (∑' j : ℤ, ∫⁻ p : ℝ × ℝ,
      ENNReal.ofReal (w (2 * |p.2| / (2:ℝ)^j) * ‖F p‖^2)) ≤ B * volume K

lemma strip_gap {x y : ℝ} (h : x < y) :
    ∃ j : ℤ, ∃ d : Fin 3, ⌊y / (2:ℝ)^j⌋ = ⌊x / (2:ℝ)^j⌋ + ((d.val : ℤ)+2) := by
  obtain ⟨j,hlo,hhi⟩ := exists_mem_Ico_zpow (half_pos (sub_pos.mpr h)) (by norm_num : (1:ℝ) < 2)
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one] at hhi
  have hp : 0 < (2:ℝ)^j := by positivity
  have h1 : 2 ≤ y / (2:ℝ)^j - x / (2:ℝ)^j := by
    rw [← sub_div, le_div_iff₀ hp]
    linarith
  have h2 : y / (2:ℝ)^j - x / (2:ℝ)^j < 4 := by
    rw [← sub_div, div_lt_iff₀ hp]
    linarith
  let a := ⌊x / (2:ℝ)^j⌋
  let b := ⌊y / (2:ℝ)^j⌋
  have low : (1 : ℝ) < (b:ℝ) - a := by
    dsimp [a,b]
    linarith [Int.floor_le (x / (2:ℝ)^j), Int.lt_floor_add_one (y / (2:ℝ)^j)]
  have high : (b:ℝ) - a < 5 := by
    dsimp [a,b]
    linarith [Int.floor_le (y / (2:ℝ)^j), Int.lt_floor_add_one (x / (2:ℝ)^j)]
  have hl : 1 < b - a := by exact_mod_cast low
  have hu : b - a < 5 := by exact_mod_cast high
  refine ⟨j, ⟨(b-a-2).toNat, by omega⟩, ?_⟩
  change b = a + (((b-a-2).toNat : ℤ)+2)
  omega

lemma ae_distinct_fst :
    ∀ᵐ z : (ℝ × ℝ) × (ℝ × ℝ) ∂volume, z.1.1 ≠ z.2.1 := by
  apply (Measure.ae_prod_iff_ae_ae (μ := (volume : Measure (ℝ × ℝ))) (ν := volume)
    (p := fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1.1 ≠ z.2.1)
    (isOpen_ne_fun (continuous_fst.fst) (continuous_snd.fst)).measurableSet).mpr
  refine Filter.Eventually.of_forall fun x => ?_
  rw [ae_iff]
  apply measure_mono_null (t := ({x.1} : Set ℝ) ×ˢ (univ : Set ℝ))
  · intro y hy
    exact ⟨(not_not.mp hy).symm, mem_univ _⟩
  · rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      Measure.prod_prod, measure_singleton, zero_mul]

lemma sum_strips (j : ℤ) (f : ℝ × ℝ → ℝ≥0∞) :
    (∑' i : ℤ, ∫⁻ p : ℝ × ℝ in {p | ⌊p.1 / (2:ℝ)^j⌋ = i}, f p) = ∫⁻ p, f p := by
  let W := fun i : ℤ => {p : ℝ × ℝ | ⌊p.1 / (2:ℝ)^j⌋ = i}
  have hm (i : ℤ) : MeasurableSet (W i) :=
    (measurableSet_singleton i).preimage (measurable_fst.div_const _).floor
  have hd : Pairwise (Function.onFun Disjoint W) := by
    intro i k hik
    exact disjoint_left.mpr fun _ hi hk => hik (Eq.trans (Eq.symm hi) hk)
  have hall : (⋃ i, W i) = univ := eq_univ_of_forall fun p => mem_iUnion.mpr ⟨_, rfl⟩
  rw [← lintegral_iUnion hm hd f, hall, Measure.restrict_univ]


lemma pair_bound (K : Set (ℝ × ℝ)) (C : ℝ≥0∞) (f : ℤ → ℝ × ℝ → ℝ≥0∞) :
    let W := fun j i : ℤ => {p : ℝ × ℝ | ⌊p.1 / (2:ℝ)^j⌋ = i}
    let S := fun j i : ℤ => K ∩ W j i
    let E := fun j i : ℤ => ∫⁻ p in W j i, f j p
    (∀ j i d : ℤ, 2 ≤ d → d ≤ 4 →
      volume (S j i) * volume (S j (i+d)) ≤ C * (E j i + E j (i+d))) →
    volume K * volume K ≤ (12 * C) * (∑' j : ℤ, ∫⁻ p, f j p) := by
  intro W S E h
  let R (j : ℤ) (d : Fin 3) (i : ℤ) :=
    let k := i + ((d.val : ℤ)+2)
    (S j i ×ˢ S j k) ∪ (S j k ×ˢ S j i)
  let μ := (volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ))
  have cover : (K ×ˢ K) ≤ᵐ[μ] (⋃ j, ⋃ d, ⋃ i, R j d i) := by
    filter_upwards [ae_distinct_fst] with z hz
    intro hzK
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · obtain ⟨j,d,hd⟩ := strip_gap hlt
      refine mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨⌊z.1.1 / (2:ℝ)^j⌋,?_⟩⟩⟩
      exact Or.inl ⟨⟨hzK.1,rfl⟩,⟨hzK.2,hd⟩⟩
    · obtain ⟨j,d,hd⟩ := strip_gap hgt
      refine mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨⌊z.2.1 / (2:ℝ)^j⌋,?_⟩⟩⟩
      exact Or.inr ⟨⟨hzK.1,hd⟩,⟨hzK.2,rfl⟩⟩
  have offset (j : ℤ) (d : Fin 3) :
      μ (⋃ i, R j d i) ≤ (4*C) * (∫⁻ p, f j p) := by
    let a := (d.val : ℤ)+2
    have term (i : ℤ) : μ (R j d i) ≤ (2*C) * (E j i + E j (i+a)) := by
      refine (measure_union_le _ _).trans ?_
      change μ (S j i ×ˢ S j (i+a)) + μ (S j (i+a) ×ˢ S j i) ≤ _
      dsimp only [μ]
      rw [Measure.prod_prod, Measure.prod_prod, mul_comm (volume (S j (i+a))),
        ← two_mul, mul_assoc]
      exact mul_le_mul_right (h j i a (by omega) (by omega)) 2
    have es : (∑' i, E j i) = ∫⁻ p, f j p := sum_strips j (f j)
    have shift : (∑' i, E j (i+a)) = ∑' i, E j i := (Equiv.addRight a).tsum_eq (E j)
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum term).trans ?_)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, shift, es]
    exact le_of_eq (by ring)
  rw [← Measure.prod_prod]
  refine (measure_mono_ae cover).trans ((measure_iUnion_le _).trans ?_)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun j => (measure_iUnion_le _).trans
    ((ENNReal.tsum_le_tsum (offset j)).trans ?_)
  rw [tsum_fintype, Fin.sum_univ_three]
  exact le_of_eq (by ring)


lemma shifted_support (K S T : Set (ℝ × ℝ)) (hs : S ⊆ K) (ht : T ⊆ K)
    (ordered : ∀ p ∈ S, ∀ q ∈ T, p.1 < q.1)
    (avoid : ∀ p ∈ K, ∀ q ∈ K, ∀ r ∈ K,
      (q.1-p.1)*(r.2-p.2) - (q.2-p.2)*(r.1-p.1) ≠ 2) :
    let pt := fun (l u : ℝ × ℝ) (x : ℝ) => (x, l.2 + l.1*x - 2/(u.2-u.1))
    Function.support (fun l : ℝ × ℝ =>
      ∫⁻ u : ℝ × ℝ in {u | pt l u u.1 ∈ S ∧ pt l u u.2 ∈ T},
        ENNReal.ofReal (u.2-u.1)) ⊆ {l | ∀ x : ℝ, (x,l.2 + l.1*x) ∉ K} := by
  intro pt l hl x hx
  have hempty : {u : ℝ × ℝ | pt l u u.1 ∈ S ∧ pt l u u.2 ∈ T} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro u ⟨hp,hq⟩
    have hgap : u.2-u.1 ≠ 0 := (sub_pos.mpr (ordered _ hp _ hq)).ne'
    apply avoid _ (hs hp) _ (ht hq) _ hx
    dsimp only [pt]
    field_simp
    ring
  apply hl
  simp [hempty]

lemma compact_bound (h₁ : H1) (incidence : H2) (energy : H3) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ K : Set (ℝ × ℝ), IsCompact K →
      (∀ p ∈ K, ∀ q ∈ K, ∀ r ∈ K,
        (q.1-p.1)*(r.2-p.2) - (q.2-p.2)*(r.1-p.1) ≠ 2) → volume K ≤ M := by
  obtain ⟨C,hC,h₂⟩ := incidence
  obtain ⟨B,hB,h₃⟩ := energy
  refine ⟨12*C*B, ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hC) hB, ?_⟩
  intro K kc avoid
  let w := fun t : ℝ => min (t ^ (1/100 : ℝ)) (t ^ (-1/100 : ℝ))
  let F := fun p : ℝ × ℝ =>
    𝓕 (fun y : ℝ => K.indicator (fun _ => (1 : ℂ)) (p.1,y)) p.2
  let f := fun (j : ℤ) (p : ℝ × ℝ) => ENNReal.ofReal (w (2 * |p.2| / (2:ℝ)^j) * ‖F p‖^2)
  by_cases hzero : volume K = 0
  · rw [hzero]
    exact zero_le
  apply (ENNReal.mul_le_mul_iff_left hzero kc.measure_lt_top.ne).mp
  rw [mul_assoc (12*C) B]
  refine le_trans (pair_bound K C f ?_) (mul_le_mul_right (h₃ K kc) (12*C))
  intro j i d hd hd'
  let W := fun k : ℤ => {p : ℝ × ℝ | ⌊p.1 / (2:ℝ)^j⌋ = k}
  have hm (k : ℤ) : MeasurableSet (K ∩ W k) :=
    kc.measurableSet.inter ((measurableSet_singleton k).preimage
      (measurable_fst.div_const _).floor)
  have sep : ∀ p ∈ K ∩ W i, ∀ q ∈ K ∩ W (i+d), p.1 < q.1 := by
    intro p hp q hq
    by_contra! hn
    have hle := Int.floor_mono (div_le_div_of_nonneg_right hn
      (show 0 ≤ (2:ℝ)^j by positivity))
    have heq : ⌊p.1 / (2:ℝ)^j⌋ = i := hp.2
    have heq' : ⌊q.1 / (2:ℝ)^j⌋ = i+d := hq.2
    omega
  have ht := h₂ K kc j i d hd hd'
  have hs := shifted_support K _ _ inter_subset_left inter_subset_left sep avoid
  dsimp only at hs ht
  rw [setLIntegral_eq_of_support_subset hs] at ht
  exact (h₁ _ _ (hm i) (hm (i+d)) sep).trans_le ht


lemma triangle_of_det {A : Set ℝ²} (p q r : ℝ × ℝ) :
    let φ := fun v : ℝ × ℝ => WithLp.toLp 2 ![v.1,v.2]
    φ p ∈ A → φ q ∈ A → φ r ∈ A →
    (q.1-p.1)*(r.2-p.2) - (q.2-p.2)*(r.1-p.1) = 2 →
    ∃ t : Affine.Triangle ℝ ℝ², (∀ i : Fin 3, t.points i ∈ A) ∧
      triangle_area (t.points 0) (t.points 1) (t.points 2) = 1 := by
  intro φ hp hq hr h
  have area : triangle_area (φ p) (φ q) (φ r) = 1 := by
    rw [triangle_area_eq_det, Matrix.det_fin_three]
    change (p.1*q.2*1-p.1*r.2*1-q.1*p.2*1+q.1*r.2*1+r.1*p.2*1-r.1*q.2*1)/2 = 1
    linarith
  have ai : AffineIndependent ℝ ![φ p,φ q,φ r] := by
    apply affineIndependent_iff_not_collinear_set.mpr
    intro col
    obtain ⟨v,hv⟩ := (collinear_iff_of_mem (p₀ := φ r)
      (by simp : φ r ∈ ({φ p,φ q,φ r} : Set ℝ²))).mp col
    obtain ⟨a,ha⟩ := hv (φ p) (by simp)
    obtain ⟨b,hb⟩ := hv (φ q) (by simp)
    unfold triangle_area at area
    rw [ha,hb] at area
    simp at area
  refine ⟨⟨![φ p,φ q,φ r],ai⟩,?_,area⟩
  intro i
  fin_cases i
  · exact hp
  · exact hq
  · exact hr

theorem main : H1 → H2 → H3 → OMA.R_Erdos352_erdos_352_R1.H1 := by
  intro changeVars incidence energy
  obtain ⟨M,hM,bound⟩ := compact_bound changeVars incidence energy
  refine ⟨M.toReal + 1, by positivity, ?_⟩
  intro A meas _ _ avoids
  let φ := fun v : ℝ × ℝ => WithLp.toLp 2 ![v.1,v.2]
  have mp : MeasurePreserving φ volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have small : volume A ≤ M := by
    rw [← mp.measure_preimage meas.nullMeasurableSet]
    by_contra! large
    obtain ⟨K,sub,kc,hK⟩ := (mp.measurable meas).exists_lt_isCompact large
    apply hK.not_ge
    apply bound K kc
    intro p hp q hq r hr hdet
    exact avoids (triangle_of_det p q r (sub hp) (sub hq) (sub hr) hdet)
  have lt : M < ENNReal.ofReal (M.toReal + 1) := by
    exact (ENNReal.lt_ofReal_iff_toReal_lt hM).mpr (lt_add_one _)
  have v := EReal.coe_ennreal_lt_coe_ennreal_iff.mpr (small.trans_lt lt)
  rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity : 0 ≤ M.toReal + 1)] at v
  exact v

end OMA.R_Erdos352_erdos_352_R1_H1_R2
