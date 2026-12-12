import OMAReductions.R_Erdos352_erdos_352_R2_H2_R1

open MeasureTheory Set
open scoped ENNReal

theorem OMA.solution : OMA.R_Erdos352_erdos_352_R2_H2_R1.H1 := by
  classical
  unfold OMA.R_Erdos352_erdos_352_R2_H2_R1.H1
  dsimp only
  intro s d hd h
  rcases s.eq_empty_or_nonempty with he | hs
  · rw [he]
    simp
  obtain ⟨p,hp,hmin⟩ := s.exists_min_image Prod.fst hs
  obtain ⟨q,hq,hmax⟩ := s.exists_max_image Prod.fst hs
  let K := convexHull ℝ (s : Set (ℝ × ℝ))
  let I := Icc p.1 q.1
  have proj : K ⊆ I ×ˢ (univ : Set ℝ) :=
    convexHull_min (fun r hr => ⟨⟨hmin r hr, hmax r hr⟩, trivial⟩)
      ((convex_Icc _ _).prod (convex_univ))
  rw [Measure.volume_eq_prod]
  rcases (hmin q hq).eq_or_lt with he | hl
  · apply (measure_mono proj).trans
    simp [Measure.prod_prod, I, he]
  let w := q.1 - p.1
  have hw : 0 < w := sub_pos.mpr hl
  let D := fun r : ℝ × ℝ => w * (r.2-p.2) - (q.2-p.2)*(r.1-p.1)
  have strip : K ⊆ {r | D r ∈ Icc (-d) d} := by
    refine convexHull_min (fun r hr => abs_le.mp (h p hp q hq r hr)) ?_
    intro x hx y hy a b ha hb hab
    change D (a • x + b • y) ∈ Icc (-d) d
    have e : D (a • x + b • y) = a * D x + b * D y := by
      simp only [D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination (w * p.2 - (q.2-p.2)*p.1) * hab
    rw [e]
    exact convex_Icc (-d) d hx hy ha hb hab
  rw [Measure.prod_apply (s.finite_toSet.isCompact_convexHull ℝ).measurableSet]
  refine le_trans (b := ∫⁻ x, I.indicator (fun _ => ENNReal.ofReal (2*d/w)) x ∂volume) ?_ ?_
  · apply lintegral_mono
    intro x
    by_cases hx : x ∈ I
    · rw [indicator_of_mem hx]
      let c := w * p.2 + (q.2-p.2)*(x-p.1)
      apply le_trans (measure_mono (t := Icc ((c-d)/w) ((c+d)/w)) ?_)
      · rw [Real.volume_Icc]
        exact le_of_eq (congrArg ENNReal.ofReal (by ring))
      intro y hy
      have hh : -d ≤ w*(y-p.2)-(q.2-p.2)*(x-p.1) ∧
          w*(y-p.2)-(q.2-p.2)*(x-p.1) ≤ d := strip (show (x,y) ∈ K from hy)
      rw [mem_Icc, div_le_iff₀ hw, le_div_iff₀ hw]
      dsimp [c]
      constructor <;> linarith
    · have hem : Prod.mk x ⁻¹' K = ∅ :=
        eq_empty_of_forall_notMem fun y hy => hx (proj (show (x,y) ∈ K from hy)).1
      change volume (Prod.mk x ⁻¹' K) ≤ _
      simp [hem]
  · rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by positivity)]
    change ENNReal.ofReal (2*d/w*w) ≤ _
    rw [div_mul_cancel₀ _ hw.ne', ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_left (by norm_num) _
