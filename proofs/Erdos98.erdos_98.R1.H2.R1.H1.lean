import OMAReductions.R_Erdos98_erdos_98_R1_H2_R1

open Finset EuclideanGeometry

private noncomputable def pt98 (x : ℝ) : ℝ² := !₂[x, x^2]

private lemma circle98 (o : ℝ²) (r a b c : ℝ)
    (ha : dist (pt98 a) o = r) (hb : dist (pt98 b) o = r)
    (hc : dist (pt98 c) o = r) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    a^2 + b^2 + c^2 + a*b + a*c + b*c + 1 - 2 * o 1 = 0 := by
  have slope (x : ℝ) (hx : dist (pt98 x) o = r) (hne : a ≠ x) :
      (a+x)*(a^2+x^2+1-2*o 1) - 2*o 0 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    have h := congrArg (fun t : ℝ => t^2) (ha.trans hx.symm)
    simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs, pt98] at h
    linear_combination h
  apply mul_left_cancel₀ (sub_ne_zero.mpr hbc)
  linear_combination slope b hb hab - slope c hc hac

theorem OMA.solution : OMA.R_Erdos98_erdos_98_R1_H2_R1.H1 := by
  classical
  intro n
  let f := fun i : ℕ => pt98 (i + 1)
  have inj : Function.Injective f := by
    intro i j h
    have e := congrArg (fun p : ℝ² => p 0) h
    simpa [f, pt98] using e
  have mem (p : ℝ²) (hp : p ∈ (range n).image f) :
      ∃ x : ℝ, 0 < x ∧ pt98 x = p := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact ⟨i + 1, by positivity, rfl⟩
  refine ⟨(range n).image f, by rw [card_image_of_injective _ inj, card_range], ?_, ?_⟩
  · intro p hp q hq s hs hpq hqs hps h
    obtain ⟨a, _, rfl⟩ := mem p hp
    obtain ⟨b, _, rfl⟩ := mem q hq
    obtain ⟨c, _, rfl⟩ := mem s hs
    obtain ⟨o, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp h
    obtain ⟨u, hu⟩ := hv (pt98 a) (by simp)
    obtain ⟨w, hw⟩ := hv (pt98 b) (by simp)
    obtain ⟨t, ht⟩ := hv (pt98 c) (by simp)
    have coords (x y : ℝ) (e : pt98 x = y • v +ᵥ o) :
        x = y * v 0 + o 0 ∧ x^2 = y * v 1 + o 1 := by
      exact ⟨congrArg (fun p : ℝ² => p 0) e, congrArg (fun p : ℝ² => p 1) e⟩
    obtain ⟨a0,a1⟩ := coords a u hu
    obtain ⟨b0,b1⟩ := coords b w hw
    obtain ⟨c0,c1⟩ := coords c t ht
    apply mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (mt (congrArg pt98) hpq))
      (sub_ne_zero.mpr (mt (congrArg pt98) hqs))) (sub_ne_zero.mpr (mt (congrArg pt98) hps))
    calc
      _ = a^2*(b-c) + b^2*(c-a) + c^2*(a-b) := by ring
      _ = 0 := by rw [a1,b1,c1,a0,b0,c0]; ring
  · intro T hT hn h
    obtain ⟨p,q,s,t,hpq,hps,hpt,hqs,hqt,hst,rfl⟩ := Set.ncard_eq_four.mp hn
    obtain ⟨a,ha,rfl⟩ := mem p (hT (by simp))
    obtain ⟨b,hb,rfl⟩ := mem q (hT (by simp))
    obtain ⟨c,hc,rfl⟩ := mem s (hT (by simp))
    obtain ⟨d,hd,rfl⟩ := mem t (hT (by simp))
    obtain ⟨o,r,hr⟩ := h
    have eq := circle98 o r a b
    have E := eq c (hr _ (by simp)) (hr _ (by simp)) (hr _ (by simp))
      (mt (congrArg pt98) hpq) (mt (congrArg pt98) hps) (mt (congrArg pt98) hqs)
    have G := eq d (hr _ (by simp)) (hr _ (by simp)) (hr _ (by simp))
      (mt (congrArg pt98) hpq) (mt (congrArg pt98) hpt) (mt (congrArg pt98) hqt)
    apply mul_ne_zero (sub_ne_zero.mpr (mt (congrArg pt98) hst))
      (show a+b+c+d ≠ 0 by positivity)
    linear_combination E - G
