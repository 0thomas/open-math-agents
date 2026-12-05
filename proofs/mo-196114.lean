import OMAStatements.S_mo_196114
import Mathlib

lemma OMA.fderiv_g_apply (p v : Fin 4 → ℂ) :
    fderiv ℂ OMA.S_mo_196114.g p v
      = 2 * p 0 * v 0 + 4 * p 1 ^ 3 * v 1 + 4 * p 2 ^ 3 * v 2 + 3 * p 3 ^ 2 * v 3 := by
  have h := ((((hasFDerivAt_apply (𝕜 := ℂ) (0 : Fin 4) p).pow 2).add
    ((hasFDerivAt_apply (𝕜 := ℂ) (1 : Fin 4) p).pow 4)).add
    ((hasFDerivAt_apply (𝕜 := ℂ) (2 : Fin 4) p).pow 4)).add
    ((hasFDerivAt_apply (𝕜 := ℂ) (3 : Fin 4) p).pow 3)
  have h2 : HasFDerivAt OMA.S_mo_196114.g _ p := h
  rw [h2.fderiv]
  simp

lemma OMA.eq_zero_of_punctured (F : ℂ → ℂ) (hF : ContinuousAt F 0)
    (hev : ∀ᶠ ζ in nhdsWithin (0 : ℂ) {0}ᶜ, F ζ = 0) : F 0 = 0 := by
  have h1 : Filter.Tendsto F (nhdsWithin 0 {0}ᶜ) (nhds (F 0)) :=
    hF.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Filter.Tendsto F (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
    tendsto_const_nhds.congr' (hev.mono fun ζ hζ => hζ.symm)
  exact tendsto_nhds_unique h1 h2

lemma OMA.dslope_mul (x : ℂ → ℂ) (hx0 : x 0 = 0) (ζ : ℂ) : x ζ = ζ * dslope x 0 ζ := by
  have h := sub_smul_dslope_of_zero hx0 ζ
  simpa using h.symm

lemma OMA.no_section (x y z : ℂ → ℂ) (hx : AnalyticAt ℂ x 0) (hy : AnalyticAt ℂ y 0)
    (hz : AnalyticAt ℂ z 0) (hx0 : x 0 = 0) (hy0 : y 0 = 0) (hz0 : z 0 = 0)
    (h : ∀ᶠ ζ in nhds (0 : ℂ), x ζ ^ 2 + y ζ ^ 4 + z ζ ^ 4 + ζ ^ 3 = 0) : False := by
  obtain ⟨x1, hx1⟩ : ∃ x1, x1 = dslope x 0 := ⟨_, rfl⟩
  obtain ⟨y1, hy1⟩ : ∃ y1, y1 = dslope y 0 := ⟨_, rfl⟩
  obtain ⟨z1, hz1⟩ : ∃ z1, z1 = dslope z 0 := ⟨_, rfl⟩
  have ex : ∀ ζ, x ζ = ζ * x1 ζ := fun ζ => hx1 ▸ OMA.dslope_mul x hx0 ζ
  have ey : ∀ ζ, y ζ = ζ * y1 ζ := fun ζ => hy1 ▸ OMA.dslope_mul y hy0 ζ
  have ez : ∀ ζ, z ζ = ζ * z1 ζ := fun ζ => hz1 ▸ OMA.dslope_mul z hz0 ζ
  have cx1 : ContinuousAt x1 0 := hx1 ▸ continuousAt_dslope_same.2 hx.differentiableAt
  have cy1 : ContinuousAt y1 0 := hy1 ▸ continuousAt_dslope_same.2 hy.differentiableAt
  have cz1 : ContinuousAt z1 0 := hz1 ▸ continuousAt_dslope_same.2 hz.differentiableAt
  have hev : ∀ᶠ ζ in nhdsWithin (0 : ℂ) {0}ᶜ,
      x ζ ^ 2 + y ζ ^ 4 + z ζ ^ 4 + ζ ^ 3 = 0 ∧ ζ ≠ 0 :=
    (h.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  have hx10 : x1 0 = 0 := by
    have hk := OMA.eq_zero_of_punctured
      (fun ζ => x1 ζ ^ 2 + ζ ^ 2 * (y1 ζ ^ 4 + z1 ζ ^ 4) + ζ) (by fun_prop) ?_
    · simpa using hk
    · filter_upwards [hev] with ζ hζ
      obtain ⟨hζ, hne⟩ := hζ
      rw [ex, ey, ez] at hζ
      have h3 : ζ ^ 2 * (x1 ζ ^ 2 + ζ ^ 2 * (y1 ζ ^ 4 + z1 ζ ^ 4) + ζ) = 0 := by
        linear_combination hζ
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h4) hne
      · exact h4
  have dx1 : DifferentiableAt ℂ x1 0 := by
    obtain ⟨s, hs, hsa⟩ := Filter.eventually_iff_exists_mem.1 hx.eventually_analyticAt
    have hd : DifferentiableOn ℂ x s := fun w hw => (hsa w hw).differentiableAt.differentiableWithinAt
    have hd1 := (Complex.differentiableOn_dslope hs).2 hd
    rw [hx1]
    exact hd1.differentiableAt hs
  obtain ⟨x2, hx2⟩ : ∃ x2, x2 = dslope x1 0 := ⟨_, rfl⟩
  have ex1 : ∀ ζ, x1 ζ = ζ * x2 ζ := fun ζ => hx2 ▸ OMA.dslope_mul x1 hx10 ζ
  have cx2 : ContinuousAt x2 0 := hx2 ▸ continuousAt_dslope_same.2 dx1
  have hk := OMA.eq_zero_of_punctured
    (fun ζ => ζ * (x2 ζ ^ 2 + y1 ζ ^ 4 + z1 ζ ^ 4) + 1) (by fun_prop) ?_
  · simp at hk
  · filter_upwards [hev] with ζ hζ
    obtain ⟨hζ, hne⟩ := hζ
    rw [ex, ex1, ey, ez] at hζ
    have h3 : ζ ^ 3 * (ζ * (x2 ζ ^ 2 + y1 ζ ^ 4 + z1 ζ ^ 4) + 1) = 0 := by
      linear_combination hζ
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd (pow_eq_zero_iff three_ne_zero |>.1 h4) hne
    · exact h4

theorem OMA.solution : type_of% @OMA.S_mo_196114.main := by
  refine ⟨by simp [OMA.S_mo_196114.g], ?_, ?_, ?_, ?_⟩
  · ext v
    rw [OMA.fderiv_g_apply]
    simp
  · intro p _ hd
    have h0 := OMA.fderiv_g_apply p (Pi.single 0 1)
    have h1 := OMA.fderiv_g_apply p (Pi.single 1 1)
    have h2 := OMA.fderiv_g_apply p (Pi.single 2 1)
    have h3 := OMA.fderiv_g_apply p (Pi.single 3 1)
    rw [hd] at h0 h1 h2 h3
    simp at h0 h1 h2 h3
    funext i
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · simpa using h3
  · intro t
    refine ⟨fun _ => t, ?_, rfl⟩
    show fderiv ℂ OMA.S_mo_196114.g 0 _ = 0
    rw [OMA.fderiv_g_apply]
    simp
  · rintro ⟨f, hf, hf0, hev⟩
    have hpa : ∀ i : Fin 4, AnalyticAt ℂ (fun ζ => f ζ i) 0 := fun i =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) i).analyticAt (f 0)).comp hf
    refine OMA.no_section (fun ζ => f ζ 0) (fun ζ => f ζ 1) (fun ζ => f ζ 2)
      (hpa 0) (hpa 1) (hpa 2) (by simp [hf0]) (by simp [hf0]) (by simp [hf0]) ?_
    filter_upwards [hev] with ζ hζ
    obtain ⟨hg, hh⟩ := hζ
    simp only [OMA.S_mo_196114.g, OMA.S_mo_196114.h] at hg hh
    rw [hh] at hg
    exact hg
