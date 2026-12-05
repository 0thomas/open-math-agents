import OMAStatements.S_mo_469886
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_469886.main) := by
  intro h
  have hX : OMA.S_mo_469886.IsStrongDeformationRetract
      (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) :=
    ⟨⟨fun p => p.2, continuous_snd⟩, fun x => rfl, fun x => Set.mem_univ _, fun t a _ => rfl⟩
  obtain ⟨D, hDc, hCD, -, hD⟩ := h 2 Set.univ hX {0} isCompact_singleton (Set.subset_univ _)
  obtain ⟨r, hr⟩ := hDc.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = |r| + 1 := ⟨_, rfl⟩
  have hRpos : 0 < R := by rw [hRdef]; positivity
  have hRr : r < R := by rw [hRdef]; linarith [le_abs_self r]
  obtain ⟨ψ, -⟩ : ∃ ψ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2), True :=
    ⟨Complex.orthonormalBasisOneI.repr, trivial⟩
  obtain ⟨c, hcdef⟩ : ∃ c : unitInterval → ℂ, ∀ t, c t =
      (R : ℂ) * Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) := ⟨_, fun _ => rfl⟩
  have hcont : Continuous c := by
    have : c = fun t : unitInterval =>
        (R : ℂ) * Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) := funext hcdef
    rw [this]; fun_prop
  have hc0 : c 0 = R := by rw [hcdef]; simp
  have hc1 : c 1 = R := by
    rw [hcdef]
    simp only [Set.Icc.coe_one, mul_one]
    push_cast
    rw [Complex.exp_two_pi_mul_I, mul_one]
  have hcn : ∀ t, ‖c t‖ = R := by
    intro t
    rw [hcdef, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hRpos.le]
  obtain ⟨γ, hγ⟩ : ∃ γ : Path (ψ (R : ℂ)) (ψ (R : ℂ)), ∀ t, γ t = ψ (c t) :=
    ⟨{ toFun := fun t => ψ (c t), continuous_toFun := ψ.continuous.comp hcont,
       source' := congrArg ψ hc0, target' := congrArg ψ hc1 }, fun _ => rfl⟩
  have hγD : ∀ t, γ t ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) \ D := by
    intro t
    refine ⟨Set.mem_univ _, fun hmem => ?_⟩
    have h1 := hr hmem
    rw [mem_closedBall_zero_iff, hγ, ψ.norm_map, hcn] at h1
    linarith
  obtain ⟨F, hF⟩ := hD _ γ hγD
  have hF0 : ∀ t, F (0, t) = ψ (c t) := fun t => (F.apply_zero t).trans (hγ t)
  have hF1 : ∀ t, F (1, t) = ψ (R : ℂ) := fun t => F.apply_one t
  have hFne : ∀ q, ψ.symm (F q) ≠ 0 := by
    intro q hq
    have h2 : F q = 0 := by simpa using hq
    exact (hF q).2 (by rw [h2]; rfl)
  have cov := Complex.isCoveringMap_exp
  obtain ⟨G, hG⟩ : ∃ G : C(unitInterval × unitInterval, {z : ℂ // z ≠ 0}),
      ∀ q, (G q : ℂ) = ψ.symm (F q) :=
    ⟨⟨fun q => ⟨ψ.symm (F q), hFne q⟩,
      (ψ.symm.continuous.comp (map_continuous F)).subtype_mk _⟩, fun _ => rfl⟩
  obtain ⟨γ₀, hγ₀⟩ : ∃ γ₀ : C(unitInterval, {z : ℂ // z ≠ 0}), ∀ t, γ₀ t = G (0, t) :=
    ⟨⟨fun t => G (0, t), G.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      fun _ => rfl⟩
  obtain ⟨γ₁, hγ₁⟩ : ∃ γ₁ : C(unitInterval, {z : ℂ // z ≠ 0}), ∀ t, γ₁ t = G (1, t) :=
    ⟨⟨fun t => G (1, t), G.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      fun _ => rfl⟩
  have hrel : γ₀.HomotopicRel γ₁ {0, 1} := by
    refine ⟨{ toFun := G, continuous_toFun := G.continuous,
              map_zero_left := fun t => (hγ₀ t).symm,
              map_one_left := fun t => (hγ₁ t).symm, prop' := ?_ }⟩
    intro t x hx
    show G (t, x) = γ₀ x
    rw [hγ₀]
    apply Subtype.ext
    rw [hG, hG, F.eq_fst t hx, F.eq_fst 0 hx]
  obtain ⟨e, hedef⟩ : ∃ e : ℂ, e = ((Real.log R : ℝ) : ℂ) := ⟨_, rfl⟩
  have hexp : Complex.exp e = (R : ℂ) := by
    rw [hedef, ← Complex.ofReal_exp, Real.exp_log hRpos]
  have h₀ : γ₀ 0 = (⟨Complex.exp e, Complex.exp_ne_zero e⟩ : {z : ℂ // z ≠ 0}) := by
    apply Subtype.ext
    rw [hγ₀, hG, hF0, ψ.symm_apply_apply, hc0]
    exact hexp.symm
  have h₁ : γ₁ 0 = (⟨Complex.exp e, Complex.exp_ne_zero e⟩ : {z : ℂ // z ≠ 0}) := by
    apply Subtype.ext
    rw [hγ₁, hG, hF1, ψ.symm_apply_apply]
    exact hexp.symm
  have key := cov.liftPath_apply_one_eq_of_homotopicRel hrel e h₀ h₁
  obtain ⟨Γ₀, hΓ₀⟩ : ∃ Γ₀ : C(unitInterval, ℂ), ∀ t, Γ₀ t =
      e + ((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I :=
    ⟨⟨fun t => e + ((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I, by fun_prop⟩, fun _ => rfl⟩
  have hL0 : Γ₀ = cov.liftPath γ₀ e h₀ := by
    refine (cov.eq_liftPath_iff' h₀).2 ⟨?_, ?_⟩
    · funext t
      apply Subtype.ext
      show Complex.exp (Γ₀ t) = ((γ₀ t : {z : ℂ // z ≠ 0}) : ℂ)
      rw [hγ₀, hG, hF0, ψ.symm_apply_apply, hcdef, hΓ₀, Complex.exp_add, hexp]
    · rw [hΓ₀]; simp
  have hL1 : ContinuousMap.const unitInterval e = cov.liftPath γ₁ e h₁ := by
    refine (cov.eq_liftPath_iff' h₁).2 ⟨?_, rfl⟩
    funext t
    apply Subtype.ext
    show Complex.exp e = ((γ₁ t : {z : ℂ // z ≠ 0}) : ℂ)
    rw [hγ₁, hG, hF1, ψ.symm_apply_apply]
    exact hexp
  rw [← hL0, ← hL1] at key
  have key2 : e + ((2 * Real.pi * ((1 : unitInterval) : ℝ) : ℝ) : ℂ) * Complex.I = e := by
    rw [← hΓ₀]; exact key
  have h3 := congrArg Complex.im key2
  simp [Real.pi_ne_zero] at h3
