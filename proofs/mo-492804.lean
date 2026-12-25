import OMAStatements.S_mo_492804
import Mathlib

open scoped ContDiff
open OMA.S_mo_492804

namespace OMA_Helpers

section fwd
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (φ : Smooth n →ₐ[ℝ] (H →L[ℂ] H))

lemma sq_inner (hsa : ∀ a, IsSelfAdjoint (φ a)) (f g : Smooth n) (v : H) :
    inner ℂ (φ (f * (g * f)) v) v = inner ℂ (φ g (φ f v)) (φ f v) := by
  rw [map_mul, map_mul]
  exact (hsa f).isSymmetric (φ g (φ f v)) v

lemma pos (hsa : ∀ a, IsSelfAdjoint (φ a)) (f : Smooth n) (hf : ∀ x, 0 ≤ f.1 x) (v : H) :
    0 ≤ (inner ℂ (φ f v) v).re := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hv : 0 < ‖v‖ ^ 2 + 1 := by positivity
  set δ := ε / (‖v‖ ^ 2 + 1) with hδ
  have hδ0 : 0 < δ := div_pos hε hv
  have hfs : ContDiff ℝ ∞ f.1 := f.2
  let s : Smooth n := ⟨fun x => √(f.1 x + δ),
    (hfs.add contDiff_const).sqrt fun x => by have := hf x; positivity⟩
  have hs : s * (1 * s) = f + algebraMap ℝ (Smooth n) δ := by
    rw [one_mul]
    refine Subtype.ext (funext fun x => ?_)
    change √(f.1 x + δ) * √(f.1 x + δ) = f.1 x + δ
    exact Real.mul_self_sqrt (by have := hf x; positivity)
  have h1 := sq_inner φ hsa s 1 v
  rw [hs, map_add, map_one, AlgHom.commutes, Algebra.algebraMap_eq_smul_one] at h1
  have h2 : (inner ℂ (φ f v) v).re + δ * ‖v‖ ^ 2 = ‖φ s v‖ ^ 2 := by
    have h3 := congrArg Complex.re h1
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, inner_add_left, Complex.add_re] at h3
    rw [← Complex.coe_smul, inner_smul_left, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K] at h3
    simpa [← Complex.ofReal_pow] using h3
  have h4 : δ * ‖v‖ ^ 2 ≤ ε := by
    rw [hδ, div_mul_eq_mul_div, div_le_iff₀ hv]
    nlinarith
  nlinarith [sq_nonneg ‖φ s v‖]

noncomputable def chi (n : ℕ) (R : ℝ) : Smooth n :=
  ⟨fun x => Real.smoothTransition (‖x‖ ^ 2 - R),
    Real.smoothTransition.contDiff.comp ((contDiff_norm_sq ℝ).sub contDiff_const)⟩

lemma chi_ker (hsa : ∀ a, IsSelfAdjoint (φ a)) : ∃ R, φ (chi n R) = 0 := by
  have hq : ContDiff ℝ ∞ (fun x : Space n => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  let q : Smooth n := ⟨fun x => ‖x‖ ^ 2, hq⟩
  refine ⟨‖φ q‖ + 1, ContinuousLinearMap.ext fun v => ?_⟩
  set R := ‖φ q‖ + 1 with hR
  have h := pos φ hsa (chi n R * ((q - algebraMap ℝ (Smooth n) R) * chi n R)) (fun x => by
    change 0 ≤ Real.smoothTransition (‖x‖ ^ 2 - R) *
      ((‖x‖ ^ 2 - R) * Real.smoothTransition (‖x‖ ^ 2 - R))
    rcases le_total (‖x‖ ^ 2 - R) 0 with h | h
    · simp [Real.smoothTransition.zero_of_nonpos h]
    · have := Real.smoothTransition.nonneg (‖x‖ ^ 2 - R)
      positivity) v
  rw [sq_inner φ hsa] at h
  set w := φ (chi n R) v
  rw [map_sub, AlgHom.commutes, Algebra.algebraMap_eq_smul_one] at h
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, inner_sub_left, Complex.sub_re] at h
  rw [← Complex.coe_smul, inner_smul_left, inner_self_eq_norm_sq_to_K] at h
  have h1 : (inner ℂ (φ q w) w).re ≤ ‖φ q‖ * ‖w‖ * ‖w‖ :=
    (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((φ q).le_opNorm w) (norm_nonneg _)))
  have h2 : 0 ≤ (inner ℂ (φ q w) w).re - R * ‖w‖ ^ 2 := by
    simpa [← Complex.ofReal_pow] using h
  have h3 : ‖w‖ = 0 := by
    rw [hR] at h2
    nlinarith [norm_nonneg w, sq_nonneg ‖w‖]
  simpa using h3

lemma fwd (hsa : ∀ a, IsSelfAdjoint (φ a)) (I : Ideal (Smooth n)) (hI : ∀ f, f ∈ I ↔ φ f = 0) :
    ∃ K : Set (Space n), IsCompact K ∧ I = vanishing K := by
  obtain ⟨R, hR⟩ := chi_ker φ hsa
  have hcont : ∀ f : Smooth n, Continuous f.1 := fun f => ContDiff.continuous (𝕜 := ℝ) (n := ∞) f.2
  have hB : ∀ S, IsCompact {x : Space n | ‖x‖ ^ 2 ≤ S} := fun S => by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le (by fun_prop) continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : Space n)) (r := S + 1)).subset fun x hx => ?_
    have hx' : ‖x‖ ^ 2 ≤ S := hx
    rw [mem_closedBall_zero_iff]
    nlinarith [sq_nonneg (‖x‖ - 1)]
  refine ⟨{x | ∀ f ∈ I, f.1 x = 0}, ?_, le_antisymm (fun f hf x hx => hx f hf) fun f hf => ?_⟩
  · refine (hB R).of_isClosed_subset ?_ fun x hx => ?_
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun f => isClosed_iInter fun _ =>
        isClosed_eq (hcont f) continuous_const
    · by_contra h
      have h' : R < ‖x‖ ^ 2 := not_le.mp h
      exact (Real.smoothTransition.pos_of_pos (sub_pos.mpr h')).ne' (hx _ ((hI _).2 hR))
  · rw [hI]
    refine ContinuousLinearMap.ext fun v => ?_
    have key : ∀ δ > 0, ‖φ f v‖ ^ 2 ≤ δ * ‖v‖ ^ 2 := fun δ hδ => by
      have hC : IsCompact ({x : Space n | ‖x‖ ^ 2 ≤ R + 1} ∩ {x | δ ≤ f.1 x ^ 2}) :=
        (hB _).inter_right (isClosed_le continuous_const ((hcont f).pow 2))
      obtain ⟨g, hgI, hg0, hg⟩ : ∃ g ∈ I, (∀ x, 0 ≤ g.1 x) ∧
          ∀ x ∈ ({x : Space n | ‖x‖ ^ 2 ≤ R + 1} ∩ {x | δ ≤ f.1 x ^ 2}), 0 < g.1 x := by
        refine hC.induction_on (p := fun s => ∃ g ∈ I, (∀ x, 0 ≤ g.1 x) ∧ ∀ x ∈ s, 0 < g.1 x)
          ⟨0, I.zero_mem, fun x => le_rfl, by simp⟩ ?_ ?_ ?_
        · rintro s t hst ⟨g, h1, h2, h3⟩
          exact ⟨g, h1, h2, fun x hx => h3 x (hst hx)⟩
        · rintro s t ⟨g, h1, h2, h3⟩ ⟨g', h1', h2', h3'⟩
          refine ⟨g + g', I.add_mem h1 h1', fun x => add_nonneg (h2 x) (h2' x), ?_⟩
          rintro x (hx | hx)
          · exact add_pos_of_pos_of_nonneg (h3 x hx) (h2' x)
          · exact add_pos_of_nonneg_of_pos (h2 x) (h3' x hx)
        · intro x hx
          have : ¬ ∀ g ∈ I, g.1 x = 0 := fun h => by
            have h1 : f.1 x = 0 := hf x h
            have h2 : δ ≤ f.1 x ^ 2 := hx.2
            rw [h1] at h2
            norm_num at h2
            linarith
          push Not at this
          obtain ⟨g, hgI, hgx⟩ := this
          exact ⟨{y | 0 < (g * g).1 y}, mem_nhdsWithin_of_mem_nhds
            ((isOpen_lt continuous_const (hcont (g * g))).mem_nhds (mul_self_pos.mpr hgx)),
            g * g, I.mul_mem_left _ hgI, fun y => mul_self_nonneg (g.1 y), fun y hy => hy⟩
      obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn (f := fun x => f.1 x ^ 2 / g.1 x)
        (((hcont f).pow 2).continuousOn.div (hcont g).continuousOn fun x hx => (hg x hx).ne')
      have hp := pos φ hsa (algebraMap ℝ (Smooth n) δ + algebraMap ℝ (Smooth n) (max M 0) * g
          + f * f * chi n R - f * (1 * f)) (fun x => by
        change 0 ≤ δ + max M 0 * g.1 x + f.1 x * f.1 x * Real.smoothTransition (‖x‖ ^ 2 - R)
          - f.1 x * (1 * f.1 x)
        have a1 := Real.smoothTransition.nonneg (‖x‖ ^ 2 - R)
        have a2 : 0 ≤ max M 0 * g.1 x := mul_nonneg (le_max_right _ _) (hg0 x)
        have a3 := mul_nonneg (mul_self_nonneg (f.1 x)) a1
        by_cases h1 : ‖x‖ ^ 2 ≤ R + 1
        · by_cases h2 : δ ≤ f.1 x ^ 2
          · have h3 := (le_abs_self _).trans (hM x ⟨h1, h2⟩)
            have h4 := hg x ⟨h1, h2⟩
            rw [div_le_iff₀ h4] at h3
            have h5 := mul_le_mul_of_nonneg_right (le_max_left M 0) h4.le
            nlinarith
          · nlinarith
        · rw [Real.smoothTransition.one_of_one_le (by linarith)]
          linarith) v
      rw [map_sub, map_add, map_add, map_mul, map_mul, hR, (hI g).1 hgI, mul_zero, mul_zero,
        add_zero, add_zero, ContinuousLinearMap.sub_apply, inner_sub_left, sq_inner φ hsa, map_one,
        ContinuousLinearMap.one_apply, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, ← Complex.coe_smul,
        inner_smul_left, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hp
      have : 0 ≤ δ * ‖v‖ ^ 2 - ‖φ f v‖ ^ 2 := by
        simpa [← Complex.ofReal_pow] using hp
      linarith
    have h0 : ‖φ f v‖ ^ 2 ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hv : 0 < ‖v‖ ^ 2 + 1 := by positivity
      refine (key _ (div_pos hε hv)).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ hv]
      nlinarith
    have : ‖φ f v‖ = 0 := by nlinarith [norm_nonneg (φ f v)]
    simpa using this
end fwd

section bwd
variable {n : ℕ} (K : Set (Space n)) (hK : IsCompact K)

noncomputable abbrev L2 := lp (fun _ : K => ℂ) 2

include hK in
lemma bdd (f : Smooth n) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ i : K, ‖((f.1 i : ℂ) • ContinuousLinearMap.id ℂ ℂ)‖ ≤ C := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (ContDiff.continuous (𝕜 := ℝ) (n := ∞) f.2).continuousOn
  refine ⟨max M 0, le_max_right _ _, fun i => ?_⟩
  rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Complex.norm_real]
  exact (hM i i.2).trans (le_max_left _ _)

noncomputable def T (f : Smooth n) : L2 K →L[ℂ] L2 K :=
  lp.mapCLM 2 (fun i : K => (f.1 i : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    (bdd K hK f).choose_spec.1 (bdd K hK f).choose_spec.2

lemma T_apply (f : Smooth n) (v : L2 K) (i : K) : T K hK f v i = (f.1 i : ℂ) * v i := by
  simp [T]

noncomputable def rep : Smooth n →ₐ[ℝ] (L2 K →L[ℂ] L2 K) where
  toFun := T K hK
  map_one' := by
    ext v i
    rw [T_apply]
    change ((1 : ℝ) : ℂ) * v i = v i
    simp
  map_mul' f g := by
    ext v i
    change _ = T K hK f (T K hK g v) i
    rw [T_apply, T_apply, T_apply]
    change ((f.1 i * g.1 i : ℝ) : ℂ) * v i = _
    push_cast; ring
  map_zero' := by
    ext v i
    rw [T_apply]
    change ((0 : ℝ) : ℂ) * v i = 0
    simp
  map_add' f g := by
    ext v i
    change _ = T K hK f v i + T K hK g v i
    rw [T_apply, T_apply, T_apply]
    change ((f.1 i + g.1 i : ℝ) : ℂ) * v i = _
    push_cast; ring
  commutes' c := by
    ext v i
    rw [T_apply, Algebra.algebraMap_eq_smul_one (A := L2 K →L[ℂ] L2 K)]
    change (c : ℂ) * v i = c • v i
    simp

lemma rep_sa (f : Smooth n) : IsSelfAdjoint (rep K hK f) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro v w
  change inner ℂ (T K hK f v) w = inner ℂ v (T K hK f w)
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun i => ?_
  rw [T_apply, T_apply]
  simp
  ring

lemma rep_ker (f : Smooth n) : rep K hK f = 0 ↔ f ∈ vanishing K := by
  classical
  constructor
  · intro h x hx
    have h1 := T_apply K hK f (lp.single 2 ⟨x, hx⟩ 1) ⟨x, hx⟩
    have h2 : T K hK f = 0 := h
    rw [h2, lp.single_apply_self] at h1
    have h3 : (0 : ℂ) = (f.1 x : ℂ) * 1 := h1
    rw [mul_one] at h3
    exact_mod_cast h3.symm
  · intro h
    ext v i
    change T K hK f v i = 0
    rw [T_apply, h i i.2]
    simp

end bwd

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_492804.main := by
  intro n I
  constructor
  · rintro ⟨H, _, _, _, π, hsa, hinj⟩
    refine fwd (π.comp (Ideal.Quotient.mkₐ ℝ I)) (fun a => hsa _) I fun f => ?_
    change _ ↔ π (Ideal.Quotient.mk I f) = 0
    rw [map_eq_zero_iff π hinj, Ideal.Quotient.eq_zero_iff_mem]
  · rintro ⟨K, hK, rfl⟩
    refine ⟨L2 K, inferInstance, inferInstance, inferInstance,
      Ideal.Quotient.liftₐ (vanishing K) (rep K hK) fun f hf => (rep_ker K hK f).2 hf, ?_, ?_⟩
    · intro a
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact rep_sa K hK f
    · rw [injective_iff_map_eq_zero]
      intro a ha
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact Ideal.Quotient.eq_zero_iff_mem.2 ((rep_ker K hK f).1 ha)
