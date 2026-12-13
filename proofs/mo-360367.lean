import OMAStatements.S_mo_360367

-- Source: https://mathoverflow.net/questions/360367
-- Credit: @yuanli19960805

namespace OMA.P_mo_360367
open OMA.S_mo_360367 Filter Topology Set
open scoped ContDiff
noncomputable section
variable {B E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem frame [TopologicalSpace B] [FiniteDimensional ℝ E]
    (M : Submodule ℝ (B → E)) (h : ∀ X ∈ M, Continuous X) (p : B) (k : ℕ) :
    FrameAt M p k ↔ ∀ᶠ y in 𝓝 p, Module.finrank ℝ (fiber M y) = k := by
  constructor
  · rintro ⟨V, _, hV⟩
    filter_upwards [hV] with y hy
    rw [← hy.2, finrank_span_eq_card hy.1, Fintype.card_fin]
  · intro hr
    let b := (Module.finBasis ℝ (fiber M p)).reindex (finCongr hr.self_of_nhds)
    have ex (i : Fin k) : ∃ X ∈ M, X p = (b i : E) := (b i).property
    choose V hV e using ex
    have ind : LinearIndependent ℝ (fun i => V i p) := by
      simp_rw [e]
      exact b.linearIndependent.map' (fiber M p).subtype
        (LinearMap.ker_eq_bot.mpr (fiber M p).injective_subtype)
    have hc : Continuous fun y i => V i y := continuous_pi fun i => h _ (hV i)
    refine ⟨V, hV, ?_⟩
    filter_upwards [hr, (hc.tendsto p).eventually ind.eventually] with y hy hi
    refine ⟨hi, Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨V i, hV i, rfl⟩
    · rw [finrank_span_eq_card hi, Fintype.card_fin, hy]

private theorem detect (M : Submodule ℝ (B → E)) (n : ℕ) (w : B → (Fin n → E) → ℝ) :
    (∀ X : Fin n → B → E, (∀ i, X i ∈ M) → ∀ p, w p (fun i => X i p) = 0) ↔
    (∀ p (v : Fin n → E), (∀ i, v i ∈ fiber M p) → w p v = 0) := by
  constructor
  · intro h p v hv
    have ex (i) : ∃ X ∈ M, X p = v i := hv i
    choose X hX e using ex
    rw [← funext e]
    exact h X hX p
  · exact fun h X hx p => h p _ fun i => ⟨X i, hx i, rfl⟩

private theorem here (W : Submodule ℝ P) : fiber (atZero W) 0 = W := by
  ext v
  constructor
  · rintro ⟨X, hx, rfl⟩
    exact hx.2
  · intro h
    exact ⟨fun _ => v, ⟨contDiff_const, h⟩, rfl⟩

private theorem bump (x : P) (hx : x ≠ 0) :
    ∃ f : P → ℝ, ContDiff ℝ ∞ f ∧ f 0 = 0 ∧ f x = 1 := by
  by_cases h : x.1 = 0
  · have h' : x.2 ≠ 0 := fun k => hx (Prod.ext h k)
    exact ⟨fun y => y.2 * x.2⁻¹, contDiff_snd.mul contDiff_const, zero_mul _,
      mul_inv_cancel₀ h'⟩
  · exact ⟨fun y => y.1 * x.1⁻¹, contDiff_fst.mul contDiff_const, zero_mul _,
      mul_inv_cancel₀ h⟩

private theorem away (W : Submodule ℝ P) {x : P} (hx : x ≠ 0) :
    fiber (atZero W) x = ⊤ := by
  obtain ⟨f, hf, h0, h1⟩ := bump x hx
  apply top_unique
  intro v _
  refine ⟨fun y => f y • v, ⟨hf.smul contDiff_const, ?_⟩, ?_⟩
  · simp [h0]
  · change f x • v = v
    simp [h1]

private theorem blind (W : Submodule ℝ P) (n : ℕ) (w : P → (Fin n → P) → ℝ)
    (hc : ∀ v, ContinuousAt (fun x => w x v) 0)
    (hw : ∀ᶠ x in 𝓝 (0 : P), ∀ v, (∀ i, v i ∈ fiber (atZero W) x) → w x v = 0) :
    ∀ v, w 0 v = 0 := by
  intro v
  have he : (fun x => w x v) =ᶠ[𝓝[≠] (0 : P)] fun _ => 0 := by
    filter_upwards [hw.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x h hx
    exact h v (fun i => by rw [away W (show x ≠ 0 from hx)]; exact Submodule.mem_top)
  exact tendsto_nhds_unique ((hc v).tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' he.symm)

private theorem noCurve : ¬ IntegralCurve (atZero horizontal) := by
  rintro ⟨c, hc, h⟩
  have hz : c =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
    filter_upwards [h] with t ht
    by_contra hn
    have hr := ht.2
    rw [away horizontal hn] at hr
    let L := fderiv ℝ c t
    have sur : Function.Surjective L := range_eq_univ.mp hr
    obtain ⟨a, ha⟩ := sur (1, 0)
    obtain ⟨b, hb⟩ := sur (0, 1)
    have he : b • L a = a • L b := by
      rw [← map_smul, ← map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
    rw [ha, hb] at he
    have ea : a = 0 := by simpa using (congrArg Prod.snd he).symm
    subst a
    have hbad := congrArg Prod.fst ha
    simp at hbad
  have hr := h.self_of_nhds.2
  rw [hc, here, hz.fderiv_eq, fderiv_fun_const] at hr
  have hm : ((1, 0) : P) ∈ horizontal := rfl
  obtain ⟨t, ht⟩ := (show ((1, 0) : P) ∈ range (0 : ℝ →L[ℝ] P) from hr.symm ▸ hm)
  have hbad := congrArg Prod.fst ht
  simp at hbad

private theorem inv0 : Involutive (atZero ⊥) := by
  intro X hX Y hY
  have hx : X 0 = 0 := hX.2
  have hy : Y 0 = 0 := hY.2
  exact ⟨hX.1.lieBracket_vectorField hY.1 (by simp), by simp [VectorField.lieBracket, hx, hy]⟩

private def A : P →L[ℝ] P :=
  (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
private def D : P →L[ℝ] P :=
  (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)

private theorem notInv : ¬ Involutive (atZero horizontal) := by
  intro h
  have bad := (h (fun _ => (1, 0)) ⟨contDiff_const, rfl⟩ D
    ⟨D.contDiff, by rw [map_zero]; exact horizontal.zero_mem⟩).2
  have b : (VectorField.lieBracket ℝ (fun _ => ((1, 0) : P)) D 0).2 = 0 := bad
  simp [VectorField.lieBracket, D] at b

private theorem commuteD {X Y : P → P} (hx : ContDiffAt ℝ ∞ X 0)
    (hy : ContDiffAt ℝ ∞ Y 0) (ex : X 0 = 0) (ey : Y 0 = 0)
    (h : VectorField.lieBracket ℝ X Y =ᶠ[𝓝 0] 0) (v : P) :
    fderiv ℝ X 0 (fderiv ℝ Y 0 v) = fderiv ℝ Y 0 (fderiv ℝ X 0 v) := by
  have dx := hx.differentiableAt (by simp)
  have dy := hy.differentiableAt (by simp)
  have ddx := (hx.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have ddy := (hy.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have eq : (fun p => fderiv ℝ X p (Y p)) =ᶠ[𝓝 0] fun p => fderiv ℝ Y p (X p) := by
    filter_upwards [h] with p hp
    exact (sub_eq_zero.mp hp).symm
  have he := eq.fderiv_eq (𝕜 := ℝ)
  rw [(ddx.hasFDerivAt.clm_apply dy.hasFDerivAt).fderiv,
      (ddy.hasFDerivAt.clm_apply dx.hasFDerivAt).fderiv, ex, ey] at he
  simpa using congrArg (fun T : P →L[ℝ] P => T v) he

private theorem noGens : ¬ CommutingGerms (atZero ⊥) := by
  rintro ⟨ι, X, hx, hc, gen⟩
  have hz (i : ι) : X i 0 = 0 := by
    have h := (hx i).2
    rwa [here, Submodule.mem_bot] at h
  let J := fun i => fderiv ℝ (X i) 0
  have pair (i j : ι) (v : P) : J i (J j v) = J j (J i v) :=
    commuteD (hx i).1 (hx j).1 (hz i) (hz j) (hc i j) v
  have rep (L : P →L[ℝ] P) : ∃ (s : Finset ι) (b : ι → ℝ),
      ∀ v, L v = ∑ i ∈ s, b i • (J i v) := by
    obtain ⟨s, a, ha, e⟩ := gen L ⟨L.contDiff, map_zero L⟩
    have da (i) (hi : i ∈ s) := (ha i hi).differentiableAt (by simp)
    have dx (i) := (hx i).1.differentiableAt (by simp)
    have de := e.fderiv_eq (𝕜 := ℝ)
    rw [L.fderiv, fderiv_fun_sum (A := fun i x => a i x • X i x)
      (fun i hi => (da i hi).smul (dx i))] at de
    refine ⟨s, fun i => a i 0, fun v => ?_⟩
    conv_lhs => rw [de, sum_apply]
    apply Finset.sum_congr rfl
    intro i hi
    rw [fderiv_fun_smul (da i hi) (dx i), hz]
    simp [J]
  have central (L : P →L[ℝ] P) (i : ι) (v : P) : L (J i v) = J i (L v) := by
    obtain ⟨s, b, h⟩ := rep L
    rw [h, h v, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, pair j i]
  have all (L K : P →L[ℝ] P) (v : P) : L (K v) = K (L v) := by
    obtain ⟨s, b, h⟩ := rep K
    rw [h, h, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, central]
  have absurd := congrArg Prod.snd (all A D (1, 0))
  simp [A, D] at absurd

private theorem pointModule (W : Submodule ℝ P) : SmoothModule (atZero W) :=
  ⟨fun _ h => h.1, fun a ha _ h => ⟨ha.smul h.1, W.smul_mem (a 0) h.2⟩⟩

private theorem sameFiber :
    ∃ N : Submodule ℝ (P → P), SmoothModule N ∧ N < atZero ⊥ ∧
      ∀ x, fiber N x = fiber (atZero ⊥) x := by
  let N : Submodule ℝ (P → P) :=
    { carrier := {X | X ∈ atZero ⊥ ∧ fderiv ℝ X 0 = 0}
      zero_mem' := ⟨(atZero ⊥).zero_mem, by simp⟩
      add_mem' := by
        intro X Y hx hy
        refine ⟨(atZero ⊥).add_mem hx.1 hy.1, ?_⟩
        rw [fderiv_add (hx.1.1.differentiable (by simp) 0) (hy.1.1.differentiable (by simp) 0),
          hx.2, hy.2, add_zero]
      smul_mem' := by
        intro c X hx
        refine ⟨(atZero ⊥).smul_mem c hx.1, ?_⟩
        rw [fderiv_const_smul (hx.1.1.differentiable (by simp) 0), hx.2, smul_zero] }
  have le : N ≤ atZero ⊥ := fun _ h => h.1
  have sm (f : P → ℝ) (hf : ContDiff ℝ ∞ f) (X : P → P) (h : X ∈ atZero ⊥)
      (hz : f 0 = 0 ∨ fderiv ℝ X 0 = 0) : (fun x => f x • X x) ∈ N := by
    refine ⟨(pointModule ⊥).2 f hf X h, ?_⟩
    have h0 : X 0 = 0 := h.2
    rw [fderiv_fun_smul (hf.differentiable (by simp) 0) (h.1.differentiable (by simp) 0)]
    rcases hz with hh | hh <;> simp [h0, hh]
  refine ⟨N, ⟨fun _ h => h.1.1, fun f hf X h => sm f hf X h.1 (.inr h.2)⟩, ⟨le, ?_⟩, ?_⟩
  · intro h
    have ha : (A : P → P) ∈ N := h ⟨A.contDiff, map_zero A⟩
    have hbad : fderiv ℝ A 0 = 0 := ha.2
    rw [A.fderiv] at hbad
    have hm := congrArg (fun T : P →L[ℝ] P => (T (1, 0)).1) hbad
    simp [A] at hm
  · intro x
    apply le_antisymm (Submodule.map_mono le)
    by_cases hx : x = 0
    · change fiber (atZero ⊥) x ≤ fiber N x
      rw [hx, here]
      exact bot_le
    · obtain ⟨f, hf, h0, h1⟩ := bump x hx
      rintro _ ⟨X, hX, rfl⟩
      exact ⟨_, sm f hf X hX (.inl h0), show f x • X x = X x by rw [h1, one_smul]⟩

end
end OMA.P_mo_360367

open OMA.P_mo_360367 in
theorem OMA.solution : type_of% @OMA.S_mo_360367.main := by
  exact ⟨fun _ _ _ _ _ _ => frame, fun _ _ _ _ => detect, sameFiber,
    fun W => ⟨pointModule W, here W, fun _ hx => away W hx, blind W⟩,
    inv0, noGens, notInv, noCurve⟩
