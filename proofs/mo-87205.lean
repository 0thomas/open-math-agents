import OMAStatements.S_mo_87205
import Mathlib
namespace OMA_H_O
open OMA.S_mo_87205

lemma par (a b p F : Fin 3 → ℝ) (haa : ∑ i, a i * a i = 1) (hab : ∑ i, a i * b i = 0)
    (hbb : ∑ i, b i * b i = 1) (h1 : ∑ i, a i * p i = 0) (h2 : ∑ i, b i * p i = 0)
    (h3 : ∑ i, F i * a i = 0) (h4 : ∑ i, F i * b i = 0) :
    p 1 * F 2 - p 2 * F 1 = 0 ∧ p 2 * F 0 - p 0 * F 2 = 0 ∧ p 0 * F 1 - p 1 * F 0 = 0 := by
  simp only [Fin.sum_univ_three] at *
  obtain ⟨x, hx⟩ : ∃ x, x = p 1 * F 2 - p 2 * F 1 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ x, x = p 2 * F 0 - p 0 * F 2 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ x, x = p 0 * F 1 - p 1 * F 0 := ⟨_, rfl⟩
  have key : ∀ c : Fin 3 → ℝ, c 0 * p 0 + c 1 * p 1 + c 2 * p 2 = 0 →
      F 0 * c 0 + F 1 * c 1 + F 2 * c 2 = 0 →
      y * c 2 = z * c 1 ∧ z * c 0 = x * c 2 ∧ x * c 1 = y * c 0 := by
    intro c u v
    subst hx hy hz
    refine ⟨?_, ?_, ?_⟩
    · linear_combination F 0 * u - p 0 * v
    · linear_combination F 1 * u - p 1 * v
    · linear_combination F 2 * u - p 2 * v
  obtain ⟨a1, a2, a3⟩ := key a h1 h3
  obtain ⟨b1, b2, b3⟩ := key b h2 h4
  rw [← hx, ← hy, ← hz]
  have ex : x = (x * a 0 + y * a 1 + z * a 2) * a 0 := by
    linear_combination (-x) * haa + a 1 * a3 - a 2 * a2
  have ey : y = (x * a 0 + y * a 1 + z * a 2) * a 1 := by
    linear_combination (-y) * haa - a 0 * a3 + a 2 * a1
  have ez : z = (x * a 0 + y * a 1 + z * a 2) * a 2 := by
    linear_combination (-z) * haa + a 0 * a2 - a 1 * a1
  have mb : x * b 0 + y * b 1 + z * b 2 = 0 := by
    linear_combination b 0 * ex + b 1 * ey + b 2 * ez + (x * a 0 + y * a 1 + z * a 2) * hab
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-x) * hbb + b 1 * b3 - b 2 * b2 + b 0 * mb
  · linear_combination (-y) * hbb - b 0 * b3 + b 2 * b1 + b 1 * mb
  · linear_combination (-z) * hbb + b 0 * b2 - b 1 * b1 + b 2 * mb

abbrev E := Fin 2 → ℝ
noncomputable def D (v : E) (g : E → ℝ) (x : E) : ℝ := fderiv ℝ g x v

lemma D_smooth (v : E) (g : E → ℝ) (n : ℕ) (h : ContDiff ℝ (n+1 : ℕ) g) : ContDiff ℝ n (D v g) :=
  (h.fderiv_right (m := n) (by norm_cast)).clm_apply contDiff_const

lemma D_comm (v w : E) (g : E → ℝ) (h : ContDiff ℝ 2 g) (x : E) : D v (D w g) x = D w (D v g) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    ((h.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  have e : ∀ u t : E, D u (D t g) x = fderiv ℝ (fderiv ℝ g) x u t := by
    intro u t
    unfold D
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [e, e]
  exact (h.contDiffAt.isSymmSndFDerivAt (by simp)) v w

lemma D_sum (v : E) (g h : Fin 3 → E → ℝ) (hg : ∀ i, Differentiable ℝ (g i))
    (hh : ∀ i, Differentiable ℝ (h i)) (x : E) :
    D v (fun y => ∑ i, g i y * h i y) x = ∑ i, (D v (g i) x * h i x + g i x * D v (h i) x) := by
  unfold D
  rw [show fderiv ℝ (fun y => ∑ i, g i y * h i y) x = ∑ i, fderiv ℝ (fun y => g i y * h i y) x from fderiv_fun_sum (fun i _ => (hg i x).mul (hh i x))]
  simp only [ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_fun_mul (hg i x) (hh i x)]
  simp; ring

lemma sec (g : ℝ → ℝ) (hc : Continuous g) (hm : ∀ t, g t ≤ g 0) : deriv (deriv g) 0 ≤ 0 := by
  by_contra h
  push_neg at h
  have hM : IsLocalMax g 0 := Filter.Eventually.of_forall hm
  have h2 := isLocalMin_of_deriv_deriv_pos h hM.deriv_eq_zero hc.continuousAt
  have h3 : g =ᶠ[nhds 0] fun _ => g 0 := h2.mono fun t ht => le_antisymm (hm t) ht
  have h4 := h3.deriv.deriv_eq
  simp at h4
  linarith

lemma sum2 (m : ℕ) (g : ℕ → ℝ) : ∑ k : Fin (2*m), g k = ∑ j : Fin m, (g (2*j) + g (2*j+1)) := by
  rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range (fun j => g (2*j) + g (2*j+1))]
  induction m with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih, show 2*(n+1) = 2*n+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]; ring

lemma torus_d (m : ℕ) (r θ v : Fin m → ℝ) (k : Fin (2*m)) :
    fderiv ℝ (flatTorusEmbed m r) θ v k =
    if k.1 % 2 = 0 then r ⟨k.1/2, by omega⟩ * (-Real.sin (θ ⟨k.1/2, by omega⟩) * v ⟨k.1/2, by omega⟩)
    else r ⟨k.1/2, by omega⟩ * (Real.cos (θ ⟨k.1/2, by omega⟩) * v ⟨k.1/2, by omega⟩) := by
  have hd : DifferentiableAt ℝ (flatTorusEmbed m r) θ := by
    rw [differentiableAt_pi]; intro k; unfold flatTorusEmbed; split_ifs <;> fun_prop
  have h := (hasFDerivAt_pi'.1 hd.hasFDerivAt k).fderiv
  have h' := congrArg (fun T => T v) h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at h'
  rw [← h']
  have hp := fun j : Fin m => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).hasFDerivAt (x := θ)
  unfold flatTorusEmbed
  split_ifs
  · have := ((hp ⟨k.1/2, by omega⟩).cos.const_mul (r ⟨k.1/2, by omega⟩)).fderiv
    have e := congrArg (fun T => T v) this
    first
    | exact e.trans rfl
    | simpa using e
  · have := ((hp ⟨k.1/2, by omega⟩).sin.const_mul (r ⟨k.1/2, by omega⟩)).fderiv
    have e := congrArg (fun T => T v) this
    first
    | exact e.trans rfl
    | simpa using e
end OMA_H_O
open OMA.S_mo_87205 OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_87205.main := by
  refine ⟨fun m hm => ⟨?_, fun r hr => ⟨?_, ?_, ?_⟩⟩, ?_⟩
  · have : 2 * m + 1 ≤ m * (3*m+11)/2 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]; nlinarith
    omega
  · rw [contDiff_pi]; intro k; unfold flatTorusEmbed; split_ifs <;> fun_prop
  · intro θ φ
    constructor
    · intro h j
      have h0 := congrFun h ⟨2*j.1, by omega⟩
      have h1 := congrFun h ⟨2*j.1+1, by omega⟩
      have e : (2*j.1+1)/2 = j.1 := by omega
      simp [flatTorusEmbed, e, Nat.add_mod, (hr j).ne'] at h0 h1
      have := Real.Angle.cos_sin_inj h0 h1
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 this
      exact ⟨k, hk⟩
    · intro h
      have hθ : ∀ j, Real.cos (θ j) = Real.cos (φ j) ∧ Real.sin (θ j) = Real.sin (φ j) := by
        intro j
        obtain ⟨k, hk⟩ := h j
        have : θ j = φ j + k * (2 * Real.pi) := by linarith
        rw [this]; exact ⟨Real.cos_add_int_mul_two_pi _ _, Real.sin_add_int_mul_two_pi _ _⟩
      funext k
      simp only [flatTorusEmbed, (hθ _).1, (hθ _).2]
  · intro θ v w
    unfold dot
    simp only [torus_d]
    let g : ℕ → ℝ := fun k => if h : k/2 < m then (if k % 2 = 0 then r ⟨k/2,h⟩^2 * Real.sin (θ ⟨k/2,h⟩)^2 * v ⟨k/2,h⟩ * w ⟨k/2,h⟩ else r ⟨k/2,h⟩^2 * Real.cos (θ ⟨k/2,h⟩)^2 * v ⟨k/2,h⟩ * w ⟨k/2,h⟩) else 0
    trans ∑ k : Fin (2*m), g k
    · refine Finset.sum_congr rfl fun k _ => ?_
      have : k.1/2 < m := by omega
      simp only [g, this, dif_pos]
      split_ifs <;> ring
    · rw [sum2]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e : (2*j.1+1)/2 = j.1 := by omega
      have e' : (2*j.1+1)%2 = 1 := by omega
      simp [g, e, e']
      linear_combination (r j^2 * v j * w j) * Real.sin_sq_add_cos_sq (θ j)
  · intro f hf hper hiso
    let F : Fin 3 → E → ℝ := fun i x => f x i
    have hF : ∀ i, ContDiff ℝ 3 (F i) := fun i => contDiff_pi.1 hf i
    have hDf : ∀ x v i, fderiv ℝ f x v i = D v (F i) x := by
      intro x v i
      have h := (hasFDerivAt_pi'.1 (hf.differentiable (by norm_num) x).hasFDerivAt i).fderiv
      exact (congrArg (fun T => T v) h).symm
    have hD1 : ∀ v i, ContDiff ℝ 2 (D v (F i)) := fun v i => D_smooth v _ 2 (hF i)
    have hD2 : ∀ u v i, ContDiff ℝ 1 (D u (D v (F i))) := fun u v i => D_smooth u _ 1 (hD1 v i)
    have d0 : ∀ i, Differentiable ℝ (F i) := fun i => (hF i).differentiable (by norm_num)
    have d1 : ∀ v i, Differentiable ℝ (D v (F i)) := fun v i => (hD1 v i).differentiable (by norm_num)
    have d2 : ∀ u v i, Differentiable ℝ (D u (D v (F i))) := fun u v i => (hD2 u v i).differentiable (by norm_num)
    have i0 : ∀ v w x, ∑ i, D v (F i) x * D w (F i) x = dot v w := by
      intro v w x; rw [← hiso x v w]; simp only [dot, hDf]
    have c1 : ∀ u v i x, D u (D v (F i)) x = D v (D u (F i)) x :=
      fun u v i x => D_comm u v _ ((hF i).of_le (by norm_num)) x
    have i1 : ∀ u v w x, ∑ i, D u (D v (F i)) x * D w (F i) x + ∑ i, D v (F i) x * D u (D w (F i)) x = 0 := by
      intro u v w x
      rw [← Finset.sum_add_distrib, ← D_sum u _ _ (d1 v) (d1 w) x, funext (i0 v w)]
      simp [D]
    have i2 : ∀ u v w x, ∑ i, D w (F i) x * D u (D v (F i)) x = 0 := by
      intro u v w x
      have h1 := i1 u v w x
      have h2 := i1 v w u x
      have h3 := i1 w u v x
      simp only [c1 v u, c1 w v, c1 w u, Fin.sum_univ_three] at *
      linarith
    have i3 : ∀ t u v w x, ∑ i, D t (D w (F i)) x * D u (D v (F i)) x + ∑ i, D w (F i) x * D t (D u (D v (F i))) x = 0 := by
      intro t u v w x
      rw [← Finset.sum_add_distrib, ← D_sum t _ _ (d1 w) (d2 u v) x, funext (i2 u v w)]
      simp [D]
    let a : E := ![1,0]
    let b : E := ![0,1]
    have gauss : ∀ x, ∑ i, D b (D b (F i)) x * D a (D a (F i)) x = ∑ i, D a (D b (F i)) x * D a (D b (F i)) x := by
      intro x
      have h1 := i3 b a a b x
      have h2 := i3 a a b b x
      have h3 : ∀ i, D b (D a (D a (F i))) x = D a (D a (D b (F i))) x := by
        intro i
        rw [D_comm b a _ (hD1 a i) x, funext (c1 b a i)]
      simp only [h3] at h1
      linarith
    let N : E → ℝ := fun x => ∑ i, F i x * F i x
    have hNc : Continuous N := continuous_finset_sum _ fun i _ => (d0 i).continuous.mul (d0 i).continuous
    obtain ⟨x, hx⟩ : ∃ x, ∀ y, N y ≤ N x := by
      obtain ⟨x, -, hx⟩ := (isCompact_univ_pi (fun _ : Fin 2 => isCompact_Icc (a := (0:ℝ)) (b := 2*Real.pi))).exists_isMaxOn
        ⟨0, fun i _ => ⟨le_rfl, by positivity⟩⟩ hNc.continuousOn
      refine ⟨x, fun y => ?_⟩
      have hp : (0:ℝ) < 2*Real.pi := by positivity
      have h := hper y (fun i => -⌊y i / (2*Real.pi)⌋)
      have h' : N (fun i => y i + 2*Real.pi*((-⌊y i / (2*Real.pi)⌋ : ℤ):ℝ)) = N y := by
        simp only [N, F, h]
      rw [← h']
      apply hx
      intro i _
      have l1 := Int.floor_le (y i / (2*Real.pi))
      have l2 := Int.lt_floor_add_one (y i / (2*Real.pi))
      rw [le_div_iff₀ hp] at l1
      rw [div_lt_iff₀ hp] at l2
      constructor <;> push_cast <;> nlinarith
    have line : ∀ (g : E → ℝ) (v : E), Differentiable ℝ g → ∀ t : ℝ, HasDerivAt (fun t : ℝ => g (x + t • v)) (D v g (x + t • v)) t := by
      intro g v hg t
      have h1 : HasDerivAt (fun t : ℝ => x + t • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add x
      exact (hg _).hasFDerivAt.comp_hasDerivAt t h1
    have dN : Differentiable ℝ N := by
      have := d0
      show Differentiable ℝ (fun x => ∑ i, F i x * F i x)
      fun_prop
    have DN : ∀ v, D v N = fun y => 2 * ∑ i, F i y * D v (F i) y := by
      intro v; funext y
      rw [D_sum v _ _ d0 d0 y, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have first : ∀ v, ∑ i, F i x * D v (F i) x = 0 := by
      intro v
      have hM : IsLocalMax N x := Filter.Eventually.of_forall hx
      have h := congrFun (DN v) x
      simp only [D, hM.fderiv_eq_zero] at h
      simp at h
      simpa [D] using h
    have second : ∀ v, dot v v + ∑ i, F i x * D v (D v (F i)) x ≤ 0 := by
      intro v
      have h := sec (fun t : ℝ => N (x + t • v)) (hNc.comp (by fun_prop)) (fun t => by simpa using hx _)
      have dS : Differentiable ℝ (fun y => ∑ i, F i y * D v (F i) y) := by
        have := d0; have := d1 v
        fun_prop
      have e1 : deriv (fun t : ℝ => N (x + t • v)) = fun t => 2 * (fun y => ∑ i, F i y * D v (F i) y) (x + t • v) := by
        funext t; rw [(line N v dN t).deriv, DN v]
      rw [e1, ((line _ v dS 0).const_mul 2).deriv, D_sum v _ _ d0 (d1 v), Finset.sum_add_distrib] at h
      simp only [zero_smul, add_zero, i0] at h
      linarith
    have lin : ∀ (α β : ℝ) (g : E → ℝ) y, D (α • a + β • b) g y = α * D a g y + β * D b g y := by
      intro α β g y; simp [D]
    have quad : ∀ α β : ℝ, α^2+β^2 + (α^2 * ∑ i, F i x * D a (D a (F i)) x + 2*α*β* ∑ i, F i x * D a (D b (F i)) x + β^2 * ∑ i, F i x * D b (D b (F i)) x) ≤ 0 := by
      intro α β
      have h := second (α • a + β • b)
      have e : ∀ i, D (α • a + β • b) (D (α • a + β • b) (F i)) x = α^2 * D a (D a (F i)) x + 2*α*β*D a (D b (F i)) x + β^2 * D b (D b (F i)) x := by
        intro i
        rw [lin, c1 a, c1 b, lin, lin, c1 b a]; ring
      simp only [e] at h
      simp [dot, a, b, Fin.sum_univ_two, Fin.sum_univ_three] at h ⊢
      linarith
    have haa := i0 a a x
    have hab := i0 a b x
    have hbb := i0 b b x
    rw [show dot a a = 1 by simp [dot, a]] at haa
    rw [show dot a b = 0 by simp [dot, a, b]] at hab
    rw [show dot b b = 1 by simp [dot, b]] at hbb
    have P := fun u v => par (fun i => D a (F i) x) (fun i => D b (F i) x) (fun i => D u (D v (F i)) x) (fun i => F i x) haa hab hbb (i2 u v a x) (i2 u v b x) (first a) (first b)
    obtain ⟨p1, p2, p3⟩ := P a a
    obtain ⟨q1, q2, q3⟩ := P a b
    have G := gauss x
    simp only [Fin.sum_univ_three] at quad G p1 p2 p3 q1 q2 q3
    generalize D a (D a (F 0)) x = A0 at *
    generalize D a (D a (F 1)) x = A1 at *
    generalize D a (D a (F 2)) x = A2 at *
    generalize D a (D b (F 0)) x = B0 at *
    generalize D a (D b (F 1)) x = B1 at *
    generalize D a (D b (F 2)) x = B2 at *
    generalize D b (D b (F 0)) x = C0 at *
    generalize D b (D b (F 1)) x = C1 at *
    generalize D b (D b (F 2)) x = C2 at *
    generalize F 0 x = f0 at *
    generalize F 1 x = f1 at *
    generalize F 2 x = f2 at *
    have K : (f0*A0+f1*A1+f2*A2)*(f0*C0+f1*C1+f2*C2) = (f0*B0+f1*B1+f2*B2)^2 := by
      linear_combination (f0^2+f1^2+f2^2)*G - (C1*f2-C2*f1)*p1 - (C2*f0-C0*f2)*p2 - (C0*f1-C1*f0)*p3 + (B1*f2-B2*f1)*q1 + (B2*f0-B0*f2)*q2 + (B0*f1-B1*f0)*q3
    generalize f0*A0+f1*A1+f2*A2 = X at *
    generalize f0*B0+f1*B1+f2*B2 = Y at *
    generalize f0*C0+f1*C1+f2*C2 = Z at *
    have k1 := quad 1 0
    have k2 := quad (-Y) X
    have k3 : (-Y)^2*X+2*(-Y)*X*Y+X^2*Z = 0 := by linear_combination X*K
    have : X ≤ -1 := by linarith
    nlinarith [sq_nonneg Y]
