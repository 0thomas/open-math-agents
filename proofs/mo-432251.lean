import OMAStatements.S_mo_432251

/-!
The local inverse equation gives a polynomial differential equation on the disk.
Orders of vanishing rule out f = 1. Thus there is a holomorphic primitive g of
f'/(1-f), normalized by g(0) = 0. We obtain f = g f' and 1-f = exp(-g).
The resulting autonomous equation forces g' to be positive real whenever
g is real. This controls the direction of every crossing of the real axis.
-/

open Filter Metric Set OMA.S_mo_432251
open scoped Topology

noncomputable section

namespace Dilo432251

def A (z : ℂ) : ℂ := ∑' n : ℕ, z^n / ((n:ℂ)+1)

def B (z : ℂ) : ℂ := ∑' n : ℕ, z^(n+1) / ((n:ℂ)+1)

lemma series {u v : ℕ → ℂ → ℂ} (du : ∀ n z, HasDerivAt (u n) (v n z) z)
    (hu : ∀ n, u n 0 = 0) (hv : ∀ n z, ‖v n z‖ ≤ ‖z‖^n)
    {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    HasDerivAt (fun w => ∑' n, u n w) (∑' n, v n z) z := by
  apply hasDerivAt_tsum_of_isPreconnected
    (summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num))
    (isOpen_ball (x := (0:ℂ)) (ε := 1/2)) (convex_ball (0:ℂ) _).isPreconnected
    (fun n y _ => du n y) _ (mem_ball_self (by norm_num)) (by simp [hu])
    (mem_ball_zero_iff.mpr hz)
  intro n y hy
  exact (hv n y).trans (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hy).le n)

lemma li_deriv {z : ℂ} (hz : ‖z‖ < 1/2) : HasDerivAt li₂ (A z) z := by
  refine series (u := fun n x => x^(n+1) / ((n:ℂ)+1)^2) (v := fun n x => x^n / ((n:ℂ)+1))
    ?_ (by simp) ?_ hz
  · intro n x
    convert (hasDerivAt_pow (n+1) x).div_const (((n:ℂ)+1)^2) using 1
    push_cast
    have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp
  · intro n x
    rw [norm_div, norm_pow, ← Nat.cast_add_one, Complex.norm_natCast]
    exact div_le_self (by positivity) (by push_cast; simp)

lemma B_deriv {z : ℂ} (hz : ‖z‖ < 1/2) : HasDerivAt B (1-z)⁻¹ z := by
  rw [← tsum_geometric_of_norm_lt_one (show ‖z‖ < 1 by linarith)]
  refine series (u := fun n x => x^(n+1) / ((n:ℂ)+1)) (v := fun n x => x^n)
    ?_ (by simp) (by simp) hz
  intro n x
  convert (hasDerivAt_pow (n+1) x).div_const ((n:ℂ)+1) using 1
  push_cast
  have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp

lemma B_eq (z : ℂ) : B z = z * A z := by
  rw [A, ← tsum_mul_left]
  exact tsum_congr fun n => by rw [pow_succ', mul_div_assoc]

lemma inv_exists : ∃ (f : ℂ → ℂ) (R : ℝ), 0 < R ∧ InverseOn f R := by
  have ha : AnalyticAt ℂ li₂ 0 := by
    have d : DifferentiableOn ℂ li₂ (ball 0 (1/2)) :=
      fun z hz => (li_deriv (mem_ball_zero_iff.mp hz)).differentiableAt.differentiableWithinAt
    exact d.analyticOnNhd isOpen_ball _ (mem_ball_self (by norm_num))
  have hd : deriv li₂ 0 ≠ 0 := by
    rw [(li_deriv (z := 0) (by norm_num)).deriv]
    rw [A, tsum_eq_single 0]
    · simp
    · intro n hn
      simp [zero_pow hn]
  have h0 : li₂ 0 = 0 := by simp [li₂]
  let f := ha.hasStrictDerivAt.localInverse _ _ _ hd
  have hf : AnalyticAt ℂ f 0 := by
    simpa only [h0] using ha.analyticAt_localInverse hd
  obtain ⟨R,hR,HR⟩ := Metric.eventually_nhds_iff.mp hf.eventually_analyticAt
  refine ⟨f,R,hR,fun z hz => HR hz, ?_, ?_⟩
  · have h : f (li₂ 0) = 0 := (ha.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds
    rwa [h0] at h
  · simpa only [h0] using (ha.hasStrictDerivAt.eventually_right_inverse hd)

variable {f : ℂ → ℂ} {R : ℝ}

lemma near_zero (hr : 0 < R) (hf : InverseOn f R) :
    ∀ᶠ z in 𝓝 0, f z = B (f z) * deriv f z ∧
      HasDerivAt (B ∘ f) (deriv f z / (1 - f z)) z ∧ f z ≠ 1 := by
  have hc := (hf.1 0 (mem_ball_self hr)).continuousAt
  have he : (li₂ ∘ f) =ᶠ[𝓝 0] id := hf.2.2
  filter_upwards [he.eventuallyEq_nhds, ball_mem_nhds (0:ℂ) hr,
      hc.norm.eventually (gt_mem_nhds (show ‖f 0‖ < 1 / 2 by simp [hf.2.1]))]
      with z hz hR hsmall
  have d := (hf.1 z hR).differentiableAt.hasDerivAt
  have hl := (li_deriv hsmall).comp z d
  have e : A (f z) * deriv f z = 1 :=
    hl.unique ((hasDerivAt_id z).congr_of_eventuallyEq hz)
  refine ⟨?_, ?_, ?_⟩
  · rw [B_eq, mul_assoc, e, mul_one]
  · simpa only [div_eq_mul_inv, mul_comm] using (B_deriv hsmall).comp z d
  · rintro h
    change ‖f z‖ < (1:ℝ)/2 at hsmall
    norm_num [h] at hsmall

lemma ode (hr : 0 < R) (hf : InverseOn f R) :
    ∀ z ∈ ball (0:ℂ) R, deriv (deriv f) z * f z * (f z - 1) =
      (deriv f z)^2 * ((f z - 1) + deriv f z) := by
  have ha := hf.1
  have hd : AnalyticOnNhd ℂ (deriv f) (ball 0 R) := fun z hz => (ha z hz).deriv
  have h₁ : AnalyticOnNhd ℂ (fun z => deriv (deriv f) z * f z * (f z - 1)) (ball 0 R) :=
    fun z hz => (((hd z hz).deriv).mul (ha z hz)).mul ((ha z hz).sub analyticAt_const)
  have h₂ : AnalyticOnNhd ℂ (fun z => (deriv f z)^2 * ((f z - 1) + deriv f z)) (ball 0 R) :=
    fun z hz => ((hd z hz).pow 2).mul (((ha z hz).sub analyticAt_const).add (hd z hz))
  suffices EqOn (fun z => deriv (deriv f) z * f z * (f z - 1))
      (fun z => (deriv f z)^2 * ((f z - 1) + deriv f z)) (ball 0 R) from
    fun _ hz => this hz
  apply h₁.eqOn_of_preconnected_of_eventuallyEq h₂ (convex_ball (0:ℂ) R).isPreconnected
    (mem_ball_self hr)
  have h := near_zero hr hf
  have he : f =ᶠ[𝓝 0] fun z => B (f z) * deriv f z := h.mono (fun _ hz => hz.1)
  filter_upwards [he.eventuallyEq_nhds, h, ball_mem_nhds (0:ℂ) hr] with z hz hb hR
  have d := (hb.2.1.mul (hd z hR).differentiableAt.hasDerivAt).congr_of_eventuallyEq hz
  have e := d.deriv
  simp only [Function.comp_apply] at e
  have hz1 := sub_ne_zero.mpr (Ne.symm hb.2.2)
  field_simp at e
  linear_combination (deriv f z) * e + deriv (deriv f) z * (f z - 1) * hb.1

lemma finite (hr : 0 < R) (hf : InverseOn f R) {z : ℂ} (hz : z ∈ ball (0:ℂ) R) :
    analyticOrderAt (deriv f) z ≠ ⊤ := by
  have hd : AnalyticOnNhd ℂ (deriv f) (ball 0 R) := fun w hw => (hf.1 w hw).deriv
  apply hd.analyticOrderAt_ne_top_of_isPreconnected (convex_ball (0:ℂ) R).isPreconnected
    (mem_ball_self hr) hz
  have h := (hf.1 0 (mem_ball_self hr)).differentiableAt.hasDerivAt
  have he : (li₂ ∘ f) =ᶠ[𝓝 0] id := hf.2.2
  have e := ((li_deriv (show ‖f 0‖ < 1 / 2 by simp [hf.2.1])).comp 0 h).unique
    ((hasDerivAt_id _).congr_of_eventuallyEq he)
  have dn : deriv f 0 ≠ 0 := fun h0 => by simp [h0] at e
  rw [(hd 0 (mem_ball_self hr)).analyticOrderAt_eq_zero.mpr dn]
  simp

lemma omit_one (hr : 0 < R) (hf : InverseOn f R) {z : ℂ} (hz : z ∈ ball (0:ℂ) R) :
    f z ≠ 1 := by
  intro h
  have ha := hf.1 z hz
  have hd := ha.deriv
  have e := ode hr hf z hz
  have h0 : deriv f z = 0 := by
    rw [h] at e
    simpa [sq, eq_comm] using e
  let a := fun w => f w - 1
  have aa : AnalyticAt ℂ a z := ha.sub analyticAt_const
  have he : deriv (deriv f) * f * a =ᶠ[𝓝 z] (deriv f)^2 * (a + deriv f) :=
    (isOpen_ball.eventually_mem hz).mono (fun w hw => ode hr hf w hw)
  have ep := analyticOrderAt_congr he
  rw [analyticOrderAt_mul (hd.deriv.mul ha) aa, analyticOrderAt_mul hd.deriv ha,
    ha.analyticOrderAt_eq_zero.mpr (by simp [h]),
    analyticOrderAt_mul (hd.pow _) (aa.add hd), analyticOrderAt_pow hd] at ep
  have h1 := ha.analyticOrderAt_deriv_add_one
  rw [h] at h1
  have h2 := hd.analyticOrderAt_deriv_add_one
  simp only [h0, sub_zero] at h2
  have h3 : analyticOrderAt a z = analyticOrderAt (deriv f) z + 1 := h1.symm
  have eq : analyticOrderAt (a + deriv f) z = 0 := by
    apply ENat.add_right_injective_of_ne_top
      (show 2 • analyticOrderAt (deriv f) z ≠ ⊤ by
        rw [two_nsmul, ne_eq, ENat.add_eq_top]
        exact not_or.mpr ⟨finite hr hf hz, finite hr hf hz⟩)
    dsimp only
    rw [← ep, h3, two_nsmul, ← h2]
    ac_rfl
  exact ((aa.add hd).analyticOrderAt_eq_zero.mp eq) (by simp [a,h,h0])

structure Lift (f g : ℂ → ℂ) (R : ℝ) : Prop where
  analytic : AnalyticOnNhd ℂ g (ball 0 R)
  zero : g 0 = 0
  deriv_eq : ∀ z ∈ ball (0:ℂ) R, deriv g z = deriv f z / (1 - f z)
  prod : ∀ z ∈ ball (0:ℂ) R, f z = g z * deriv f z
  expo : ∀ z ∈ ball (0:ℂ) R, Complex.exp (g z) * (1 - f z) = 1

lemma lift (hr : 0 < R) (hf : InverseOn f R) : ∃ g, Lift f g R := by
  have hn (z) (hz : z ∈ ball (0:ℂ) R) : 1 - f z ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm (omit_one hr hf hz))
  have da : DifferentiableOn ℂ (fun z => deriv f z / (1 - f z)) (ball 0 R) :=
    fun z hz => (((hf.1 z hz).deriv.differentiableAt.div
      (differentiableAt_const (1:ℂ) |>.sub (hf.1 z hz).differentiableAt) (hn z hz))).differentiableWithinAt
  obtain ⟨g,g0,dg⟩ := da.isExactOn_ball.with_val_at 0 0
  have ag : AnalyticOnNhd ℂ g (ball 0 R) :=
    DifferentiableOn.analyticOnNhd (fun z hz =>
      (dg z hz).differentiableAt.differentiableWithinAt) isOpen_ball
  refine ⟨g,ag,g0,fun _ hz => (dg _ hz).deriv,?_,?_⟩
  · have near : g =ᶠ[𝓝 0] B ∘ f := by
      obtain ⟨r,hr',hh⟩ := Metric.eventually_nhds_iff.mp
        ((near_zero hr hf).and (ball_mem_nhds (0:ℂ) hr))
      have d (z) (hz : z ∈ ball (0:ℂ) r) := (hh hz).1.2.1
      have e (z) (hz : z ∈ ball (0:ℂ) r) := dg z (hh hz).2
      have h := isOpen_ball.eqOn_of_deriv_eq (convex_ball (0:ℂ) r).isPreconnected
        (f := g) (g := B ∘ f)
        (fun z hz => (e z hz).differentiableAt.differentiableWithinAt)
        (fun z hz => (d z hz).differentiableAt.differentiableWithinAt)
        (fun z hz => (e z hz).deriv.trans (d z hz).deriv.symm)
        (mem_ball_self hr') (by simp [g0,hf.2.1,B])
      exact Filter.eventually_of_mem (ball_mem_nhds (0:ℂ) hr') (fun z hz => h hz)
    have ap : AnalyticOnNhd ℂ (g * deriv f) (ball 0 R) :=
      fun z hz => (ag z hz).mul (hf.1 z hz).deriv
    have pe : f =ᶠ[𝓝 0] g * deriv f := by
      filter_upwards [near, near_zero hr hf] with z h e
      rw [Pi.mul_apply, h]
      exact e.1
    exact fun _ hz => hf.1.eqOn_of_preconnected_of_eventuallyEq ap
      (convex_ball (0:ℂ) R).isPreconnected (mem_ball_self hr) pe hz
  · let h := fun z => Complex.exp (g z) * (1 - f z)
    have dh (z) (hz : z ∈ ball (0:ℂ) R) : HasDerivAt h 0 z := by
      refine ((dg z hz).cexp.mul
        ((hf.1 z hz).differentiableAt.hasDerivAt.const_sub (1:ℂ))).congr_deriv ?_
      have h' := hn z hz
      field_simp
      ring
    have e := isOpen_ball.eqOn_of_deriv_eq (convex_ball (0:ℂ) R).isPreconnected
      (f := h) (g := fun _ => (1:ℂ))
      (fun z hz => (dh z hz).differentiableAt.differentiableWithinAt)
      (differentiableOn_const _)
      (fun z hz => (dh z hz).deriv.trans (hasDerivAt_const z _).deriv.symm)
      (mem_ball_self hr) (by simp [h,g0,hf.2.1])
    exact fun _ hz => e hz

variable {g : ℂ → ℂ}

lemma zero_order (hr : 0 < R) (hf : InverseOn f R) (hg : Lift f g R)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) R) (h : f z = 0) : g z = 0 ∧ deriv g z = 1 := by
  have af := hf.1 z hz
  have ag := hg.analytic z hz
  have he : f =ᶠ[𝓝 z] g * deriv f :=
    (isOpen_ball.eventually_mem hz).mono (fun w hw => hg.prod w hw)
  have ho := analyticOrderAt_congr he
  rw [analyticOrderAt_mul ag af.deriv] at ho
  have k := af.analyticOrderAt_deriv_add_one
  simp only [h, sub_zero] at k
  have e : analyticOrderAt g z = 1 := by
    apply ENat.add_right_injective_of_ne_top (finite hr hf hz)
    dsimp only
    rw [add_comm, ← ho, k]
  have gz : g z = 0 := ag.analyticOrderAt_ne_zero.mp (by simp [e])
  have t := ag.analyticOrderAt_deriv_add_one
  simp only [gz, sub_zero] at t
  change analyticOrderAt (deriv g) z + 1 = analyticOrderAt g z at t
  have dg : deriv g z ≠ 0 := ag.deriv.analyticOrderAt_eq_zero.mp <|
    ENat.add_left_injective_of_ne_top (show (1:ℕ∞) ≠ ⊤ by simp)
      (by dsimp only; rw [t,e,zero_add])
  have eq := (ag.differentiableAt.hasDerivAt.mul
    af.deriv.differentiableAt.hasDerivAt).congr_of_eventuallyEq he
  have ep := eq.deriv
  simp only [gz, zero_mul, add_zero] at ep
  have df : deriv f z ≠ 0 := by
    simpa [hg.deriv_eq z hz, h] using dg
  exact ⟨gz, mul_right_cancel₀ df (by rw [← ep, one_mul])⟩

lemma positive (hr : 0 < R) (hf : InverseOn f R) (hg : Lift f g R)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) R) (h : (g z).im = 0) :
    ∃ r : ℝ, 0 < r ∧ deriv g z = r := by
  by_cases gz : g z = 0
  · have fz : f z = 0 := by rw [hg.prod z hz,gz,zero_mul]
    exact ⟨1,one_pos,by simpa using (zero_order hr hf hg hz fz).2⟩
  let x := (g z).re
  have hx : (x:ℂ) = g z := by apply Complex.ext <;> simp [h,x]
  have nx : x ≠ 0 := by intro e; exact gz (by rw [← hx,e]; simp)
  have hn := sub_ne_zero.mpr (Ne.symm (omit_one hr hf hz))
  have p : 0 < (Real.exp x - 1) / x := by
    rcases lt_or_gt_of_ne nx with h' | h'
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr h')) h'
    · exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr h')) h'
  refine ⟨_,p,?_⟩
  rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_one,
      hx, hg.deriv_eq z hz]
  field_simp
  linear_combination - (hg.prod z hz) - (hg.expo z hz)

lemma ray {z : ℂ} (hz : z ∈ ball (0:ℂ) R) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (t:ℂ) * z ∈ ball (0:ℂ) R := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (mem_ball_zero_iff.mp hz)

lemma im_deriv {h : ℝ → ℂ} {t : ℝ} {a : ℂ} (dh : HasDerivAt h a t) :
    HasDerivAt (fun t => (h t).im) a.im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t dh

lemma ray_deriv (hg : Lift f g R) {z : ℂ} (hz : z ∈ ball (0:ℂ) R)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivAt (fun t : ℝ => g ((t:ℂ)*z)) (z * deriv g ((t:ℂ)*z)) t := by
  have d : HasDerivAt (fun t : ℝ => (t:ℂ) * z) z t := by
    simpa using (hasDerivAt_id' t).ofReal_comp.mul_const z
  exact (hg.analytic _ (ray hz ht)).differentiableAt.hasDerivAt.scomp t d

lemma sign_im (hr : 0 < R) (hf : InverseOn f R) (hg : Lift f g R)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) R) : 0 ≤ z.im * (g z).im := by
  by_cases h : z.im = 0
  · simp [h]
  let u := fun t : ℝ => z.im * (g ((t:ℂ)*z)).im
  let v := fun t : ℝ => z.im * (z * deriv g ((t:ℂ)*z)).im
  have d (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt u (v t) t :=
    (im_deriv (ray_deriv hg hz ht)).const_mul _
  have p (t) (ht : t ∈ Ico (0:ℝ) 1) (e : 0 = u t) : (0:ℝ) < v t := by
    have eq := (mul_eq_zero.mp e.symm).resolve_left h
    obtain ⟨r,hr',he⟩ := positive hr hf hg (ray hz (Ico_subset_Icc_self ht)) eq
    simp only [v,he,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
      zero_add,← mul_assoc,← sq]
    exact mul_pos (sq_pos_of_ne_zero h) hr'
  have k := image_le_of_deriv_right_lt_deriv_boundary' (f := fun _ => 0)
    (f' := fun _ => 0) (B := u) (B' := v) (a := 0) (b := 1)
    continuousOn_const (fun t _ => (hasDerivAt_const t _).hasDerivWithinAt)
    (by simp [u,hg.zero]) (fun t ht => (d t ht).continuousAt.continuousWithinAt)
    (fun t ht => (d t (Ico_subset_Icc_self ht)).hasDerivWithinAt) p (right_mem_Icc.mpr zero_le_one)
  simpa [u] using k

lemma sign_eq (hr : 0 < R) (hf : InverseOn f R) (hg : Lift f g R)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) R) : (g z).im = 0 ↔ z.im = 0 := by
  let w (t : ℝ) := z + (t:ℂ) * Complex.I
  have dw : HasDerivAt w Complex.I 0 := by
    simpa [w] using (((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const Complex.I).const_add z)
  have w0 : w 0 = z := by simp [w]
  have hw : w 0 ∈ ball (0:ℂ) R := w0.symm ▸ hz
  have d := (im_deriv dw).mul
    (im_deriv ((hg.analytic _ hw).differentiableAt.hasDerivAt.scomp 0 dw))
  have p (e : z.im * (g z).im = 0) : (g z).im + z.im * (deriv g z).re = 0 := by
    have m : IsLocalMin (fun t => (w t).im * (g (w t)).im) 0 := by
      filter_upwards [dw.continuousAt.eventually (isOpen_ball.eventually_mem hw)] with t ht
      change (w 0).im * (g (w 0)).im ≤ _
      rw [w0,e]
      exact sign_im hr hf hg ht
    simpa [Function.comp_def,w0] using m.hasDerivAt_eq_zero d
  constructor
  · intro h
    obtain ⟨r,hr',he⟩ := positive hr hf hg hz h
    have q := p (by simp [h])
    simpa [he,h,hr'.ne'] using q
  · intro h
    simpa [h] using p (by simp [h])

lemma only_zero (hr : 0 < R) (hf : InverseOn f R) (hg : Lift f g R)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) R) (h : f z = 0) : z = 0 := by
  have gz := (zero_order hr hf hg hz h).1
  have iz := (sign_eq hr hf hg hz).mp (by simp [gz])
  by_contra hn
  have rz : z.re ≠ 0 := fun h => hn (Complex.ext h iz)
  let u := fun t : ℝ => z.re * (g ((t:ℂ)*z)).re
  let v := fun t : ℝ => z.re * (z * deriv g ((t:ℂ)*z)).re
  have d (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt u (v t) t :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (ray_deriv hg hz ht)).const_mul _
  have p : StrictMonoOn u (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun t ht => (d t ht).continuousAt.continuousWithinAt)
    intro t ht
    have hc := interior_subset ht
    have ht' := ray hz hc
    obtain ⟨r,hr',he⟩ := positive hr hf hg ht'
      ((sign_eq hr hf hg ht').mpr (by simp [Complex.mul_im,iz]))
    rw [(d t hc).deriv]
    simp only [v,he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
      sub_zero,← mul_assoc,← sq]
    exact mul_pos (sq_pos_of_ne_zero rz) hr'
  have k := p (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  simp [u,hg.zero,gz] at k

end Dilo432251

end

open Dilo432251 in
theorem OMA.solution : type_of% @OMA.S_mo_432251.main := by
  refine ⟨inv_exists,?_⟩
  intro f R hr hf z hz
  obtain ⟨g,hg⟩ := lift hr hf
  exact ⟨only_zero hr hf hg hz, fun e => e.symm ▸ hf.2.1⟩
