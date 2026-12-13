import OMAStatements.S_mo_503432

namespace OMA.S_mo_503432
open Set Metric
noncomputable section

variable {u v : ℂ}

lemma punctured : IsOpen U := isClosed_singleton.isOpen_compl
lemma conn : IsConnected U := by
  have hu : 1 < Module.rank ℝ V := by
    rw [← Module.finrank_eq_rank]
    norm_cast
    norm_num [V,Module.finrank_prod,Complex.finrank_real_complex]
  exact isConnected_compl_singleton_of_one_lt_rank hu (0:V)

lemma unz (h : ‖u‖ = 1) : u ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; norm_num)

lemma comp (hu : ‖u‖ = 1) (j k : ℤ) (x : V) :
    move u (j+k) x = move u j (move u k x) := by
  ext1 <;> simp only [move,zpow_add₀ (unz hu),zpow_add₀ (by norm_num : (2:ℂ)≠0)] <;> ring

lemma atZero (u : ℂ) (x : V) : move u 0 x = x := by simp [move]
lemma invol (hu : ‖u‖ = 1) (j : ℤ) (x : V) : move u (-j) (move u j x) = x := by
  rw [← comp hu,neg_add_cancel,atZero]
lemma hol (u : ℂ) (n : ℤ) : Differentiable ℂ (move u n) := by unfold move;fun_prop

lemma size (hu : ‖u‖ = 1) (n : ℤ) (q : V) :
    ‖move u n q‖ = (2:ℝ)^n * ‖q‖ := by
  simp only [move,Prod.norm_def,norm_mul,norm_zpow,hu,one_zpow,one_mul]
  rw [show ‖(2:ℂ)‖ = (2:ℝ) by norm_num,mul_max_of_nonneg _ _ (by positivity)]

lemma stays (hu : ‖u‖ = 1) (n : ℤ) (x : V) (hx : x ∈ U) : move u n x ∈ U := by
  apply norm_pos_iff.mp
  rw [size hu];exact mul_pos (by positivity) (norm_pos_iff.mpr hx)

lemma scale (hv : ‖v‖ = 1) (n : ℤ) : ‖factor v n‖ = (2:ℝ)^n := by
  rw [factor,norm_zpow,norm_mul,hv,mul_one];norm_num

def ann : Set V := closedBall (0:V) 2 ∩ {q | 1 ≤ ‖q‖}

lemma annular : IsCompact ann :=
  (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
lemma annSub : ann ⊆ U := by
  rintro q ⟨_,h⟩
  exact norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one h)

lemma annCover (hu : ‖u‖ = 1) (q : V) (hq : q ∈ U) :
    ∃ n, move u n q ∈ ann := by
  have hz : 0 < ‖q‖ := norm_pos_iff.mpr hq
  obtain ⟨i,lo,hi⟩ := exists_mem_Ico_zpow hz (by norm_num : (1:ℝ)<2)
  have hp : 0 < (2:ℝ)^i := by positivity
  refine ⟨-i,?_⟩
  rw [zpow_add₀ (by norm_num : (2:ℝ)≠0),zpow_one] at hi
  simp only [ann,mem_inter_iff,mem_closedBall,dist_zero_right,mem_ofPred_eq,
    size hu,zpow_neg,inv_mul_eq_div,one_le_div hp,div_le_iff₀ hp]
  exact ⟨by linarith,lo⟩

lemma uniq (hu : ‖u‖ = 1) (x : V) (hx : x ∈ U) {i j : ℤ}
    (e : move u i x = move u j x) : i=j := by
  have eq := congrArg norm e
  rw [size hu,size hu] at eq
  exact (zpow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).injective
    (mul_right_cancel₀ (norm_pos_iff.mpr hx).ne' eq)

def gap (p : V × V) : ℝ := (Real.log ‖p.2‖ - Real.log ‖p.1‖)/Real.log 2

lemma meetFinite (hu : ‖u‖ = 1) {C : Set V} (c : IsCompact C) (h : C ⊆ U) :
    {n : ℤ | ∃ x ∈ C, move u n x ∈ C}.Finite := by
  have cont : ContinuousOn gap (C ×ˢ C) := by
    exact ((continuous_snd.norm.continuousOn.log
      (fun _ hx => (norm_pos_iff.mpr (h hx.2)).ne')).sub
      (continuous_fst.norm.continuousOn.log
        fun _ hx => (norm_pos_iff.mpr (h hx.1)).ne')).div_const _
  obtain ⟨A,hA⟩ := (c.prod c).exists_bound_of_continuousOn cont
  obtain ⟨m,hm⟩ := exists_nat_gt A
  apply (Set.finite_Icc (-(m:ℤ)) m).subset
  rintro n ⟨x,hx,hn⟩
  have hb := hA (x,move u n x) ⟨hx,hn⟩
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hz : 0 < ‖x‖ := norm_pos_iff.mpr (h hx)
  simp only [gap,size hu,Real.log_mul (by positivity : (2:ℝ)^n ≠ 0) hz.ne',Real.log_zpow,
    add_sub_cancel_right,mul_div_cancel_right₀ _ lp.ne',Real.norm_eq_abs] at hb
  have w := abs_le.mp (hb.trans hm.le)
  exact ⟨by exact_mod_cast w.1,by exact_mod_cast w.2⟩

end
end OMA.S_mo_503432

namespace OMA.S_mo_503432
noncomputable section
open Set Topology
variable {u : ℂ} (hu : ‖u‖ = 1)

def rel : Setoid U where
  r x y := ∃ n, move u n x.val = y.val
  iseqv := by
    constructor
    · exact fun x => ⟨0,atZero _ _⟩
    · rintro x y ⟨n,h⟩
      exact ⟨-n,by rw [←h,invol hu]⟩
    · rintro x y z ⟨n,h⟩ ⟨m,k⟩
      exact ⟨m+n,by rw [comp hu,h,k]⟩

def proj : U → Quotient (rel hu) := Quotient.mk _
def deck (n : ℤ) (x : U) : U := ⟨move u n x.val,stays hu n _ x.property⟩
lemma deckCont (n : ℤ) : Continuous (deck hu n) :=
  ((hol u n).continuous.comp continuous_subtype_val).subtype_mk _
lemma related (x y : U) : proj hu x = proj hu y ↔ ∃ n, move u n x.val = y.val := Quotient.eq
lemma quotientMap : IsQuotientMap (proj hu) := isQuotientMap_quotient_mk'

lemma projOpen : IsOpenMap (proj hu) := by
  intro W h
  apply (quotientMap hu).isCoinducing.isOpen_preimage.mp
  have eq : proj hu ⁻¹' (proj hu '' W) = ⋃ n, deck hu n ⁻¹' W := by
    ext x
    constructor
    · rintro ⟨y,hy,e⟩
      obtain ⟨n,hn⟩ := (related hu x y).mp e.symm
      exact mem_iUnion.mpr ⟨n,show deck hu n x ∈ W from (Subtype.ext hn : deck hu n x = y).symm ▸ hy⟩
    · intro hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      exact ⟨deck hu n x,hn,((related hu _ _).mpr ⟨n,rfl⟩).symm⟩
  rw [eq]
  exact isOpen_iUnion fun n => h.preimage (deckCont hu n)

def graphs (u : ℂ) (s : Set ℤ) := {p : U × U | ∃ n ∈ s, move u n p.1.val = p.2.val}

include hu in
lemma graphClosed (s : Set ℤ) : IsClosed (graphs u s) := by
  have : LocallyCompactSpace U := punctured.locallyCompactSpace
  apply (CompactlyCoherentSpace.isClosed_iff _).mpr
  intro K hk
  let C := ((fun x : U × U => x.1.val) '' K) ∪ ((fun x : U × U => x.2.val) '' K)
  have cc : IsCompact C := (hk.image (continuous_subtype_val.comp continuous_fst)).union
    (hk.image (continuous_subtype_val.comp continuous_snd))
  have hc : C ⊆ U := by
    rintro _ (⟨x,_,rfl⟩|⟨x,_,rfl⟩)
    · exact x.1.property
    · exact x.2.property
  let t := {n : ℤ | ∃ x ∈ C, move u n x ∈ C} ∩ s
  have ft : t.Finite := (meetFinite hu cc hc).inter_of_left _
  let F := fun n => {z : K | move u n z.val.1.val = z.val.2.val}
  have eq : ((↑) : K → U × U) ⁻¹' graphs u s = ⋃ n ∈ t, F n := by
    ext z
    constructor
    · rintro ⟨n,hn,e⟩
      have c1 : z.val.1.val ∈ C := Or.inl ⟨z.val,z.property,rfl⟩
      have c2 : z.val.2.val ∈ C := Or.inr ⟨z.val,z.property,rfl⟩
      exact mem_iUnion₂.mpr ⟨n,⟨⟨_,c1,e.symm ▸ c2⟩,hn⟩,e⟩
    · intro hz
      obtain ⟨n,hn,e⟩ := mem_iUnion₂.mp hz
      exact ⟨n,hn.2,e⟩
  rw [eq]
  exact ft.isClosed_biUnion fun n _ => isClosed_eq
    ((hol u n).continuous.comp (continuous_subtype_val.comp continuous_subtype_val.fst))
    (continuous_subtype_val.comp continuous_subtype_val.snd)

lemma separate : T2Space (Quotient (rel hu)) := by
  apply t2_iff_isClosed_diagonal.mpr
  have q : IsQuotientMap (Prod.map (proj hu) (proj hu)) :=
    ((projOpen hu).prodMap (projOpen hu)).isQuotientMap
      ((quotientMap hu).continuous.prodMap (quotientMap hu).continuous)
        ((quotientMap hu).surjective.prodMap (quotientMap hu).surjective)
  apply (isQuotientMap_iff_isClosed.mp q).2 _ |>.mpr
  have e : Prod.map (proj hu) (proj hu) ⁻¹' diagonal (Quotient (rel hu)) = graphs u univ := by
    ext x
    change proj hu x.1 = proj hu x.2 ↔ _
    simp only [related,graphs,mem_ofPred_eq,mem_univ,true_and]
  rw [e]
  exact graphClosed hu _

lemma localChart (x : U) : ∃ W, IsOpen W ∧ x ∈ W ∧ InjOn (proj hu) W := by
  let C := graphs u {n | n ≠ 0}
  have h : (x,x) ∈ Cᶜ := by
    rintro ⟨n,hn,e⟩
    exact hn (uniq hu _ x.property (e.trans (atZero _ _).symm))
  obtain ⟨L,R,hL,hR,xL,xR,ok⟩ :=
    isOpen_prod_iff.mp (graphClosed hu {n | n ≠ 0}).isOpen_compl x x h
  refine ⟨L ∩ R,hL.inter hR,⟨xL,xR⟩,?_⟩
  intro y hy z hz e
  obtain ⟨n,hn⟩ := (related hu y z).mp e
  by_cases eq : n=0
  · apply Subtype.ext
    rwa [eq,atZero] at hn
  exact (ok (show (y,z) ∈ L ×ˢ R from ⟨hy.1,hz.2⟩) ⟨n,eq,hn⟩).elim

lemma compactQ : CompactSpace (Quotient (rel hu)) := by
  let C : Set U := {x | x.val ∈ ann}
  have im : ((↑) : U → V) '' C = ann := by
    ext x
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact hy,fun h => ⟨⟨x,annSub h⟩,h,rfl⟩⟩
  have co : IsCompact C := IsInducing.subtypeVal.isCompact_iff.mpr (by rw [im]; exact annular)
  have range : proj hu '' C = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨x,rfl⟩ := (quotientMap hu).surjective z
    obtain ⟨n,hn⟩ := annCover hu x.val x.property
    exact ⟨deck hu n x,hn,((related hu _ _).mpr ⟨n,rfl⟩).symm⟩
  exact ⟨range ▸ co.image (quotientMap hu).continuous⟩

lemma hopf : atlas u (rel hu) := by
  have : ConnectedSpace U := isConnected_iff_connectedSpace.mp conn
  refine ⟨punctured,separate hu,TopologicalSpace.Quotient.secondCountableTopology (projOpen hu),
    compactQ hu,?_,(quotientMap hu).continuous,projOpen hu,localChart hu,?_,
    fun n => ⟨hol _ _,stays hu n,invol hu n⟩⟩
  · exact (quotientMap hu).surjective.connectedSpace (quotientMap hu).continuous
  · intro x y
    change proj hu x = proj hu y ↔ _
    rw [related]
    exact ⟨by rintro ⟨n,e⟩; exact ⟨n,e,fun m h => uniq hu _ x.property (h.trans e.symm)⟩,
      ExistsUnique.exists⟩
end
end OMA.S_mo_503432

namespace OMA.S_mo_503432
noncomputable section
open Complex Filter Topology

lemma rp (x : V) (hx : x ∈ U) : 0 < rho x := by
  by_cases h : x.1 = 0
  · have h2 : x.2 ≠ 0 := fun e => hx (Prod.ext h e)
    simpa [rho,h] using normSq_pos.mpr h2
  exact add_pos_of_pos_of_nonneg (normSq_pos.mpr h) (normSq_nonneg _)

lemma smooth : ContDiff ℝ ⊤ rho := by
  have c : ContDiff ℝ ⊤ (fun z : ℂ => normSq z) := by
    simp only [normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  exact (c.comp contDiff_fst).add (c.comp contDiff_snd)

lemma metric {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : lineMetric u v := by
  refine ⟨fun n => zpow_ne_zero _ (mul_ne_zero (by norm_num) (unz hv)),by simp [factor],?_,
    comp hu,smooth.contDiffOn.log (fun x h => (rp x h).ne'),rp,?_⟩
  · exact fun j k => zpow_add₀ (mul_ne_zero (by norm_num) (unz hv)) j k
  · intro n x
    simp only [rho,move,normSq_eq_norm_sq,norm_mul,norm_zpow,hu,one_zpow,one_mul,scale hv,
      show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
    ring

def innerRe (x d : V) : ℝ := x.1.re*d.1.re + x.1.im*d.1.im +
  x.2.re*d.2.re + x.2.im*d.2.im

lemma radial (x d : V) (t : ℝ) :
    rho (x + t • d) = rho x + (2*innerRe x d)*t + rho d*t^2 := by
  simp [rho,innerRe,normSq_apply]
  ring

lemma logSecond (r s t : ℝ) (hr : 0 < r) :
    deriv (deriv fun z : ℝ => Real.log (r + s*z + t*z^2)) 0 = (2*t*r - s^2)/r^2 := by
  let q := fun z : ℝ => r + s*z + t*z^2
  let p := fun z : ℝ => s + t*(2*z)
  have hq (z) : HasDerivAt q (p z) z := by
    have d := hasDerivAt_id' z
    convert! ((hasDerivAt_const z r).add (d.const_mul s)).add ((d.pow 2).const_mul t) using 1
    simp [p]
  have hp : HasDerivAt p (2*t) 0 := by
    convert! (hasDerivAt_const (0:ℝ) s).add (((hasDerivAt_id' (0:ℝ)).const_mul 2).const_mul t) using 1
    ring
  have nz : q 0 ≠ 0 := by simpa [q] using hr.ne'
  have he : deriv (fun z => Real.log (q z)) =ᶠ[𝓝 (0:ℝ)] (fun z => p z / q z) := by
    filter_upwards [(hq 0).continuousAt.eventually_ne nz] with z hz
    exact ((hq z).log hz).deriv
  rw [he.deriv_eq]
  change deriv (p / q) 0 = _
  rw [(hp.div (hq 0) nz).deriv]
  simp [p,q,sq]

lemma second (x : V) (hx : x ∈ U) (d : V) :
    deriv (deriv fun t : ℝ => weight (x+t • d)) 0 =
      (2 * rho d * rho x - (2*innerRe x d)^2) / rho x^2 := by
  simp only [weight,radial]
  exact logSecond _ _ _ (rp _ hx)

lemma curvature (x : V) (hx : x ∈ U) (d : V) :
    levi x d = normSq (x.1*d.2-x.2*d.1) / rho x^2 := by
  rw [levi,second x hx,second x hx,← add_div,div_right_comm]
  congr 1
  simp [innerRe,rho,normSq_apply]
  ring

lemma positiveDir (x : V) (hx : x ∈ U) : ∃ d, 0 < levi x d := by
  have h := rp x hx
  by_cases e : x.1 = 0
  · have ne : x.2 ≠ 0 := fun a => hx (Prod.ext e a)
    exact ⟨(1,0),by rw [curvature x hx];exact div_pos (normSq_pos.mpr (by simpa using ne)) (by positivity)⟩
  exact ⟨(0,1),by rw [curvature x hx];exact div_pos (normSq_pos.mpr (by simpa using e)) (by positivity)⟩
end
end OMA.S_mo_503432

namespace OMA.S_mo_503432
noncomputable section
open Complex Filter Topology Set
open scoped Classical

lemma angle : ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ n : ℕ, 0 < n → u^n ≠ 1 := by
  let a := 2*Real.pi*Real.sqrt 2
  refine ⟨exp ((a:ℂ)*I),norm_exp_ofReal_mul_I a,?_⟩
  intro n hn he
  rw [← exp_nat_mul,exp_eq_one_iff] at he
  obtain ⟨k,hk⟩ := he
  have hh := congrArg Complex.im hk
  simp [a] at hh
  apply (irrational_sqrt_two.natCast_mul hn.ne').ne_int k
  apply mul_left_cancel₀ (show 2*Real.pi ≠ 0 by positivity)
  linear_combination hh

variable {u v : ℂ} {m : ℕ} {f : V → ℂ}

lemma growth (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hf : sec u v m f) :
    ∃ C : ℝ, ∀ q ∈ U, ‖f q‖ / ‖q‖^m ≤ C := by
  have co : ContinuousOn (fun q => ‖f q‖ / ‖q‖^m) ann :=
    (hf.1.continuousOn.mono annSub).norm.div (continuous_norm.pow _).continuousOn
      (fun x hx => pow_ne_zero _ (norm_pos_iff.mpr (annSub hx)).ne')
  obtain ⟨C,hC⟩ := annular.exists_bound_of_continuousOn co
  refine ⟨C,?_⟩
  intro q hq
  obtain ⟨n,hn⟩ := annCover hu q hq
  have e := hC _ hn
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),hf.2 n _ hq,norm_mul,norm_pow,
    scale hv,size hu,mul_pow,mul_div_mul_left _ _ (by positivity)] at e
  exact e

/-- On the line through q the quotient by the mth power is bounded.
The exponential covers the punctured parameter line. -/
lemma homogeneous (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hf : sec u v m f)
    (q : V) (hq : q ∈ U) (a : ℂ) (ha : a ≠ 0) : f (a • q) = a^m * f q := by
  obtain ⟨C,hC⟩ := growth hu hv hf
  let g (z : ℂ) := f (exp z • q) / (exp z)^m
  have good (z : ℂ) : exp z • q ∈ U := smul_ne_zero (exp_ne_zero z) hq
  have hg : Differentiable ℂ g := by
    intro z
    exact ((hf.1.differentiableAt (punctured.mem_nhds (good z))).comp z
      (show DifferentiableAt ℂ (fun x => exp x • q) z by fun_prop)).div
      (by fun_prop) (pow_ne_zero _ (exp_ne_zero z))
  have bg : Bornology.IsBounded (range g) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨C*‖q‖^m,?_⟩
    rintro _ ⟨z,rfl⟩
    have h := hC _ (good z)
    have pos := norm_pos_iff.mpr (show q ≠ 0 from hq)
    rw [norm_smul,mul_pow,div_mul_eq_div_div] at h
    unfold g
    rw [norm_div,norm_pow]
    exact (div_le_iff₀ (by positivity : 0 < ‖q‖^m)).mp h
  have e := hg.apply_eq_apply_of_bounded bg (log a) 0
  simp only [g,exp_log ha,exp_zero,one_smul,one_pow,div_one] at e
  rw [mul_comm]
  exact (div_eq_iff (pow_ne_zero _ ha)).mp e

lemma rigidity (hu : ‖u‖ = 1) (un : ∀ n : ℕ, 0 < n → u^n ≠ 1)
    (g : ℂ → ℂ) (hg : Differentiable ℂ g) (period : ∀ n : ℕ, g (u^n) = g 1) :
    ∀ x, g x = g 1 := by
  have inj : Function.Injective (fun n : ℕ => u^n) := by
    have le (n m : ℕ) (h : u^n = u^m) : n ≤ m := by
      by_contra! hn
      have e := h
      conv_lhs at e => rw [← Nat.add_sub_of_le hn.le,pow_add]
      exact un (n-m) (by omega) (mul_left_cancel₀ (pow_ne_zero m (unz hu)) (by rwa [mul_one]))
    exact fun _ _ h => le_antisymm (le _ _ h) (le _ _ h.symm)
  obtain ⟨a,_,acc⟩ := (Set.infinite_range_of_injective inj).exists_accPt_of_subset_isCompact
    (isCompact_closedBall (0:ℂ) 1) (by rintro _ ⟨n,rfl⟩;simp [norm_pow,hu])
  have e : ∃ᶠ z in 𝓝[≠] a, g z = g 1 := by
    apply frequently_nhdsWithin_iff.mpr
    apply (accPt_iff_frequently.mp acc).mono
    rintro _ ⟨ne,n,rfl⟩
    exact ⟨period _,ne⟩
  have ag : AnalyticOnNhd ℂ g univ := fun x _ => hg.analyticAt x
  have ac : AnalyticOnNhd ℂ (fun _ : ℂ => g 1) univ := analyticOnNhd_const
  exact fun x => ag.eqOn_of_preconnected_of_frequently_eq ac isPreconnected_univ
    (mem_univ a) e (mem_univ x)
end
end OMA.S_mo_503432

namespace OMA.S_mo_503432
noncomputable section
open Set Complex
open scoped Classical
variable {u v : ℂ} {m : ℕ} {f : V → ℂ}

lemma twisted (hu : ‖u‖=1) (hv : ‖v‖=1) (hf : sec u v m f)
    (z w : ℂ) (h : (z,w) ∈ U) (n : ℕ) :
    f (z,u^n*w) = (v^n)^m * f (z,w) := by
  have hx : (z,u^n*w) ∈ U := by
    intro e
    have h1 := congrArg Prod.fst e
    have h2 : u^n * w = 0 := congrArg Prod.snd e
    exact h (Prod.ext h1 ((mul_eq_zero.mp h2).resolve_left (pow_ne_zero n (unz hu))))
  have e := hf.2 n _ h
  have key : move u n (z,w) = (2:ℂ)^n • (z,u^n*w) := by
    simp [move,Prod.smul_mk]
  rw [key,homogeneous hu hv hf _ hx _ (pow_ne_zero n (by norm_num)),factor,zpow_natCast,mul_pow,mul_pow,
      mul_assoc] at e
  exact mul_left_cancel₀ (pow_ne_zero m (pow_ne_zero n (by norm_num)) : ((2:ℂ)^n)^m ≠ 0) e

lemma oneOnly (hu : ‖u‖ = 1) (un : ∀ n : ℕ, 0 < n → u^n ≠ 1) (hm : 0 < m)
    (hf : sec u 1 m f) : ∃ a : ℂ, ∀ x ∈ U, f x = a*x.1^m := by
  refine ⟨f (1,0),?_⟩
  rintro ⟨z,w⟩ h
  have inv (n : ℕ) : f (z,u^n*w) = f (z,w) := by
    simpa using twisted hu (by simp) hf z w h n
  by_cases hz : z=0
  · subst z
    have e := homogeneous hu (by simp) hf (0,w) h u (unz hu)
    rw [show u • ((0,w):V) = (0,u^1*w) by simp [Prod.smul_mk],inv] at e
    have eq : f (0,w) = 0 := by
      by_contra ne
      exact un m hm (mul_right_cancel₀ ne (by rw [one_mul];exact e.symm))
    simpa [zero_pow hm.ne'] using eq
  let g := fun r : ℂ => f (z,r*w)
  have hg : Differentiable ℂ g := by
    intro r
    have h' : (z,r*w) ∈ U := fun e => hz (congrArg Prod.fst e)
    exact (hf.1.differentiableAt (punctured.mem_nhds h')).comp r
      (show DifferentiableAt ℂ (fun a => (z,a*w)) r by fun_prop)
  have eq := rigidity hu un g hg (fun n => by simpa [g] using inv n) 0
  have hom := homogeneous hu (by simp) hf (1,0) (by simp [U,Prod.mk_eq_zero]) z hz
  simp only [g,one_mul,zero_mul] at eq
  change f (z,w) = _ * z^m
  rw [← eq,mul_comm]; simpa [Prod.smul_mk] using hom

lemma noneAtAll (hu : ‖u‖ = 1) (un : ∀ n : ℕ, 0 < n → u^n ≠ 1) (hm : 0 < m)
    (hf : sec 1 u m f) : ∀ x ∈ U, f x = 0 := by
  rintro ⟨z,w⟩ h
  have e := twisted (by simp) hu hf z w h 1
  simp only [pow_one,one_mul] at e
  by_contra ne
  exact un m hm (mul_right_cancel₀ ne (by rw [one_mul];exact e.symm))
end
end OMA.S_mo_503432

open OMA.S_mo_503432

theorem OMA.solution : type_of% @OMA.S_mo_503432.main := by
  refine ⟨fun _ hu => ⟨⟨rel hu,hopf hu⟩,fun _ hv => metric hu hv⟩,?_,?_⟩
  · intro x hx
    refine ⟨fun d => ⟨curvature x hx d,?_⟩,?_,positiveDir x hx⟩
    · rw [curvature x hx];exact div_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)
    · simp [curvature x hx,mul_comm x.1 x.2]
  · obtain ⟨u,hu,un⟩ := angle
    refine ⟨u,hu,un,fun m hm => ⟨?_,fun _ hf => oneOnly hu un hm hf⟩,
      fun _ hm _ hf => noneAtAll hu un hm hf,?_,?_,?_⟩
    · refine ⟨by fun_prop,?_⟩
      intro n x _
      simp [factor,move,mul_pow]
    · exact ⟨by fun_prop,by intros;simp [factor,move]⟩
    · exact ⟨by fun_prop,by intros;simp [factor,move]⟩
    · exact fun t => ⟨(1,t),by simp [U,Prod.mk_eq_zero],one_ne_zero,div_one _⟩
