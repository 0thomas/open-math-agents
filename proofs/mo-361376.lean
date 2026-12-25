import OMAStatements.S_mo_361376

open OMA.S_mo_361376

namespace OMA.P_mo_361376

lemma airy_symm (u u' : ℝ → ℝ) (x y : ℝ) :
    airyKernel u u' x y = airyKernel u u' y x := by
  unfold airyKernel
  by_cases h : x = y
  · subst h
    simp
  · have h' : y ≠ x := Ne.symm h
    have hsub : y - x = -(x - y) := by ring
    simp only [h, h', ↓reduceIte]
    rw [hsub, div_neg]
    ring

lemma airy_tendsto_diag (u u' : ℝ → ℝ)
    (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : ∀ x, HasDerivAt u' (x * u x) x)
    (x : ℝ) :
    Filter.Tendsto (fun y => airyKernel u u' x y) (nhds x)
      (nhds (airyKernel u u' x x)) := by
  rw [← nhdsNE_sup_pure x]
  refine Filter.Tendsto.sup ?_ (tendsto_pure_nhds _ _)
  let g : ℝ → ℝ := fun y => u' x * slope u x y - u x * slope u' x y
  have hg : Filter.Tendsto g (nhdsWithin x {x}ᶜ) (nhds (airyKernel u u' x x)) := by
    have h1 := (hu x).tendsto_slope
    have h2 := (hu' x).tendsto_slope
    have h3 := (h1.const_mul (u' x)).sub (h2.const_mul (u x))
    have heq : u' x * u' x - u x * (x * u x) = airyKernel u u' x x := by
      unfold airyKernel
      simp only [↓reduceIte]
      ring
    rwa [heq] at h3
  refine hg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : y ≠ x := hy
  have hxy : x ≠ y := Ne.symm hy'
  have hsub : y - x ≠ 0 := sub_ne_zero.mpr hy'
  have hsub' : x - y ≠ 0 := sub_ne_zero.mpr hxy
  dsimp [g, slope]
  unfold airyKernel
  simp only [hxy, ↓reduceIte, smul_eq_mul]
  field_simp [hsub, hsub']
  ring

lemma airy_hasDerivAt_shift (u u' : ℝ → ℝ)
    (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : ∀ x, HasDerivAt u' (x * u x) x)
    (x y s : ℝ) :
    HasDerivAt (fun t => airyKernel u u' (x + t) (y + t)) (-(u (x + s) * u (y + s))) s := by
  have hu_x : HasDerivAt (fun t => u (x + t)) (u' (x + s) * 1) s :=
    (hu (x + s)).comp s ((hasDerivAt_id s).const_add x)
  have hu_y : HasDerivAt (fun t => u (y + t)) (u' (y + s) * 1) s :=
    (hu (y + s)).comp s ((hasDerivAt_id s).const_add y)
  have hu'_x : HasDerivAt (fun t => u' (x + t)) (((x + s) * u (x + s)) * 1) s :=
    (hu' (x + s)).comp s ((hasDerivAt_id s).const_add x)
  have hu'_y : HasDerivAt (fun t => u' (y + t)) (((y + s) * u (y + s)) * 1) s :=
    (hu' (y + s)).comp s ((hasDerivAt_id s).const_add y)
  by_cases hxy : x = y
  · have hfun : (fun t => airyKernel u u' (x + t) (y + t)) =
        (fun t => u' (x + t) ^ 2 - (x + t) * u (x + t) ^ 2) := by
      funext t
      unfold airyKernel
      simp [hxy]
    rw [hfun]
    have hd := (hu'_x.pow 2).sub (((hasDerivAt_id s).const_add x).mul (hu_x.pow 2))
    refine hd.congr_deriv ?_
    dsimp
    rw [hxy]
    ring
  · have hfun : (fun t => airyKernel u u' (x + t) (y + t)) =
        (fun t => (u (x + t) * u' (y + t) - u' (x + t) * u (y + t)) / (x - y)) := by
      funext t
      unfold airyKernel
      have hne : x + t ≠ y + t := fun h => hxy (add_right_cancel h)
      simp only [hne, ↓reduceIte]
      have hsub : x + t - (y + t) = x - y := by ring
      rw [hsub]
    rw [hfun]
    have hd := ((hu_x.mul hu'_y).sub (hu'_x.mul hu_y)).div_const (x - y)
    refine hd.congr_deriv ?_
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    rw [div_eq_iff hne]
    ring

lemma airy_integral (u u' : ℝ → ℝ)
    (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : ∀ x, HasDerivAt u' (x * u x) x)
    (x y R : ℝ) :
    airyKernel u u' x y - airyKernel u u' (x + R) (y + R) =
      ∫ s in (0 : ℝ)..R, u (x + s) * u (y + s) := by
  have hcont_u : Continuous u := continuous_iff_continuousAt.mpr fun z => (hu z).continuousAt
  have hcont : Continuous (fun s => -(u (x + s) * u (y + s))) :=
    ((hcont_u.comp (continuous_const.add continuous_id)).mul
      (hcont_u.comp (continuous_const.add continuous_id))).neg
  have hint : IntervalIntegrable (fun s => -(u (x + s) * u (y + s))) MeasureTheory.volume 0 R :=
    hcont.intervalIntegrable 0 R
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => airy_hasDerivAt_shift u u' hu hu' x y s) hint
  rw [intervalIntegral.integral_neg] at hftc
  have h0 : airyKernel u u' (x + 0) (y + 0) = airyKernel u u' x y := by simp
  rw [h0] at hftc
  linarith

lemma airy_diag_antitone (u u' : ℝ → ℝ)
    (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : ∀ x, HasDerivAt u' (x * u x) x)
    (x R : ℝ) (hR : 0 ≤ R) :
    airyKernel u u' (x + R) (x + R) ≤ airyKernel u u' x x := by
  have hint := airy_integral u u' hu hu' x x R
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..R, u (x + s) * u (x + s) :=
    intervalIntegral.integral_nonneg hR fun s _ => mul_self_nonneg (u (x + s))
  linarith

lemma airy_psd (u u' : ℝ → ℝ)
    (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : ∀ x, HasDerivAt u' (x * u x) x)
    (hlim : ∀ x y, Filter.Tendsto (fun R => airyKernel u u' (x + R) (y + R))
      Filter.atTop (nhds 0))
    (m : ℕ) (xs c : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, c i * c j * airyKernel u u' (xs i) (xs j) := by
  let Q : ℝ := ∑ i : Fin m, ∑ j : Fin m, c i * c j * airyKernel u u' (xs i) (xs j)
  let S : ℝ → ℝ := fun R =>
    ∑ i : Fin m, ∑ j : Fin m, c i * c j * airyKernel u u' (xs i + R) (xs j + R)
  have hS_tendsto : Filter.Tendsto S Filter.atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∑ _i : Fin m, ∑ _j : Fin m, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ => ?_
    simpa using (hlim (xs i) (xs j)).const_mul (c i * c j)
  have hcont_u : Continuous u := continuous_iff_continuousAt.mpr fun z => (hu z).continuousAt
  have hS_le : ∀ᶠ R in Filter.atTop, S R ≤ Q := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
    have hdiff : Q - S R =
        ∑ i : Fin m, ∑ j : Fin m,
          c i * c j * (airyKernel u u' (xs i) (xs j) - airyKernel u u' (xs i + R) (xs j + R)) := by
      dsimp [Q, S]
      simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
    have hint_ij : ∀ i j : Fin m,
        IntervalIntegrable (fun s => c i * c j * (u (xs i + s) * u (xs j + s)))
          MeasureTheory.volume 0 R := fun i j =>
      ((continuous_const.mul ((hcont_u.comp (continuous_const.add continuous_id)).mul
        (hcont_u.comp (continuous_const.add continuous_id))))).intervalIntegrable 0 R
    have hsum_int' :
        Q - S R = ∫ s in (0 : ℝ)..R,
          ∑ i : Fin m, ∑ j : Fin m, c i * c j * (u (xs i + s) * u (xs j + s)) := by
      rw [hdiff]
      simp_rw [airy_integral u u' hu hu', ← intervalIntegral.integral_const_mul]
      have hinner : ∀ i : Fin m,
          (∑ j : Fin m, ∫ s in (0 : ℝ)..R, c i * c j * (u (xs i + s) * u (xs j + s))) =
            ∫ s in (0 : ℝ)..R, ∑ j : Fin m, c i * c j * (u (xs i + s) * u (xs j + s)) :=
        fun i => (intervalIntegral.integral_finsetSum (fun j _ => hint_ij i j)).symm
      simp_rw [hinner]
      have hint_i : ∀ i : Fin m,
          IntervalIntegrable
            (fun s => ∑ j : Fin m, c i * c j * (u (xs i + s) * u (xs j + s)))
            MeasureTheory.volume 0 R := fun i =>
        (continuous_finset_sum Finset.univ fun j _ =>
          continuous_const.mul ((hcont_u.comp (continuous_const.add continuous_id)).mul
            (hcont_u.comp (continuous_const.add continuous_id)))).intervalIntegrable 0 R
      exact (intervalIntegral.integral_finsetSum (s := Finset.univ) (fun i _ => hint_i i)).symm
    have hnonneg : 0 ≤ Q - S R := by
      rw [hsum_int']
      refine intervalIntegral.integral_nonneg hR fun s _ => ?_
      have hsq :
          ∑ i : Fin m, ∑ j : Fin m, c i * c j * (u (xs i + s) * u (xs j + s)) =
            (∑ i : Fin m, c i * u (xs i + s)) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hsq]
      exact sq_nonneg _
    linarith
  exact le_of_tendsto hS_tendsto hS_le

lemma det_abs_le_prod_rowSum {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    |M.det| ≤ ∏ i : Fin m, ∑ j : Fin m, |M i j| := by
  rw [Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      |Equiv.Perm.sign σ • ∏ i : Fin m, M (σ i) i| = ∏ i : Fin m, |M i (σ⁻¹ i)| := by
    intro σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h, one_smul, Finset.abs_prod]
      exact Fintype.prod_equiv σ (fun i => |M (σ i) i|) (fun i => |M i (σ⁻¹ i)|) (fun i => by simp)
    · rw [h, Units.neg_smul, one_smul, abs_neg, Finset.abs_prod]
      exact Fintype.prod_equiv σ (fun i => |M (σ i) i|) (fun i => |M i (σ⁻¹ i)|) (fun i => by simp)
  simp_rw [hterm]
  rw [Fintype.prod_sum (fun i j => |M i j|)]
  let φ : Equiv.Perm (Fin m) → (Fin m → Fin m) := fun σ i => σ⁻¹ i
  have hφ : Function.Injective φ := by
    intro σ₁ σ₂ h
    have hinv : σ₁⁻¹ = σ₂⁻¹ := Equiv.ext fun i => congr_fun h i
    exact inv_injective hinv
  calc
    ∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m, |M i (φ σ i)|
      = ∑ f ∈ Finset.univ.image φ, ∏ i : Fin m, |M i (f i)| :=
        (Finset.sum_image (f := fun f : Fin m → Fin m => ∏ i : Fin m, |M i (f i)|)
          (g := φ) (s := Finset.univ) (fun σ₁ _ σ₂ _ h => hφ h)).symm
    _ ≤ ∑ f : Fin m → Fin m, ∏ i : Fin m, |M i (f i)| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun f _ _ => Finset.prod_nonneg fun i _ => abs_nonneg _)

lemma det_sub_le (m : ℕ) (A B : Matrix (Fin m) (Fin m) ℝ)
    (M ε : ℝ) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hA : RowSumBounded A M) (hB : RowSumBounded B M)
    (hAB : RowSumBounded (B - A) ε) :
    |A.det - B.det| ≤ (m : ℝ) * M ^ (m - 1) * ε := by
  let Z : ℕ → Matrix (Fin m) (Fin m) ℝ := fun k =>
    Matrix.of (fun i j => if (i : ℕ) < k then B i j else A i j)
  have hZ0 : Z 0 = A := by
    ext i j
    simp [Z]
  have hZm : Z m = B := by
    ext i j
    simp [Z, i.isLt]
  have hstep : ∀ k : Fin m, |(Z k.1).det - (Z (k.1 + 1)).det| ≤ ε * M ^ (m - 1) := by
    intro k
    have hk_eq1 : Z k.1 = (Z k.1).updateRow k (A k) := by
      ext i j
      by_cases hi : i = k
      · subst hi
        simp [Z, Matrix.updateRow_self]
      · simp [Matrix.updateRow_ne hi]
    have hk_eq2 : Z (k.1 + 1) = (Z k.1).updateRow k (B k) := by
      ext i j
      by_cases hi : i = k
      · subst hi
        simp [Z, Matrix.updateRow_self]
      · have hne : (i : ℕ) ≠ k.1 := fun h => hi (Fin.ext h)
        have hlt : (i : ℕ) < k.1 + 1 ↔ (i : ℕ) < k.1 := Nat.lt_succ_iff_lt_or_eq.trans
          (or_iff_left hne)
        simp [Z, Matrix.updateRow_ne hi, hlt]
    have hdiff_det :
        (Z k.1).det - (Z (k.1 + 1)).det = ((Z k.1).updateRow k (A k - B k)).det := by
      have h1 : (Z k.1).det = ((Z k.1).updateRow k (A k)).det := congrArg Matrix.det hk_eq1
      have h2 : (Z (k.1 + 1)).det = ((Z k.1).updateRow k (B k)).det := congrArg Matrix.det hk_eq2
      rw [h1, h2, sub_eq_add_neg, ← neg_one_mul (((Z k.1).updateRow k (B k)).det),
        ← Matrix.det_updateRow_smul, ← Matrix.det_updateRow_add]
      congr 1
      ext i j
      by_cases hi : i = k <;> simp [hi, sub_eq_add_neg]
    rw [hdiff_det]
    refine (det_abs_le_prod_rowSum _).trans ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin m => ∑ j : Fin m,
      |((Z k.1).updateRow k (A k - B k)) i j|) (Finset.mem_univ k)]
    have hrow_k : ∑ j : Fin m, |((Z k.1).updateRow k (A k - B k)) k j| ≤ ε := by
      have hsum_eq :
          (∑ j : Fin m, |((Z k.1).updateRow k (A k - B k)) k j|) =
            ∑ j : Fin m, |(B - A) k j| := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Matrix.updateRow_self, Pi.sub_apply, Matrix.sub_apply]
        rw [← abs_neg, neg_sub]
      rw [hsum_eq]
      exact hAB k
    have hrow_ne : ∀ i ∈ Finset.univ.erase k,
        ∑ j : Fin m, |((Z k.1).updateRow k (A k - B k)) i j| ≤ M := by
      intro i hi
      have hne : i ≠ k := (Finset.mem_erase.mp hi).1
      simp_rw [Matrix.updateRow_ne hne]
      by_cases hlt : (i : ℕ) < k.1
      · simp_rw [Z, Matrix.of_apply, if_pos hlt]
        exact hB i
      · simp_rw [Z, Matrix.of_apply, if_neg hlt]
        exact hA i
    have hprod_le :
        (∏ i ∈ Finset.univ.erase k, ∑ j : Fin m, |((Z k.1).updateRow k (A k - B k)) i j|) ≤
          M ^ (m - 1) := by
      calc
        ∏ i ∈ Finset.univ.erase k, ∑ j : Fin m, |((Z k.1).updateRow k (A k - B k)) i j|
          ≤ ∏ _i ∈ Finset.univ.erase k, M :=
            Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) hrow_ne
        _ = M ^ (m - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k),
              Finset.card_fin]
    exact mul_le_mul hrow_k hprod_le
      (Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) hε
  have htel : A.det - B.det = ∑ k ∈ Finset.range m, ((Z k).det - (Z (k + 1)).det) := by
    rw [Finset.sum_range_sub' (fun k => (Z k).det) m, hZ0, hZm]
  rw [htel]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ k ∈ Finset.range m, |(Z k).det - (Z (k + 1)).det|
      = ∑ k : Fin m, |(Z k.1).det - (Z (k.1 + 1)).det| := (Fin.sum_univ_eq_sum_range _ m).symm
    _ ≤ ∑ _k : Fin m, ε * M ^ (m - 1) := Finset.sum_le_sum fun k _ => hstep k
    _ = (m : ℝ) * M ^ (m - 1) * ε := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        ring

lemma erdos_szekeres (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    n ≤ lis σ * lds σ := by
  classical
  let incEnd : Fin n → Finset (Finset (Fin n)) := fun i =>
    Finset.univ.filter fun s => i ∈ s ∧ (∀ x ∈ s, x ≤ i) ∧ StrictMonoOn σ (s : Set (Fin n))
  let decEnd : Fin n → Finset (Finset (Fin n)) := fun i =>
    Finset.univ.filter fun s => i ∈ s ∧ (∀ x ∈ s, x ≤ i) ∧ StrictAntiOn σ (s : Set (Fin n))
  let a : Fin n → ℕ := fun i => (incEnd i).sup Finset.card
  let b : Fin n → ℕ := fun i => (decEnd i).sup Finset.card
  have h_inc_mem : ∀ i : Fin n, ({i} : Finset (Fin n)) ∈ incEnd i := by
    intro i
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.mem_singleton_self i,
        fun x hx => (Finset.mem_singleton.mp hx) ▸ le_rfl, ?_⟩
    intro x hx y hy hxy
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
    exact False.elim (hxy.ne (hx.trans hy.symm))
  have h_dec_mem : ∀ i : Fin n, ({i} : Finset (Fin n)) ∈ decEnd i := by
    intro i
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.mem_singleton_self i,
        fun x hx => (Finset.mem_singleton.mp hx) ▸ le_rfl, ?_⟩
    intro x hx y hy hxy
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
    exact False.elim (hxy.ne (hx.trans hy.symm))
  have ha_ge : ∀ i : Fin n, 1 ≤ a i := fun i =>
    (by simp : 1 = ({i} : Finset (Fin n)).card) ▸ Finset.le_sup (h_inc_mem i)
  have hb_ge : ∀ i : Fin n, 1 ≤ b i := fun i =>
    (by simp : 1 = ({i} : Finset (Fin n)).card) ▸ Finset.le_sup (h_dec_mem i)
  have ha_le : ∀ i : Fin n, a i ≤ lis σ := by
    intro i
    refine Finset.sup_le fun s hs => ?_
    have hs' := (Finset.mem_filter.mp hs).2.2.2
    exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs'⟩)
  have hb_le : ∀ i : Fin n, b i ≤ lds σ := by
    intro i
    refine Finset.sup_le fun s hs => ?_
    have hs' := (Finset.mem_filter.mp hs).2.2.2
    exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs'⟩)
  have h_inj_aux : ∀ {i j : Fin n}, i < j → (a i, b i) ≠ (a j, b j) := by
    intro i j hij h_eq
    rcases lt_or_gt_of_ne (σ.injective.ne hij.ne) with hσ | hσ
    · obtain ⟨s, hs_mem, hs_card⟩ := Finset.exists_mem_eq_sup (incEnd i) ⟨{i}, h_inc_mem i⟩ Finset.card
      have hs_props := (Finset.mem_filter.mp hs_mem).2
      have hj_notin : j ∉ s := fun hj => (hs_props.2.1 j hj).not_gt hij
      have h_insert_mem : insert j s ∈ incEnd j := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self j s, ?_, ?_⟩
        · rintro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact le_rfl
          · exact (hs_props.2.1 x hx').trans hij.le
        · intro x hx y hy hxy
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx'
          · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy'
            · exact False.elim (hxy.ne rfl)
            · exact False.elim (hxy.not_gt ((hs_props.2.1 y hy').trans_lt hij))
          · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy'
            · rcases (hs_props.2.1 x hx').eq_or_lt with rfl | hx_lt
              · exact hσ
              · exact (hs_props.2.2 hx' hs_props.1 hx_lt).trans hσ
            · exact hs_props.2.2 hx' hy' hxy
      have h_le : a i + 1 ≤ a j := by
        have hcard : (insert j s).card = a i + 1 := by
          rw [Finset.card_insert_of_notMem hj_notin]
          dsimp [a]
          rw [hs_card]
        exact hcard ▸ Finset.le_sup h_insert_mem
      have ha_eq : a i = a j := congrArg Prod.fst h_eq
      omega
    · obtain ⟨t, ht_mem, ht_card⟩ := Finset.exists_mem_eq_sup (decEnd i) ⟨{i}, h_dec_mem i⟩ Finset.card
      have ht_props := (Finset.mem_filter.mp ht_mem).2
      have hj_notin : j ∉ t := fun hj => (ht_props.2.1 j hj).not_gt hij
      have h_insert_mem : insert j t ∈ decEnd j := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self j t, ?_, ?_⟩
        · rintro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact le_rfl
          · exact (ht_props.2.1 x hx').trans hij.le
        · intro x hx y hy hxy
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx'
          · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy'
            · exact False.elim (hxy.ne rfl)
            · exact False.elim (hxy.not_gt ((ht_props.2.1 y hy').trans_lt hij))
          · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy'
            · rcases (ht_props.2.1 x hx').eq_or_lt with rfl | hx_lt
              · exact hσ
              · exact hσ.trans (ht_props.2.2 hx' ht_props.1 hx_lt)
            · exact ht_props.2.2 hx' hy' hxy
      have h_le : b i + 1 ≤ b j := by
        have hcard : (insert j t).card = b i + 1 := by
          rw [Finset.card_insert_of_notMem hj_notin]
          dsimp [b]
          rw [ht_card]
        exact hcard ▸ Finset.le_sup h_insert_mem
      have hb_eq : b i = b j := congrArg Prod.snd h_eq
      omega
  have h_inj : Function.Injective (fun i : Fin n => (a i, b i)) := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h_inj_aux hlt hij
    · exact h_inj_aux hgt hij.symm
  let box : Finset (ℕ × ℕ) := Finset.Icc 1 (lis σ) ×ˢ Finset.Icc 1 (lds σ)
  have h_maps : ∀ i ∈ (Finset.univ : Finset (Fin n)), (a i, b i) ∈ box := by
    intro i _
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha_ge i, ha_le i⟩,
      Finset.mem_Icc.mpr ⟨hb_ge i, hb_le i⟩⟩
  have hcard := Finset.card_le_card_of_injOn (fun i => (a i, b i)) h_maps (fun i _ j _ h => h_inj h)
  simpa [box, Finset.card_product, Nat.card_Icc] using hcard

lemma strictMonoOn_eq_of_image_eq {n : ℕ} {s : Finset (Fin n)} {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (h1 : StrictMonoOn σ₁ (s : Set (Fin n)))
    (h2 : StrictMonoOn σ₂ (s : Set (Fin n)))
    (him : s.image σ₁ = s.image σ₂) :
    ∀ x ∈ s, σ₁ x = σ₂ x := by
  by_contra hne
  push_neg at hne
  let diff := s.filter (fun x => σ₁ x ≠ σ₂ x)
  have hdiff_ne : diff.Nonempty := by
    obtain ⟨x, hx, hxx⟩ := hne
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxx⟩⟩
  let x := diff.min' hdiff_ne
  have hx_mem : x ∈ diff := Finset.min'_mem diff hdiff_ne
  have hx_s : x ∈ s := (Finset.mem_filter.mp hx_mem).1
  have hx_ne : σ₁ x ≠ σ₂ x := (Finset.mem_filter.mp hx_mem).2
  have hmin : ∀ y ∈ s, y < x → σ₁ y = σ₂ y := by
    intro y hy hyx
    by_contra hy_ne
    have hy_diff : y ∈ diff := Finset.mem_filter.mpr ⟨hy, hy_ne⟩
    exact (Finset.min'_le diff y hy_diff).not_gt hyx
  rcases lt_or_gt_of_ne hx_ne with hlt | hlt
  · have him1 : σ₁ x ∈ s.image σ₂ := him ▸ Finset.mem_image_of_mem σ₁ hx_s
    obtain ⟨y, hy_s, hy_eq⟩ := Finset.mem_image.mp him1
    have hy_lt : y < x := by
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hxy
      · exact hx_ne hy_eq.symm
      · exact hlt.not_gt (hy_eq ▸ h2 hx_s hy_s hxy)
    have hxy_eq := hmin y hy_s hy_lt
    exact hy_lt.ne (σ₁.injective (hxy_eq.trans hy_eq))
  · have him2 : σ₂ x ∈ s.image σ₁ := him.symm ▸ Finset.mem_image_of_mem σ₂ hx_s
    obtain ⟨y, hy_s, hy_eq⟩ := Finset.mem_image.mp him2
    have hy_lt : y < x := by
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hxy
      · exact hx_ne hy_eq
      · exact hlt.not_gt (hy_eq ▸ h1 hx_s hy_s hxy)
    have hxy_eq := hmin y hy_s hy_lt
    exact hy_lt.ne (σ₂.injective (hxy_eq.symm.trans hy_eq))

lemma card_strictMonoOn_mul_factorial {n : ℕ} (s : Finset (Fin n)) :
    Nat.factorial s.card *
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => StrictMonoOn σ (s : Set (Fin n)))).card ≤
      Nat.factorial n := by
  classical
  let A := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => StrictMonoOn σ (s : Set (Fin n)))
  let f : {σ : Equiv.Perm (Fin n) // σ ∈ A} × Equiv.Perm {x : Fin n // x ∈ s} →
      Equiv.Perm (Fin n) :=
    fun ⟨σ, π⟩ => σ.1 * Equiv.Perm.ofSubtype π
  have hf : Function.Injective f := by
    rintro ⟨⟨σ₁, hσ₁⟩, π₁⟩ ⟨⟨σ₂, hσ₂⟩, π₂⟩ heq
    have h1 : StrictMonoOn σ₁ (s : Set (Fin n)) := (Finset.mem_filter.mp hσ₁).2
    have h2 : StrictMonoOn σ₂ (s : Set (Fin n)) := (Finset.mem_filter.mp hσ₂).2
    have him_perm : ∀ (π : Equiv.Perm {x : Fin n // x ∈ s}),
        s.image (Equiv.Perm.ofSubtype π) = s := by
      intro π
      ext x
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (Equiv.Perm.ofSubtype_apply_mem_iff_mem π y).mpr hy
      · intro hx
        refine ⟨Equiv.Perm.ofSubtype π⁻¹ x,
          (Equiv.Perm.ofSubtype_apply_mem_iff_mem π⁻¹ x).mpr hx, ?_⟩
        change (Equiv.Perm.ofSubtype π * Equiv.Perm.ofSubtype π⁻¹) x = x
        rw [← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
    have him1 : s.image (f (⟨σ₁, hσ₁⟩, π₁)) = s.image σ₁ := by
      dsimp [f]
      rw [← Finset.image_image, him_perm π₁]
    have him2 : s.image (f (⟨σ₂, hσ₂⟩, π₂)) = s.image σ₂ := by
      dsimp [f]
      rw [← Finset.image_image, him_perm π₂]
    have him : s.image σ₁ = s.image σ₂ := by rw [← him1, heq, him2]
    have heq_on := strictMonoOn_eq_of_image_eq h1 h2 him
    have hσ_eq : σ₁ = σ₂ := by
      refine Equiv.ext fun x => ?_
      by_cases hx : x ∈ s
      · exact heq_on x hx
      · have h1x := Equiv.Perm.ofSubtype_apply_of_not_mem π₁ hx
        have h2x := Equiv.Perm.ofSubtype_apply_of_not_mem π₂ hx
        have hfx := congrArg (fun g : Equiv.Perm (Fin n) => g x) heq
        dsimp [f] at hfx
        change σ₁ (Equiv.Perm.ofSubtype π₁ x) = σ₂ (Equiv.Perm.ofSubtype π₂ x) at hfx
        rwa [h1x, h2x] at hfx
    subst hσ_eq
    have hπ_ext : Equiv.Perm.ofSubtype π₁ = Equiv.Perm.ofSubtype π₂ :=
      mul_left_cancel heq
    have hπ_eq : π₁ = π₂ := Equiv.Perm.ofSubtype_injective hπ_ext
    subst hπ_eq
    rfl
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_perm, Fintype.card_perm,
    Fintype.card_coe, Fintype.card_fin] at hcard
  simpa [mul_comm] using hcard

lemma lis_tail_bound (n k : ℕ) :
    Nat.factorial k *
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => k ≤ lis σ)).card ≤
      Nat.choose n k * Nat.factorial n := by
  classical
  have hcover :
      Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => k ≤ lis σ) ⊆
        ((Finset.univ : Finset (Fin n)).powersetCard k).biUnion
          (fun s => Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
            StrictMonoOn σ (s : Set (Fin n)))) := by
    intro σ hσ
    have hk : k ≤ lis σ := (Finset.mem_filter.mp hσ).2
    refine Finset.mem_biUnion.mpr ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · refine ⟨∅, by simp, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, ?_⟩⟩
      intro x hx
      simp at hx
    · let S := Finset.univ.filter (fun s : Finset (Fin n) => StrictMonoOn σ (s : Set (Fin n)))
      have hS_ne : S.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, by
        intro x hx; simp at hx⟩⟩
      obtain ⟨t, ht_mem, ht_eq⟩ := Finset.exists_mem_eq_sup S hS_ne Finset.card
      have ht_card : k ≤ t.card := by
        change k ≤ S.sup Finset.card at hk
        omega
      obtain ⟨s, hsub, hscard⟩ := Finset.exists_subset_card_eq ht_card
      refine ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hscard⟩, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ σ, ?_⟩
      exact (Finset.mem_filter.mp ht_mem).2.mono (Finset.coe_subset.mpr hsub)
  calc
    Nat.factorial k * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => k ≤ lis σ)).card
      ≤ Nat.factorial k *
          (((Finset.univ : Finset (Fin n)).powersetCard k).biUnion
            (fun s => Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
              StrictMonoOn σ (s : Set (Fin n))))).card :=
          Nat.mul_le_mul_left _ (Finset.card_le_card hcover)
    _ ≤ Nat.factorial k *
          ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
              StrictMonoOn σ (s : Set (Fin n)))).card :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          Nat.factorial k *
            (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
              StrictMonoOn σ (s : Set (Fin n)))).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, Nat.factorial n := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hsc : s.card = k := (Finset.mem_powersetCard.mp hs).2
          simpa [hsc] using card_strictMonoOn_mul_factorial s
    _ = Nat.choose n k * Nat.factorial n := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, smul_eq_mul]

end OMA.P_mo_361376

theorem OMA.solution : type_of% @OMA.S_mo_361376.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u u' hu hu'
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact OMA.P_mo_361376.airy_symm u u'
    · exact OMA.P_mo_361376.airy_tendsto_diag u u' hu hu'
    · exact OMA.P_mo_361376.airy_integral u u' hu hu'
    · exact OMA.P_mo_361376.airy_diag_antitone u u' hu hu'
    · exact OMA.P_mo_361376.airy_psd u u' hu hu'
  · intro m A K M C hM hC hA hK hKA n hn
    have hε : 0 ≤ C * (n : ℝ) ^ (-(2 : ℝ) / 3) :=
      mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have hsub : RowSumBounded ((1 - A) - (1 - K n)) (C * (n : ℝ) ^ (-(2 : ℝ) / 3)) := by
      intro i
      have heq : (∑ j : Fin m, |((1 - A) - (1 - K n)) i j|) = ∑ j : Fin m, |(K n - A) i j| := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Matrix.sub_apply]
        ring_nf
      rw [heq]
      exact hKA n hn i
    have hdet := OMA.P_mo_361376.det_sub_le m (1 - K n) (1 - A) M
      (C * (n : ℝ) ^ (-(2 : ℝ) / 3)) hM hε (hK n) hA hsub
    simpa [mul_assoc] using hdet
  · exact OMA.P_mo_361376.erdos_szekeres
  · exact OMA.P_mo_361376.lis_tail_bound
