import OMAStatements.S_mo_177123

namespace OMA.S_mo_177123_Proof

open OMA.S_mo_177123

/-! ### Part 1: Symbolic matrix expansion -/

private lemma evalEntry_conjEntry {n : ℕ} (x : Fin n → ℂ) (e : Entry n) :
    evalEntry x (conjEntry e) = starRingEnd ℂ (evalEntry x e) := by
  cases e with
  | zero => simp [conjEntry, evalEntry]
  | const c => simp [conjEntry, evalEntry]
  | var i b =>
      cases b <;> simp [conjEntry, evalEntry, evalFactor]

private lemma evalMatrix_conjTransposeSpec {n r c : ℕ} (x : Fin n → ℂ)
    (M : MatrixSpec n r c) :
    evalMatrix x (conjTransposeSpec M) = (evalMatrix x M).conjTranspose := by
  ext i j
  simp [evalMatrix, conjTransposeSpec, Matrix.conjTranspose_apply, evalEntry_conjEntry]

private lemma evalPoly_append {n : ℕ} (x : Fin n → ℂ) (p q : Poly n) :
    evalPoly x (p ++ q) = evalPoly x p + evalPoly x q := by
  simp [evalPoly, List.map_append, List.sum_append]

private lemma evalPoly_negPoly {n : ℕ} (x : Fin n → ℂ) (p : Poly n) :
    evalPoly x (negPoly p) = -evalPoly x p := by
  induction p with
  | nil => simp [negPoly, evalPoly]
  | cons t ps ih =>
      simp only [negPoly, List.map_cons, evalPoly, List.sum_cons, evalTerm] at ih ⊢
      rw [ih]
      ring

private lemma evalTerm_mulTerm {n : ℕ} (x : Fin n → ℂ) (a b : Term n) :
    evalTerm x (mulTerm a b) = evalTerm x a * evalTerm x b := by
  simp only [mulTerm, evalTerm, List.map_append, List.prod_append]
  ring

private lemma evalPoly_map_mulTerm {n : ℕ} (x : Fin n → ℂ) (a : Term n) (q : Poly n) :
    evalPoly x (q.map (mulTerm a)) = evalTerm x a * evalPoly x q := by
  induction q with
  | nil => simp [evalPoly]
  | cons b qs ih =>
      simp only [List.map_cons, evalPoly, List.sum_cons] at ih ⊢
      rw [evalTerm_mulTerm, ih]
      ring

private lemma evalPoly_mulPoly {n : ℕ} (x : Fin n → ℂ) (p q : Poly n) :
    evalPoly x (mulPoly p q) = evalPoly x p * evalPoly x q := by
  induction p with
  | nil => simp [mulPoly, evalPoly]
  | cons a ps ih =>
      simp only [mulPoly, List.flatMap_cons] at ih ⊢
      rw [evalPoly_append, evalPoly_map_mulTerm, ih]
      simp only [evalPoly, List.map_cons, List.sum_cons]
      ring

private lemma evalPoly_entryToPoly {n : ℕ} (x : Fin n → ℂ) (e : Entry n) :
    evalPoly x (entryToPoly e) = evalEntry x e := by
  cases e with
  | zero => simp [entryToPoly, evalPoly, evalEntry]
  | const c => simp [entryToPoly, evalPoly, evalEntry, evalTerm]
  | var i b => simp [entryToPoly, evalPoly, evalEntry, evalTerm]

private lemma evalPoly_flatMap {α : Type*} {n : ℕ} (x : Fin n → ℂ)
    (l : List α) (f : α → Poly n) :
    evalPoly x (l.flatMap f) = (l.map fun a => evalPoly x (f a)).sum := by
  induction l with
  | nil => simp [evalPoly]
  | cons a ls ih =>
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
      rw [evalPoly_append, ih]

private lemma evalPoly_expandMul {n r k c : ℕ} (x : Fin n → ℂ)
    (A : MatrixSpec n r k) (B : MatrixSpec n k c) (i : Fin r) (j : Fin c) :
    evalPoly x (expandMul A B i j) = (evalMatrix x A * evalMatrix x B) i j := by
  rw [expandMul, evalPoly_flatMap]
  simp only [evalPoly_mulPoly, evalPoly_entryToPoly]
  rw [← Fin.sum_univ_def, Matrix.mul_apply]
  rfl

private lemma evalPoly_expandMul3 {n r k l c : ℕ} (x : Fin n → ℂ)
    (A : MatrixSpec n r k) (B : MatrixSpec n k l) (C : MatrixSpec n l c)
    (i : Fin r) (j : Fin c) :
    evalPoly x (expandMul3 A B C i j) =
      (evalMatrix x A * evalMatrix x B * evalMatrix x C) i j := by
  rw [expandMul3, evalPoly_flatMap]
  simp only [evalPoly_mulPoly, evalPoly_expandMul, evalPoly_entryToPoly]
  rw [← Fin.sum_univ_def, Matrix.mul_apply]
  rfl

private lemma evalPoly_pentagonResidual {n r k l s c : ℕ} (x : Fin n → ℂ)
    (A : MatrixSpec n r k) (B : MatrixSpec n k l) (C : MatrixSpec n l c)
    (D : MatrixSpec n r s) (E : MatrixSpec n s c) (i : Fin r) (j : Fin c) :
    evalPoly x (pentagonResidual A B C D E i j) =
      (evalMatrix x A * evalMatrix x B * evalMatrix x C -
        evalMatrix x D * evalMatrix x E) i j := by
  rw [pentagonResidual, evalPoly_append, evalPoly_negPoly,
      evalPoly_expandMul3, evalPoly_expandMul, Matrix.sub_apply, sub_eq_add_neg]

/-! ### Part 2: Unitarity bounds -/

private lemma unitary_entry_bounds {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : U.conjTranspose * U = 1) (i j : Fin d) :
    ‖U i j‖ ≤ 1 ∧ |(U i j).re| ≤ 1 ∧ |(U i j).im| ≤ 1 := by
  have hjj : (U.conjTranspose * U) j j = 1 := by
    rw [hU]
    simp
  have hsum : ∑ k : Fin d, ‖U k j‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re hjj
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
      Complex.one_re] at hre
    have hterm : ∀ k : Fin d, (star (U k j) * U k j).re = ‖U k j‖ ^ 2 := by
      intro k
      have h := Complex.normSq_eq_norm_sq (U k j)
      rw [Complex.normSq_apply] at h
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      linarith
    rw [← hre]
    exact Finset.sum_congr rfl fun k _ => (hterm k).symm
  have hsq : ‖U i j‖ ^ 2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun k => ‖U k j‖ ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  have hnorm : ‖U i j‖ ≤ 1 := by
    nlinarith [norm_nonneg (U i j)]
  exact ⟨hnorm, le_trans (Complex.abs_re_le_norm _) hnorm,
    le_trans (Complex.abs_im_le_norm _) hnorm⟩

/-! ### Part 3: Local repair soundness -/

private lemma localRepair_sound {n : ℕ} (eqs : List (Poly n)) (tol : ℝ) (c : Fin n → ℂ)
    (hc : c ∈ unitPolydisc n) :
    localRepair eqs tol c ∈ unitPolydisc n ∧
    residualEnergy eqs (localRepair eqs tol c) ≤ residualEnergy eqs c := by
  unfold localRepair
  split_ifs with h
  · dsimp only
    split_ifs with h2
    · have hspec := Classical.choose_spec h2
      have hz := Classical.choose_spec hspec.2
      refine ⟨?_, le_of_lt hz.2⟩
      intro j
      by_cases hj : j = Classical.choose h2
      · subst hj
        simpa using hz.1
      · simpa [Function.update_of_ne hj] using hc j
    · exact ⟨hc, le_rfl⟩
  · exact ⟨hc, le_rfl⟩

/-! ### Part 4: Polynomial Lipschitz radius bound -/

private lemma norm_evalFactor_le_one {n : ℕ} {x : Fin n → ℂ} (hx : x ∈ unitPolydisc n)
    (f : Factor n) : ‖evalFactor x f‖ ≤ 1 := by
  cases hf : f.2 <;> simp [evalFactor, hf, hx f.1]

private lemma norm_evalFactor_sub_le {n : ℕ} {x y : Fin n → ℂ} {r : Fin n → ℝ}
    (hr : ∀ i, ‖x i - y i‖ ≤ r i) (f : Factor n) :
    ‖evalFactor x f - evalFactor y f‖ ≤ r f.1 := by
  cases hf : f.2
  · simp [evalFactor, hf, hr f.1]
  · simp only [evalFactor, hf, ↓reduceIte, ← map_sub, Complex.norm_conj]
    exact hr f.1

private lemma norm_prod_evalFactor_le_one {n : ℕ} {x : Fin n → ℂ} (hx : x ∈ unitPolydisc n)
    (fs : List (Factor n)) : ‖(fs.map (evalFactor x)).prod‖ ≤ 1 := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
      simp only [List.map_cons, List.prod_cons, norm_mul]
      calc ‖evalFactor x f‖ * ‖(fs.map (evalFactor x)).prod‖
          ≤ 1 * 1 := mul_le_mul (norm_evalFactor_le_one hx f) ih (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1

private lemma norm_prod_evalFactor_sub_le {n : ℕ} {x y : Fin n → ℂ} {r : Fin n → ℝ}
    (hx : x ∈ unitPolydisc n) (hy : y ∈ unitPolydisc n) (hr : ∀ i, ‖x i - y i‖ ≤ r i)
    (fs : List (Factor n)) :
    ‖(fs.map (evalFactor x)).prod - (fs.map (evalFactor y)).prod‖ ≤
      (fs.map fun f => r f.1).sum := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      have hdecomp :
          evalFactor x f * (fs.map (evalFactor x)).prod -
            evalFactor y f * (fs.map (evalFactor y)).prod =
          (evalFactor x f - evalFactor y f) * (fs.map (evalFactor x)).prod +
            evalFactor y f * ((fs.map (evalFactor x)).prod - (fs.map (evalFactor y)).prod) := by
        ring
      rw [hdecomp]
      have h1 : ‖(evalFactor x f - evalFactor y f) * (fs.map (evalFactor x)).prod‖ ≤ r f.1 := by
        rw [norm_mul]
        calc ‖evalFactor x f - evalFactor y f‖ * ‖(fs.map (evalFactor x)).prod‖
            ≤ ‖evalFactor x f - evalFactor y f‖ * 1 :=
              mul_le_mul_of_nonneg_left (norm_prod_evalFactor_le_one hx fs) (norm_nonneg _)
          _ = ‖evalFactor x f - evalFactor y f‖ := mul_one _
          _ ≤ r f.1 := norm_evalFactor_sub_le hr f
      have h2 :
          ‖evalFactor y f * ((fs.map (evalFactor x)).prod - (fs.map (evalFactor y)).prod)‖ ≤
            (fs.map fun f => r f.1).sum := by
        rw [norm_mul]
        calc ‖evalFactor y f‖ * ‖(fs.map (evalFactor x)).prod - (fs.map (evalFactor y)).prod‖
            ≤ 1 * ‖(fs.map (evalFactor x)).prod - (fs.map (evalFactor y)).prod‖ :=
              mul_le_mul_of_nonneg_right (norm_evalFactor_le_one hy f) (norm_nonneg _)
          _ = ‖(fs.map (evalFactor x)).prod - (fs.map (evalFactor y)).prod‖ := one_mul _
          _ ≤ (fs.map fun f => r f.1).sum := ih
      exact le_trans (norm_add_le _ _) (add_le_add h1 h2)

private lemma norm_evalTerm_sub_le {n : ℕ} {x y : Fin n → ℂ} {r : Fin n → ℝ}
    (hx : x ∈ unitPolydisc n) (hy : y ∈ unitPolydisc n) (hr : ∀ i, ‖x i - y i‖ ≤ r i)
    (t : Term n) :
    ‖evalTerm x t - evalTerm y t‖ ≤ termRadiusBound r t := by
  rw [evalTerm, evalTerm, ← mul_sub, norm_mul, termRadiusBound]
  exact mul_le_mul_of_nonneg_left (norm_prod_evalFactor_sub_le hx hy hr t.factors) (norm_nonneg _)

private lemma norm_evalPoly_sub_le {n : ℕ} (x y : Fin n → ℂ) (r : Fin n → ℝ) (p : Poly n)
    (hx : x ∈ unitPolydisc n) (hy : y ∈ unitPolydisc n) (hr : ∀ i, ‖x i - y i‖ ≤ r i) :
    ‖evalPoly x p - evalPoly y p‖ ≤ polyRadiusBound r p := by
  induction p with
  | nil => simp [evalPoly, polyRadiusBound]
  | cons t ps ih =>
      simp only [evalPoly, polyRadiusBound, List.map_cons, List.sum_cons] at ih ⊢
      have hdecomp :
          evalTerm x t + (ps.map (evalTerm x)).sum - (evalTerm y t + (ps.map (evalTerm y)).sum) =
            (evalTerm x t - evalTerm y t) +
              ((ps.map (evalTerm x)).sum - (ps.map (evalTerm y)).sum) := by
        ring
      rw [hdecomp]
      exact le_trans (norm_add_le _ _) (add_le_add (norm_evalTerm_sub_le hx hy hr t) ih)

/-! ### Part 5: Radius budget strictly decreases under bisection -/

private lemma halvingsNeeded_half_lt {δ r : ℝ} (hδ : 0 < δ) (hr : δ < r) :
    halvingsNeeded δ (r / 2) < halvingsNeeded δ r := by
  have hnotle : ¬ r ≤ δ := not_le.mpr hr
  have hgt1 : (1 : ℝ) < r / δ := (one_lt_div hδ).mpr hr
  have hb_gt1 : 1 < Nat.ceil (r / δ) := by
    by_contra hle
    have hle1 : Nat.ceil (r / δ) ≤ 1 := Nat.le_of_not_lt hle
    have h1 : r / δ ≤ (Nat.ceil (r / δ) : ℝ) := Nat.le_ceil (r / δ)
    have h2 : (Nat.ceil (r / δ) : ℝ) ≤ 1 := by exact_mod_cast hle1
    linarith
  have hk_pos : 0 < Nat.clog 2 (Nat.ceil (r / δ)) :=
    Nat.clog_pos (by norm_num) hb_gt1
  unfold halvingsNeeded
  rw [if_neg hnotle]
  split_ifs with hhalf
  · exact hk_pos
  · set k := Nat.clog 2 (Nat.ceil (r / δ))
    have hpow : Nat.ceil (r / δ) ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) _
    have hpow_real : r / δ ≤ (2 : ℝ) ^ k := by
      calc r / δ ≤ (Nat.ceil (r / δ) : ℝ) := Nat.le_ceil _
        _ ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hpow
        _ = (2 : ℝ) ^ k := by push_cast; rfl
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
    have hhalf_real : (r / 2) / δ ≤ ((2 ^ (k - 1) : ℕ) : ℝ) := by
      have hpow_split : (2 : ℝ) ^ k = 2 * ((2 ^ (k - 1) : ℕ) : ℝ) := by
        conv_lhs => rw [hk_eq]
        rw [pow_succ]
        push_cast
        ring
      have hdiv : (r / 2) / δ = (r / δ) / 2 := by ring
      rw [hdiv]
      linarith
    have ha_le : Nat.ceil ((r / 2) / δ) ≤ 2 ^ (k - 1) := Nat.ceil_le.mpr hhalf_real
    have hclog_le : Nat.clog 2 (Nat.ceil ((r / 2) / δ)) ≤ k - 1 :=
      (Nat.clog_le_iff_le_pow (by norm_num)).mpr ha_le
    omega

private lemma radiusBudget_split_lt {n : ℕ} (δ : ℝ) (B : Box n) (i : Fin n) (isIm : Bool)
    (hδ : 0 < δ) (hgt : if isIm then δ < B.imRad i else δ < B.reRad i) :
    radiusBudget δ (B.split i isIm).1 < radiusBudget δ B ∧
    radiusBudget δ (B.split i isIm).2 < radiusBudget δ B := by
  cases isIm
  · simp only [Bool.false_eq_true, ↓reduceIte] at hgt
    have hlt := halvingsNeeded_half_lt hδ hgt
    have hside : ∀ (B' : Box n),
        B'.reRad = Function.update B.reRad i (B.reRad i / 2) →
        B'.imRad = B.imRad →
        radiusBudget δ B' < radiusBudget δ B := by
      intro B' hre him
      unfold radiusBudget
      apply Finset.sum_lt_sum
      · intro j _
        rw [hre, him]
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self]
          omega
        · simp [Function.update_of_ne hj]
      · refine ⟨i, Finset.mem_univ i, ?_⟩
        rw [hre, him]
        simp only [Function.update_self]
        omega
    exact ⟨hside _ (by simp [Box.split]) (by simp [Box.split]),
      hside _ (by simp [Box.split]) (by simp [Box.split])⟩
  · simp only [↓reduceIte] at hgt
    have hlt := halvingsNeeded_half_lt hδ hgt
    have hside : ∀ (B' : Box n),
        B'.reRad = B.reRad →
        B'.imRad = Function.update B.imRad i (B.imRad i / 2) →
        radiusBudget δ B' < radiusBudget δ B := by
      intro B' hre him
      unfold radiusBudget
      apply Finset.sum_lt_sum
      · intro j _
        rw [hre, him]
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self]
          omega
        · simp [Function.update_of_ne hj]
      · refine ⟨i, Finset.mem_univ i, ?_⟩
        rw [hre, him]
        simp only [Function.update_self]
        omega
    exact ⟨hside _ (by simp [Box.split]) (by simp [Box.split]),
      hside _ (by simp [Box.split]) (by simp [Box.split])⟩

/-! ### Part 6: Solver soundness -/

private lemma norm_clampUnit_le_one (z : ℂ) : ‖clampUnit z‖ ≤ 1 := by
  unfold clampUnit
  split_ifs with h
  · exact h
  · have hpos : 0 < ‖z‖ := by linarith
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hpos), div_self (ne_of_gt hpos)]

private lemma clampVec_mem_unitPolydisc {n : ℕ} (x : Fin n → ℂ) :
    clampVec x ∈ unitPolydisc n := fun i => norm_clampUnit_le_one (x i)

private lemma unitPolydisc_subset_unitBox {n : ℕ} {x : Fin n → ℂ}
    (hx : x ∈ unitPolydisc n) : x ∈ unitBox n := fun i =>
  ⟨le_trans (Complex.abs_re_le_norm _) (hx i), le_trans (Complex.abs_im_le_norm _) (hx i)⟩

private lemma norm_sub_clampUnit_le {w z : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖w - clampUnit z‖ ≤ ‖w - z‖ := by
  unfold clampUnit
  split_ifs with hz
  · exact le_rfl
  · have hr : 1 < ‖z‖ := lt_of_not_ge hz
    have hr_pos : 0 < ‖z‖ := by linarith
    set r : ℝ := ‖z‖
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
    have hre : (z / (r : ℂ)).re = z.re / r := by
      rw [Complex.div_ofReal_re]
    have him : (z / (r : ℂ)).im = z.im / r := by
      rw [Complex.div_ofReal_im]
    have hnorm_z : z.re ^ 2 + z.im ^ 2 = r ^ 2 := by
      have h := Complex.normSq_eq_norm_sq z
      rw [Complex.normSq_apply] at h
      nlinarith
    have hnorm_w : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
      have h := Complex.normSq_eq_norm_sq w
      rw [Complex.normSq_apply] at h
      nlinarith [norm_nonneg w]
    have hip_sq : (w.re * z.re + w.im * z.im) ^ 2 ≤ r ^ 2 := by
      have hcs : (w.re * z.re + w.im * z.im) ^ 2 ≤
          (w.re ^ 2 + w.im ^ 2) * (z.re ^ 2 + z.im ^ 2) := by
        nlinarith [sq_nonneg (w.re * z.im - w.im * z.re)]
      nlinarith
    have hip : w.re * z.re + w.im * z.im ≤ r := by
      nlinarith
    have hsq1 : ‖w - z / (r : ℂ)‖ ^ 2 =
        (w.re - z.re / r) ^ 2 + (w.im - z.im / r) ^ 2 := by
      have h := (Complex.normSq_eq_norm_sq (w - z / (r : ℂ))).symm
      rw [h, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hre, him]
      ring
    have hsq2 : ‖w - z‖ ^ 2 = (w.re - z.re) ^ 2 + (w.im - z.im) ^ 2 := by
      have h := (Complex.normSq_eq_norm_sq (w - z)).symm
      rw [h, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      ring
    have hdiff : ‖w - z / (r : ℂ)‖ ^ 2 ≤ ‖w - z‖ ^ 2 := by
      rw [hsq1, hsq2]
      have hmul : 0 ≤ r ^ 2 * (((w.re - z.re) ^ 2 + (w.im - z.im) ^ 2) -
          ((w.re - z.re / r) ^ 2 + (w.im - z.im / r) ^ 2)) := by
        have halg : r ^ 2 * (((w.re - z.re) ^ 2 + (w.im - z.im) ^ 2) -
            ((w.re - z.re / r) ^ 2 + (w.im - z.im / r) ^ 2)) =
            r * (r - 1) * (r * (r + 1) - 2 * (w.re * z.re + w.im * z.im)) := by
          field_simp [ne_of_gt hr_pos]
          nlinarith [hnorm_z]
        rw [halg]
        have h1 : 0 < r * (r - 1) := by nlinarith
        have h2 : 0 ≤ r * (r + 1) - 2 * (w.re * z.re + w.im * z.im) := by nlinarith
        exact mul_nonneg (le_of_lt h1) h2
      have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
      nlinarith
    nlinarith [norm_nonneg (w - z / (r : ℂ)), norm_nonneg (w - z)]

private lemma norm_le_abs_re_add_abs_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  have hsq : ‖z‖ ^ 2 ≤ (|z.re| + |z.im|) ^ 2 := by
    have h := (Complex.normSq_eq_norm_sq z).symm
    rw [h, Complex.normSq_apply]
    have ha : |z.re| ^ 2 = z.re ^ 2 := sq_abs z.re
    have hb : |z.im| ^ 2 = z.im ^ 2 := sq_abs z.im
    nlinarith [abs_nonneg z.re, abs_nonneg z.im]
  nlinarith [norm_nonneg z, abs_nonneg z.re, abs_nonneg z.im]

private lemma norm_clamp_sub_le_rad {n : ℕ} {B : Box n} {x : Fin n → ℂ}
    (hx : x ∈ unitPolydisc n) (hB : B.mem x) (i : Fin n) :
    ‖clampVec B.center i - x i‖ ≤ B.rad i := by
  rw [norm_sub_rev]
  calc ‖x i - clampUnit (B.center i)‖
      ≤ ‖x i - B.center i‖ := norm_sub_clampUnit_le (hx i)
    _ ≤ |(x i - B.center i).re| + |(x i - B.center i).im| := norm_le_abs_re_add_abs_im _
    _ = |(x i).re - (B.center i).re| + |(x i).im - (B.center i).im| := by simp
    _ ≤ B.reRad i + B.imRad i := add_le_add (hB i).1 (hB i).2

private lemma mem_unitBoxInit {n : ℕ} {x : Fin n → ℂ} (hx : x ∈ unitPolydisc n) :
    (unitBoxInit n).mem x := by
  intro i
  have hbox := unitPolydisc_subset_unitBox hx i
  simpa [unitBoxInit] using hbox

private lemma Box.mem_split {n : ℕ} {B : Box n} {x : Fin n → ℂ} (i : Fin n) (isIm : Bool)
    (hB : B.mem x) : (B.split i isIm).1.mem x ∨ (B.split i isIm).2.mem x := by
  cases isIm
  · simp only [Box.split, Bool.false_eq_true, ↓reduceIte]
    by_cases hle : (x i).re ≤ (B.center i).re
    · left
      intro j
      by_cases hj : j = i
      · subst hj
        have hbi := hB j
        have hbi1 := abs_le.mp hbi.1
        simp only [Function.update_self]
        refine ⟨?_, hbi.2⟩
        rw [abs_le]
        constructor <;> linarith [hbi1.1, hbi1.2]
      · simpa [Function.update_of_ne hj] using hB j
    · right
      intro j
      by_cases hj : j = i
      · subst hj
        have hbi := hB j
        have hbi1 := abs_le.mp hbi.1
        simp only [Function.update_self]
        refine ⟨?_, hbi.2⟩
        rw [abs_le]
        constructor <;> linarith [hbi1.1, hbi1.2]
      · simpa [Function.update_of_ne hj] using hB j
  · simp only [Box.split, ↓reduceIte]
    by_cases hle : (x i).im ≤ (B.center i).im
    · left
      intro j
      by_cases hj : j = i
      · subst hj
        have hbi := hB j
        have hbi2 := abs_le.mp hbi.2
        simp only [Function.update_self]
        refine ⟨hbi.1, ?_⟩
        rw [abs_le]
        constructor <;> linarith [hbi2.1, hbi2.2]
      · simpa [Function.update_of_ne hj] using hB j
    · right
      intro j
      by_cases hj : j = i
      · subst hj
        have hbi := hB j
        have hbi2 := abs_le.mp hbi.2
        simp only [Function.update_self]
        refine ⟨hbi.1, ?_⟩
        rw [abs_le]
        constructor <;> linarith [hbi2.1, hbi2.2]
      · simpa [Function.update_of_ne hj] using hB j

private lemma le_foldl_max {n : ℕ} (l : List (Poly n)) (a : ℝ) :
    a ≤ l.foldl (fun acc p => max acc (polyWeight p)) a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons p ps ih =>
      exact le_trans (le_max_left a (polyWeight p)) (ih _)

private lemma one_le_systemWeight {n : ℕ} (eqs : List (Poly n)) : 1 ≤ systemWeight eqs :=
  le_foldl_max eqs 1

private lemma mem_le_foldl_max {n : ℕ} (l : List (Poly n)) (a : ℝ) {p : Poly n} (hp : p ∈ l) :
    polyWeight p ≤ l.foldl (fun acc q => max acc (polyWeight q)) a := by
  induction l generalizing a with
  | nil => cases hp
  | cons q qs ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact le_trans (le_max_right a (polyWeight p)) (le_foldl_max qs _)
      · exact ih (max a (polyWeight q)) hmem

private lemma polyWeight_le_systemWeight {n : ℕ} {eqs : List (Poly n)} {p : Poly n}
    (hp : p ∈ eqs) : polyWeight p ≤ systemWeight eqs :=
  mem_le_foldl_max eqs 1 hp

private lemma targetDelta_pos {n : ℕ} (eqs : List (Poly n)) {tol : ℝ} (htol : 0 < tol) :
    0 < targetDelta eqs tol := by
  unfold targetDelta
  have hsw : 1 ≤ systemWeight eqs := one_le_systemWeight eqs
  positivity

private lemma list_sum_le_length_mul {n : ℕ} {r : Fin n → ℝ} {C : ℝ}
    (fs : List (Factor n)) (h : ∀ f ∈ fs, r f.1 ≤ C) :
    (fs.map fun f => r f.1).sum ≤ (fs.length : ℝ) * C := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hf : r f.1 ≤ C := h f (List.mem_cons_self ..)
      have hfs : (fs.map fun g => r g.1).sum ≤ (fs.length : ℝ) * C :=
        ih (fun g hg => h g (List.mem_cons_of_mem f hg))
      linarith

private lemma polyRadiusBound_le_polyWeight_mul {n : ℕ} {r : Fin n → ℝ} {C : ℝ}
    (p : Poly n) (h : ∀ i ∈ polyVars p, r i ≤ C) :
    polyRadiusBound r p ≤ polyWeight p * C := by
  induction p with
  | nil => simp [polyRadiusBound, polyWeight]
  | cons t ps ih =>
      simp only [polyRadiusBound, polyWeight, List.map_cons, List.sum_cons]
      have ht : termRadiusBound r t ≤ ‖t.coeff‖ * (t.factors.length : ℝ) * C := by
        rw [termRadiusBound, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        apply list_sum_le_length_mul
        intro f hf
        apply h f.1
        rw [polyVars, List.mem_flatMap]
        exact ⟨t, List.mem_cons_self .., List.mem_map.mpr ⟨f, hf, rfl⟩⟩
      have hps : polyRadiusBound r ps ≤ polyWeight ps * C := by
        apply ih
        intro i hi
        apply h i
        rw [polyVars, List.mem_flatMap] at hi ⊢
        rcases hi with ⟨t', ht', hi'⟩
        exact ⟨t', List.mem_cons_of_mem t ht', hi'⟩
      unfold polyRadiusBound polyWeight at hps
      linarith

private lemma polyRadiusBound_le_tol {n : ℕ} {eqs : List (Poly n)} {tol : ℝ}
    (htol : 0 < tol) {B : Box n} {p : Poly n} (hp : p ∈ eqs)
    (hsmall : ∀ i ∈ polyVars p, B.reRad i ≤ targetDelta eqs tol ∧ B.imRad i ≤ targetDelta eqs tol) :
    polyRadiusBound B.rad p ≤ tol := by
  have h1 : polyRadiusBound B.rad p ≤ polyWeight p * (2 * targetDelta eqs tol) := by
    apply polyRadiusBound_le_polyWeight_mul
    intro i hi
    have hsi := hsmall i hi
    unfold Box.rad
    linarith
  have hsw : 1 ≤ systemWeight eqs := one_le_systemWeight eqs
  have hsw_pos : 0 < systemWeight eqs := by linarith
  have h2d_nonneg : 0 ≤ 2 * targetDelta eqs tol := le_of_lt (by linarith [targetDelta_pos eqs htol])
  calc polyRadiusBound B.rad p
      ≤ polyWeight p * (2 * targetDelta eqs tol) := h1
    _ ≤ systemWeight eqs * (2 * targetDelta eqs tol) :=
        mul_le_mul_of_nonneg_right (polyWeight_le_systemWeight hp) h2d_nonneg
    _ = tol := by
        unfold targetDelta
        field_simp [ne_of_gt hsw_pos]

private lemma le_of_halvingsNeeded_eq_zero {δ r : ℝ} (hδ : 0 < δ)
    (h : halvingsNeeded δ r = 0) : r ≤ δ := by
  by_contra hnot
  have hr : δ < r := lt_of_not_ge hnot
  have hgt1 : (1 : ℝ) < r / δ := (one_lt_div hδ).mpr hr
  have hb_gt1 : 1 < Nat.ceil (r / δ) := by
    by_contra hle
    have hle1 : Nat.ceil (r / δ) ≤ 1 := Nat.le_of_not_lt hle
    have h1 : r / δ ≤ (Nat.ceil (r / δ) : ℝ) := Nat.le_ceil (r / δ)
    have h2 : (Nat.ceil (r / δ) : ℝ) ≤ 1 := by exact_mod_cast hle1
    linarith
  have hpos : 0 < Nat.clog 2 (Nat.ceil (r / δ)) := Nat.clog_pos (by norm_num) hb_gt1
  unfold halvingsNeeded at h
  rw [if_neg hnot] at h
  omega

private lemma solveBox_sound {n : ℕ} (eqs : List (Poly n)) (tol : ℝ) (htol : 0 < tol) :
    ∀ (fuel : ℕ) (B : Box n),
      radiusBudget (targetDelta eqs tol) B ≤ fuel →
      match solveBox eqs tol (targetDelta eqs tol) fuel B with
      | some y => y ∈ unitPolydisc n ∧ y ∈ unitBox n ∧ ∀ p ∈ eqs, ‖evalPoly y p‖ ≤ tol
      | none => ¬ ∃ x ∈ unitPolydisc n, B.mem x ∧ ∀ p ∈ eqs, evalPoly x p = 0 := by
  classical
  set δ := targetDelta eqs tol
  have hδ : 0 < δ := targetDelta_pos eqs htol
  intro fuel
  induction fuel with
  | zero =>
      intro B hbud
      have hbud0 : radiusBudget δ B = 0 := Nat.eq_zero_of_le_zero hbud
      have hall_le : ∀ i : Fin n, B.reRad i ≤ δ ∧ B.imRad i ≤ δ := by
        intro i
        have hterm0 : halvingsNeeded δ (B.reRad i) + halvingsNeeded δ (B.imRad i) = 0 :=
          (Finset.sum_eq_zero_iff.mp hbud0) i (Finset.mem_univ i)
        exact ⟨le_of_halvingsNeeded_eq_zero hδ (by omega),
          le_of_halvingsNeeded_eq_zero hδ (by omega)⟩
      unfold solveBox
      dsimp only
      split_ifs with hy hc
      · have hlr := (localRepair_sound eqs tol (clampVec B.center)
          (clampVec_mem_unitPolydisc B.center)).1
        exact ⟨hlr, unitPolydisc_subset_unitBox hlr, hy⟩
      · have hcm := clampVec_mem_unitPolydisc B.center
        exact ⟨hcm, unitPolydisc_subset_unitBox hcm, hc⟩
      · rintro ⟨x, hx, hBx, hzero⟩
        simp only [not_forall, not_le] at hc
        rcases hc with ⟨p, hp, hgt⟩
        have hbound : ‖evalPoly (clampVec B.center) p‖ ≤ polyRadiusBound B.rad p := by
          have hsub := norm_evalPoly_sub_le (clampVec B.center) x B.rad p
            (clampVec_mem_unitPolydisc B.center) hx (norm_clamp_sub_le_rad hx hBx)
          simpa [hzero p hp] using hsub
        have htol_le : polyRadiusBound B.rad p ≤ tol :=
          polyRadiusBound_le_tol htol hp (fun i _ => hall_le i)
        linarith
  | succ fuel ih =>
      intro B hbud
      unfold solveBox
      dsimp only
      split_ifs with hy hc hprune hsplit
      · have hlr := (localRepair_sound eqs tol (clampVec B.center)
          (clampVec_mem_unitPolydisc B.center)).1
        exact ⟨hlr, unitPolydisc_subset_unitBox hlr, hy⟩
      · have hcm := clampVec_mem_unitPolydisc B.center
        exact ⟨hcm, unitPolydisc_subset_unitBox hcm, hc⟩
      · rintro ⟨x, hx, hBx, hzero⟩
        rcases hprune with ⟨p, hp, hlt⟩
        have hbound : ‖evalPoly (clampVec B.center) p‖ ≤ polyRadiusBound B.rad p := by
          have hsub := norm_evalPoly_sub_le (clampVec B.center) x B.rad p
            (clampVec_mem_unitPolydisc B.center) hx (norm_clamp_sub_le_rad hx hBx)
          simpa [hzero p hp] using hsub
        linarith
      · set i := Classical.choose (Classical.choose_spec hsplit).2
        set isIm := !(decide (δ < B.reRad i))
        have hi_or : δ < B.reRad i ∨ δ < B.imRad i :=
          (Classical.choose_spec (Classical.choose_spec hsplit).2).2
        have hcond : if isIm then δ < B.imRad i else δ < B.reRad i := by
          by_cases hre : δ < B.reRad i
          · simp [isIm, hre]
          · simp only [isIm, decide_eq_false hre, Bool.not_false, ↓reduceIte]
            exact hi_or.resolve_left hre
        have hdec := radiusBudget_split_lt δ B i isIm hδ hcond
        have hbud1 : radiusBudget δ (B.split i isIm).1 ≤ fuel := Nat.lt_succ_iff.mp (lt_of_lt_of_le hdec.1 hbud)
        have hbud2 : radiusBudget δ (B.split i isIm).2 ≤ fuel := Nat.lt_succ_iff.mp (lt_of_lt_of_le hdec.2 hbud)
        have ih1 := ih (B.split i isIm).1 hbud1
        have ih2 := ih (B.split i isIm).2 hbud2
        cases h1 : solveBox eqs tol δ fuel (B.split i isIm).1 with
        | some sol =>
            rw [h1] at ih1
            exact ih1
        | none =>
            rw [h1] at ih1
            cases h2 : solveBox eqs tol δ fuel (B.split i isIm).2 with
            | some sol =>
                rw [h2] at ih2
                exact ih2
            | none =>
                rw [h2] at ih2
                rintro ⟨x, hx, hBx, hzero⟩
                rcases Box.mem_split i isIm hBx with hlo | hhi
                · exact ih1 ⟨x, hx, hlo, hzero⟩
                · exact ih2 ⟨x, hx, hhi, hzero⟩
      · rintro ⟨x, hx, hBx, hzero⟩
        simp only [not_forall, not_le] at hc
        rcases hc with ⟨p, hp, hgt⟩
        have hsmall : ∀ i ∈ polyVars p, B.reRad i ≤ δ ∧ B.imRad i ≤ δ := by
          intro i hi
          constructor
          · by_contra hnot
            exact hsplit ⟨p, hp, i, hi, Or.inl (lt_of_not_ge hnot)⟩
          · by_contra hnot
            exact hsplit ⟨p, hp, i, hi, Or.inr (lt_of_not_ge hnot)⟩
        have hbound : ‖evalPoly (clampVec B.center) p‖ ≤ polyRadiusBound B.rad p := by
          have hsub := norm_evalPoly_sub_le (clampVec B.center) x B.rad p
            (clampVec_mem_unitPolydisc B.center) hx (norm_clamp_sub_le_rad hx hBx)
          simpa [hzero p hp] using hsub
        have htol_le : polyRadiusBound B.rad p ≤ tol :=
          polyRadiusBound_le_tol htol hp hsmall
        linarith

private lemma solvePentagon_sound {n : ℕ} (eqs : List (Poly n)) (tol : ℝ) (htol : 0 < tol) :
    match solvePentagon eqs tol with
    | some y => y ∈ unitPolydisc n ∧ y ∈ unitBox n ∧ ∀ p ∈ eqs, ‖evalPoly y p‖ ≤ tol
    | none => ¬ ∃ x ∈ unitPolydisc n, ∀ p ∈ eqs, evalPoly x p = 0 := by
  have h := solveBox_sound eqs tol htol
    (radiusBudget (targetDelta eqs tol) (unitBoxInit n)) (unitBoxInit n) le_rfl
  unfold solvePentagon
  cases hsp : solveBox eqs tol (targetDelta eqs tol)
      (radiusBudget (targetDelta eqs tol) (unitBoxInit n)) (unitBoxInit n) with
  | some y =>
      rw [hsp] at h
      exact h
  | none =>
      rw [hsp] at h
      rintro ⟨x, hx, hzero⟩
      exact h ⟨x, hx, mem_unitBoxInit hx, hzero⟩

/-! ### Part 7: Compactness completeness characterization -/

private lemma isCompact_unitPolydisc (n : ℕ) : IsCompact (unitPolydisc n) := by
  have heq : unitPolydisc n = Set.pi Set.univ (fun _ : Fin n => Metric.closedBall (0 : ℂ) 1) := by
    ext x
    simp [unitPolydisc, Metric.mem_closedBall, dist_zero_right]
  rw [heq]
  exact isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1

private lemma continuous_evalFactor {n : ℕ} (f : Factor n) :
    Continuous (fun x : Fin n → ℂ => evalFactor x f) := by
  cases hf : f.2
  · simp only [evalFactor, hf, Bool.false_eq_true, ↓reduceIte]
    exact continuous_apply f.1
  · simp only [evalFactor, hf, ↓reduceIte]
    exact Complex.continuous_conj.comp (continuous_apply f.1)

private lemma continuous_prod_evalFactor {n : ℕ} (fs : List (Factor n)) :
    Continuous (fun x : Fin n → ℂ => (fs.map (evalFactor x)).prod) := by
  induction fs with
  | nil =>
      simp only [List.map_nil, List.prod_nil]
      exact continuous_const
  | cons f fs ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (continuous_evalFactor f).mul ih

private lemma continuous_evalTerm {n : ℕ} (t : Term n) :
    Continuous (fun x : Fin n → ℂ => evalTerm x t) := by
  simp only [evalTerm]
  exact continuous_const.mul (continuous_prod_evalFactor t.factors)

private lemma continuous_evalPoly {n : ℕ} (p : Poly n) :
    Continuous (fun x : Fin n → ℂ => evalPoly x p) := by
  induction p with
  | nil =>
      simp only [evalPoly, List.map_nil, List.sum_nil]
      exact continuous_const
  | cons t ps ih =>
      simp only [evalPoly, List.map_cons, List.sum_cons]
      exact (continuous_evalTerm t).add ih

private lemma exact_sol_iff_solvePentagon_isSome {n : ℕ} (eqs : List (Poly n)) :
    (∃ x ∈ unitPolydisc n, ∀ p ∈ eqs, evalPoly x p = 0) ↔
      ∀ tol : ℝ, 0 < tol → (solvePentagon eqs tol).isSome := by
  constructor
  · intro hex tol htol
    have h := solvePentagon_sound eqs tol htol
    cases hsp : solvePentagon eqs tol with
    | some y => rfl
    | none =>
        rw [hsp] at h
        exact False.elim (h hex)
  · intro hall
    have hseq : ∀ k : ℕ, ∃ y ∈ unitPolydisc n,
        ∀ p ∈ eqs, ‖evalPoly y p‖ ≤ 1 / ((k : ℝ) + 1) := by
      intro k
      set ε : ℝ := 1 / ((k : ℝ) + 1)
      have htol : (0 : ℝ) < ε := by positivity
      have his := hall ε htol
      have hs := solvePentagon_sound eqs ε htol
      cases hsp : solvePentagon eqs ε with
      | none =>
          rw [hsp] at his
          simp at his
      | some y =>
          rw [hsp] at hs
          exact ⟨y, hs.1, hs.2.2⟩
    choose y hy_mem hy_res using hseq
    rcases (isCompact_unitPolydisc n).tendsto_subseq hy_mem with ⟨x, hx_mem, φ, hφ_mono, hφ_tend⟩
    refine ⟨x, hx_mem, fun p hp => ?_⟩
    have hcont : Continuous (fun z : Fin n → ℂ => ‖evalPoly z p‖) :=
      (continuous_evalPoly p).norm
    have htend : Filter.Tendsto (fun k => ‖evalPoly (y (φ k)) p‖)
        Filter.atTop (nhds ‖evalPoly x p‖) :=
      (hcont.tendsto x).comp hφ_tend
    have hle : ∀ k : ℕ, ‖evalPoly (y (φ k)) p‖ ≤ 1 / ((k : ℝ) + 1) := by
      intro k
      have hk : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφ_mono.id_le k
      calc ‖evalPoly (y (φ k)) p‖
          ≤ 1 / ((φ k : ℝ) + 1) := hy_res (φ k) p hp
        _ ≤ 1 / ((k : ℝ) + 1) := by
            apply one_div_le_one_div_of_le (by positivity) (by linarith)
    have hnorm_le : ‖evalPoly x p‖ ≤ 0 :=
      le_of_tendsto_of_tendsto htend tendsto_one_div_add_atTop_nhds_zero_nat
        (Filter.Eventually.of_forall hle)
    exact norm_le_zero_iff.mp hnorm_le

end OMA.S_mo_177123_Proof

theorem OMA.solution : type_of% @OMA.S_mo_177123.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n r k l s c x M A B C D E
    exact ⟨OMA.S_mo_177123_Proof.evalMatrix_conjTransposeSpec x M,
      OMA.S_mo_177123_Proof.evalPoly_pentagonResidual x A B C D E⟩
  · intro d U hU i j
    exact OMA.S_mo_177123_Proof.unitary_entry_bounds U hU i j
  · intro n eqs tol c hc
    exact OMA.S_mo_177123_Proof.localRepair_sound eqs tol c hc
  · intro n x y r p hx hy hr
    exact OMA.S_mo_177123_Proof.norm_evalPoly_sub_le x y r p hx hy hr
  · intro n δ B i isIm hδ hgt
    exact OMA.S_mo_177123_Proof.radiusBudget_split_lt δ B i isIm hδ hgt
  · intro n eqs tol htol
    exact OMA.S_mo_177123_Proof.solvePentagon_sound eqs tol htol
  · intro n eqs
    exact OMA.S_mo_177123_Proof.exact_sol_iff_solvePentagon_isSome eqs
