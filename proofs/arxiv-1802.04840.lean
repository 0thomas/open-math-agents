import OMAStatements.S_arxiv_1802_04840

open scoped Manifold
open OMA.S_arxiv_1802_04840

theorem OMA.solution : type_of% @OMA.S_arxiv_1802_04840.main := by
  intro E H M _ _ _ I _ _ h κ hp hd x
  have hx : h x ≠ 0 := (hp x).ne'
  have weight (p : ℝ) :
      HasMFDerivAt I 𝓘(ℝ, ℝ) (fun y => h y ^ p) x ((-p * h x ^ p) • κ x) := by
    have outer := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hx)).hasFDerivAt.hasMFDerivAt
    have heq :
        (ContinuousLinearMap.toSpanSingleton ℝ (p * h x ^ (p - 1))).comp
          ((-h x) • κ x) = (-p * h x ^ p) • κ x := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul, Real.rpow_sub_one hx]
      field_simp <;> ring
    rw [← heq]
    exact outer.comp x (hd x)
  constructor
  · simpa only [neg_div] using weight (1 / 2)
  · simpa only [neg_neg] using weight (-(1 / 2))
