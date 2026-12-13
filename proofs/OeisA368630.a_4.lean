import FormalConjectures.OEIS.«368630»

open PowerSeries Finset OeisA368630

noncomputable section

private lemma cs (F D : ℚ⟦X⟧) (n : ℕ) :
    coeff n (F.subst (X * D)) = ∑ k ∈ range (n + 1), coeff k F * coeff (n - k) (D ^ k) := by
  rw [coeff_subst' (.of_constantCoeff_zero' (by simp)),
    finsum_eq_sum_of_support_subset _ (s := range (n + 1)) fun k hk => by
      by_contra h; exact hk (by simp_all [mul_pow, coeff_X_pow_mul'])]
  exact sum_congr rfl fun k hk => by simp [mul_pow, coeff_X_pow_mul', Nat.lt_succ_iff.1 (mem_range.1 hk)]

private def Hz (F : ℚ⟦X⟧) := ∀ n, ∃ z : ℤ, (n.factorial : ℚ) * coeff n F = z

private lemma hm {F G : ℚ⟦X⟧} (hF : Hz F) (hG : Hz G) : Hz (F * G) := fun n => by
  choose f hf using hF; choose g hg using hG
  refine ⟨∑ p ∈ antidiagonal n, n.choose p.2 * f p.1 * g p.2, ?_⟩
  rw [coeff_mul, mul_sum]; push_cast
  refine sum_congr rfl fun ⟨i, j⟩ hp => ?_
  obtain rfl := HasAntidiagonal.mem_antidiagonal.1 hp
  dsimp only; rw [← hf, ← hg, ← Nat.add_choose_mul_factorial_mul_factorial i j]; push_cast; ring

private lemma hp {F : ℚ⟦X⟧} (hF : Hz F) (k : ℕ) : Hz (F ^ k) := by
  induction k with
  | zero => exact fun n => ⟨if n = 0 then 1 else 0, by rw [pow_zero, coeff_one]; split_ifs <;> simp_all⟩
  | succ k ih => exact pow_succ F k ▸ hm ih hF

private lemma hsub {F D : ℚ⟦X⟧} (hF : Hz F) (hD : Hz D) : Hz (F.subst (X * D)) := fun n => by
  choose f hf using hF; choose g hg using fun k => hp hD k
  refine ⟨∑ k ∈ range (n + 1), n.choose k * f k * g k (n - k), ?_⟩
  rw [cs, mul_sum]; push_cast
  refine sum_congr rfl fun k hk => ?_
  rw [← hf, ← hg, ← Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.1 (mem_range.1 hk))]
  push_cast; ring

private lemma hs (D : ℚ⟦X⟧) : HasSubst (X * D) := .of_constantCoeff_zero' (by simp)

private lemma K (h : ℚ⟦X⟧) {a b : ℚ⟦X⟧} {e : ℕ} (ha : HasSubst a) (hb : HasSubst b)
    (H : X ^ e ∣ a - b) : X ^ e ∣ h.subst a - h.subst b :=
  X_pow_dvd_iff.2 fun n hn => by
    rw [map_sub, coeff_subst' ha, coeff_subst' hb, sub_eq_zero]
    refine finsum_congr fun k => ?_
    obtain ⟨q, hq⟩ := H.trans (sub_dvd_pow_sub_pow a b k)
    rw [sub_eq_iff_eq_add.1 hq]; simp [coeff_X_pow_mul', hn.not_ge]

private def Φ (B : ℚ⟦X⟧) : ℚ⟦X⟧ := subst (X * B ^ 2) (subst (X * B ^ 3) (exp ℚ) : ℚ⟦X⟧)

private lemma ct {B C : ℚ⟦X⟧} {n : ℕ} (h : X ^ n ∣ B - C) : X ^ (n + 1) ∣ Φ B - Φ C := by
  have e k : X ^ (n + 1) ∣ X * B ^ k - X * C ^ k := by
    rw [← mul_sub, pow_succ']; exact mul_dvd_mul_left X (h.trans (sub_dvd_pow_sub_pow _ _ _))
  rw [Φ, Φ, ← sub_add_sub_cancel _ (subst (X * C ^ 2) (subst (X * B ^ 3) (exp ℚ) : ℚ⟦X⟧)),
    ← subst_sub (hs _)]
  refine dvd_add (K _ (hs _) (hs _) (e 2)) ?_
  obtain ⟨q, hq⟩ := K _ (hs _) (hs _) (e 3)
  rw [hq, subst_mul (hs _), subst_pow (hs _), subst_X (hs _), mul_pow, mul_assoc]
  exact dvd_mul_right _ _

private def it : ℕ → ℚ⟦X⟧ | 0 => 1 | k + 1 => Φ (it k)

private lemma stab {n m : ℕ} (h : n ≤ m) : X ^ n ∣ it m - it n := by
  have itd k : X ^ k ∣ it (k + 1) - it k := by induction k with | zero => simp | succ k ih => exact ct ih
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    rw [← sub_add_sub_cancel _ (it m)]
    exact dvd_add ((pow_dvd_pow X (by omega)).trans (itd m)) ih

private def L : ℚ⟦X⟧ := mk fun n => coeff n (it (n + 1))

private lemma La (n : ℕ) : X ^ n ∣ L - it n := X_pow_dvd_iff.2 fun k hk => by
  have := X_pow_dvd_iff.1 (stab (show k + 1 ≤ n by omega)) k (by omega)
  simp only [map_sub, L, coeff_mk] at this ⊢; linarith

private lemma sp : ∃ c, IsGeneratingSequence c := by
  have he : Hz (exp ℚ) := fun n => ⟨1, by simp [coeff_exp, Nat.factorial_ne_zero]⟩
  have Lz : Hz L := fun n => by
    have hi k : Hz (it k) := by
      induction k with
      | zero => simpa [it] using hp he 0
      | succ k ih => exact hsub (hsub he (hp ih 3)) (hp ih 2)
    obtain ⟨z, h⟩ := hi (n + 1) n; exact ⟨z, by simpa [L] using h⟩
  set F : ℚ⟦X⟧ := subst (X * L ^ 3) (exp ℚ) with hF
  choose c hc using hsub he (hp Lz 3)
  have hE : egf c = F := by ext n; simp [egf, ← hc, Nat.factorial_ne_zero, F]
  refine ⟨c, ?_⟩; rw [IsGeneratingSequence, hE]
  have hF0 : constantCoeff F = 1 := by rw [← coeff_zero_eq_constantCoeff_apply, hF, cs]; simp
  have hL : subst (X * L ^ 2) F = L := by
    ext n
    have h1 := X_pow_dvd_iff.1 (ct (La (n + 1))) n (by omega)
    have h2 : coeff n (L - Φ (it (n + 1))) = 0 := X_pow_dvd_iff.1 (La (n + 2)) n (by omega)
    simp only [map_sub, Φ] at h1 h2; linarith
  have hiF : F⁻¹ * F = 1 := PowerSeries.inv_mul_cancel F (by simp [hF0])
  have hi : subst (X * L ^ 2) F⁻¹ * L = 1 := by
    have := congrArg (subst (X * L ^ 2)) hiF
    rwa [subst_mul (hs _), hL, ← coe_substAlgHom (hs _), map_one, coe_substAlgHom] at this
  have hGH : subst (X * L ^ 2) (X * F⁻¹ ^ 2) = X := by
    rw [subst_mul (hs _), subst_X (hs _), subst_pow (hs _)]
    linear_combination X * (subst (X * L ^ 2) F⁻¹ * L + 1) * hi
  have hu : IsUnit (coeff 1 (X * L ^ 2)) := by
    have L0 : constantCoeff L = 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; simp [L, it, Φ, cs, coeff_exp]
    simp [coeff_succ_X_mul, L0]
  have hJ := HasSubst.substInvOfIsUnit _ hu
  have hHJ := subst_substInvOfIsUnit_right (X * L ^ 2) (by simp) hu
  have hGJ := congrArg (subst ((X * L ^ 2).substInvOfIsUnit hu)) hGH
  rw [subst_comp_subst_apply (hs _) hJ, hHJ, X_subst, subst_X hJ] at hGJ
  have hLG : subst (X * F⁻¹ ^ 2) L = F := by
    rw [← hL, subst_comp_subst_apply (hs _) (hs _), hGJ, hHJ, X_subst]
  refine ⟨hF0, ?_⟩
  show subst (X * F⁻¹ ^ 2) (subst (X * L ^ 3) (exp ℚ)) = _
  rw [subst_comp_subst_apply (hs _) (hs _), subst_mul (hs _), subst_X (hs _), subst_pow (hs _), hLG]
  congr 1; linear_combination X * F * (F⁻¹ * F + 1) * hiF

end

theorem OMA.solution : type_of% @OeisA368630.a_4 := by
  obtain ⟨h0, h2⟩ : IsGeneratingSequence a := Classical.epsilon_spec sp
  have hi := PowerSeries.mul_inv_cancel (egf a) (by simp [h0])
  have c1 := congr(coeff 1 $h2)
  have c2 := congr(coeff 2 $h2)
  have c3 := congr(coeff 3 $h2)
  have c4 := congr(coeff 4 $h2)
  have i1 := congr(coeff 1 $hi)
  have i2 := congr(coeff 2 $hi)
  have i3 := congr(coeff 3 $hi)
  rw [coeff_mul] at i1 i2 i3
  norm_num [cs, pow_succ, coeff_mul, Nat.antidiagonal_succ, sum_range_succ, constantCoeff_inv, h0] at c1 c2 c3 c4 i1 i2 i3
  have e4 : coeff 4 (egf a) = a 4 / 24 := by norm_num [egf]
  exact_mod_cast (show (a 4 : ℚ) = 4933 by grind)
