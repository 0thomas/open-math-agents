import FormalConjectures.OEIS.«396843»

open PowerSeries OeisA396843

noncomputable section

def u (f : ℤ⟦X⟧) : ℤ⟦X⟧ := X * f - 3 * X * f ^ 2
def o (f : ℤ⟦X⟧) : ℤ⟦X⟧ := f.subst (u f)

def f : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => -coeff (n + 3) (o (mk fun i => if _ : i < n + 2 then f i else 0))

theorem OMA.solution : type_of% @OeisA396843.a_2 := by
  have hs (g : ℤ⟦X⟧) : HasSubst (u g) := .of_constantCoeff_zero' (by simp [u])
  have hX : o X = X ^ 2 - 3 * X ^ 3 := by rw [o, subst_X (hs _)]; unfold u; ring
  have L (a b : ℤ⟦X⟧) (k m : ℕ) (hb0 : constantCoeff b = 0) (hb1 : coeff 1 b = 1)
      (H : ∀ i < k + 2, coeff i a = coeff i b) (hm : m < k + 4) :
      coeff m (o a) - coeff m (o b) = coeff m (X * (a - b)) := by
    have ha0 : constantCoeff a = 0 := by simpa [hb0] using H 0 (by omega)
    have H' : X ^ (k + 2) ∣ a - b := X_pow_dvd_iff.2 fun i hi => by simp [H i hi]
    have hv : X ^ (k + 2) ∣ (a - 3 * a ^ 2) - (b - 3 * b ^ 2) := H'.trans ⟨1 - 3 * (a + b), by ring⟩
    obtain ⟨q, hq⟩ := H'
    obtain ⟨s, hs'⟩ := X_dvd_iff.2 (show constantCoeff (a + b) = 0 by simp [ha0, hb0])
    have hu {h : ℤ⟦X⟧} (h0 : constantCoeff h = 0) (j : ℕ) (hj : m < 2 * j) : coeff m (u h ^ j) = 0 := by
      obtain ⟨r, rfl⟩ := X_dvd_iff.2 h0
      exact X_pow_dvd_iff.1 ⟨(r - 3 * X * r ^ 2) ^ j, by rw [pow_mul, ← mul_pow]; unfold u; ring⟩ m hj
    have hsub : coeff m ((a - X).subst (u a)) = coeff m ((b - X).subst (u b)) := by
      rw [coeff_subst' (hs a), coeff_subst' (hs b)]
      refine finsum_congr fun i => ?_
      rcases i with _ | _ | i
      · simp [ha0, hb0]
      · simp [H 1 (by omega), hb1]
      · by_cases hi : m < 2 * (i + 2)
        · simp [hu ha0 _ hi, hu hb0 _ hi]
        · have hpow : X ^ (2 + (k + 2)) ∣ u a ^ (i + 2) - u b ^ (i + 2) := by
            rw [show u a = X * (a - 3 * a ^ 2) by unfold u; ring,
                show u b = X * (b - 3 * b ^ 2) by unfold u; ring, mul_pow, mul_pow, ← mul_sub, pow_add]
            exact mul_dvd_mul (pow_dvd_pow X (by omega)) (hv.trans (sub_dvd_pow_sub_pow _ _ _))
          simp [H (i + 2) (by omega), sub_eq_zero.1 (by simpa using X_pow_dvd_iff.1 hpow m (by omega))]
    have h0 := X_pow_dvd_iff.1 (⟨-3 * q * s, by
      rw [show u a - u b - X * (a - b) = -3 * X * (a - b) * (a + b) by unfold u; ring, hq, hs']; ring⟩ :
      X ^ (k + 4) ∣ u a - u b - X * (a - b)) m hm
    simp only [o, subst_sub (hs _), subst_X (hs _), map_sub] at hsub h0 ⊢
    linarith
  have hS : SourceEquation series := Classical.epsilon_spec ⟨mk f, by simp [f], by simp [f], by
    ext m
    change coeff m (o (mk f)) = coeff m (X ^ 2)
    by_cases hm : m < 3
    · have h := L (mk f) X 0 m (by simp) (by simp) (fun i hi => by interval_cases i <;> simp [f]) (by omega)
      rw [hX] at h
      interval_cases m <;> simp [f, coeff_succ_X_mul, coeff_X_pow, coeff_mul_X_pow'] at h ⊢ <;> linarith
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
      let p : ℤ⟦X⟧ := mk fun i => if _ : i < n + 2 then f i else 0
      have h := L (mk f) p n (n + 3) (by simp [p, f]) (by simp [p, f]) (fun i hi => by simp [p, hi]) (by omega)
      rw [coeff_succ_X_mul, map_sub, coeff_mk, f, show coeff (n + 2) p = 0 by simp [p]] at h
      rw [coeff_X_pow, if_neg (by omega)]
      linarith⟩
  have h := L series X 0 3 (by simp) (by simp) (fun i hi => by interval_cases i <;> simp [hS.1, hS.2.1]) (by omega)
  rw [show o series = X ^ 2 from hS.2.2, hX] at h
  simp [coeff_succ_X_mul, coeff_X, coeff_mul_X_pow', map_ofNat] at h
  rw [a]; linarith

end
