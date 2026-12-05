import OMAStatements.S_mo_361037
import Mathlib

open MeasureTheory Set

/-- Normalising a posterior that was reweighted by a ratio `r` with `w1 * r = wk` on the cell. -/
theorem OMA.aux_361037 (f w1 wk r : ℝ → ℝ)
    (hr : ∀ x ∈ Ioo (0 : ℝ) 1, w1 x * r x = wk x)
    (hZ : (∫ x in Ioo (0 : ℝ) 1, f x * w1 x) ≠ 0) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
    f s * wk s / (∫ x in Ioo (0 : ℝ) 1, f x * wk x) =
      (f s * w1 s / (∫ x in Ioo (0 : ℝ) 1, f x * w1 x) * r s) /
        (∫ x in Ioo (0 : ℝ) 1, f x * w1 x / (∫ y in Ioo (0 : ℝ) 1, f y * w1 y) * r x) := by
  have key : (∫ x in Ioo (0 : ℝ) 1, f x * w1 x / (∫ y in Ioo (0 : ℝ) 1, f y * w1 y) * r x) =
      (∫ x in Ioo (0 : ℝ) 1, f x * wk x) / (∫ y in Ioo (0 : ℝ) 1, f y * w1 y) := by
    rw [← MeasureTheory.integral_div]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    simp only
    rw [← hr x hx]
    ring
  rw [key, ← hr s hs]
  by_cases hk : (∫ x in Ioo (0 : ℝ) 1, f x * wk x) = 0
  · simp [hk]
  · field_simp

theorem OMA.solution : type_of% @OMA.S_mo_361037.main := by
  intro f
  dsimp only
  refine ⟨?_, ?_⟩
  · intro lam k _ hZ s hs
    refine OMA.aux_361037 f (fun s => Real.exp (-lam * s) * s ^ 1)
      (fun s => Real.exp (-lam * s) * s ^ k) (fun x => x ^ k / x) ?_ hZ s hs
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    field_simp
  · intro n k _ _ hZ s hs
    refine OMA.aux_361037 f (fun s => s ^ 1 * (1 - s) ^ (n - 1))
      (fun s => s ^ k * (1 - s) ^ (n - k))
      (fun x => x ^ k * (1 - x) ^ (n - k) / (x * (1 - x) ^ (n - 1))) ?_ hZ s hs
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
    field_simp
