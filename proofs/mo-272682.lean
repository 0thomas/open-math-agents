import OMAStatements.S_mo_272682
import Mathlib

open MeasureTheory ProbabilityTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_272682.main := by
  intro Ω _ P _ m B w hmeas hmarg s t hs ht
  intro X
  have hL : ∀ i r, r ∈ Icc (0 : ℝ) 1 → MemLp (B i r) 2 P := by
    intro i r hr
    have h1 : MemLp id 2 (P.map (B i r)) := by
      rw [hmarg i r hr]
      exact memLp_id_gaussianReal' 2 (by simp)
    exact h1.comp_of_map (hmeas i r).aemeasurable
  have hmean : ∀ i r, r ∈ Icc (0 : ℝ) 1 → ∫ ω, B i r ω ∂P = 0 := by
    intro i r hr
    have h : ∫ y, y ∂(P.map (B i r)) = ∫ ω, B i r ω ∂P :=
      integral_map (hmeas i r).aemeasurable aestronglyMeasurable_id
    rw [← h, hmarg i r hr, integral_id_gaussianReal]
  have hLw : ∀ i r, r ∈ Icc (0 : ℝ) 1 → MemLp (fun ω => w i r * B i r ω) 2 P :=
    fun i r hr => (hL i r hr).const_mul _
  have h2 : covariance (X s) (X t) P
      = ∑ i, ∑ j, w i s * w j t * covariance (B i s) (B j t) P := by
    show covariance (fun ω => ∑ i, w i s * B i s ω) (fun ω => ∑ i, w i t * B i t ω) P = _
    rw [covariance_fun_sum_fun_sum (fun i => hLw i s hs) (fun j => hLw j t ht)]
    simp only [covariance_const_mul_left, covariance_const_mul_right]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  refine ⟨?_, h2, ?_⟩
  · show ∫ ω, ∑ i, w i s * B i s ω ∂P = 0
    rw [integral_finsetSum _ (fun i _ => (hLw i s hs).integrable one_le_two)]
    simp [integral_const_mul, fun i => hmean i s hs]
  · intro hind hcov
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [hcov i]; ring
    · intro j _ hji
      have h0 := (hind.indepFun (Ne.symm hji)).comp measurable_fst measurable_snd
      have hindep : IndepFun (B i s) (B j t) P := h0
      rw [hindep.covariance_eq_zero (hL i s hs) (hL j t ht), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
