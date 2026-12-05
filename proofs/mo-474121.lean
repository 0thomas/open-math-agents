import OMAStatements.S_mo_474121
import Mathlib

open OMA.S_mo_474121

def OMA.P474 : Fin 4 → Fin 2 → ℝ := ![![1, 0], ![0, 1], ![-1, 0], ![0, -1]]

lemma OMA.lt474 (a : Fin 2 → ℝ) (i j : Fin 2) :
    levelTwo OMA.P474 a i j =
      a i * a j * (if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0) := by
  unfold levelTwo
  congr 1
  fin_cases i <;> fin_cases j <;>
    simp [OMA.P474, Fin.sum_univ_four, Finset.sum_filter] <;> norm_num

lemma OMA.part1a (d : ℕ) (p : Fin d → ℝ) :
    ConvexOn ℝ Set.univ (fun a => ∑ i, |levelOne p a i|) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht _ => ?_⟩
  simp only [levelOne, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  calc |(s * x i + t * y i) * p i| = |s * (x i * p i) + t * (y i * p i)| := by ring_nf
    _ ≤ |s * (x i * p i)| + |t * (y i * p i)| := abs_add_le _ _
    _ = s * |x i * p i| + t * |y i * p i| := by
      rw [abs_mul, abs_mul t, abs_of_nonneg hs, abs_of_nonneg ht]

lemma OMA.part1b (d : ℕ) (p : Fin d → ℝ) :
    ConvexOn ℝ Set.univ (fun a => Real.sqrt (oneNormSq (levelOne p a))) := by
  have key : ∀ a : Fin d → ℝ, Real.sqrt (oneNormSq (levelOne p a)) =
      ‖(WithLp.toLp 2 (fun i => a i * p i) : EuclideanSpace ℝ (Fin d))‖ := by
    intro a
    rw [EuclideanSpace.norm_eq]
    simp [oneNormSq, levelOne]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← abs_mul, sq_abs]
  refine ⟨convex_univ, fun x _ y _ s t hs ht _ => ?_⟩
  simp only [key]
  have h : (WithLp.toLp 2 (fun i => (s • x + t • y) i * p i) : EuclideanSpace ℝ (Fin d)) =
      s • (WithLp.toLp 2 (fun i => x i * p i) : EuclideanSpace ℝ (Fin d)) +
        t • (WithLp.toLp 2 (fun i => y i * p i) : EuclideanSpace ℝ (Fin d)) := by
    ext i
    simp
    ring
  rw [h]
  calc _ ≤ ‖s • (WithLp.toLp 2 (fun i => x i * p i) : EuclideanSpace ℝ (Fin d))‖ +
        ‖t • (WithLp.toLp 2 (fun i => y i * p i) : EuclideanSpace ℝ (Fin d))‖ := norm_add_le _ _
    _ = _ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
      rfl

lemma OMA.part2a : ¬ ConvexOn ℝ Set.univ (fun a => ∑ i, ∑ j, |levelTwo OMA.P474 a i j|) := by
  intro h
  have := h.2 (Set.mem_univ ![1, 0]) (Set.mem_univ ![0, 1]) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp [Fin.sum_univ_two, OMA.lt474] at this
  norm_num at this

lemma OMA.part2b : ¬ ConvexOn ℝ Set.univ
    (fun a => Real.sqrt (twoNormSq (levelTwo OMA.P474 a))) := by
  intro h
  have := h.2 (Set.mem_univ ![1, 0]) (Set.mem_univ ![0, 1]) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp [twoNormSq, Fin.sum_univ_two, OMA.lt474] at this
  norm_num at this
  linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 8 by norm_num)]

theorem OMA.solution : type_of% @OMA.S_mo_474121.main := by
  exact ⟨fun d p => ⟨OMA.part1a d p, OMA.part1b d p⟩, OMA.P474, OMA.part2a, OMA.part2b⟩
