import OMAStatements.S_arxiv_2511_21014

open OMA.S_arxiv_2511_21014

namespace OMA.P_arxiv_2511_21014

variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
variable {q r : K} {x y z : A}

lemma swaps (h : q * r = 1) (hxy : QRelation q r x y z) (hzx : QRelation q r z x y) :
    y * x = q ^ 2 • (x * y) - (q * (q ^ 2 - r ^ 2)) • z ∧
    z * x = r ^ 2 • (x * z) + (r * (q ^ 2 - r ^ 2)) • y := by
  have hrq : r * q = 1 := by rwa [mul_comm]
  unfold QRelation at hxy hzx
  have hy := congrArg (fun a : A => q • a) hxy
  have hz := congrArg (fun a : A => r • a) hzx
  simp only [smul_sub, smul_smul, h, one_smul, ← pow_two] at hy
  simp only [smul_sub, smul_smul, hrq, one_smul, ← pow_two] at hz
  constructor
  · calc
      y * x = q ^ 2 • (x * y) - (q ^ 2 • (x * y) - y * x) := by abel
      _ = _ := by rw [hy]
  · calc
      z * x = r ^ 2 • (x * z) + (z * x - r ^ 2 • (x * z)) := by abel
      _ = _ := by rw [hz]

lemma swaps_right (h : q * r = 1) (hxy : QRelation q r x y z)
    (hzx : QRelation q r z x y) (a : A) :
    y * (x * a) = q ^ 2 • (x * (y * a)) - (q * (q ^ 2 - r ^ 2)) • (z * a) ∧
    z * (x * a) = r ^ 2 • (x * (z * a)) + (r * (q ^ 2 - r ^ 2)) • (y * a) := by
  obtain ⟨hyx, hzx'⟩ := swaps h hxy hzx
  constructor
  · rw [← mul_assoc, hyx]
    simp only [sub_mul, smul_mul_assoc, mul_assoc]
  · rw [← mul_assoc, hzx']
    simp only [add_mul, smul_mul_assoc, mul_assoc]

lemma rotate (h : q * r = 1) (hxy : QRelation q r x y z) (hzx : QRelation q r z x y) :
    casimir q r y z x = casimir q r x y z := by
  obtain ⟨hyx, hzx'⟩ := swaps h hxy hzx
  have hy := fun a => (swaps_right h hxy hzx a).1
  simp only [casimir, hy, hyx, hzx', mul_add, mul_sub, mul_smul_comm, mul_assoc]
  match_scalars <;> grind

lemma commute_first (h : q * r = 1) (hxy : QRelation q r x y z)
    (hzx : QRelation q r z x y) :
    x * casimir q r x y z = casimir q r x y z * x := by
  obtain ⟨hyx, hzx'⟩ := swaps h hxy hzx
  have hy := fun a => (swaps_right h hxy hzx a).1
  have hz := fun a => (swaps_right h hxy hzx a).2
  simp only [casimir, add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm,
    mul_assoc, hyx, hzx', hy, hz]
  match_scalars <;> grind

end OMA.P_arxiv_2511_21014

open OMA.P_arxiv_2511_21014

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_21014.main := by
  intro K A _ _ _ q r h x y z hxy hzx hyz
  let S : Set A := {x, y, z}
  have hx : x ∈ Algebra.adjoin K S := Algebra.subset_adjoin (by simp [S])
  have hy : y ∈ Algebra.adjoin K S := Algebra.subset_adjoin (by simp [S])
  have hz : z ∈ Algebra.adjoin K S := Algebra.subset_adjoin (by simp [S])
  constructor
  · unfold casimir
    exact sub_mem
      (add_mem (add_mem (Subalgebra.smul_mem _ (mul_mem hx hx) _)
        (Subalgebra.smul_mem _ (mul_mem hy hy) _)) (Subalgebra.smul_mem _ (mul_mem hz hz) _))
      (Subalgebra.smul_mem _ (mul_mem hx (mul_mem hy hz)) _)
  · have hx' := commute_first h hxy hzx
    have hy' := commute_first h hyz hxy
    have hz' := commute_first h hzx hyz
    have hrot := rotate h hxy hzx
    rw [hrot] at hy'
    rw [rotate h hyz hxy, hrot] at hz'
    have hle : Algebra.adjoin K S ≤ Subalgebra.centralizer K {casimir q r x y z} := by
      apply Algebra.adjoin_le
      intro a ha
      change a ∈ ({x, y, z} : Set A) at ha
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl | rfl
      · exact (Subalgebra.mem_centralizer_iff K).mpr (by simpa using hx'.symm)
      · exact (Subalgebra.mem_centralizer_iff K).mpr (by simpa using hy'.symm)
      · exact (Subalgebra.mem_centralizer_iff K).mpr (by simpa using hz'.symm)
    exact (Subalgebra.mem_centralizer_iff K).mpr fun a ha =>
      (((Subalgebra.mem_centralizer_iff K).mp (hle ha)) _ (Set.mem_singleton _)).symm
