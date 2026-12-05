import OMAStatements.S_mo_277648
import Mathlib

open Matrix OMA.S_mo_277648

lemma OMA.A277 (v : Triple) (i j : Fin 3) : v i ⨯₃ v j ∈ signed (crosses v) := by
  fin_cases i <;> fin_cases j
  · exact Or.inl (cross_self _)
  · exact Or.inr ⟨2, Or.inl rfl⟩
  · exact Or.inr ⟨1, Or.inr (cross_anticomm (v 2) (v 0)).symm⟩
  · exact Or.inr ⟨2, Or.inr (cross_anticomm (v 0) (v 1)).symm⟩
  · exact Or.inl (cross_self _)
  · exact Or.inr ⟨0, Or.inl rfl⟩
  · exact Or.inr ⟨1, Or.inl rfl⟩
  · exact Or.inr ⟨0, Or.inr (cross_anticomm (v 1) (v 2)).symm⟩
  · exact Or.inl (cross_self _)

lemma OMA.B277 (v : Triple) {x : Vec} (hx : x ∈ signed (crosses v)) :
    -x ∈ signed (crosses v) := by
  rcases hx with rfl | ⟨i, rfl | rfl⟩
  · exact Or.inl neg_zero
  · exact Or.inr ⟨i, Or.inr rfl⟩
  · exact Or.inr ⟨i, Or.inl (neg_neg _)⟩

lemma OMA.part1_277 (v : Triple) :
    {z | ∃ a ∈ Set.range v, ∃ b ∈ Set.range v, a ⨯₃ b = z} = signed (crosses v) ∧
      {z | ∃ a ∈ signed v, ∃ b ∈ signed v, a ⨯₃ b = z} = signed (crosses v) := by
  have h1 : signed (crosses v) ⊆
      {z | ∃ a ∈ Set.range v, ∃ b ∈ Set.range v, a ⨯₃ b = z} := by
    rintro z (rfl | ⟨k, rfl | rfl⟩)
    · exact ⟨v 0, ⟨0, rfl⟩, v 0, ⟨0, rfl⟩, cross_self _⟩
    · fin_cases k
      · exact ⟨v 1, ⟨1, rfl⟩, v 2, ⟨2, rfl⟩, rfl⟩
      · exact ⟨v 2, ⟨2, rfl⟩, v 0, ⟨0, rfl⟩, rfl⟩
      · exact ⟨v 0, ⟨0, rfl⟩, v 1, ⟨1, rfl⟩, rfl⟩
    · fin_cases k
      · exact ⟨v 2, ⟨2, rfl⟩, v 1, ⟨1, rfl⟩, (cross_anticomm (v 1) (v 2)).symm⟩
      · exact ⟨v 0, ⟨0, rfl⟩, v 2, ⟨2, rfl⟩, (cross_anticomm (v 2) (v 0)).symm⟩
      · exact ⟨v 1, ⟨1, rfl⟩, v 0, ⟨0, rfl⟩, (cross_anticomm (v 0) (v 1)).symm⟩
  have h2 : Set.range v ⊆ signed v := by
    rintro _ ⟨i, rfl⟩
    exact Or.inr ⟨i, Or.inl rfl⟩
  refine ⟨Set.Subset.antisymm ?_ h1, Set.Subset.antisymm ?_ ?_⟩
  · rintro z ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact OMA.A277 v i j
  · rintro z ⟨a, ha, b, hb, rfl⟩
    rcases ha with rfl | ⟨i, rfl | rfl⟩ <;> rcases hb with rfl | ⟨j, rfl | rfl⟩ <;>
      (try simp only [map_neg, map_zero, LinearMap.neg_apply, LinearMap.zero_apply, neg_neg,
        neg_zero]) <;>
      first
        | exact Or.inl rfl
        | exact OMA.A277 v _ _
        | exact OMA.B277 v (OMA.A277 v _ _)
  · intro z hz
    obtain ⟨a, ha, b, hb, hab⟩ := h1 hz
    exact ⟨a, h2 ha, b, h2 hb, hab⟩

lemma OMA.radius_smul277 (t : ℝ) (w : Triple) : radius (t • w) = |t| * radius w := by
  unfold radius
  simp only [Pi.smul_apply, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
  rw [mul_max_of_nonneg _ _ (abs_nonneg t), mul_max_of_nonneg _ _ (abs_nonneg t)]

lemma OMA.normalize_smul277 (t : ℝ) (w : Triple) :
    OMA.S_mo_277648.normalize (t • w) = (t / |t|) • OMA.S_mo_277648.normalize w := by
  unfold OMA.S_mo_277648.normalize
  rw [OMA.radius_smul277, smul_smul, smul_smul, mul_inv]
  congr 1
  ring

lemma OMA.crosses_smul277 (t : ℝ) (w : Triple) : crosses (t • w) = (t * t) • crosses w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crosses, cross_apply] <;> ring

lemma OMA.crosses_crosses277 (v : Triple) :
    crosses (crosses v) = (v 0 ⬝ᵥ (v 1 ⨯₃ v 2)) • v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [crosses, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

lemma OMA.radius_ne277 (w : Triple) (h : w 0 ≠ 0) : radius w ≠ 0 := by
  have h1 : 0 < ‖WithLp.toLp 2 (w 0)‖ := by
    rw [norm_pos_iff]
    simpa using h
  have h2 : ‖WithLp.toLp 2 (w 0)‖ ≤ radius w := le_max_left _ _
  exact (lt_of_lt_of_le h1 h2).ne'

lemma OMA.part2_277 (v : Triple) (hD : v 0 ⬝ᵥ (v 1 ⨯₃ v 2) ≠ 0) :
    step (step (step v)) = step v := by
  have hv0 : v 0 ≠ 0 := by
    intro h
    exact hD (by rw [h, zero_dotProduct])
  have hc0 : crosses v 0 ≠ 0 := by
    intro h
    apply hD
    have h' : v 1 ⨯₃ v 2 = 0 := h
    rw [h', dotProduct_zero]
  have hR := OMA.radius_ne277 v hv0
  have hr := OMA.radius_ne277 (crosses v) hc0
  obtain ⟨u, hu, e2⟩ : ∃ u : ℝ, u ≠ 0 ∧ step (step v) = u • v := by
    refine ⟨((radius (crosses v))⁻¹ * (radius (crosses v))⁻¹ * (v 0 ⬝ᵥ (v 1 ⨯₃ v 2))) /
      |(radius (crosses v))⁻¹ * (radius (crosses v))⁻¹ * (v 0 ⬝ᵥ (v 1 ⨯₃ v 2))| *
        (radius v)⁻¹, ?_, ?_⟩
    · have ht : (radius (crosses v))⁻¹ * (radius (crosses v))⁻¹ * (v 0 ⬝ᵥ (v 1 ⨯₃ v 2)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (inv_ne_zero hr) (inv_ne_zero hr)) hD
      exact mul_ne_zero (div_ne_zero ht (abs_ne_zero.mpr ht)) (inv_ne_zero hR)
    · show OMA.S_mo_277648.normalize (crosses (OMA.S_mo_277648.normalize (crosses v))) = _
      rw [show OMA.S_mo_277648.normalize (crosses v) = (radius (crosses v))⁻¹ • crosses v from rfl,
        OMA.crosses_smul277, OMA.crosses_crosses277, smul_smul, OMA.normalize_smul277,
        show OMA.S_mo_277648.normalize v = (radius v)⁻¹ • v from rfl, smul_smul]
  show OMA.S_mo_277648.normalize (crosses (step (step v))) = step v
  rw [e2, OMA.crosses_smul277, OMA.normalize_smul277]
  have huu : u * u / |u * u| = 1 := by
    rw [abs_mul_self]
    exact div_self (mul_ne_zero hu hu)
  rw [huu, one_smul]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_277648.main := by
  exact ⟨OMA.part1_277, OMA.part2_277⟩
