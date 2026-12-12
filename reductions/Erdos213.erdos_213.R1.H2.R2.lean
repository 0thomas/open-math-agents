import OMAReductions.R_Erdos213_erdos_213_R1

namespace OMA.R_Erdos213_erdos_213_R1_H2_R2

open EuclideanGeometry

-- Pure geometry of positive dilations.
def H1 : Prop := ∀ (S : Set ℝ²) (c : ℝ), 0 < c → (NonTrilinear S ∧ ∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) →
  (NonTrilinear ((fun x : ℝ² => c • x) '' S) ∧ ∀ Q : Set ℝ², Q ⊆ ((fun x : ℝ² => c • x) '' S) ∧ Q.ncard = 4 → ¬ Cospherical Q)

-- Each distance may have its own denominator.
def H2 : Prop := ∀ N : ℕ, ∃ S : Set ℝ², S.Finite ∧ N ≤ S.ncard ∧
  (NonTrilinear S ∧ ∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧ ∀ x ∈ S, ∀ y ∈ S,
    ∃ b a : ℤ, 0 < b ∧ (b : ℝ) * dist x y = a

lemma clearDenominators (D : Set ℝ) (hD : D.Finite)
    (h : ∀ x ∈ D, ∃ b a : ℤ, 0 < b ∧ (b : ℝ) * x = a) :
    ∃ c : ℤ, 0 < c ∧ ∀ x ∈ D, ∃ z : ℤ, (c : ℝ) * x = z := by
  induction D, hD using Set.Finite.induction_on with
  | empty => exact ⟨1, by decide, by simp⟩
  | @insert x S _ _ ih =>
    obtain ⟨b, a, hb, ha⟩ := h x (Set.mem_insert x S)
    obtain ⟨c, hc, H⟩ := ih fun y hy => h y (Set.mem_insert_of_mem x hy)
    refine ⟨c * b, mul_pos hc hb, ?_⟩
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact ⟨c * a, by rw [Int.cast_mul, mul_assoc, ha, Int.cast_mul]⟩
    · obtain ⟨z, hz⟩ := H y hy
      exact ⟨b * z, by rw [Int.cast_mul, mul_comm (c : ℝ), mul_assoc, hz, Int.cast_mul]⟩

theorem main : H1 → H2 → OMA.R_Erdos213_erdos_213_R1.H2 := by
  intro scale build n _ _
  obtain ⟨S, hS, hsize, ⟨ht, hq⟩, hr⟩ := build n
  obtain ⟨T, hT, hn⟩ := Set.exists_subset_card_eq hsize
  have ft := hS.subset hT
  have gp : (NonTrilinear T ∧ ∀ Q : Set ℝ², Q ⊆ T ∧ Q.ncard = 4 → ¬ Cospherical Q) :=
    ⟨fun _ hx _ hy _ hz => ht (hT hx) (hT hy) (hT hz),
     fun Q h => hq Q ⟨h.1.trans hT, h.2⟩⟩
  let d : ℝ² × ℝ² → ℝ := fun p => dist p.1 p.2
  obtain ⟨c, hc, H⟩ := clearDenominators (d '' (T ×ˢ T)) ((ft.prod ft).image d)
    (by
      rintro _ ⟨⟨x,y⟩, hxy, rfl⟩
      exact hr x (hT hxy.1) y (hT hxy.2))
  have pos : 0 < (c : ℝ) := by exact_mod_cast hc
  let f : ℝ² → ℝ² := fun x => (c : ℝ) • x
  have inj : Function.Injective f := smul_right_injective ℝ² pos.ne'
  obtain ⟨ht', hq'⟩ := scale T c pos gp
  refine ⟨f '' T, ft.image f, (Set.ncard_image_of_injective T inj).trans hn, ht', hq', ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _
  obtain ⟨z, hz⟩ := H (dist x y) ⟨(x,y), ⟨hx,hy⟩, rfl⟩
  refine ⟨z, ?_⟩
  change (z : ℝ) = dist ((c : ℝ) • x) ((c : ℝ) • y)
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos pos,
    ← dist_eq_norm, hz]

end OMA.R_Erdos213_erdos_213_R1_H2_R2
