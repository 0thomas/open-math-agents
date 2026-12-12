import OMAReductions.R_Erdos213_erdos_213_R1_H2_R2

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos213_erdos_213_R1_H2_R2.H1 := by
  rintro S c hc ⟨ht, hq⟩
  let f : ℝ² → ℝ² := fun x => c • x
  let g : ℝ² → ℝ² := fun x => c⁻¹ • x
  have left : Function.LeftInverse g f := fun x => inv_smul_smul₀ hc.ne' x
  constructor
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hxy hyz hxz hcol
    apply ht hx hy hz (mt (congrArg f) hxy) (mt (congrArg f) hyz) (mt (congrArg f) hxz)
    obtain ⟨p, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hcol
    refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨g p, g v, ?_⟩
    intro a ha
    have hm : f a ∈ ({f x, f y, f z} : Set ℝ²) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
      rcases ha with rfl | rfl | rfl <;> simp
    obtain ⟨r, hr⟩ := hv (f a) hm
    refine ⟨r, (left a).symm.trans ?_⟩
    rw [hr, vadd_eq_add, vadd_eq_add]
    exact (smul_add c⁻¹ (r • v) p).trans (congrArg (· + g p) (smul_comm c⁻¹ r v))
  · rintro Q ⟨hQ, hn⟩ ⟨p, r, hr⟩
    have inj : Function.Injective g := smul_right_injective ℝ² (inv_ne_zero hc.ne')
    apply hq (g '' Q) ⟨?_, (Set.ncard_image_of_injective Q inj).trans hn⟩
    · refine ⟨g p, ‖c⁻¹‖ * r, ?_⟩
      rintro _ ⟨a, ha, rfl⟩
      unfold g
      rw [dist_eq_norm, ← smul_sub, norm_smul, ← dist_eq_norm, hr a ha]
    · rintro _ ⟨a, ha, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hQ ha
      exact (left x).symm ▸ hx
