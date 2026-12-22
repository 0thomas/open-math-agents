import OMAStatements.S_mo_460739
open NumberField Real

-- Analytic class number formula for the residue. A map Spec 𝓞 K → Spec k would make 2 a unit
-- of 𝓞 K, hence of ℤ, since 𝓞 K is integral over ℤ.
theorem OMA.solution : type_of% @OMA.S_mo_460739.main := fun K _ _ => by
  refine ⟨?_, fun k _ => ⟨fun p => ?_⟩⟩
  · convert tendsto_sub_one_mul_dedekindZeta_nhdsGT K using 3
    have := discr_ne_zero K
    have := Units.torsionOrder_pos K
    rw [exp_neg, exp_log (by positivity), dedekindZeta_residue]
    field_simp
  · have h := map_ofNat (AlgebraicGeometry.Spec.preimage p).hom 2
    have := isUnit_of_map_unit (algebraMap ℤ (𝓞 K)) 2 (by simpa using h ▸ .map _ (.mk0 _ fun e => by simp [e] at h))
    contradiction
