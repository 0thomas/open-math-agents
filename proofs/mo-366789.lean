import OMAStatements.S_mo_366789
import Mathlib

open OMA.S_mo_366789 Topology Filter

theorem OMA.solution : type_of% @OMA.S_mo_366789.main := by
  intro h
  have h' : {J | InV J} = {J | InS J} := h
  have hJ : (⟨(0, 0), ⟨0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩ : Jet) ∈ {J | InV J} :=
    ⟨rfl, rfl⟩
  rw [h'] at hJ
  obtain ⟨-, U, W, -, -, hev, hcu, hcv⟩ := hJ
  have hev' : Dt U =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ))] W := hev.mono (fun p hp => hp.1)
  have h1 : Dt (Dt U) (0, 0) = Dt W (0, 0) := by
    show fderiv ℝ (Dt U) (0, 0) (1, 0) = fderiv ℝ W (0, 0) (1, 0)
    rw [hev'.fderiv_eq]
  have h2 : Dt (Dt U) (0, 0) = 1 := congrArg Coords.tt hcu
  have h3 : Dt W (0, 0) = 0 := congrArg Coords.t hcv
  rw [h2, h3] at h1
  exact one_ne_zero h1
