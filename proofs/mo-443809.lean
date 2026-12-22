import OMAStatements.S_mo_443809
import Mathlib
open Matrix

-- For diag(1,-1) the eigenvalues 1 - c and 1 + c add up to 2, so they are not both inside the unit disk.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443809.main) := fun H => by
  obtain ⟨c, h⟩ := H 2 (diagonal ![1, -1]) (by simp [isUnit_iff_isUnit_det])
  simp [← diagonal_one, ← diagonal_smul] at h
  have := norm_add_le (1 - c) (1 + c)
  norm_num at this
  grind
