import OMAStatements.S_mo_199049
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear

open OMA.S_mo_199049

-- The germs of 0 and of id at 0 have the same value but different derivatives at 0,
-- so evalAtZero is not injective.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_199049.main) := fun h => by
  simpa using congrArg (· 1) (Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) (Filter.Germ.coe_eq.1 (congrArg Subtype.val (@h.1 ⟨_, _, differentiable_const 0, rfl⟩ ⟨_, _, differentiable_id, rfl⟩ rfl))))
