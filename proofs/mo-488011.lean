import OMAStatements.S_mo_488011
-- Problem: mo-488011
-- Upstream: https://mathoverflow.net/questions/488011
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)
open OMA.S_mo_488011
-- The general r-step triangles follow from the twisted sphere-bundle triangle by one rotation each way; r = 1, 2, 4 are instances.
theorem OMA.solution : type_of% @OMA.S_mo_488011.main := by
  suffices G : _ from ⟨G, by grind [StableCat.shift_zero], by grind, by grind⟩
  intro S T r F d
  have h := F.sphere_thom_tri d (T.negB (F.gamma (d + 1)))
  grind [S.rot_right h, S.shift_tri r (S.rot_left h), S.shift_add, S.shift_zero, MT, F.pull_neg_gamma, T.Th_triv, T.add_neg_zero, T.Th_zero]
