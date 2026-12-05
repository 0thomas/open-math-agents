import OMAStatements.S_mo_346952
import Mathlib

open OMA.S_mo_346952

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346952.main) := by
  intro h
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Empty := ChartedSpace.empty _ _
  obtain ⟨L, Γ, H, hh⟩ := h 0 Empty
  obtain ⟨-, -, ⟨e⟩⟩ := hh
  letI := L.group
  letI := L.topologicalSpace
  exact (e.symm (Quotient.mk _ (1 : L.carrier))).elim
