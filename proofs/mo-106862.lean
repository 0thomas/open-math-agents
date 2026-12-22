import OMAStatements.S_mo_106862
-- Counterexample: the unit box [2,3] x [0,1], cut out by (x-2)(3-x) >= 0 and y(1-y) >= 0, has volume 1 but misses
-- [-1,1] x [-1,1], so the truncated cover for k = 1 is empty.
open OMA.S_mo_106862 MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106862.main) := fun h => by
  have := h [[(-1, 2, 0), (5, 1, 0), (-6, 0, 0)], [(1, 0, 1), (-1, 0, 2)]]
  rw [show semialgSet _ = Set.Icc 2 3 ×ˢ Set.Icc 0 1 by
    ext ⟨⟩
    simp [semialgSet, evalPoly2]
    constructor <;> intro <;> and_intros <;> nlinarith, Measure.volume_eq_prod, Measure.prod_prod] at this
  have ⟨_, g⟩ := nonempty_of_measure_ne_zero ((this (by simp) 1 le_rfl).trans_lt' (by norm_num)).ne'
  simp [truncatedGridCover, gridCube, Set.Nonempty] at g
  rify at g
  grind
