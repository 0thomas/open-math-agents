import OMAStatements.S_mo_384550

open OMA.S_mo_384550 MeasureTheory

-- Same argument: two triangle inequalities and symmetry of W1 in each case of the union.

lemma T {E : Type*} [MetricSpace E] [MeasurableSpace E] (μ ρ ν : Measure E) :
    W1 μ ν ≤ W1 μ ρ + W1 ρ ν :=
  iSup_le fun f => (ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)).trans ((ENNReal.ofReal_add (abs_nonneg _)
    (abs_nonneg _)).trans_le (add_le_add (le_iSup_of_le f le_rfl) (le_iSup_of_le f le_rfl)))

lemma S {E : Type*} [MetricSpace E] [MeasurableSpace E] (μ ν : Measure E) : W1 μ ν = W1 ν μ := by
  simp only [W1, abs_sub_comm]

theorem OMA.solution : type_of% @OMA.S_mo_384550.main := by
  intro E Ω _ _ _ _ _ _ P _ μ ν x₀ _ _ n m _ _ X Y _ _ a b
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra h
  simp at h hω
  rcases hω with h' | h'
  · exact h'.not_ge ((T _ _ _).trans ((add_le_add h.1 ((T _ _ _).trans (add_le_add le_rfl ((S _ _).trans_le h.2)))).trans_eq (add_left_comm _ _ _)))
  · exact h'.not_ge ((T _ _ _).trans ((add_le_add ((S _ _).trans_le h.1) ((T _ _ _).trans (add_le_add le_rfl h.2))).trans_eq (add_left_comm _ _ _)))
