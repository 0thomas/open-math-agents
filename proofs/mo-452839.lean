import OMAStatements.S_mo_452839

open OMA.S_mo_452839

theorem OMA.solution : type_of% @OMA.S_mo_452839.main := by
  intro V _ _ ω hω J K φ hJ hs hφ hp
  constructor
  · intro u v
    unfold inducedMetric
    rw [← hφ, hp]
  · intro u v
    have h := hs (J u) v
    unfold inducedMetric at h
    rw [hJ, map_neg, hω v u, neg_neg] at h
    exact h
