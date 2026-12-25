import OMAStatements.S_mo_500173

theorem OMA.solution : type_of% @OMA.S_mo_500173.main := by
  intro M _
  refine ⟨?_, ?_, ?_⟩
  · intro a b c hb hc
    have e : b = c := by rw [← one_mul c, ← hb, mul_assoc, hc, mul_one]
    exact ⟨e, e.symm ▸ hc⟩
  · intro a b c d h k s t
    constructor
    · rw [← mul_assoc, mul_assoc a, s, mul_one, h]
    · rw [← mul_assoc, mul_assoc d, k, mul_one, t]
  · intro f hr hl e a b
    have h := e a 1 1 b
    have k := e 1 a b 1
    simp only [one_mul, mul_one, hr, hl] at h k
    exact h.symm.trans k
