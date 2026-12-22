import OMAStatements.S_mo_312885
open intervalIntegral Real

-- simp evaluates the area integral (sinh has antiderivative cosh) and the derivative; the
-- three identities are then field identities. For the second part take a = R log 2.
theorem OMA.solution : type_of% @OMA.S_mo_312885.main :=
  ⟨fun R a h _ => by
    simp [h.ne', integral_eq_sub_of_hasDerivAt fun x _ => hasDerivAt_cosh x, continuous_sinh.intervalIntegrable]
    and_intros <;> field_simp <;> ring,
  fun R h => ⟨R * log 2, by positivity, by grind [cosh_log]⟩⟩
