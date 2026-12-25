import OMAStatements.S_mo_452188

open OMA.S_mo_452188

theorem OMA.solution : type_of% @OMA.S_mo_452188.main := by
  constructor
  · intro n x
    by_cases h : Even n
    · simp [differential,Nat.even_add_one,h,eq_comm]
    · simp only [differential,Nat.even_add_one,h,not_false_eq_true,if_true,if_false,true_iff]
      exact ⟨x/2,by ring⟩
  · refine ⟨(1/2,-1/2), by norm_num, by norm_num [tensorRep], ?_⟩
    rintro ⟨a,b⟩
    simp only [tensorRep, Prod.mk.injEq]
    constructor
    · intro h
      constructor <;> linarith
    · rintro ⟨h,_⟩
      linarith
