import OMAStatements.S_mo_53852

theorem OMA.solution : type_of% @OMA.S_mo_53852.main := by
  intro x y a b h k
  constructor
  · dsimp
    constructor
    · linear_combination k + 4 * (a*x+b*y)^2 * h
    · congr 1
      ring
  · intro t
    have e : (x+t*a)^2 + (y+t*b)^2 - (x*b-y*a)^2 =
        ((x+t*a)*a + (y+t*b)*b)^2 := by
      linear_combination -((x+t*a)^2 + (y+t*b)^2) * k
    exact sub_nonneg.mp (e.symm ▸ sq_nonneg _)
