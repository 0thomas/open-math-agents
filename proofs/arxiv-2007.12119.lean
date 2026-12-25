import OMAStatements.S_arxiv_2007_12119

open OMA.S_arxiv_2007_12119
open scoped BigOperators

namespace OMA.P_arxiv_2007_12119

theorem pairSum_reverse_neg {m p : ℕ} (n : ℕ) (a : Fin m → ℤ) (b : Fin p → ℤ) :
    pairSum n (fun j => -b j.rev) (fun i => -a i.rev) = pairSum n a b := by
  unfold pairSum
  calc
    (∑ j : Fin p, ∑ i : Fin m, shiftedChoose n (-b j.rev - -a i.rev)) =
        ∑ j : Fin p, ∑ i : Fin m, shiftedChoose n (a i - b j) := by
      apply Fintype.sum_equiv Fin.revPerm
      intro j
      apply Fintype.sum_equiv Fin.revPerm
      intro i
      change shiftedChoose n (-b j.rev - -a i.rev) = shiftedChoose n (a i.rev - b j.rev)
      congr 1
      omega
    _ = _ := Finset.sum_comm

end OMA.P_arxiv_2007_12119

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_12119.main := by
  intro n m p a b
  unfold dimensionInvariant
  simp only [OMA.P_arxiv_2007_12119.pairSum_reverse_neg]
  ring
