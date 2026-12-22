import OMAStatements.S_oeis_a065450
open OMA.S_oeis_a065450

-- Two steps at a time: grind adds the two new residues and does the parity arithmetic.
theorem t : ∀ n, 3 < n → reachable n = partialSum n
  | 4, _ | 5, _ => by decide
  | n + 6, _ => by grind [t (n + 4), reachable, newSquares, partialSum, residue, Finset.sum_range_succ]
theorem OMA.solution : type_of% @OMA.S_oeis_a065450.main := t
