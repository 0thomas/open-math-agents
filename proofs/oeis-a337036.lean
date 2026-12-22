import OMAStatements.S_oeis_a337036

-- Problem: A337036: both conjectures are false
-- Credit: @renatocastro33
-- Counterexample: 54101, 56503, 69709 are primes and 1 + 54101^3 + 56503^3 = 69709^3.
-- For their product m the divisors that occur are exactly the first 4 of 8, and m is odd.

open OMA.S_oeis_a337036 Nat

-- The divisor set is rewritten as {1,p} * {1,q} * {1,r} and the kernel decides the rest.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a337036.main) := fun h => by
  have := h.1 (54101 * 56503 * 69709) (by
    norm_num only [IsTerm, U, ↓divisors_mul, Prime.divisors]
    decide +kernel)
  omega
