import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# One residue class of interval endpoints suffices in Erdős 287

The even and odd endpoint statements below are the hypotheses R2.H1.R1.H1
and R2.H1.R1.H2 of the original Egyptian-fraction reduction. The witnessed
prime p = 2q-1 is 1 modulo 12. The points of that lattice in the interval
from 12k+2 to 24k+4 also lie in each of the next eleven dyadic intervals.
-/

namespace Erdos287Endpoints

def PairIn (N q : ℕ) : Prop :=
  q.Prime ∧ (2*q-1).Prime ∧ q%6=1 ∧ N≤2*q-1 ∧ 2*q-1≤2*N

def AllEndpoints : Prop := ∃ L : ℕ, ∀ N ≥ L, ∃ q, PairIn N q

def AtResidue (r : ℕ) : Prop := ∃ L : ℕ, ∀ N ≥ L, N%12=r → ∃ q, PairIn N q

def EvenEndpoints : Prop := ∃ L : ℕ, ∀ N ≥ L, N%2=0 → ∃ q, PairIn N q
def OddEndpoints : Prop := ∃ L : ℕ, ∀ N ≥ L, N%2=1 → ∃ q, PairIn N q

/-- The arithmetic condition defining the catalogued prime conjecture. -/
def PrimeConjecture : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ p : ℕ, p.Prime ∧ N ≤ p ∧ p ≤ 2*N ∧ ((p+1)/2).Prime

/-- At each of the five residues the admissible primes for one block are the same. -/
theorem one_residue_suffices {r : ℕ} (hr : 2 ≤ r ∧ r ≤ 6) :
    AtResidue r → AllEndpoints := by
  rintro ⟨L, h⟩
  refine ⟨L+14, fun N hN => ?_⟩
  let k := (N-2)/12
  have hn : 12*k+2 ≤ N ∧ N ≤ 12*k+13 := by dsimp [k]; omega
  have hL : L ≤ 12*k+r := by omega
  have hmod : (12*k+r)%12 = r := by omega
  obtain ⟨q,hq,hp,hqr,hlo,hhi⟩ := h (12*k+r) hL hmod
  refine ⟨q,hq,hp,hqr,?_,?_⟩ <;> omega

theorem all_iff_residue {r : ℕ} (hr : 2 ≤ r ∧ r ≤ 6) :
    AllEndpoints ↔ AtResidue r := by
  exact ⟨fun ⟨L,h⟩ => ⟨L,fun N hN _ => h N hN⟩, one_residue_suffices hr⟩

theorem even_iff_all : EvenEndpoints ↔ AllEndpoints := by
  constructor
  · rintro ⟨L,h⟩
    apply one_residue_suffices (r:=2) (by decide)
    exact ⟨L,fun N hN hr => h N hN (by omega)⟩
  · rintro ⟨L,h⟩
    exact ⟨L,fun N hN _ => h N hN⟩

theorem odd_iff_all : OddEndpoints ↔ AllEndpoints := by
  constructor
  · rintro ⟨L,h⟩
    apply one_residue_suffices (r:=3) (by decide)
    exact ⟨L,fun N hN hr => h N hN (by omega)⟩
  · rintro ⟨L,h⟩
    exact ⟨L,fun N hN _ => h N hN⟩

theorem even_iff_odd : EvenEndpoints ↔ OddEndpoints := even_iff_all.trans odd_iff_all.symm

-- This residue calculation is from the merged prime variant R1.H2.R2.
private theorem prime_pair_residue {q : ℕ} (hq : q.Prime) (hgt : 3 < q)
    (hp : (2 * q - 1).Prime) : q % 6 = 1 := by
  have hodd := (Nat.odd_iff.mp (hq.odd_of_ne_two (by omega)))
  have hno (m : ℕ) (hm : m.Prime) (hm3 : 3 < m) : m % 3 ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hm).mp (Nat.dvd_of_mod_eq_zero h) with hh | hh <;> omega
  have hq3 := hno q hq hgt
  have hp3 := hno (2 * q - 1) hp (by omega)
  have hq3' : q % 3 = 1 := by
    by_contra h
    have ht : q % 3 = 2 := by omega
    have he : 2 * q - 1 = 3 * (2 * (q / 3) + 1) := by omega
    exact hp3 (by rw [he]; simp)
  have h6odd : q % 6 % 2 = 1 := by
    rwa [Nat.mod_mod_of_dvd q (by decide : 2 ∣ 6)]
  have h6three : q % 6 % 3 = 1 := by
    rwa [Nat.mod_mod_of_dvd q (by decide : 3 ∣ 6)]
  have h6lt : q % 6 < 6 := Nat.mod_lt _ (by decide)
  interval_cases h6 : q % 6 <;> norm_num at h6odd <;> norm_num at h6three
  decide

theorem prime_iff_all : PrimeConjecture ↔ AllEndpoints := by
  constructor
  · rintro ⟨L,h⟩
    refine ⟨max L 12, fun N hN => ?_⟩
    obtain ⟨p,hp,hlo,hhi,hq⟩ := h N ((le_max_left L 12).trans hN)
    have h12 := (le_max_right L 12).trans hN
    have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    let q := (p+1)/2
    have hqq : q.Prime := hq
    have hpq : 2*q-1 = p := by dsimp [q]; omega
    have hqgt : 3 < q := by dsimp [q]; omega
    have hpp : (2*q-1).Prime := hpq.symm ▸ hp
    exact ⟨q,hqq,hpp,prime_pair_residue hqq hqgt hpp,by omega,by omega⟩
  · rintro ⟨L,h⟩
    refine ⟨L, fun N hN => ?_⟩
    obtain ⟨q,hq,hp,_,hlo,hhi⟩ := h N hN
    have hpos := hq.pos
    refine ⟨2*q-1,hp,hlo,hhi,?_⟩
    rw [show (2*q-1+1)/2=q by omega]
    exact hq

theorem prime_iff_one_residue {r : ℕ} (hr : 2 ≤ r ∧ r ≤ 6) :
    PrimeConjecture ↔ AtResidue r := prime_iff_all.trans (all_iff_residue hr)

#print axioms even_iff_odd
#print axioms prime_iff_one_residue

end Erdos287Endpoints
