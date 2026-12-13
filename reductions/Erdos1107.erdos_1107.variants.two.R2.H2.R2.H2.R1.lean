import OMAReductions.R_Erdos1107_erdos_1107_variants_two_R2_H2_R2

/-!
Put q = s - 4. Rotate (2,0,1) in the form X² + Y² + q Z²
using a quaternion of norm p. Restricting its coordinates by
a = q u - 4 c and b = q v - 4 d forces q to divide the new Z.
The norm on this sublattice is two copies of a binary form
of determinant q³. Thus the remaining analytic problem concerns
prime coefficients of a weight two theta series.
-/

namespace OMA.R_Erdos1107_erdos_1107_variants_two_R2_H2_R2_H2_R1

open Filter
open OMA.R_Erdos1107_erdos_1107_variants_two_R2 (full_sq full_cube_mul_sq)

/-- At odd primes dividing q the form reduces to 16 times two squares.
For a unit target at least one of the two derivatives is nonzero. -/
def H1 : Prop :=
  ∀ l : ℕ, l.Prime → l ≠ 2 → ∀ t : ZMod l, t ≠ 0 →
    ∃ c d : ZMod l, 16 * (c ^ 2 + d ^ 2) = t ∧ (c ≠ 0 ∨ d ≠ 0)

/-- Eventual prime representation by the doubled binary form, subject
to the residue tests at the odd primes of bad reduction. -/
def H2 : Prop :=
  ∀ q : ℕ, q % 8 = 3 → ∀ᶠ p : ℕ in atTop, p.Prime → p % 2 = 1 →
    (∀ l : ℕ, l.Prime → l ∣ q →
      ∃ c d : ZMod l, 16 * (c ^ 2 + d ^ 2) = (p : ZMod l) ∧ (c ≠ 0 ∨ d ≠ 0)) →
    ∃ u v c d : ℤ, ((q : ℤ)*u - 4*c)^2 + q*c^2 + (((q : ℤ)*v - 4*d)^2 + q*d^2) = (p : ℤ)

theorem local_test : H1 := by
  intro l hl h2 t ht
  letI : Fact l.Prime := ⟨hl⟩
  have hn : (2 : ZMod l) ≠ 0 := by
    change (↑(2 : ℕ) : ZMod l) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hl.two_le
    omega
  have hs : (16 : ZMod l) ≠ 0 := by
    convert pow_ne_zero 4 hn using 1
    norm_num
  obtain ⟨c,d,h⟩ := ZMod.sq_add_sq l (t / 16)
  have he : 16 * (c ^ 2 + d ^ 2) = t := by rw [h, mul_div_cancel₀ _ hs]
  refine ⟨c,d,he,?_⟩
  by_contra! hz
  exact ht (by simpa [hz.1,hz.2] using he.symm)

set_option maxHeartbeats 800000 in
theorem rotation (q a b c d : ℤ) :
    (2 * (a^2 - b^2 - q * (c^2 - d^2)) - 2*q*(a*c-b*d))^2 +
    (4 * (a*b - q*c*d) - 2*q*(a*d+b*c))^2 +
    q * (a^2 + b^2 - q*(c^2+d^2) + 4*(a*c+b*d))^2 =
    (a^2 + b^2 + q*(c^2+d^2))^2 * (q+4) := by
  ring

theorem main : H1 → H2 → OMA.R_Erdos1107_erdos_1107_variants_two_R2_H2_R2.H2 := by
  intro hlocal hrep s _ hs
  let q := s - 4
  have hq : q % 8 = 3 := by unfold q; omega
  have hqs : s = q + 4 := by unfold q; omega
  filter_upwards [hrep q hq, eventually_gt_atTop q] with p hp hbig
  intro ho hprime
  obtain ⟨u,v,c,d,h⟩ := hp hprime ho (by
    intro l hl hd
    have hlq := Nat.le_of_dvd (show 0 < q by omega) hd
    apply hlocal l hl
    · rintro rfl
      omega
    · rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdiv
      exact (show l ≠ p by omega) ((Nat.prime_dvd_prime_iff_eq hl hprime).mp hdiv))
  let a : ℤ := q * u - 4*c
  let b : ℤ := q * v - 4*d
  let x := 2 * (a^2 - b^2 - (q : ℤ) * (c^2 - d^2)) - 2*q*(a*c-b*d)
  let y := 4 * (a*b - (q : ℤ)*c*d) - 2*q*(a*d+b*c)
  let z := a*u + b*v - (c^2+d^2)
  have hn : a^2 + b^2 + (q : ℤ)*(c^2+d^2) = p := by
    rw [← h]
    unfold a b
    ring
  have hz : a^2 + b^2 - (q : ℤ)*(c^2+d^2) + 4*(a*c+b*d) = q*z := by
    unfold z a b
    ring
  have he : x^2 + y^2 + (q : ℤ)^3*z^2 = (p : ℤ)^2*s := by
    have hr := rotation q a b c d
    rw [hn,hz] at hr
    rw [hqs]
    push_cast
    unfold x y
    linear_combination hr
  refine ⟨_,_,_,full_sq x.natAbs,full_sq y.natAbs,full_cube_mul_sq q z.natAbs,?_⟩
  exact_mod_cast (show (↑x.natAbs : ℤ)^2 + (↑y.natAbs : ℤ)^2 +
    (q : ℤ)^3 * (↑z.natAbs : ℤ)^2 = (p : ℤ)^2*s by simpa [sq_abs] using he)

end OMA.R_Erdos1107_erdos_1107_variants_two_R2_H2_R2_H2_R1
