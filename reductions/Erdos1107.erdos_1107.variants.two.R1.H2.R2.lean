import OMAReductions.R_Erdos1107_erdos_1107_variants_two_R1

namespace OMA.R_Erdos1107_erdos_1107_variants_two_R1_H2_R2

open Filter Real

private lemma square_mod (x : ℕ) : x^2 % 4 = 0 ∨ x^2 % 4 = 1 := by
  rw [pow_two, Nat.mul_mod]
  have h : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases h with h | h | h | h <;> rw [h] <;> decide

private lemma complete_sieve (m : ℕ) (hm : m % 4 = 1)
    (hs : ∀ p ∈ m.primeFactors, p % 4 = 3 → p^2 ≤ m → Even (padicValNat p m)) :
    ∃ y z : ℕ, m = y^2 + z^2 := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hp hp3
  by_cases h : p^2 ≤ m
  · exact hs p hp hp3 h
  obtain ⟨pp, hd, hn⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨k, hk⟩ := hd
  have hk0 : k ≠ 0 := by intro e; simp [e] at hk; contradiction
  have hkp : k < p := by
    by_contra! e
    exact h (by rw [hk, pow_two]; exact Nat.mul_le_mul_left p e)
  have hkrep : ∃ u v : ℕ, k = u^2 + v^2 := by
    apply Nat.eq_sq_add_sq_iff.mpr
    intro r hr hr3
    obtain ⟨pr, dr, _⟩ := Nat.mem_primeFactors.mp hr
    letI : Fact r.Prime := ⟨pr⟩
    have hrk := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) dr
    have hrp : ¬ r ∣ p := by
      rw [Nat.prime_dvd_prime_iff_eq pr pp]
      omega
    have hrm : r ∈ m.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨pr, by rw [hk]; exact dvd_mul_of_dvd_right dr p, hn⟩
    have he := hs r hrm hr3 (by
      rw [hk, pow_two]
      exact Nat.mul_le_mul (by omega) hrk)
    rw [hk, padicValNat.mul pp.ne_zero hk0, padicValNat.eq_zero_of_not_dvd hrp,
      zero_add] at he
    exact he
  obtain ⟨u, v, huv⟩ := hkrep
  rw [hk, Nat.mul_mod, hp3, huv, Nat.add_mod] at hm
  rcases square_mod u with hu | hu <;> rcases square_mod v with hv | hv <;>
    rw [hu, hv] at hm <;> contradiction

-- Finite 2-adic normalization. When y,z are both even one can
-- vary the odd x by 2 and 4 to make the residual 4 modulo 16.
def H1 : Prop :=
  ∀ q n : ℕ, q % 2 = 1 →
    (∃ x y z : ZMod 8, (q : ZMod 8)^3 * x^2 + y^2 + z^2 = n ∧
      (x.val % 2 = 1 ∨ y.val % 2 = 1 ∨ z.val % 2 = 1)) → (
    ∃ a b : ZMod 16, ∃ d : ℕ, (d = 1 ∨ d = 2 ∨ d = 4) ∧ b.val % 4 = 1 ∧
    (q : ZMod 16)^3 * a^2 + d * b = n)

-- Sieve the odd part m of n - q³x² only up to its square root.
-- There is no condition on the prime factors above this cutoff.
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, q.Prime → q % 2 = 1 →
    (q : ℝ) ≤ 16 * log n → ¬ q ∣ n → (
    ∃ a b : ZMod 16, ∃ d : ℕ, (d = 1 ∨ d = 2 ∨ d = 4) ∧ b.val % 4 = 1 ∧
    (q : ZMod 16)^3 * a^2 + d * b = n) →
    ∃ x d m : ℕ, (d = 1 ∨ d = 2 ∨ d = 4) ∧ m % 4 = 1 ∧ q^3*x^2 + d*m = n ∧
      ∀ p ∈ m.primeFactors, p % 4 = 3 → p^2 ≤ m → Even (padicValNat p m)

theorem main : H1 → H2 → OMA.R_Erdos1107_erdos_1107_variants_two_R1.H2 := by
  intro localize sieve
  filter_upwards [sieve] with n hn
  intro q hq ho hb hc h8 _
  obtain ⟨x, d, m, hd, hm, he, hs⟩ := hn q hq ho hb hc (localize q n ho h8)
  obtain ⟨u, v, huv⟩ := complete_sieve m hm hs
  have hrep : ∃ a b : ℕ, d = a^2 + b^2 := by
    rcases hd with rfl | rfl | rfl
    · exact ⟨1, 0, rfl⟩
    · exact ⟨1, 1, rfl⟩
    · exact ⟨2, 0, rfl⟩
  obtain ⟨a, b, hab⟩ := hrep
  obtain ⟨y, z, hyz⟩ := Nat.sq_add_sq_mul hab huv
  exact ⟨x, y, z, by rw [add_assoc, ← hyz, he]⟩

end OMA.R_Erdos1107_erdos_1107_variants_two_R1_H2_R2
