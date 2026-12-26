import OMAReductions.R_oeis_a347824_R2

/-!
Proof of `OMA.R_oeis_a347824_R2.H1`: if `0 < d` and `d ∣ r^2 + 23`, then there exist
nonnegative integers `z, w` such that `z^2 + 23 * w^2 = 16 * d`.

Proof overview:
1. By strong induction on `d`, factors of `4` scale `(z, w)` by `2`, reducing to the cases
   `Odd d` and `d = 2 * d'` with `Odd d'`.
2. For odd `d` dividing `r^2 + 23`, replacing `r` by `r + d` if necessary makes `r` odd,
   so `4 ∣ r^2 + 23` and hence `4 * d ∣ r^2 + 23`, producing a positive definite binary
   quadratic form `d * x^2 + r * x * y + c * y^2` of discriminant `-23` representing `d`.
3. Elementary Gauss reduction (shifting `b` modulo `2a` into `[-a, a]` and swapping when
   `c < a`, by strong induction on `a.toNat`) yields an equivalent reduced form with
   `0 < a ≤ c`, `|b| ≤ a`, and `4ac - b^2 = 23`. Thus `3a^2 ≤ 23`, forcing `(a, |b|, c)`
   to be `(1, 1, 6)` or `(2, 1, 3)`.
4. Explicit polynomial identities convert both reduced forms into `z^2 + 23 * w^2 = 16 * d`
   for both `d` odd (`16 * Q`) and `d = 2 * d'` (`32 * Q`).
-/

namespace OMA.Proof_oeis_a347824_R2_H1

/-- Gauss reduction for positive definite binary quadratic forms of discriminant `-23`. -/
private lemma gauss_reduce_neg23 (d : ℤ) :
    ∀ (n : ℕ) (a b c : ℤ), a.toNat = n → 0 < a → 0 < c → 4 * a * c - b ^ 2 = 23 →
      (∃ x y : ℤ, a * x ^ 2 + b * x * y + c * y ^ 2 = d) →
      ∃ a' b' c' x' y' : ℤ,
        0 < a' ∧ a' ≤ c' ∧ -a' ≤ b' ∧ b' ≤ a' ∧ 4 * a' * c' - b' ^ 2 = 23 ∧
          a' * x' ^ 2 + b' * x' * y' + c' * y' ^ 2 = d := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b c han ha hc hdisc ⟨x, y, hrep⟩
    have h2a : 0 < 2 * a := by omega
    set q : ℤ := (b + a) / (2 * a)
    set r0 : ℤ := (b + a) % (2 * a)
    have hdiv : 2 * a * q + r0 = b + a := Int.mul_ediv_add_emod (b + a) (2 * a)
    have hr0_lo : 0 ≤ r0 := Int.emod_nonneg (b + a) (ne_of_gt h2a)
    have hr0_hi : r0 < 2 * a := Int.emod_lt_of_pos (b + a) h2a
    set b' : ℤ := b - 2 * a * q
    set c' : ℤ := a * q ^ 2 - b * q + c
    have hb'_eq : b' = r0 - a := by omega
    have hb'_lo : -a ≤ b' := by omega
    have hb'_hi : b' ≤ a := by omega
    have hdisc' : 4 * a * c' - b' ^ 2 = 23 := by
      dsimp only [b', c']
      nlinarith
    have hc' : 0 < c' := by nlinarith
    have hrep' : a * (x + q * y) ^ 2 + b' * (x + q * y) * y + c' * y ^ 2 = d := by
      dsimp only [b', c']
      linear_combination hrep
    by_cases hle : a ≤ c'
    · exact ⟨a, b', c', x + q * y, y, ha, hle, hb'_lo, hb'_hi, hdisc', hrep'⟩
    · have hc'_lt : c' < a := by omega
      have htoNat : c'.toNat < n := by omega
      have hdisc_swap : 4 * c' * a - (-b') ^ 2 = 23 := by nlinarith
      have hrep_swap : c' * y ^ 2 + (-b') * y * (-(x + q * y)) + a * (-(x + q * y)) ^ 2 = d := by
        linear_combination hrep'
      exact ih c'.toNat htoNat c' (-b') a rfl hc' ha hdisc_swap ⟨y, -(x + q * y), hrep_swap⟩

/-- Every reduced positive definite form of discriminant `-23` is equivalent (up to `y ↦ -y`)
to either `x^2 + x*y + 6*y^2` or `2*x^2 + x*y + 3*y^2`. -/
private lemma reduced_rep_neg23 {a b c x y d : ℤ}
    (ha : 0 < a) (hac : a ≤ c) (hb1 : -a ≤ b) (hb2 : b ≤ a) (hdisc : 4 * a * c - b ^ 2 = 23)
    (hrep : a * x ^ 2 + b * x * y + c * y ^ 2 = d) :
    ∃ u v : ℤ, d = u ^ 2 + u * v + 6 * v ^ 2 ∨ d = 2 * u ^ 2 + u * v + 3 * v ^ 2 := by
  have ha_sq : 3 * a ^ 2 ≤ 23 := by nlinarith
  have ha_le2 : a ≤ 2 := by nlinarith
  have ha_cases : a = 1 ∨ a = 2 := by omega
  rcases ha_cases with rfl | rfl
  · have hb_cases : b = -1 ∨ b = 0 ∨ b = 1 := by omega
    rcases hb_cases with rfl | rfl | rfl
    · have hc : c = 6 := by omega
      refine ⟨x, -y, Or.inl ?_⟩
      subst hc; linear_combination -hrep
    · omega
    · have hc : c = 6 := by omega
      refine ⟨x, y, Or.inl ?_⟩
      subst hc; linear_combination -hrep
  · have hb_cases : b = -2 ∨ b = -1 ∨ b = 0 ∨ b = 1 ∨ b = 2 := by omega
    rcases hb_cases with rfl | rfl | rfl | rfl | rfl
    · omega
    · have hc : c = 3 := by omega
      refine ⟨x, -y, Or.inr ?_⟩
      subst hc; linear_combination -hrep
    · omega
    · have hc : c = 3 := by omega
      refine ⟨x, y, Or.inr ?_⟩
      subst hc; linear_combination -hrep
    · omega

/-- Any positive odd divisor `d` of `r^2 + 23` is represented by `u^2 + uv + 6v^2` or
`2u^2 + uv + 3v^2`. -/
private lemma odd_divisor_rep {d r : ℕ} (hd : 0 < d) (hodd : Odd d) (hdvd : d ∣ r ^ 2 + 23) :
    ∃ u v : ℤ, (d : ℤ) = u ^ 2 + u * v + 6 * v ^ 2 ∨ (d : ℤ) = 2 * u ^ 2 + u * v + 3 * v ^ 2 := by
  have hex_odd_r : ∃ r' : ℕ, Odd r' ∧ d ∣ r' ^ 2 + 23 := by
    rcases Nat.even_or_odd r with hev | hod
    · refine ⟨r + d, ?_, ?_⟩
      · rcases hev with ⟨m, rfl⟩
        rcases hodd with ⟨k, rfl⟩
        exact ⟨m + k, by omega⟩
      · rcases hdvd with ⟨q, hq⟩
        refine ⟨q + 2 * r + d, ?_⟩
        nlinarith
    · exact ⟨r, hod, hdvd⟩
  obtain ⟨r', hr'_odd, hr'_dvd⟩ := hex_odd_r
  have h4_dvd : 4 ∣ r' ^ 2 + 23 := by
    rcases hr'_odd with ⟨t, rfl⟩
    refine ⟨t ^ 2 + t + 6, ?_⟩
    ring
  have hcop : Nat.Coprime 4 d := by
    rcases hodd with ⟨k, rfl⟩
    have h2 : Nat.Coprime 2 (2 * k + 1) := by simp
    simpa [show (4 : ℕ) = 2 ^ 2 by decide] using h2.pow_left 2
  have h4d_dvd : 4 * d ∣ r' ^ 2 + 23 := hcop.mul_dvd_of_dvd_of_dvd h4_dvd hr'_dvd
  obtain ⟨c, hc_eq⟩ := h4d_dvd
  have hc_pos : 0 < c := by
    by_contra h0
    have hceq : c = 0 := by omega
    rw [hceq, mul_zero] at hc_eq
    omega
  have hdisc : 4 * (d : ℤ) * (c : ℤ) - (r' : ℤ) ^ 2 = 23 := by
    have hZ : ((r' ^ 2 + 23 : ℕ) : ℤ) = ((4 * d * c : ℕ) : ℤ) := congrArg Nat.cast hc_eq
    push_cast at hZ
    linarith
  have hrep0 : ∃ x y : ℤ, (d : ℤ) * x ^ 2 + (r' : ℤ) * x * y + (c : ℤ) * y ^ 2 = (d : ℤ) :=
    ⟨1, 0, by ring⟩
  obtain ⟨a', b', c', x', y', ha', hac', hb1', hb2', hdisc', hrep'⟩ :=
    gauss_reduce_neg23 (d : ℤ) d (d : ℤ) (r' : ℤ) (c : ℤ) (by simp)
      (by exact_mod_cast hd) (by exact_mod_cast hc_pos) hdisc hrep0
  exact reduced_rep_neg23 ha' hac' hb1' hb2' hdisc' hrep'

private lemma nat_of_int_sq_eq {d : ℕ} {z w : ℤ} (h : z ^ 2 + 23 * w ^ 2 = 16 * (d : ℤ)) :
    ∃ z' w' : ℕ, z' ^ 2 + 23 * w' ^ 2 = 16 * d := by
  refine ⟨z.natAbs, w.natAbs, ?_⟩
  zify
  rw [sq_abs, sq_abs]
  exact h

end OMA.Proof_oeis_a347824_R2_H1

open OMA.Proof_oeis_a347824_R2_H1 in
theorem OMA.solution : OMA.R_oeis_a347824_R2.H1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro r hd hdvd
    by_cases h4 : 4 ∣ d
    · obtain ⟨d', rfl⟩ := h4
      have hd'_pos : 0 < d' := by omega
      have hd'_lt : d' < 4 * d' := by omega
      have hd'_dvd : d' ∣ r ^ 2 + 23 := dvd_trans (dvd_mul_left d' 4) hdvd
      obtain ⟨z, w, hzw⟩ := ih d' hd'_lt r hd'_pos hd'_dvd
      refine ⟨2 * z, 2 * w, ?_⟩
      nlinarith
    · by_cases h2 : 2 ∣ d
      · obtain ⟨d', rfl⟩ := h2
        have hd'_pos : 0 < d' := by omega
        have hd'_odd : Odd d' := by
          rcases Nat.even_or_odd d' with ⟨m, rfl⟩ | hod
          · exact False.elim (h4 ⟨m, by omega⟩)
          · exact hod
        have hd'_dvd : d' ∣ r ^ 2 + 23 := dvd_trans (dvd_mul_left d' 2) hdvd
        obtain ⟨u, v, hform | hform⟩ := odd_divisor_rep hd'_pos hd'_odd hd'_dvd
        · apply nat_of_int_sq_eq (z := 3 * u - 10 * v) (w := u + 2 * v)
          push_cast
          linear_combination -32 * hform
        · apply nat_of_int_sq_eq (z := 8 * u + 2 * v) (w := 2 * v)
          push_cast
          linear_combination -32 * hform
      · have hd_odd : Odd d := by
          rcases Nat.even_or_odd d with ⟨m, rfl⟩ | hod
          · exact False.elim (h2 ⟨m, by omega⟩)
          · exact hod
        obtain ⟨u, v, hform | hform⟩ := odd_divisor_rep hd hd_odd hdvd
        · apply nat_of_int_sq_eq (z := 4 * u + 2 * v) (w := 2 * v)
          linear_combination -16 * hform
        · apply nat_of_int_sq_eq (z := 3 * u - 5 * v) (w := u + v)
          linear_combination -16 * hform
