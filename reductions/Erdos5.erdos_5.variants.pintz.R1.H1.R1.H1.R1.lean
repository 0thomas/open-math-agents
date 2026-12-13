import OMAReductions.R_Erdos5_erdos_5_variants_pintz_R1_H1_R1

namespace OMA.R_Erdos5_erdos_5_variants_pintz_R1_H1_R1_H1_R1

open Filter

/-- A one-shift Bombieri–Vinogradov lower bound in dual form. The test
coefficients have bounded total variation at each auxiliary modulus.
Logarithmic prime weights avoid a logarithmic-integral approximation error. -/
def H1 : Prop :=
  ∀ A : ℕ, ∃ e : ℝ, 0 < e ∧ e ≤ 1/100 ∧
  ∀ᶠ X : ℕ in atTop, ∃ p₀ : ℕ, ∀ W b t : ℕ,
    1 ≤ W → Squarefree W → (W : ℝ) ≤ (X : ℝ)^e →
    (∀ p : ℕ, p.Prime → p ∣ W → (p : ℝ) ≤ Real.log X ^ 2) →
    (p₀.Prime → ¬ p₀ ∣ W) → (t : ℝ) ≤ Real.log X ^ 2 →
    Nat.Coprime (b+t) W →
    ∀ (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ),
      (∀ j ∈ s, 1 ≤ j.1 ∧ (j.1 : ℝ) ≤ (X : ℝ) ^ (1/5 : ℝ) ∧
        Nat.Coprime j.1 W ∧ Squarefree j.1 ∧ (p₀.Prime → ¬ p₀ ∣ j.1) ∧
        j.2 % W = b % W) →
      (∀ q : ℕ, (∑ j ∈ s.filter (fun j => j.1 = q), |c j|) ≤
        (1 + Real.log X)^A * (A : ℝ)^q.primeFactors.card) →
      let w := fun n : ℕ => ∑ j ∈ s, if n % (W*j.1) = j.2 % (W*j.1) then c j else 0
      (∑ j ∈ s, if Nat.Coprime (j.2 + t) (W*j.1) then
          c j * ((X : ℝ) / Nat.totient (W*j.1)) else 0) - (X : ℝ)/W ≤
        ∑ n ∈ ((Finset.Icc X (2*X)).filter (fun n => n % W = b % W)),
          w n * (if (n+t).Prime then Real.log ((n+t : ℕ) : ℝ) else 0)

/-- Deterministic sieve problem. Construct a nonnegative combination
(in value) of residue indicators with a large local-density ratio.
The margins allow the weights to be rescaled by powers of log X. -/
def H2 : Prop :=
  ∃ k A : ℕ, 2 ≤ k ∧ ∀ᶠ X : ℕ in atTop, ∀ (p₀ W b : ℕ) (h : Fin k → ℕ),
    1 ≤ W → Squarefree W → (W : ℝ) ≤ (X : ℝ)^(1/100 : ℝ) →
    (p₀.Prime → ¬ p₀ ∣ W) →
    StrictMono h → (∀ i, (h i : ℝ) ≤ Real.log X ^ 2) →
    (∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ i, h i % p ≠ r % p) →
    (∀ i, Nat.Coprime (b+h i) W) →
    ∃ (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ),
      (∀ j ∈ s, 1 ≤ j.1 ∧ (j.1 : ℝ) ≤ (X : ℝ) ^ (1/5 : ℝ) ∧
        Nat.Coprime j.1 W ∧ Squarefree j.1 ∧ (p₀.Prime → ¬ p₀ ∣ j.1) ∧
        j.2 % W = b % W) ∧
      (∀ q : ℕ, (∑ j ∈ s.filter (fun j => j.1 = q), |c j|) ≤
        (1 + Real.log X)^A * (A : ℝ)^q.primeFactors.card) ∧
      let w := fun n : ℕ => ∑ j ∈ s, if n % (W*j.1) = j.2 % (W*j.1) then c j else 0
      (∀ n, 0 ≤ w n) ∧
      ((∑ j ∈ s, c j * ((X : ℝ) / (W*j.1 : ℕ))) + (X : ℝ)/W) * Real.log (2*(X : ℝ) + Real.log X ^ 2) <
        ∑ i : Fin k, ((∑ j ∈ s, if Nat.Coprime (j.2 + (h i)) (W*j.1) then
          c j * ((X : ℝ) / Nat.totient (W*j.1)) else 0) - (X : ℝ)/W)

/-- Elementary rounding bound for signed sums of progression counts.
Each indicator incurs at most one unit of error. -/
def H3 : Prop :=
  ∀ A : ℕ, ∀ᶠ X : ℕ in atTop, ∀ p₀ W b : ℕ,
    1 ≤ W → (W : ℝ) ≤ (X : ℝ)^(1/100 : ℝ) →
    ∀ (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ),
      (∀ j ∈ s, 1 ≤ j.1 ∧ (j.1 : ℝ) ≤ (X : ℝ) ^ (1/5 : ℝ) ∧
        Nat.Coprime j.1 W ∧ Squarefree j.1 ∧ (p₀.Prime → ¬ p₀ ∣ j.1) ∧
        j.2 % W = b % W) →
      (∀ q : ℕ, (∑ j ∈ s.filter (fun j => j.1 = q), |c j|) ≤
        (1 + Real.log X)^A * (A : ℝ)^q.primeFactors.card) →
      let w := fun n : ℕ => ∑ j ∈ s, if n % (W*j.1) = j.2 % (W*j.1) then c j else 0
      (∑ n ∈ ((Finset.Icc X (2*X)).filter (fun n => n % W = b % W)), w n) ≤
        (∑ j ∈ s, c j * ((X : ℝ) / (W*j.1 : ℕ))) + (X : ℝ)/W

theorem main : H1 → H2 → H3 → OMA.R_Erdos5_erdos_5_variants_pintz_R1_H1_R1.H1 := by
  rintro hp ⟨k, A, hk, hs⟩ hm
  obtain ⟨e, he, he', hd⟩ := hp A
  refine ⟨e, he, he', k, hk, ?_⟩
  filter_upwards [hd, hs, hm A, eventually_ge_atTop 1] with X hx hy hz hX
  obtain ⟨p₀, hp₀⟩ := hx
  refine ⟨p₀, ?_⟩
  intro W b h hw sf small smooth avoid mono size adm cop
  have big : (W : ℝ) ≤ (X : ℝ)^(1/100 : ℝ) :=
    small.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) he')
  obtain ⟨s, c, spec, norm, pos, gain⟩ :=
    hy p₀ W b h hw sf big avoid mono size adm cop
  let w := fun n : ℕ => ∑ j ∈ s, if n % (W*j.1) = j.2 % (W*j.1) then c j else 0
  let D := ((Finset.Icc X (2*X)).filter (fun n => n % W = b % W))
  let L := Real.log (2*(X : ℝ) + Real.log X ^ 2)
  have mass := hz p₀ W b hw big s c spec norm
  have low := gain.trans_le (Finset.sum_le_sum (fun i _ =>
    hp₀ W b (h i) hw sf small smooth avoid (size i) (cop i) s c spec norm))
  have one : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have lp : 0 ≤ L := Real.log_nonneg (by nlinarith [sq_nonneg (Real.log X)])
  by_contra no
  apply (not_le_of_gt low)
  rw [Finset.sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right mass lp)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro n hn
  obtain ⟨hn', hnw⟩ := Finset.mem_filter.mp hn
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn'
  have few : (Finset.univ.filter (fun i : Fin k => (n+h i).Prime)).card ≤ 1 := by
    by_contra! many
    exact no ⟨n, hl, hu, hnw, many⟩
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (pos n)
  rw [← Finset.sum_filter]
  refine le_trans (Finset.sum_le_card_nsmul _ _ L ?_) ?_
  · intro i _
    apply Real.log_le_log
    · exact_mod_cast (show 0 < n + h i by omega)
    push_cast
    exact add_le_add (by exact_mod_cast hu) (size i)
  · rw [nsmul_eq_mul]
    exact mul_le_of_le_one_left lp (by exact_mod_cast few)

end OMA.R_Erdos5_erdos_5_variants_pintz_R1_H1_R1_H1_R1
