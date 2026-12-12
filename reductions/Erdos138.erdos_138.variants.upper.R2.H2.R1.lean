import OMAReductions.R_Erdos138_erdos_138_variants_upper_R2

namespace OMA.R_Erdos138_erdos_138_variants_upper_R2_H2_R1

open Finset
open scoped Classical BigOperators

/-- Numerical budget for repeated power losses in length. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → (1024 * k * 2^k + 1) ^ ((2 ^ (2 ^ (2 ^ (k + 7))) : ℕ) ^ ((2 ^ (2 ^ (2 ^ (k + 7))) : ℕ) + 1)) ≤ 2^(2^(2^2^2^(k+9)))

/-- A large balanced cube gives a density increment on a subprogression.
The parameter L is any requested length with L^cost ≤ M. -/
def H2 : Prop :=
  let density (χ : ℕ → Fin 2) (M : ℕ) : ℝ :=
    (↑((Icc 1 M).filter fun t => χ t = 0).card : ℝ) / M
  
  let small (k M P : ℕ) (χ : ℕ → Fin 2) (δ : ℝ) : Prop :=
    let s := max 2 (if Odd k then k - 2 else k - 1)
    let F : Fin (P + 1) → ℝ := fun x =>
      if 1 ≤ x.val ∧ x.val ≤ M then (if χ x.val = 0 then 1 else 0) - δ else 0
    let cube := ∑ x : Fin (P + 1), ∑ h : Fin s → Fin (P + 1),
      ∏ J : Finset (Fin s), F (x + ∑ j ∈ J, h j)
    cube < ((P + 1 : ℕ) : ℝ) ^ (s + 1) *
      (1 / (4096 * ((k + 1 : ℕ) : ℝ)^3 * (2 : ℝ)^k)) ^ (2^s)
  ∀ k M P L : ℕ, 3 ≤ k → (1024 * k * 2^k + 1) ≤ L → L ^ (2 ^ (2 ^ (2 ^ (k + 7))) : ℕ) ≤ M →
    (P + 1).Prime → 2 * M < P + 1 → P + 1 ≤ 4 * M →
    ∀ χ : ℕ → Fin 2, ¬ small k M P χ (density χ M) →
    ∃ b r m : ℕ, 0 < r ∧ L ≤ m ∧ b + m * r ≤ M ∧
      density χ M * (2 ^ (2 ^ (2 ^ (k + 7))) : ℕ) + 1 ≤ density (fun t => χ (b + t * r)) m * (2 ^ (2 ^ (2 ^ (k + 7))) : ℕ)

lemma bounds (χ : ℕ → Fin 2) (M : ℕ) (hp : 0 < M) :
    let density (χ : ℕ → Fin 2) (M : ℕ) : ℝ :=
    (↑((Icc 1 M).filter fun t => χ t = 0).card : ℝ) / M
    0 ≤ density χ M ∧ density χ M ≤ 1 := by
  dsimp only
  refine ⟨by positivity, (div_le_one (by positivity : (0 : ℝ) < M)).mpr ?_⟩
  exact_mod_cast (show ((Icc 1 M).filter fun t => χ t = 0).card ≤ M by
    exact (card_filter_le _ _).trans (by simp [Nat.card_Icc]))

set_option maxHeartbeats 800000 in
private lemma iterate (inc : H2) (k N : ℕ) (hk : 3 ≤ k) (χ : ℕ → Fin 2)
    :
  let cost (k : ℕ) : ℕ := 2 ^ (2 ^ (2 ^ (k + 7)))
  
  let base (k : ℕ) : ℕ := 1024 * k * 2^k + 1
  
  let density (χ : ℕ → Fin 2) (M : ℕ) : ℝ :=
    (↑((Icc 1 M).filter fun t => χ t = 0).card : ℝ) / M
  
  let small (k M P : ℕ) (χ : ℕ → Fin 2) (δ : ℝ) : Prop :=
    let s := max 2 (if Odd k then k - 2 else k - 1)
    let F : Fin (P + 1) → ℝ := fun x =>
      if 1 ≤ x.val ∧ x.val ≤ M then (if χ x.val = 0 then 1 else 0) - δ else 0
    let cube := ∑ x : Fin (P + 1), ∑ h : Fin s → Fin (P + 1),
      ∏ J : Finset (Fin s), F (x + ∑ j ∈ J, h j)
    cube < ((P + 1 : ℕ) : ℝ) ^ (s + 1) *
      (1 / (4096 * ((k + 1 : ℕ) : ℝ)^3 * (2 : ℝ)^k)) ^ (2^s)
  let good (k N : ℕ) (χ : ℕ → Fin 2) : Prop :=
    ∃ a d M P : ℕ, 0 < d ∧
      (∀ t : ℕ, 1 ≤ t → t ≤ M → 1 ≤ a + t * d ∧ a + t * d ≤ N) ∧
      (P + 1).Prime ∧ 2 * M < P + 1 ∧ P + 1 ≤ 4 * M ∧
      1024 * k * 2^k ≤ P + 1 ∧
      ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ 1 ∧ small k M P (fun t => χ (a + t * d)) δ
  ∀ (n : ℕ) (a d M : ℕ) (hd : 0 < d) (fit : a + M * d ≤ N)
    (size : base k ^ (cost k ^ n) ≤ M)
    (level : (cost k : ℝ) + 1 ≤ density (fun t => χ (a + t * d)) M * cost k + n) ,
    good k N χ := by
  intro cost base density small good n a d M hd fit size level
  have cp : 0 < cost k := by dsimp [cost]; positivity
  have bp : 0 < base k := Nat.succ_pos _
  induction n generalizing a d M with
  | zero =>
    have mp : 0 < M := lt_of_lt_of_le (by positivity) size
    have h := mul_le_mul_of_nonneg_right (bounds (fun t => χ (a + t * d)) M mp).2
      (Nat.cast_nonneg (α := ℝ) (cost k))
    push_cast at level
    linarith
  | succ n ih =>
    let L := base k ^ (cost k ^ n)
    have lb : base k ≤ L := Nat.le_self_pow (by positivity) _
    rw [pow_succ, pow_mul] at size
    have lm : L ^ cost k ≤ M := size
    have bm : base k ≤ M := lb.trans ((Nat.le_self_pow cp.ne' L).trans lm)
    have mp := bp.trans_le bm
    obtain ⟨p, prime, lo, hi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * M) (by omega)
    cases p with
    | zero => omega
    | succ P =>
      have hi' : P + 1 ≤ 4 * M := by omega
      let ψ := fun t => χ (a + t * d)
      by_cases h : small k M P ψ (density ψ M)
      · refine ⟨a, d, M, P, hd, ?_, prime, lo, hi', ?_, density ψ M,
          (bounds ψ M mp).1, (bounds ψ M mp).2, h⟩
        · intro t ht ht'
          exact ⟨(Nat.mul_pos ht hd).trans_le (Nat.le_add_left _ _),
            (Nat.add_le_add_left (Nat.mul_le_mul_right d ht') a).trans fit⟩
        · dsimp [base] at bm
          omega
      obtain ⟨b, r, m, hr, len, sub, gain⟩ := inc k M P L hk lb lm prime lo hi' ψ h
      have eq : (fun t => ψ (b + t * r)) = (fun t => χ (a + b * d + t * (r * d))) := by
        funext t
        dsimp [ψ]
        ring_nf
      rw [eq] at gain
      refine ih (a + b * d) (r * d) m (Nat.mul_pos hr hd) ?_ len ?_
      · rw [show a + b * d + m * (r * d) = a + (b + m * r) * d by ring]
        exact (Nat.add_le_add_left (Nat.mul_le_mul_right d sub) a).trans fit
      · push_cast at level
        dsimp [ψ] at gain
        linarith

set_option maxRecDepth 4000 in
theorem main : H1 → H2 → OMA.R_Erdos138_erdos_138_variants_upper_R2.H2 := by
  intro budget inc k hk χ
  let cost (k : ℕ) : ℕ := 2 ^ (2 ^ (2 ^ (k + 7)))
  
  let base (k : ℕ) : ℕ := 1024 * k * 2^k + 1
  
  let N := 2^(2^(2^2^2^(k+9)))
  refine iterate inc k N hk χ (cost k + 1) 0 1 N (by decide) (by simp) (budget k hk) ?_
  have np : 0 < N := by unfold N; positivity
  have h := mul_nonneg (bounds (fun t => χ (0 + t * 1)) N np).1
    (Nat.cast_nonneg (α := ℝ) (cost k))
  rw [Nat.cast_add, Nat.cast_one]
  exact le_add_of_nonneg_left h

end OMA.R_Erdos138_erdos_138_variants_upper_R2_H2_R1

