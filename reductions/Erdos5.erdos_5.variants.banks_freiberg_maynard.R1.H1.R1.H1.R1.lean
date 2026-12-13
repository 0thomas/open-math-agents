import OMAReductions.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R1_H1_R1

/-! Banks, Freiberg and Maynard, arXiv:1404.5094, §4.2, deduction of Theorem 4.3(i).
Normalize the sieve mass to k². The intended first moment is 2k² and the
two-shift upper bound is 16 per ordered pair. We allow slack in both.
H1 has no partition parameter. H2 is the finite collision inequality,
proved below independently of the sieve. -/

open Real Finset

namespace OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → 144 ∣ k →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∃ Z : ℕ, (Z = 1 ∨ (Z.Prime ∧ c * log (log (N : ℝ)) ≤ (Z : ℝ))) ∧
          ∀ (h : Fin k → ℕ) (b : ℕ),
            Function.Injective h → (∀ i, h i ≤ N) →
            (∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ i, ¬ p ∣ h i + r) →
            (∀ i j, i < j → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (h j : ℤ) - (h i : ℤ) →
              (p : ℝ) ≤ ε * log (N : ℝ)) →
            (∀ p : ℕ, p.Prime → (p : ℝ) ≤ ε * log (N : ℝ) → p ≠ Z → ∀ i, ¬ p ∣ b + h i) →
            ∃ (S : Finset ℕ) (w : ℕ → ℝ),
              (∀ n ∈ S, N < n ∧ n ≤ 2 * N ∧
                (∀ p : ℕ, p.Prime → (p : ℝ) ≤ ε * log (N : ℝ) → p ≠ Z → n ≡ b [MOD p])) ∧
              (∀ n ∈ S, 0 ≤ w n) ∧
              (∑ n ∈ S, w n) = (k : ℝ)^2 ∧
              49 * (k : ℝ)^2 ≤ 25 * ∑ n ∈ S, w n * (univ.filter fun i => (n + h i).Prime).card ∧
              ∀ i j : Fin k, i ≠ j →
                (∑ n ∈ S, w n *
                    ((if i ∈ (univ.filter fun i => (n + h i).Prime) then (1 : ℝ) else 0)
                    * (if j ∈ (univ.filter fun i => (n + h i).Prime) then (1 : ℝ) else 0))) ≤ 17

def H2 : Prop :=
  ∀ (k : ℕ) (col : Fin k → Fin 9) (s : Finset (Fin k)),
    (∀ i ∈ s, ∀ j ∈ s, col i = col j) →
    2 * (s.card : ℝ) ≤ 2 + ∑ i, ∑ j,
        (if col j = col i ∧ i ≠ j
        then (if i ∈ s then (1 : ℝ) else 0)
        * (if j ∈ s then (1 : ℝ) else 0) else (0 : ℝ))

theorem collision : H2 := by
  intro k col s mono
  have hm : ∑ i, (if i ∈ s then (1 : ℝ) else 0) = (s.card : ℝ) := by
    simp
  have he (i j : Fin k) :
     
          (if col j = col i ∧ i ≠ j
          then (if i ∈ s then (1 : ℝ) else 0)
          * (if j ∈ s then (1 : ℝ) else 0) else (0 : ℝ)) = (if i ∈ s then (1 : ℝ) else 0)
          * (if j ∈ s then (1 : ℝ) else 0) - (if i = j
          then (if i ∈ s then (1 : ℝ) else 0) else 0) := by
    by_cases e : i = j
    · subst j
      by_cases hi : i ∈ s <;> simp [hi]
    by_cases hi : i ∈ s
    · by_cases hj : j ∈ s
      · simp [e, mono j hj i hi]
      · simp [hj, e]
    · simp [hi, e]
  simp_rw [he, sum_sub_distrib, ← mul_sum, hm]
  simp [hm]
  rcases Nat.eq_zero_or_pos s.card with h|h
  · simp [h]
  rcases eq_or_lt_of_le (show 1 ≤ s.card from h) with h|h
  · norm_num [← h]
  have ht : (2 : ℝ) ≤ s.card := by exact_mod_cast (show 2 ≤ s.card by omega)
  nlinarith

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R1_H1_R1.H1 := by
  rintro ⟨c, hc, k₀, sieve⟩ bound
  refine ⟨c, hc, max 1 k₀, ?_⟩
  intro k hk hd
  obtain ⟨ε₀, he, step⟩ := sieve k (le_max_right 1 k₀ |>.trans hk) hd
  refine ⟨ε₀, he, ?_⟩
  intro ε hp hl
  obtain ⟨N₀, large⟩ := step ε hp hl
  refine ⟨N₀, ?_⟩
  intro N hN
  obtain ⟨Z, hz, weights⟩ := large N hN
  refine ⟨Z, hz, ?_⟩
  intro h col b inj small adm diff bal good
  obtain ⟨S, w, supp, pos, mass, first, second⟩ := weights h b inj small adm diff good
  by_contra fail
  have mono (n : ℕ) (hn : n ∈ S) :
      ∀ i ∈ (univ.filter fun i => (n + h i).Prime), ∀ j ∈ (univ.filter fun i => (n + h i).Prime), col i = col j := by
    intro i hi j hj
    by_contra ne
    obtain ⟨a,d,r⟩ := supp n hn
    exact fail ⟨n,a,d,r,i,j,ne,(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩
  have lower := sum_le_sum (s := S) fun n hn =>
    mul_le_mul_of_nonneg_left (bound k col (univ.filter fun i => (n + h i).Prime) (mono n hn)) (pos n hn)
  have row (i : Fin k) :
      (∑ n ∈ S, w n * ∑ j,
          (if col j = col i ∧ i ≠ j
          then (if i ∈ (univ.filter fun i => (n + h i).Prime) then (1 : ℝ) else 0)
          * (if j ∈ (univ.filter fun i => (n + h i).Prime) then (1 : ℝ) else 0) else (0 : ℝ))) ≤ 17 * k / 9 := by
    simp_rw [mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ j : Fin k, if col j = col i then (17 : ℝ) else 0 := by
        apply sum_le_sum
        intro j _
        by_cases e : col j = col i
        · by_cases d : i = j
          · simp [d]
          · simpa [e, d] using second i j d
        · simp [e]
      _ = _ := by
        have eq : (9 : ℝ) * (univ.filter fun j => col j = col i).card = k := by
          exact_mod_cast bal (col i)
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        linarith
  have upper := sum_le_sum (s := univ) fun i _ => row i
  rw [sum_comm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at upper
  simp_rw [mul_add, sum_add_distrib, ← sum_mul, mass] at lower
  have twice (n : ℕ) (x : ℝ) : w n * (2 * x) = 2 * (w n * x) := mul_left_comm _ _ _
  simp_rw [twice, ← mul_sum] at lower
  have kp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  simp_rw [← mul_sum] at upper
  linarith [sq_pos_of_pos kp]

end OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R1_H1_R1_H1_R1
