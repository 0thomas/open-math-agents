import OMAReductions.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R1

open Real Finset

namespace OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R1_H1_R1

/- Banks, Freiberg and Maynard, arXiv:1404.5094, Section 4.
Normalize the sieve mass to k². The intended mean is 2 and the pair
sieve costs a factor 4 over independence, giving 16 per ordered pair.
We allow slack on both estimates. -/

-- No partition enters the analytic estimates.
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
            ∃ (D : Finset ℕ) (w : ℕ → ℝ),
              (∀ n ∈ D, N < n ∧ n ≤ 2 * N ∧
                (∀ p : ℕ, p.Prime → (p : ℝ) ≤ ε * log (N : ℝ) → p ≠ Z →
                  n ≡ b [MOD p]) ∧ 0 ≤ w n) ∧
              (∑ n ∈ D, w n) = (k : ℝ)^2 ∧
              1.98 * (k : ℝ)^2 ≤ ∑ n ∈ D, w n * ((univ.filter fun t : Fin k => (n + h t).Prime)).card ∧
              ∀ i j : Fin k, i ≠ j →
                (∑ n ∈ D, w n * (if i ∈ (univ.filter fun t : Fin k => (n + h t).Prime) ∧ j ∈ (univ.filter fun t : Fin k => (n + h t).Prime) then 1 else 0 : ℝ)) ≤ 17

-- Second Bonferroni inequality for a monochromatic set, counting ordered pairs.
def H2 : Prop :=
  ∀ (k : ℕ) (col : Fin k → Fin 9) (s : Finset (Fin k)),
    (∀ i ∈ s, ∀ j ∈ s, col i = col j) →
    2 * (s.card : ℝ) ≤ 2 + ∑ i, ∑ j ∈ ((univ.filter fun t => col t = col i).erase i),
      (if i ∈ s ∧ j ∈ s then 1 else 0 : ℝ)

lemma bonferroni : H2 := by
  intro k col s mono
  have row (i : Fin k) :
      (∑ j ∈ ((univ.filter fun t => col t = col i).erase i), (if i ∈ s ∧ j ∈ s then 1 else 0 : ℝ)) =
        if i ∈ s then (s.card : ℝ) - 1 else 0 := by
    by_cases hi : i ∈ s
    · have eq : ((((univ.filter fun t => col t = col i).erase i)).filter fun j => j ∈ s) = s.erase i := by
        ext j
        simp only [mem_filter, mem_erase, mem_univ, true_and]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, mono j h.2 i hi⟩, h.2⟩⟩
      simp only [hi, true_and, if_true, sum_boole, eq, card_erase_of_mem hi]
      rw [Nat.cast_sub (card_pos.mpr ⟨i, hi⟩), Nat.cast_one]
    · simp [hi]
  simp_rw [row]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos s.card with h | h
  · simp [h]
  rcases Nat.eq_or_lt_of_le h with h1 | h1
  · norm_num [← h1]
  have ht : (2 : ℝ) ≤ s.card := by exact_mod_cast (show 2 ≤ s.card by omega)
  nlinarith

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R1.H1 := by
  rintro ⟨c, hc, K, sieve⟩ count
  refine ⟨c, hc, K + 1, ?_⟩
  intro k hk hd
  obtain ⟨e, he, large⟩ := sieve k (by omega) hd
  refine ⟨e, he, ?_⟩
  intro ε hp hl
  obtain ⟨L, hL⟩ := large ε hp hl
  refine ⟨L, ?_⟩
  intro N hN
  obtain ⟨Z, hz, weights⟩ := hL N hN
  refine ⟨Z, hz, ?_⟩
  intro h col b inj size adm smooth bal good
  obtain ⟨D, w, supp, mass, first, pair⟩ := weights h b inj size adm smooth good
  by_contra bad
  have mono (n : ℕ) (hn : n ∈ D) (i : Fin k) (hi : i ∈ (univ.filter fun t : Fin k => (n + h t).Prime))
      (j : Fin k) (hj : j ∈ (univ.filter fun t : Fin k => (n + h t).Prime)) : col i = col j := by
    obtain ⟨l, u, r, _⟩ := supp n hn
    exact Classical.byContradiction fun ne =>
      bad ⟨n, l, u, r, i, j, ne, (mem_filter.mp hi).2, (mem_filter.mp hj).2⟩
  let A := fun (n : ℕ) (i j : Fin k) =>
    w n * (if i ∈ (univ.filter fun t : Fin k => (n + h t).Prime) ∧ j ∈ (univ.filter fun t : Fin k => (n + h t).Prime) then 1 else 0 : ℝ)
  have upper (i : Fin k) : (∑ n ∈ D, ∑ j ∈ ((univ.filter fun t => col t = col i).erase i), A n i j) ≤ 17 * k / 9 := by
    rw [sum_comm]
    have bound : 9 * (((univ.filter fun t => col t = col i).erase i)).card ≤ k :=
      (Nat.mul_le_mul_left 9 card_erase_le).trans (bal (col i)).le
    have realBound : 9 * ((((univ.filter fun t => col t = col i).erase i)).card : ℝ) ≤ k := by exact_mod_cast bound
    calc
      _ ≤ ∑ _j ∈ ((univ.filter fun t => col t = col i).erase i), (17 : ℝ) :=
        sum_le_sum fun j hj => pair i j (mem_erase.mp hj).1.symm
      _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; linarith
  have total := sum_le_sum (s := D) (fun n hn =>
    mul_le_mul_of_nonneg_left (count k col ((univ.filter fun t : Fin k => (n + h t).Prime)) (mono n hn)) (supp n hn).2.2.2)
  simp only [mul_add, mul_sum, sum_add_distrib, ← sum_mul, mass] at total
  have cost : (∑ n ∈ D, ∑ i, ∑ j ∈ ((univ.filter fun t => col t = col i).erase i), A n i j) ≤ (k : ℝ) * (17 * k / 9) := by
    rw [sum_comm]
    simpa [nsmul_eq_mul] using sum_le_sum (s := univ) (fun i _ => upper i)
  have pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  unfold A at cost
  simp_rw [show ∀ n : ℕ, w n * (2 * (((univ.filter fun t : Fin k => (n + h t).Prime)).card : ℝ)) =
    2 * (w n * ((univ.filter fun t : Fin k => (n + h t).Prime)).card) from fun n => by ring] at total
  rw [← mul_sum] at total
  linarith [sq_pos_of_pos pos]

end OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R1_H1_R1
