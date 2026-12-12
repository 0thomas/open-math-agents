import OMAReductions.R_Erdos1108_erdos_1108_parts_i_R2

namespace OMA.R_Erdos1108_erdos_1108_parts_i_R2_H2_R1

/-- Multiples of p in the factorial supply at least k copies of p. -/
def H1 : Prop :=
  ∀ p k n : ℕ, 0 < p → k * p ≤ n → p ^ k ∣ n.factorial

theorem factorial_bound : H1 := by
  intro p k
  induction k with
  | zero => simp
  | succ k ih =>
    intro n hp hn
    rw [Nat.succ_mul] at hn
    apply dvd_trans _ (Nat.factorial_dvd_factorial hn)
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (show k * p + p ≠ 0 by omega)
    rw [ht, Nat.factorial_succ, pow_succ, Nat.mul_comm (t + 1)]
    apply Nat.mul_dvd_mul (ih t hp (by omega))
    change p ∣ t.succ
    rw [← ht]
    exact dvd_add (dvd_mul_left p k) (dvd_refl p)

/-- Squares passing all the prefix tests. -/
def H2 : Prop :=
  Set.Finite {a : ℕ | ∃ (S : Finset ℕ) (m : ℕ),
    (∃ r ∈ S, 2 ≤ r ∧ (∀ i ∈ S, r ≤ i) ∧
    ∀ p : ℕ, p.Prime → p ≤ r →
      p ^ 2 ∣ ∑ i ∈ S.filter (fun i => i < 2 * p), i.factorial) ∧ a = ∑ i ∈ S, i.factorial ∧ m ^ 2 = a}

/-- A uniform finiteness question for odd prime exponents only. -/
def H3 : Prop :=
  Set.Finite {a : ℕ | ∃ (S : Finset ℕ) (m q : ℕ),
    q.Prime ∧ 2 < q ∧ (∃ r ∈ S, 2 ≤ r ∧ (∀ i ∈ S, r ≤ i) ∧
    ∀ p : ℕ, p.Prime → p ≤ r →
      p ^ q ∣ ∑ i ∈ S.filter (fun i => i < q * p), i.factorial) ∧ a = ∑ i ∈ S, i.factorial ∧ m ^ q = a}

theorem main : H1 → H2 → H3 → OMA.R_Erdos1108_erdos_1108_parts_i_R2.H2 := by
  intro bound squares oddPowers
  apply (squares.union oddPowers).subset
  rintro a ⟨_, m, k, hk, hm, S, _, ⟨r, hr, hmin, s, _, hrs, hsr⟩, ha⟩
  obtain ⟨q, hq, d, hd⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
  have he : (m ^ d) ^ q = a := by
    rw [← pow_mul, Nat.mul_comm d q, ← hd, hm]
  have had : (∃ r ∈ S, 2 ≤ r ∧ (∀ i ∈ S, r ≤ i) ∧
    ∀ p : ℕ, p.Prime → p ≤ r →
      p ^ q ∣ ∑ i ∈ S.filter (fun i => i < q * p), i.factorial) := by
    refine ⟨r, hr, by omega, hmin, ?_⟩
    intro p hp hpr
    have hdiv : p ∣ a := by
      rw [ha]
      exact Finset.dvd_sum fun i hi => Nat.dvd_factorial hp.pos (hpr.trans (hmin i hi))
    rw [← he] at hdiv
    have hall : p ^ q ∣ ∑ i ∈ S, i.factorial := by
      rw [← ha, ← he]
      exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hdiv) q
    rw [← Finset.sum_filter_add_sum_filter_not S (fun i => i < q * p)] at hall
    have tail : p ^ q ∣ ∑ i ∈ S.filter (fun i => ¬ i < q * p), i.factorial :=
      Finset.dvd_sum fun i hi => bound p q i hp.pos (le_of_not_gt (Finset.mem_filter.mp hi).2)
    exact (Nat.dvd_add_iff_left tail).mpr hall
  rcases hq.two_le.eq_or_lt with h | h
  · subst q
    exact Or.inl ⟨S, m ^ d, had, ha, he⟩
  · exact Or.inr ⟨S, m ^ d, q, hq, h, had, ha, he⟩

end OMA.R_Erdos1108_erdos_1108_parts_i_R2_H2_R1
