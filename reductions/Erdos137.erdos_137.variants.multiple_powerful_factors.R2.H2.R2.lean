import OMAReductions.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2

namespace OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R2

/-- Each prime occurring just once needs one extra copy to cover the radical squared. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → (∏ p ∈ n.primeFactors, p) ^ 2 ≤ n * (∏ p ∈ n.primeFactors.filter (fun p => ¬ p ^ 2 ∣ n), p)

/-- Bounded runs of exceptional squares. For the coprime triple
1 + n(n+2) = (n+1)², the radical of the triple is rad(n(n+1)(n+2)).
The open input only excludes long runs of quality at least 8/7. -/
def H2 : Prop :=
  ∃ h : ℕ, ∀ᶠ t : ℕ in Filter.atTop, ∃ n ∈ Finset.Ioc t (t + h),
    (n + 1) ^ 7 < (∏ p ∈ (n * (n + 1) * (n + 2)).primeFactors, p) ^ 4

theorem prime_estimate : H1 := by
  intro n hn
  rw [Finset.prod_filter, ← Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors,
        p ^ n.factorization p * (if ¬ p ^ 2 ∣ n then p else 1) := by
      apply Finset.prod_le_prod'
      intro p hp
      obtain ⟨pp, hd, hne⟩ := Nat.mem_primeFactors.mp hp
      split
      · rw [← pow_succ]
        exact Nat.pow_le_pow_right pp.pos
          (Nat.succ_le_succ (pp.factorization_pos_of_dvd hne hd))
      · rename_i h
        rw [mul_one]
        exact Nat.pow_le_pow_right pp.pos ((pp.pow_dvd_iff_le_factorization hne).mp
          (of_not_not h))
    _ = _ := by rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn.ne']

lemma rad_mul (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (∏ p ∈ (a * b).primeFactors, p) ≤ (∏ p ∈ a.primeFactors, p) * (∏ p ∈ b.primeFactors, p) := by
  rw [Nat.primeFactors_mul ha.ne' hb.ne', ← Finset.prod_union_inter]
  apply Nat.le_mul_of_pos_right
  exact Finset.prod_pos fun p hp =>
    (Nat.mem_primeFactors.mp (Finset.mem_inter.mp hp).1).1.pos

theorem main : H1 → H2 →
    OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2.H2 := by
  rintro hrad ⟨h, hh⟩
  refine ⟨h + 2, 6, by omega, by decide, ?_⟩
  filter_upwards [hh] with t ht
  obtain ⟨n, hn, hex⟩ := ht
  obtain ⟨htn, hnh⟩ := Finset.mem_Ioc.mp hn
  have hn0 : 0 < n := by omega
  by_contra hbad
  have small (x : ℕ) (hx : n ≤ x) (hy : x ≤ n + 2) : (∏ p ∈ x.primeFactors.filter (fun p => ¬ p ^ 2 ∣ x), p) ^ 6 ≤ t :=
    le_of_not_gt fun hgt => hbad ⟨x, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hgt⟩
  have bound (x : ℕ) (hx : n ≤ x) (hy : x ≤ n + 2) :
      ((∏ p ∈ x.primeFactors, p) ^ 2) ^ 6 ≤ x ^ 6 * t := by
    refine (Nat.pow_le_pow_left (hrad x (by omega)) 6).trans ?_
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (small x hx hy)
  have triple : n * (n + 1) * (n + 2) ≤ (n + 1) ^ 3 := by nlinarith
  apply (not_le_of_gt (Nat.pow_lt_pow_left hex (by decide : 3 ≠ 0)))
  calc
    _ ≤ (((∏ p ∈ n.primeFactors, p) * (∏ p ∈ (n + 1).primeFactors, p) * (∏ p ∈ (n + 2).primeFactors, p)) ^ 4) ^ 3 := by
      apply Nat.pow_le_pow_left
      apply Nat.pow_le_pow_left
      exact (rad_mul (n * (n + 1)) (n + 2) (by positivity) (by positivity)).trans
        (Nat.mul_le_mul_right _ (rad_mul n (n + 1) hn0 (by positivity)))
    _ = ((∏ p ∈ n.primeFactors, p) ^ 2) ^ 6 * ((∏ p ∈ (n + 1).primeFactors, p) ^ 2) ^ 6 * ((∏ p ∈ (n + 2).primeFactors, p) ^ 2) ^ 6 := by ring
    _ ≤ n ^ 6 * t * ((n + 1) ^ 6 * t) * ((n + 2) ^ 6 * t) :=
      Nat.mul_le_mul (Nat.mul_le_mul (bound n le_rfl (by omega))
        (bound (n + 1) (by omega) (by omega))) (bound _ (by omega) le_rfl)
    _ = (n * (n + 1) * (n + 2)) ^ 6 * t ^ 3 := by ring
    _ ≤ ((n + 1) ^ 3) ^ 6 * (n + 1) ^ 3 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left triple _) (Nat.pow_le_pow_left (by omega) _)
    _ = ((n + 1) ^ 7) ^ 3 := by ring

end OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R2
