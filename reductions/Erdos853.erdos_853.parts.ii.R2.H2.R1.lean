import OMAReductions.R_Erdos853_erdos_853_parts_ii_R2

namespace OMA.R_Erdos853_erdos_853_parts_ii_R2_H2_R1


/-- Passing from consecutive prime values to indices costs no increase in the bound. -/
def H1 : Prop :=
  ∀ p t : ℕ, 0 < t → (p.Prime ∧ (p + t).Prime ∧ ∀ q : ℕ, p < q → q < p + t → ¬ q.Prime) → ∃ i ≤ p, primeGap i = t

/-- The qualitative occurrence problem, needed for the finite exceptional range. -/
def H2 : Prop :=
  ∀ t : ℕ, 0 < t → t % 2 = 0 → ∃ p : ℕ, (p.Prime ∧ (p + t).Prime ∧ ∀ q : ℕ, p < q → q < p + t → ¬ q.Prime)

/-- For large even differences the least starting prime is subexponential. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ T : ℕ, ∀ t : ℕ, T ≤ t → 0 < t → t % 2 = 0 →
    ∃ p : ℕ, (p.Prime ∧ (p + t).Prime ∧ ∀ q : ℕ, p < q → q < p + t → ¬ q.Prime) ∧ p ^ k ≤ 2 ^ t

lemma indexing : H1 := by
  intro p t ht hp
  let i := Nat.count Nat.Prime p
  have hi : Nat.nth Nat.Prime i = p := Nat.nth_count hp.1
  have hl := Nat.add_two_le_nth_prime i
  rw [hi] at hl
  refine ⟨i, by omega, ?_⟩
  have ha := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
  rw [hi] at ha
  have hb : Nat.nth Nat.Prime (i + 1) = p + t := by
    apply le_antisymm
    · by_contra! h
      have h' := Nat.le_nth_of_lt_nth_succ h hp.2.1
      rw [hi] at h'
      omega
    · exact le_of_not_gt fun h => hp.2.2 _ ha h (Nat.prime_nth_prime _)
  unfold primeGap
  rw [hb, hi, Nat.add_sub_cancel_left]

theorem main : H1 → H2 → H3 → OMA.R_Erdos853_erdos_853_parts_ii_R2.H2 := by
  intro index occurs small k
  obtain ⟨T, hT⟩ := small k
  have finite : ∃ N : ℕ, ∀ t : ℕ, t < T → 0 < t → t % 2 = 0 →
      ∃ i ≤ N, primeGap i = t := by
    clear hT
    induction T with
    | zero => exact ⟨0, by intros; omega⟩
    | succ m ih =>
      obtain ⟨N, hN⟩ := ih
      by_cases hm : 0 < m ∧ m % 2 = 0
      · obtain ⟨p, hp⟩ := occurs m hm.1 hm.2
        refine ⟨N + p, ?_⟩
        intro t ht hpos he
        by_cases e : t = m
        · subst t
          obtain ⟨i, hi, eq⟩ := index p m hm.1 hp
          exact ⟨i, by omega, eq⟩
        · obtain ⟨i, hi, eq⟩ := hN t (by omega) hpos he
          exact ⟨i, by omega, eq⟩
      · exact ⟨N, fun t ht hpos he => hN t (by omega) hpos he⟩
  obtain ⟨N, hN⟩ := finite
  refine ⟨N, ?_⟩
  intro n hn
  let B := (Finset.range (n + 1)).sup primeGap
  have missing : {t : ℕ | 0 < t ∧ t % 2 = 0 ∧ ¬ ∃ i ≤ n, primeGap i = t}.Nonempty := by
    refine ⟨2 * (B + 1), by omega, by omega, ?_⟩
    rintro ⟨i, hi, eq⟩
    have h : primeGap i ≤ B := Finset.le_sup (f := primeGap) (Finset.mem_range.mpr (by omega))
    omega
  have hr : 0 < Erdos853.r n ∧ Erdos853.r n % 2 = 0 ∧
      ¬ ∃ i ≤ n, primeGap i = Erdos853.r n := Nat.sInf_mem missing
  have large : T ≤ Erdos853.r n := by
    by_contra! h
    obtain ⟨i, hi, eq⟩ := hN _ h hr.1 hr.2.1
    exact hr.2.2 ⟨i, hi.trans hn, eq⟩
  obtain ⟨p, hp, bound⟩ := hT _ large hr.1 hr.2.1
  obtain ⟨i, hi, eq⟩ := index _ _ hr.1 hp
  have hnp : n ≤ p := le_of_not_gt fun h => hr.2.2 ⟨i, hi.trans h.le, eq⟩
  exact (Nat.pow_le_pow_left hnp k).trans bound

end OMA.R_Erdos853_erdos_853_parts_ii_R2_H2_R1
