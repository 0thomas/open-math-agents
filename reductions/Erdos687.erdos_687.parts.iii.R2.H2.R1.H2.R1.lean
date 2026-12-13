import OMAReductions.R_Erdos687_erdos_687_parts_iii_R2_H2_R1

open scoped Classical

namespace OMA.R_Erdos687_erdos_687_parts_iii_R2_H2_R1_H2_R1

/-- A weak dyadic prime count, obtainable from the prime number theorem. -/
def H1 : Prop :=
  ∃ J : ℕ, ∀ j ≥ J,
    2 ^ (2 * j) ≤ ((Finset.Ioc (2 ^ (4 * j)) (2 * 2 ^ (4 * j))).filter Nat.Prime).card

/-- Single-band sieve loss. While at least H^(5/12) points remain,
increasing the cutoff by at most H^(1/6) costs at most H^(1/12)
in relative density, provided the upper cutoff has a power margin. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ J : ℕ, ∀ j ≥ J, ∀ t u : ℕ,
    2 ^ (4 * j) ≤ t → t ≤ u → u ≤ t * 2 ^ (2 * j) →
    u ^ (k + 1) ≤ (2 ^ (12 * j)) ^ k → ∀ a : ℕ → ℕ,
    let survivors (j t : ℕ) (a : ℕ → ℕ) : Finset ℕ :=
      (Finset.Icc 1 (2 ^ (12 * j))).filter fun m ↦
        ¬ ∃ p ≤ t, p.Prime ∧ m ≡ a p [MOD p]
    2 ^ (5 * j) ≤ (survivors j t a).card →
    (survivors j t a).card ≤ 2 ^ j * (survivors j u a).card

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_parts_iii_R2_H2_R1.H2 := by
  rintro ⟨A, hA⟩ h k hk
  obtain ⟨B, hB⟩ := h k hk
  refine ⟨max A B, ?_⟩
  intro j hj x hx a ha
  let survivors (j t : ℕ) (a : ℕ → ℕ) : Finset ℕ :=
    (Finset.Icc 1 (2 ^ (12 * j))).filter fun m ↦
      ¬ ∃ p ≤ t, p.Prime ∧ m ≡ a p [MOD p]
  let K : ℕ := 2 ^ (6 * j)
  let z : ℕ := 2 ^ (4 * j)
  let H : ℕ := 2 ^ (12 * j)
  have hK : 0 < K := by unfold K; positivity
  have hH : H = K * K := by
    unfold H K
    rw [← pow_add, show 6 * j + 6 * j = 12 * j by omega]
  have hdiv : H / K = K := by rw [hH, Nat.mul_div_cancel _ hK]
  have empty (t : ℕ) (ht : x ≤ t) : (survivors j t a).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro m hm
    obtain ⟨hi, hn⟩ := Finset.mem_filter.mp hm
    obtain ⟨p, hp, hpr, he⟩ := ha m hi
    exact hn ⟨p, hp.trans ht, hpr, he⟩
  by_contra bad
  have initial : 2 ^ (8 * j) ≤ (survivors j z a).card := by
    have hb := OMA.R_Erdos687_erdos_687_parts_iii_R2.mul_le_card_filter_of_block_lower_bound
      (fun m ↦ ¬ ∃ p ≤ z, p.Prime ∧ m ≡ a p [MOD p])
      (H := H) (K := K) (B := 2 ^ (2 * j)) (by
        intro i hi
        have hend := (Nat.mul_le_mul_right K (show i + 1 ≤ H / K from hi)).trans
          (Nat.div_mul_le_self H K)
        rw [Nat.add_mul, one_mul] at hend
        apply (hA j (by omega)).trans
        exact le_of_not_ge fun hc => bad ⟨i * K, hend, hc⟩)
    rw [hdiv, show K * 2 ^ (2 * j) = 2 ^ (8 * j) by
      unfold K
      rw [← pow_add, show 6 * j + 2 * j = 8 * j by omega]] at hb
    exact hb
  have hzx : z ≤ x := by
    by_contra! he
    rw [empty z he.le] at initial
    exact (by positivity : 0 < (2 : ℕ) ^ (8 * j)).not_ge initial
  let cutoff (i : ℕ) := min x (2 ^ ((4 + 2 * i) * j))
  have iter (i : ℕ) (hi : i ≤ 4) :
      2 ^ ((8 - i) * j) ≤ (survivors j (cutoff i) a).card := by
    induction i with
    | zero =>
      change 2 ^ (8 * j) ≤ (survivors j (min x z) a).card
      rwa [min_eq_right hzx]
    | succ i ih =>
      have prev := ih (by omega)
      have low : z ≤ cutoff i := le_min hzx
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right j (by omega)))
      have mono : cutoff i ≤ cutoff (i + 1) := min_le_min le_rfl
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right j (by omega)))
      have growth : cutoff (i + 1) ≤ cutoff i * 2 ^ (2 * j) := by
        unfold cutoff
        rw [← (Nat.mul_min_mul_right _ _ _), ← pow_add,
          show (4 + 2 * i) * j + 2 * j = (4 + 2 * (i + 1)) * j by ring]
        exact min_le_min (Nat.le_mul_of_pos_right _ (by positivity)) le_rfl
      have loss := hB j (by omega) _ _ low mono growth
        ((Nat.pow_le_pow_left (min_le_left x _) _).trans hx) a
        ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right j (by omega))).trans prev)
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2 : ℕ) ^ j)
      rw [← pow_add, show j + (8 - (i + 1)) * j = (8 - i) * j by
        rw [show 8 - i = 1 + (8 - (i + 1)) by omega, add_mul, one_mul]]
      exact prev.trans loss
  have xH : x ≤ H := by
    by_contra! hlt
    have hp : H ^ k < x ^ k := Nat.pow_lt_pow_left hlt hk.ne'
    exact hp.not_ge ((Nat.pow_le_pow_right (by omega : 0 < x) (Nat.le_succ k)).trans hx)
  have last := iter 4 le_rfl
  rw [empty _ (le_min le_rfl xH)] at last
  exact (by positivity : 0 < (2 : ℕ) ^ ((8 - 4) * j)).not_ge last

end OMA.R_Erdos687_erdos_687_parts_iii_R2_H2_R1_H2_R1
