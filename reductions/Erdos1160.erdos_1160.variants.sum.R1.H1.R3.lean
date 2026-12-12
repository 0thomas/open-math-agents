import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R1

/-!
In the open interval between consecutive powers of two, the odd part q
determines the order. Charge that order against the drop in ⌊B/q⌋ from
q - 1 to q, where B counts groups at the left endpoint. Since q starts
at 3, the total charge is at most B/2. The resulting surplus absorbs any
finite initial segment.
-/

open Filter Finset Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R3

/-- Finiteness of the classes at each endpoint, so that the cyclic group
gives a positive lower bound for the count defined using Set.ncard. -/
def H1 : Prop :=
  ∀ k : ℕ, (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2 ^ k}).Finite

/-- For large odd parts, a uniform polynomial saving suffices. -/
def H2 : Prop :=
  ∀ᶠ q : ℕ in atTop, Odd q → ∀ a : ℕ,
    q ^ 2 * g (2 ^ a * q) ≤ g (2 ^ (a + Nat.log 2 q))

/-- For each fixed nontrivial odd part the threshold may depend on q. -/
def H3 : Prop :=
  ∀ q : ℕ, 3 ≤ q → Odd q → ∀ᶠ a : ℕ in atTop,
    q ^ 2 * g (2 ^ a * q) ≤ g (2 ^ (a + Nat.log 2 q))

lemma endpoint_pos (h : H1) (k : ℕ) : 0 < g (2 ^ k) := by
  apply (Set.ncard_pos (h k)).mpr
  let G := FiniteGrp.of (Multiplicative (ZMod (2 ^ k)))
  refine ⟨_, G, ?_, rfl⟩
  change Nat.card (Multiplicative (ZMod (2 ^ k))) = 2 ^ k
  exact (Nat.card_congr (Multiplicative.toAdd (α := ZMod (2 ^ k)))).trans (Nat.card_zmod _)

lemma uniform_bound (hu : H2) (hf : H3) :
    ∀ᶠ k : ℕ in atTop, ∀ a q : ℕ, 3 ≤ q → Odd q → a + Nat.log 2 q = k →
      q ^ 2 * g (2 ^ a * q) ≤ g (2 ^ k) := by
  obtain ⟨Q, hQ⟩ := eventually_atTop.mp hu
  have small : ∀ᶠ a : ℕ in atTop, ∀ q ∈ (Ico 3 Q).filter Odd,
      q ^ 2 * g (2 ^ a * q) ≤ g (2 ^ (a + Nat.log 2 q)) := by
    apply (eventually_all_finset _).mpr
    intro q hq
    obtain ⟨hi, ho⟩ := mem_filter.mp hq
    exact hf q (mem_Ico.mp hi).1 ho
  obtain ⟨A, hA⟩ := eventually_atTop.mp small
  refine eventually_atTop.mpr ⟨A + Q, ?_⟩
  rintro k hk a q hq ho rfl
  by_cases h : Q ≤ q
  · exact hQ q h ho a
  · have hl := Nat.log_le_self 2 q
    exact hA a (by omega) q (mem_filter.mpr ⟨mem_Ico.mpr ⟨hq, by omega⟩, ho⟩)

/-- Integer version of the reciprocal difference estimate. -/
lemma charge (B q x : ℕ) (hq : 3 ≤ q) (hx : q ^ 2 * x ≤ B) :
    x + B / q ≤ B / (q - 1) := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < q - 1)).mpr
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < q)
  have hx' : x * (q - 1) * q ≤ B := by
    calc
      _ ≤ x * q * q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      _ = q ^ 2 * x := by ring
      _ ≤ B := hx
  rw [add_mul, add_mul]
  calc
    _ = x * (q - 1) * q + B / q * q * (q - 1) := by ring
    _ ≤ B + B * (q - 1) := Nat.add_le_add hx' (Nat.mul_le_mul_right _ (Nat.div_mul_le_self B q))
    _ = B * q := by rw [add_comm, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ q)]

lemma total_charge (B N : ℕ) (hN : 3 ≤ N) :
    (∑ q ∈ Ico 3 N, (B / (q - 1) - B / q)) + B / (N - 1) = B / 2 := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ico_succ_top hn, Nat.add_sub_cancel, add_assoc, Nat.sub_add_cancel]
    · exact ih
    · simpa using charge B n 0 hn (by simp)

lemma log_factor (a q : ℕ) (hq : Odd q) :
    Nat.log 2 (2 ^ a * q) = a + Nat.log 2 q := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by obtain ⟨r, hr⟩ := hq; omega))
  · rw [add_assoc, pow_add]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self Nat.one_lt_two q)
      (Nat.two_pow_pos a)

lemma interval_bound (k : ℕ)
    (h : ∀ a q : ℕ, 3 ≤ q → Odd q → a + Nat.log 2 q = k →
      q ^ 2 * g (2 ^ a * q) ≤ g (2 ^ k)) :
    (∑ n ∈ Ico (2 ^ k + 1) (2 ^ (k + 1)), g n) ≤ g (2 ^ k) / 2 := by
  let S := Ico (2 ^ k + 1) (2 ^ (k + 1))
  let B := g (2 ^ k)
  have factor : ∀ n ∈ S, ∃ a q : ℕ, Odd q ∧ n = 2 ^ a * q := by
    intro n hn
    have hl := (mem_Ico.mp hn).1
    exact Nat.exists_eq_two_pow_mul_odd ((Nat.succ_pos _).trans_le hl).ne'
  choose! a q ho he using factor
  have index (n : ℕ) (hn : n ∈ S) : a n + Nat.log 2 (q n) = k := by
    rw [← log_factor _ _ (ho n hn), ← he n hn]
    obtain ⟨hl, hu⟩ := mem_Ico.mp hn
    exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) hu
  have lower (n : ℕ) (hn : n ∈ S) : 3 ≤ q n := by
    have hodd := ho n hn
    by_contra! hsmall
    obtain ⟨r, hr⟩ := hodd
    have hone : q n = 1 := by omega
    have ha := index n hn
    rw [hone, Nat.log_one_right, add_zero] at ha
    have heq := he n hn
    rw [hone, mul_one, ha] at heq
    have hl := (mem_Ico.mp hn).1
    omega
  have inj : Set.InjOn q S := by
    intro n hn m hm heq
    have hn' := index n hn
    rw [heq] at hn'
    have ha := Nat.add_right_cancel (hn'.trans (index m hm).symm)
    rw [he n hn, he m hm, ha, heq]
  have sub : S.image q ⊆ Ico 3 (2 ^ (k + 1) + 3) := by
    intro t ht
    obtain ⟨n, hn, rfl⟩ := mem_image.mp ht
    have le : q n ≤ n := by
      conv_rhs => rw [he n hn]
      exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    have hu := (mem_Ico.mp hn).2
    exact mem_Ico.mpr ⟨lower n hn, by omega⟩
  let d := fun t : ℕ => B / (t - 1) - B / t
  calc
    ∑ n ∈ S, g n ≤ ∑ n ∈ S, d (q n) := by
      apply sum_le_sum
      intro n hn
      have bound : q n ^ 2 * g n ≤ B := by
        conv_lhs => rhs; rw [he n hn]
        exact h (a n) (q n) (lower n hn) (ho n hn) (index n hn)
      have hc := charge B (q n) (g n) (lower n hn) bound
      dsimp [d]
      omega
    _ = ∑ t ∈ S.image q, d t := (sum_image inj).symm
    _ ≤ ∑ t ∈ Ico 3 (2 ^ (k + 1) + 3), d t := sum_le_sum_of_subset sub
    _ ≤ B / 2 := Nat.le.intro (total_charge B (2 ^ (k + 1) + 3) (Nat.le_add_left _ _))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1160_erdos_1160_variants_sum_R1.H1 := by
  intro hfin hu hf
  obtain ⟨K, hK⟩ := eventually_atTop.mp (uniform_bound hu hf)
  let S (m : ℕ) := ∑ n ∈ Ico 1 (2 ^ m), g n
  let P (m : ℕ) := ∑ k ∈ range m, g (2 ^ k)
  have step (k : ℕ) (hk : K ≤ k) : S (k + 1) + 1 ≤ S k + 2 * g (2 ^ k) := by
    have hlt : 2 ^ k < (2 : ℕ) ^ (k + 1) :=
      Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self k)
    have ht := interval_bound k (hK k hk)
    have hp := endpoint_pos hfin k
    dsimp [S]
    rw [← sum_Ico_consecutive g (Nat.one_le_two_pow (n := k)) hlt.le,
      sum_eq_sum_Ico_succ_bot hlt g]
    omega
  -- Each new interval reduces the original deficit by at least one.
  have bound (m : ℕ) (hm : K ≤ m) :
      S m + m ≤ 2 * P m + S K + K := by
    induction m, hm using Nat.le_induction with
    | base => omega
    | succ k hk ih =>
      have hs := step k hk
      have hp : P (k + 1) = P k + g (2 ^ k) := sum_range_succ _ _
      omega
  refine eventually_atTop.mpr ⟨K + S K, ?_⟩
  intro m hm
  have hb := bound m (by omega)
  change S m ≤ 2 * P m
  omega

end OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R3
