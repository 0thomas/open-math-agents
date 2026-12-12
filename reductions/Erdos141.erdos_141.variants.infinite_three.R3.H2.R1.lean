import OMAReductions.R_Erdos141_erdos_141_variants_infinite_three_R3

namespace OMA.R_Erdos141_erdos_141_variants_infinite_three_R3_H2_R1
open Finset



/-- Dimension four upper sieve for arbitrary omitted residues, represented
by their negatives. The square root allowance covers an initial segment. -/
def H1 : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    ∀ P : Finset ℕ, P ⊆ ((Icc 1 (Nat.sqrt X)).filter Nat.Prime) → ∀ A : Finset ℕ, A ⊆ Icc 1 X →
    (∀ q ∈ P, ∃ B : Finset ℕ, B ⊆ range q ∧ B.card = 4 ∧
      ∀ n ∈ A, ∀ b ∈ B, ¬ q ∣ n + b) →
    ((A.card : ℝ) + Nat.sqrt X) * (∏ q ∈ P, (1 - (q : ℝ)⁻¹)⁻¹)^4 ≤ K * X

/-- Lower Euler product estimate obtainable by expanding the harmonic sum. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    Real.log X ≤ C * ∏ q ∈ ((Icc 1 (Nat.sqrt X)).filter Nat.Prime), (1 - (q : ℝ)⁻¹)⁻¹

lemma unit_le (q : ℕ) (hq : q.Prime) : 1 ≤ (1 - (q : ℝ)⁻¹)⁻¹ := by
  have h : 1 < (q : ℝ) := by exact_mod_cast hq.one_lt
  rw [one_le_inv₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ h))]
  exact sub_le_self _ (by positivity)

theorem main : H1 → H2 → OMA.R_Erdos141_erdos_141_variants_infinite_three_R3.H2 := by
  rintro ⟨K,hK,M,hM⟩ ⟨C,hC,N,hN⟩
  refine ⟨C^4 * K, by positivity, max 1 (max M N), ?_⟩
  intro X hX S hS D hD hd
  let T := (Icc 1 X).filter fun p => ∀ a ∈ S, (p+a).Prime
  let A := T.filter fun p => Nat.sqrt X < p
  let F := (24*D).primeFactors
  let P := ((Icc 1 (Nat.sqrt X)).filter Nat.Prime) \ F
  have hp : P ⊆ ((Icc 1 (Nat.sqrt X)).filter Nat.Prime) := sdiff_subset
  have ha : A ⊆ Icc 1 X := (filter_subset _ _).trans (filter_subset _ _)
  have hs := hM X (by omega) P hp A ha
  have avoid : ∀ q ∈ P, ∃ B : Finset ℕ, B ⊆ range q ∧ B.card = 4 ∧
      ∀ n ∈ A, ∀ b ∈ B, ¬ q ∣ n + b := by
    intro q hq
    obtain ⟨hpr,hf⟩ := mem_sdiff.mp hq
    obtain ⟨hi,hprime⟩ := mem_filter.mp hpr
    have hn : ¬ q ∣ D := fun h => hf (Nat.mem_primeFactors.mpr
      ⟨hprime, dvd_mul_of_dvd_right h _, by positivity⟩)
    have neq : ∀ a ∈ S, ∀ b ∈ S, a < b → ¬ Nat.ModEq q a b :=
      fun a u b v l e => hn (e.dvd'.trans (hd a u b v l))
    refine ⟨S.image (fun a => a % q), ?_, ?_, ?_⟩
    · intro b hb
      obtain ⟨a,_,rfl⟩ := mem_image.mp hb
      exact mem_range.mpr (Nat.mod_lt _ hprime.pos)
    · rw [card_image_of_injOn, hS]
      intro a u b v e
      rcases lt_trichotomy a b with l|l|l
      · exact (neq a u b v l e).elim
      · exact l
      · exact (neq b v a u l (Eq.symm e)).elim
    · intro n hn' b hb hdiv
      obtain ⟨a,u,rfl⟩ := mem_image.mp hb
      obtain ⟨ht,hl⟩ := mem_filter.mp hn'
      have hv := (mem_filter.mp ht).2 a u
      have he : Nat.ModEq q (n+a) (n+a%q) :=
        Nat.ModEq.add_left n (by simp [Nat.ModEq])
      have hdv := Nat.modEq_zero_iff_dvd.mp (he.trans hdiv.modEq_zero_nat)
      have heq := (Nat.dvd_prime hv).mp hdv
      have := (mem_Icc.mp hi).2
      have := hprime.one_lt
      omega
  specialize hs avoid
  have count : (T.card : ℝ) ≤ (A.card : ℝ) + Nat.sqrt X := by
    norm_cast
    have sub : T ⊆ A ∪ Icc 1 (Nat.sqrt X) := by
      intro n hn
      have := (mem_Icc.mp (mem_filter.mp hn).1).1
      by_cases l : Nat.sqrt X < n
      · exact mem_union_left _ (mem_filter.mpr ⟨hn,l⟩)
      · exact mem_union_right _ (mem_Icc.mpr ⟨this,by omega⟩)
    simpa using (card_le_card sub).trans (card_union_le A (Icc 1 (Nat.sqrt X)))
  have hu : ∀ q ∈ P ∪ F, 1 ≤ (1 - (q : ℝ)⁻¹)⁻¹ := by
    intro q hq
    apply unit_le
    rcases mem_union.mp hq with h|h
    · exact (mem_filter.mp (hp h)).2
    · exact (Nat.mem_primeFactors.mp h).1
  have sub : ((Icc 1 (Nat.sqrt X)).filter Nat.Prime) ⊆ P ∪ F := by
    intro q hq
    by_cases h : q ∈ F
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hq,h⟩)
  have prodle : (∏ q ∈ ((Icc 1 (Nat.sqrt X)).filter Nat.Prime), (1 - (q : ℝ)⁻¹)⁻¹) ≤ (∏ q ∈ P, (1 - (q : ℝ)⁻¹)⁻¹) * ∏ q ∈ F, (1 - (q : ℝ)⁻¹)⁻¹ := by
    rw [← prod_union (show Disjoint P F from Finset.disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2))]
    exact prod_le_prod_of_subset_of_one_le sub
      (fun q h => zero_le_one.trans (hu q (sub h))) (fun q h _ => hu q h)
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have lo := (hN X (by omega)).trans (mul_le_mul_of_nonneg_left prodle hC.le)
  change Real.log X ^ 4 * (T.card : ℝ) ≤ C^4 * K * X * (∏ q ∈ F, (1 - (q : ℝ)⁻¹)⁻¹)^4
  calc
    _ ≤ (C * ((∏ q ∈ P, (1 - (q : ℝ)⁻¹)⁻¹) * ∏ q ∈ F, (1 - (q : ℝ)⁻¹)⁻¹))^4 *
        ((A.card : ℝ) + Nat.sqrt X) :=
      mul_le_mul (pow_le_pow_left₀ (Real.log_nonneg hx) lo _) count
        (by positivity) (by positivity)
    _ = C^4 * (((A.card : ℝ) + Nat.sqrt X) * (∏ q ∈ P, (1 - (q : ℝ)⁻¹)⁻¹)^4) *
        (∏ q ∈ F, (1 - (q : ℝ)⁻¹)⁻¹)^4 := by ring
    _ ≤ C^4 * (K * X) * (∏ q ∈ F, (1 - (q : ℝ)⁻¹)⁻¹)^4 := by gcongr
    _ = _ := by ring

end OMA.R_Erdos141_erdos_141_variants_infinite_three_R3_H2_R1
