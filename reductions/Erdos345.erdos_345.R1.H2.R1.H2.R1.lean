import OMAReductions.R_Erdos345_erdos_345_R1_H2_R1

/- Following Howe, Huffman, Kohlmeyer and Kruer (Ghuffy1/erdos345,
78012848fd02d20ffd2d2dec70fdc7408483f201, RepresentedIntervalSelection
and FiniteFamilyInterval). Separate the density estimates from the
purely additive interval theorem. -/
namespace OMA.R_Erdos345_erdos_345_R1_H2_R1_H2_R1
open Finset Filter Real

/-- Dense primitive families of attainable sums on disjoint blocks.
No interval is required of the individual families. -/
def H1 : Prop := (∀ J : ℕ, 0<J → ∃ (w : ℕ → ℕ) (a : ℝ),
    AntitoneOn w (Set.Iio J) ∧ (∑ i ∈ Finset.range J, w i) = J ∧
    (∀ θ : ℝ, 0 ≤ a + ∑ i ∈ Finset.range J, (w i : ℝ)*Real.cos (((i+1:ℕ):ℝ)*θ)) ∧
    a ≤ (2:ℝ)^32*(1+Real.log (J:ℝ))^5) →
  ∀ᶠ Y : ℕ in atTop, ∃ (k N m : ℕ) (B A : Fin 128 → Finset ℕ),
    Y ≤ k ∧ k ≤ 2*Y ∧ 0 < k ∧ 2*k ≤ N ∧
    Real.log N ≤ 2*(1+Real.log (2*(k:ℝ)))^8 ∧
    1536 ≤ m ∧ N^k ≤ m ∧
    Pairwise (fun i j => Disjoint (B i) (B j)) ∧
    (∀ i, B i ⊆ Icc 1 N) ∧
    (∀ i, 0 ∈ A i) ∧ (∀ i, m / 16 ≤ (A i).card) ∧
    (∀ i, A i ⊆ Icc 0 (2*m)) ∧
    (∀ i (d r : ℕ), (∀ v ∈ A i, v % d = r % d) → d = 1) ∧
    ∀ i, ∀ v ∈ A i, ∃ S ⊆ B i, ∑ b ∈ S, b^k = v

/-- A sufficient form of Lev's interval theorem for finite sets. -/
def H2 : Prop := ∀ (A : Fin 128 → Finset ℕ) (n l : ℕ),
    3 ≤ n → l ≤ 33*(n-2)+1 →
    (∀ i, 0 ∈ A i) → (∀ i, n ≤ (A i).card) →
    (∀ i, A i ⊆ Icc 0 l) →
    (∀ i (d r : ℕ), (∀ v ∈ A i, v % d = r % d) → d = 1) →
    ∃ a : ℕ, ∀ t ≤ 128*(n-1), ∃ f : Fin 128 → ℕ,
      (∀ i, f i ∈ A i) ∧ ∑ i, f i = a+t

theorem main : H1 → H2 → OMA.R_Erdos345_erdos_345_R1_H2_R1.H2 := by
  intro groups lev cosine
  filter_upwards [groups cosine] with Y h
  obtain ⟨k,N,m,B,A,hy,hk,hp,hN,hlog,hm,hpow,hd,hB,hz,hcard,hr,hprim,hrep⟩ := h
  obtain ⟨a,ha⟩ := lev A (m/16) (2*m) (by omega) (by omega) hz hcard hr hprim
  have rep (t : ℕ) (ht : t ≤ 128*(m/16-1)) :
      ∃ S : Finset ℕ, (∀ i ∈ S, 0 < i ∧ i ≤ N) ∧ ∑ i ∈ S, i^k = a+t := by
    obtain ⟨f,hf,hs⟩ := ha t ht
    choose T hT he using fun i => hrep i (f i) (hf i)
    refine ⟨univ.biUnion T, ?_, ?_⟩
    · intro b hb
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hb
      exact mem_Icc.mp (hB i (hT i hi))
    · rw [sum_biUnion (show (↑(univ : Finset (Fin 128)) : Set (Fin 128)).PairwiseDisjoint T from
        fun i _ j _ hij => (hd hij).mono (hT i) (hT j))]
      exact (sum_congr rfl (fun i _ => he i)).trans hs
  have hn : 0 < N := by omega
  refine ⟨k,N,a,128*(m/16-1),hy,hk,hp,by omega,?_,?_,rep⟩
  · have := Erdos345Envelope.doubling hn hN
    omega
  obtain ⟨S,hS,hs⟩ := rep 0 (Nat.zero_le _)
  have bound : a ≤ N^(k+1) := by
    calc
      a = ∑ i ∈ S, i^k := by simpa using hs.symm
      _ ≤ ∑ _i ∈ S, N^k := sum_le_sum fun i hi => Nat.pow_le_pow_left (hS i hi).2 _
      _ ≤ ∑ _i ∈ Icc 1 N, N^k := sum_le_sum_of_subset_of_nonneg
        (fun i hi => mem_Icc.mpr (hS i hi)) (fun _ _ _ => Nat.zero_le _)
      _ = _ := by simp [Nat.card_Icc, pow_succ, mul_comm]
  have hb : max 1 (a:ℝ) ≤ (N:ℝ)^(k+1) := by
    exact max_le (one_le_pow₀ (by exact_mod_cast hn : (1:ℝ) ≤ N)) (by exact_mod_cast bound)
  apply (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hb).trans
  rw [Real.log_pow]
  push_cast
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hp
  have hc : ((k:ℝ)+1)*2 ≤ 512*k := by linarith
  exact (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (k:ℝ)+1)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc (by positivity))

end OMA.R_Erdos345_erdos_345_R1_H2_R1_H2_R1
