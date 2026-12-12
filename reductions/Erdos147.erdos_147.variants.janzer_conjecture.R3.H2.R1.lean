import OMAReductions.R_Erdos147_erdos_147_variants_janzer_conjecture_R3

namespace OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R3_H2_R1

open SimpleGraph
open scoped Classical

/- The degree threshold is m^(1 - 2/r + 1/k). For k > r the corresponding
edge exponent lies strictly between one and two, the range for almost
regular subgraph extraction. For k ≤ r the extraction premise is vacuous
with C ≥ 1. The distortion K must be chosen before the minimum size M. -/

/-- Bipartite almost regularization, independent of any forbidden pattern. -/
def H1 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∀ k : ℕ, 0 < k →
    ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, ∃ C N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ G : SimpleGraph (Fin n),
        C ^ (r * k) * n ^ (2 * r * k + r) < G.edgeFinset.card ^ (r * k) * n ^ (2 * k) →
        ∃ (m d : ℕ) (B : SimpleGraph (Fin m)), M ≤ m ∧ B.IsContained G ∧
          B.IsBipartite ∧ m ^ ((r - 2) * k + r) < d ^ (r * k) ∧
          ∀ v : Fin m, d ≤ B.degree v ∧ B.degree v ≤ K * d

/-- Force one fixed regular pattern in bipartite hosts with all degrees in
[d,Kd]. The pattern may depend on the distortion bound. -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∀ k : ℕ, 0 < k → ∀ K : ℕ, 0 < K →
    ∃ (q : ℕ) (H : SimpleGraph (Fin q)), 0 < q ∧ H.IsRegularOfDegree r ∧
      ∃ M : ℕ, ∀ m d : ℕ, M ≤ m → ∀ B : SimpleGraph (Fin m),
        B.IsBipartite → m ^ ((r - 2) * k + r) < d ^ (r * k) →
        (∀ v : Fin m, d ≤ B.degree v ∧ B.degree v ≤ K * d) → H.IsContained B

theorem main : H1 → H2 → OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R3.H2 := by
  intro extract embed r hr k hk
  obtain ⟨K, hK, regularize⟩ := extract r hr k hk
  obtain ⟨q, H, hq, hH, M, force⟩ := embed r hr k hk K hK
  obtain ⟨C, N, reduce⟩ := regularize M
  refine ⟨q, H, hq, hH, C, N, ?_⟩
  intro n hn
  by_contra! bad
  have pos : 0 < extremalNumber n H := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, zero_pow (Nat.mul_pos (by omega : 0 < r) hk).ne',
      zero_mul] at bad
    exact Nat.not_lt_zero _ bad
  have near : extremalNumber n H - 1 < extremalNumber n H := by omega
  unfold extremalNumber at near
  obtain ⟨G, hg, he⟩ := Finset.lt_sup_iff.mp near
  have free : H.Free G := (Finset.mem_filter.mp hg).2
  have large : extremalNumber n H ≤ G.edgeFinset.card := by
    unfold extremalNumber
    omega
  obtain ⟨m, d, B, hm, sub, bip, dense, degrees⟩ :=
    reduce n hn G (bad.trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left large _)))
  exact free ((force m d hm B bip dense degrees).trans sub)

end OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R3_H2_R1
