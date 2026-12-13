import OMAReductions.R_Erdos911_erdos_911_R1

namespace OMA.R_Erdos911_erdos_911_R1_H2_R1

open SimpleGraph
open scoped Classical

/-- Finite Ramsey existence. A sufficiently large complete graph suffices. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ∃ (t : ℕ) (F : SimpleGraph (Fin t)),
    ∀ R : SimpleGraph (Fin t), R ≤ F →
      G.IsContained R ∨ G.IsContained (F \ R)

/-- Color small hosts to avoid targets strictly maximizing e²/v over their
nonempty smaller subgraphs. In particular, deleting any vertex of such a
target on n ≥ 2 vertices costs more than e/(2n) edges. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n →
    C * n ≤ G.edgeSet.ncard →
    (∀ (k : ℕ) (K : SimpleGraph (Fin k)), 0 < k → k < n → K.IsContained G →
      n * K.edgeSet.ncard ^ 2 < k * G.edgeSet.ncard ^ 2) →
    ∀ (t : ℕ) (F : SimpleGraph (Fin t)),
      n * F.edgeSet.ncard ≤ M * G.edgeSet.ncard ^ 2 →
      ∃ R : SimpleGraph (Fin t), R ≤ F ∧
        ¬ G.IsContained R ∧ ¬ G.IsContained (F \ R)

theorem main : H1 → H2 → OMA.R_Erdos911_erdos_911_R1.H2 := by
  intro hex hcolor M
  obtain ⟨C, hc⟩ := hcolor M
  refine ⟨C, ?_⟩
  intro n G hn hd
  let S : Set ℕ := {m | ∃ (t : ℕ) (F : SimpleGraph (Fin t)),
    F.edgeSet.ncard = m ∧ ∀ R : SimpleGraph (Fin t), R ≤ F →
      G.IsContained R ∨ G.IsContained (F \ R)}
  obtain ⟨u, U, hu⟩ := hex n G
  have hs : S.Nonempty := ⟨_, u, U, rfl, hu⟩
  obtain ⟨t, F, he, hf⟩ := Nat.sInf_mem hs
  change M * G.edgeSet.ncard ^ 2 < n * sInf S
  rw [← he]
  clear he hs hu U u S
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hb : ∀ (k : ℕ) (K : SimpleGraph (Fin k)), 0 < k → k < n →
        K.IsContained G → n * K.edgeSet.ncard ^ 2 < k * G.edgeSet.ncard ^ 2
    · by_contra! hsmall
      obtain ⟨R, hr, hred, hblue⟩ := hc n G hn hd hb t F hsmall
      exact (hf R hr).elim hred hblue
    push Not at hb
    obtain ⟨k, K, hk, hkn, hKG, hratio⟩ := hb
    have dk : C * k ≤ K.edgeSet.ncard := by
      by_contra! hbad
      have hlt : n * K.edgeSet.ncard ^ 2 < k * G.edgeSet.ncard ^ 2 := calc
        _ < n * (C * k) ^ 2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hbad (by decide)) hn
        _ = (k * (C ^ 2 * n)) * k := by ring
        _ ≤ (k * (C ^ 2 * n)) * n := Nat.mul_le_mul_left _ hkn.le
        _ = k * (C * n) ^ 2 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 2)
      exact hlt.not_ge hratio
    have fk : ∀ R : SimpleGraph (Fin t), R ≤ F →
        K.IsContained R ∨ K.IsContained (F \ R) :=
      fun R hr => (hf R hr).imp hKG.trans hKG.trans
    have hrec := ih k hkn K hk dk fk
    apply Nat.lt_of_mul_lt_mul_left (a := k)
    calc
      _ = M * (k * G.edgeSet.ncard ^ 2) := by ring
      _ ≤ M * (n * K.edgeSet.ncard ^ 2) := Nat.mul_le_mul_left _ hratio
      _ = n * (M * K.edgeSet.ncard ^ 2) := by ring
      _ < n * (k * F.edgeSet.ncard) := Nat.mul_lt_mul_of_pos_left hrec hn
      _ = _ := by ring

end OMA.R_Erdos911_erdos_911_R1_H2_R1
