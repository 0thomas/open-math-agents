import OMAStatements.S_oeis_a332784

namespace OMA.R_oeis_a332784_R1

open OMA.S_oeis_a332784

/-- Match the square words with distinct endpoints to the longer words. -/
def H1 : Prop := ∀ m : ℕ,
  let n := m + 2
  Nonempty ({w : Fin (n * n) → Fin n // Good n n w ∧ w 0 ≠ w (Fin.rev 0)} ≃
    {w : Fin ((n + 1) * n) → Fin n // Good (n + 1) n w})

/-- Classify the square words with equal endpoints by their block order. -/
def H2 : Prop := ∀ m : ℕ,
  let n := m + 2
  Nonempty ({w : Fin (n * n) → Fin n // Good n n w ∧ w 0 = w (Fin.rev 0)} ≃
    Equiv.Perm (Fin (m + 1)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a332784.main := by
  classical
  intro h1 h2 n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  let n := m + 2
  let A : Set (Fin (n * n) → Fin n) := {w | Good n n w ∧ w 0 ≠ w (Fin.rev 0)}
  let B : Set (Fin (n * n) → Fin n) := {w | Good n n w ∧ w 0 = w (Fin.rev 0)}
  have hdis : Disjoint A B := Set.disjoint_left.mpr (fun _ ha hb => ha.2 hb.2)
  have hpartition : {w : Fin (n * n) → Fin n | Good n n w} = A ∪ B := by
    ext w
    change Good n n w ↔ (Good n n w ∧ _) ∨ (Good n n w ∧ _)
    tauto
  have hA : A.ncard = cnt (n + 1) n := Nat.card_congr (h1 m).some
  have hB : B.ncard = (m + 1).factorial := by
    calc
      B.ncard = Nat.card (Equiv.Perm (Fin (m + 1))) := Nat.card_congr (h2 m).some
      _ = (m + 1).factorial := by simp [Nat.card_eq_fintype_card, Fintype.card_perm]
  change ({w : Fin (n * n) → Fin n | Good n n w} : Set _).ncard =
    cnt (n + 1) n + (m + 1).factorial
  rw [hpartition, Set.ncard_union_eq hdis, hA, hB]

end OMA.R_oeis_a332784_R1
