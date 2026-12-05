import OMAStatements.S_mo_457091
import Mathlib

open OMA.S_mo_457091

def OMA.tbl : List ℕ := [1, 2, 1, 2, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 2, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 2, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2]

def OMA.uc (n : ℕ) : ℕ := OMA.tbl.getD (n - 1) 0

set_option maxRecDepth 100000 in
lemma OMA.chk : ∀ n ∈ Finset.Icc 2 200,
    ((0 : ℚ) ≤ (-1) ^ (n - 1) * S OMA.uc n + (OMA.uc n : ℚ) / n) ∧
    (OMA.uc n = 1 ∨ (OMA.uc n = 2 ∧
      ¬ ((0 : ℚ) ≤ (-1) ^ (n - 1) * S OMA.uc n + ((1 : ℕ) : ℚ) / n))) := by
  decide +kernel

lemma OMA.key (u : ℕ → ℕ) (hu1 : u 1 = 1)
    (hleast : ∀ n ≥ 2, IsLeast {m : ℕ | 0 < m ∧ Cond u n m} (u n)) :
    ∀ n, 1 ≤ n → n ≤ 200 → u n = OMA.uc n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h1 h200
    rcases Nat.lt_or_ge n 2 with h | h
    · have hn : n = 1 := by omega
      subst hn
      rw [hu1]
      rfl
    · have hS : S u n = S OMA.uc n := by
        unfold OMA.S_mo_457091.S
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_Ico] at hk
        rw [ih k hk.2 hk.1 (by omega)]
      have hc := OMA.chk n (by rw [Finset.mem_Icc]; exact ⟨h, h200⟩)
      obtain ⟨hpos, hcond⟩ := (hleast n h).1
      have hlow := (hleast n h).2
      have hin : OMA.uc n ∈ {m : ℕ | 0 < m ∧ Cond u n m} := by
        refine ⟨?_, ?_⟩
        · rcases hc.2 with h1' | ⟨h2', _⟩ <;> omega
        · unfold OMA.S_mo_457091.Cond
          rw [hS]
          exact hc.1
      have hle : u n ≤ OMA.uc n := hlow hin
      rcases hc.2 with h1' | ⟨h2', hnot⟩
      · omega
      · by_contra hne
        have hu : u n = 1 := by omega
        apply hnot
        unfold OMA.S_mo_457091.Cond at hcond
        rw [hS, hu] at hcond
        exact hcond

theorem OMA.solution : type_of% @OMA.S_mo_457091.main := by
  intro u hu1 hleast
  have key := OMA.key u hu1 hleast
  refine ⟨[0, 2, 0, 1, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1], by decide, ?_⟩
  have h1 : (List.range' 51 150).map u = (List.range' 51 150).map OMA.uc := by
    apply List.map_congr_left
    intro a ha
    rw [List.mem_range'_1] at ha
    exact key a (by omega) (by omega)
  rw [h1]
  decide +kernel
