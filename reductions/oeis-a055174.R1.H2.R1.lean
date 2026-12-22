import OMAReductions.R_oeis_a055174_R1

namespace OMA.R_oeis_a055174_R1_H2_R1

open OMA.S_oeis_a055174

/-- Discrete intermediate-value crossing theorem: every value `v` present at stage `K`
    unconditionally reaches a crossing stage `k` with `(stage k).count v < m ≤ (stage (k + 1)).count v`
    for every `m ≥ 2`. -/
def H1 : Prop :=
  ∀ (m K v : ℕ), 2 ≤ m → v ∈ stage K →
    ∃ k : ℕ, (stage k).count v < m ∧ m ≤ (stage (k + 1)).count v

/-- Non-overshoot at the guaranteed crossing stage for at least one candidate `1 ≤ v < m`. -/
def H2 : Prop :=
  ∀ m : ℕ, 188 < m → (∃ K : ℕ, ∀ j : ℕ, 0 < j → j < m → j ∈ stage K) →
    ∃ v : ℕ, 0 < v ∧ v < m ∧
      ∀ k : ℕ, (stage k).count v < m → m ≤ (stage (k + 1)).count v →
        (stage (k + 1)).count v = m

theorem main : H1 → H2 → OMA.R_oeis_a055174_R1.H2 := by
  intro h1 h2 m hm hK_ex
  obtain ⟨v, hv_pos, hv_lt, hno_over⟩ := h2 m hm hK_ex
  obtain ⟨K, hK⟩ := hK_ex
  obtain ⟨k, hk_lt, hk_ge⟩ := h1 m K v (by omega) (hK v hv_pos hv_lt)
  exact ⟨k + 1, v, hno_over k hk_lt hk_ge⟩

end OMA.R_oeis_a055174_R1_H2_R1
