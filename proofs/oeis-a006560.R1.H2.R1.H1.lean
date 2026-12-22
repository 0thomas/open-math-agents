import OMAReductions.R_oeis_a006560_R1_H2_R1
import Mathlib

private lemma count_prime_step {a b : ℕ} (ha : a.Prime) (hab : a < b)
    (hgap : ∀ m, a < m → m < b → ¬ m.Prime) :
    Nat.count Nat.Prime b = Nat.count Nat.Prime a + 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, b = a + 1 + t := ⟨b - (a + 1), by omega⟩
  induction t with
  | zero =>
    simp [Nat.count_succ, ha]
  | succ t ih =>
    have hlt : a < a + 1 + t := by omega
    have hprev := ih hlt (fun m hm1 hm2 => hgap m hm1 (by omega))
    have hnot : ¬ (a + 1 + t).Prime := hgap (a + 1 + t) (by omega) (by omega)
    calc
      Nat.count Nat.Prime (a + 1 + (t + 1)) = Nat.count Nat.Prime ((a + 1 + t) + 1) := by ring_nf
      _ = Nat.count Nat.Prime (a + 1 + t) := by simp [Nat.count_succ, hnot]
      _ = Nat.count Nat.Prime a + 1 := hprev

theorem OMA.solution : OMA.R_oeis_a006560_R1_H2_R1.H1 := by
  intro n p₀ d hd hpr hgap
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun k hk => by omega⟩
  refine ⟨Nat.count Nat.Prime p₀, ?_⟩
  have hp0 : p₀.Prime := by simpa using hpr 0 hn
  have hnth0 : Nat.nth Nat.Prime (Nat.count Nat.Prime p₀) = p₀ := Nat.nth_count hp0
  have hcnt : ∀ k < n, Nat.count Nat.Prime (p₀ + k * d) = Nat.count Nat.Prime p₀ + k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk1
      have hk : k < n := by omega
      have hstep := count_prime_step (hpr k hk)
        (show p₀ + k * d < p₀ + (k + 1) * d by nlinarith)
        (hgap k hk1)
      rw [hstep, ih hk]
      omega
  intro k hk
  rw [hnth0, ← hcnt k hk, Nat.nth_count (hpr k hk)]
