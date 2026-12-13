import OMAReductions.R_Erdos3_erdos_3_variants_green_tao_R1_H1_R1

/-! A point mass on one proper progression suffices. For interval density α and
t = η ^ C, the iteration maintains log N ≥ (2 - α) / t². A gain of t
therefore pays for a loss of at most 1/t in log N. -/

namespace OMA.R_Erdos3_erdos_3_variants_green_tao_R1_H1_R1_H2_R1

private lemma cap (N : ℕ) (B : Finset ℕ) (h : B ⊆ Finset.range N) (hn : 0 < (N : ℝ)) :
    ((B.card : ℝ) / N) ≤ 1 := by
  rw [div_le_iff₀ hn, one_mul]
  exact_mod_cast (Finset.card_le_card h).trans_eq (Finset.card_range N)

/-- One density increment with a bounded loss in log length. -/
def H1 : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ η : ℝ, 0 < η → η ≤ 1 / 10 →
    ∀ N : ℕ, Real.exp ((η ^ C)⁻¹) ≤ (N : ℝ) →
    ∀ B : Finset ℕ, B ⊆ Finset.range N → (∀ a d : ℕ, 0 < d → a ∈ B → a + d ∈ B → a + 2*d ∈ B → a + 3*d ∈ B → False) → η ≤ ((B.card : ℝ) / N) →
    ∃ M : ℕ, M < N ∧ (N : ℝ) ≤ M * Real.exp ((η ^ C)⁻¹) ∧
      ∃ D : Finset ℕ, D ⊆ Finset.range M ∧ (∀ a d : ℕ, 0 < d → a ∈ D → a + d ∈ D → a + 2*d ∈ D → a + 3*d ∈ D → False) ∧
        ((B.card : ℝ) / N) + η ^ C ≤ ((D.card : ℝ) / M)

/-- Transfer by taking least nonnegative representatives. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
    (∀ x r : ZMod p, r ≠ 0 → x ∈ A → x+r ∈ A → x+2*r ∈ A → x+3*r ∈ A → False) →
    ∃ B : Finset ℕ, B ⊆ Finset.range p ∧ B.card = A.card ∧ (∀ a d : ℕ, 0 < d → a ∈ B → a + d ∈ B → a + 2*d ∈ B → a + 3*d ∈ B → False)

theorem main : H1 → H2 → OMA.R_Erdos3_erdos_3_variants_green_tao_R1_H1_R1.H2 := by
  classical
  rintro ⟨C, hc, step⟩ transfer
  refine ⟨2, C, by decide, hc, ?_⟩
  intro p hp _ η he hu hlarge A _
  have hp' : 0 < (p : ℝ) := (Real.exp_pos _).trans_le hlarge
  obtain ⟨x, r, hr, hx⟩ : ∃ x r : ZMod p, r ≠ 0 ∧
      ((x ∉ A ∧ (A.card : ℝ) / p ≤ η) ∨
       (x ∈ A ∧ x+r ∈ A ∧ x+2*r ∈ A ∧ x+3*r ∈ A)) := by
    by_cases hs : (A.card : ℝ) / p ≤ η
    · have hn : ∃ x, x ∉ A := by
        by_contra! hall
        have ha : A = Finset.univ := Finset.eq_univ_of_forall hall
        rw [ha, Finset.card_univ, ZMod.card, div_self hp'.ne'] at hs
        linarith
      obtain ⟨x, hx⟩ := hn
      exact ⟨x, 1, one_ne_zero, Or.inl ⟨hx, hs⟩⟩
    by_contra! hnone
    obtain ⟨B, hb, hcard, hf⟩ := transfer p A (by
      intro x r hr ha h1 h2 h3
      exact (hnone x r hr).2 ha h1 h2 h3)
    let t := η ^ C
    have ht : 0 < t := by unfold t; positivity
    have ht' : t ≤ 1 / 10 := (pow_le_of_le_one he.le (by linarith) (Nat.ne_of_gt hc)).trans hu
    have iter : ∀ N : ℕ, ∀ D : Finset ℕ, D ⊆ Finset.range N → (∀ a d : ℕ, 0 < d → a ∈ D → a + d ∈ D → a + 2*d ∈ D → a + 3*d ∈ D → False) →
        η ≤ ((D.card : ℝ) / N) → Real.exp ((2 - ((D.card : ℝ) / N)) / t^2) ≤ (N : ℝ) → False := by
      intro N
      induction N using Nat.strong_induction_on with
      | h N ih =>
        intro D hd fd low big
        have top := cap N D hd ((Real.exp_pos _).trans_le big)
        have thresh : Real.exp (t⁻¹) ≤ (N : ℝ) := by
          apply le_trans _ big
          apply Real.exp_le_exp.mpr
          rw [le_div_iff₀ (by positivity : 0 < t^2)]
          rw [show t⁻¹ * t^2 = t by field_simp]
          linarith
        obtain ⟨M, hm, loss, E, hE, fE, gain⟩ := step η he hu N thresh D hd fd low
        change ((D.card : ℝ) / N) + t ≤ ((E.card : ℝ) / M) at gain
        apply ih M hm E hE fE (by linarith)
        apply le_of_mul_le_mul_right _ (Real.exp_pos (t⁻¹))
        rw [← Real.exp_add]
        refine le_trans (Real.exp_le_exp.mpr ?_) (big.trans loss)
        field_simp
        linarith
    have low : η ≤ ((B.card : ℝ) / p) := by rw [hcard]; exact le_of_not_ge hs
    apply iter p B hb hf low
    apply le_trans _ hlarge
    rw [pow_mul' η 3 C]
    change Real.exp ((2 - ((B.card : ℝ) / p)) / t^2) ≤ Real.exp ((t^3)⁻¹)
    apply Real.exp_le_exp.mpr
    field_simp
    nlinarith
  let w : ZMod p × ZMod p → ℝ := fun z => if z = (x,r) then 1 else 0
  let m : ℝ := if x ∈ A then 1 else 0
  refine ⟨fun _ => w, fun _ => m, fun _ => m, fun _ => 0, fun _ => 0, fun _ => 0,
    fun _ => le_rfl, zero_le_one, rfl, fun _ => le_rfl, ?_⟩
  intro k _
  have mass (P : ZMod p × ZMod p → Prop) [DecidablePred P] :
      (∑ z, if P z then w z else 0) = if P (x,r) then (1 : ℝ) else 0 := by
    rw [Finset.sum_eq_single (x,r)]
    · simp [w]
    · intro b _ hb
      simp [w, hb]
    · simp
  dsimp only
  refine ⟨fun z => by dsimp only [w]; split <;> norm_num, by simp [w],
    by dsimp only [m]; split <;> norm_num, by dsimp only [m]; split <;> norm_num, ?_, ?_, Or.inl ?_⟩
  · rw [mass]
    rcases hx with ⟨ha, hl⟩ | ⟨ha, _⟩
    · simpa [ha] using hl
    · have hcard : (A.card : ℝ) ≤ p := by
        exact_mod_cast (Finset.card_le_univ A).trans_eq (ZMod.card p)
      have hle := (div_le_one hp').mpr hcard
      simp only [if_pos ha]
      linarith
  · refine ⟨∅, 1, le_rfl, by simpa using Real.one_le_exp (by positivity : 0 ≤ (η ^ (3*C))⁻¹), ?_⟩
    rw [mass]
    simp [hr]
  · rw [mass, mass]
    rcases hx with ⟨ha, _⟩ | ⟨ha, hb, hc', hd⟩
    · simp [m, ha, he.le]
    · simp [m, ha, hb, hc', hd, he.le]

end OMA.R_Erdos3_erdos_3_variants_green_tao_R1_H1_R1_H2_R1
