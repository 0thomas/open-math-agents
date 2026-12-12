import OMAReductions.R_Erdos1178_erdos_1178_R2

namespace OMA.R_Erdos1178_erdos_1178_R2_H2_R1

open Filter Asymptotics Hypergraph

private lemma filtered {α : Type} {s : Finset α} {x : α} {P : α → Prop}
    : x ∈ @Finset.filter α P (fun a => Classical.propDecidable (P a)) s ↔ x ∈ s ∧ P x :=
  @Finset.mem_filter α P (fun a => Classical.propDecidable (P a)) s x

private lemma bound {n r v k : ℕ} {F : Finset (Finset (Fin n))}
    (hu : F.IsUniform r) (hf : ¬ F.ContainsSubgraph v k) :
    F.card ≤ configurationExtremalNumber n r v k := by
  classical
  unfold configurationExtremalNumber extremalNumber
  apply Finset.le_sup (f := Finset.card)
  apply filtered.mpr
  exact ⟨Finset.mem_powerset.mpr fun x hx =>
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hu x hx⟩, hf⟩

private lemma inheritFree {n v k : ℕ} {F G : Finset (Finset (Fin n))}
    (hs : G ⊆ F) (hf : ¬ F.ContainsSubgraph v k) : ¬ G.ContainsSubgraph v k := by
  rintro ⟨S, hS, h⟩
  exact hf ⟨S, hS, h.trans (Finset.card_le_card (Finset.filter_subset_filter _ hs))⟩

/-- Random alteration lower bound. Delete one edge per bad configuration
from a random family of density a small constant times n^(2-r). -/
def H1 : Prop :=
  ∀ r k : ℕ, 3 ≤ r → 4 ≤ k → ∃ c : ℝ, 0 < c ∧
    ∃ᶠ n : ℕ in atTop, ∃ F : Finset (Finset (Fin n)), F.IsUniform r ∧
      c * (n : ℝ)^2 < F.card ∧
      ∀ v : ℕ, v ≤ (r - 2) * k + 2 → ¬ F.ContainsSubgraph v k

/-- Greedy linearization. Each pair belongs to fewer than k edges,
so choosing an edge rules out only boundedly many competitors. -/
def H2 : Prop :=
  ∀ r k : ℕ, 3 ≤ r → 4 ≤ k → ∃ B : ℝ, 0 < B ∧
    ∀ᶠ n : ℕ in atTop, ∀ F : Finset (Finset (Fin n)), F.IsUniform r →
      ¬ F.ContainsSubgraph ((r - 2) * k + 3) k →
      ∃ L ⊆ F, L.IsLinearHypergraph ∧ (F.card : ℝ) ≤ B * L.card

/-- The remaining structural problem. In a dense linear family avoiding
the next configuration, retain positive quadratic density while eliminating
the previous configuration. The retained density may depend on the input density. -/
def H3 : Prop :=
  ∀ r e : ℕ, 3 ≤ r → 3 ≤ e → ∀ a : ℝ, 0 < a → ∃ b : ℝ, 0 < b ∧
    ∀ᶠ n : ℕ in atTop, ∀ L : Finset (Finset (Fin n)), L.IsUniform r →
      L.IsLinearHypergraph → a * (n : ℝ)^2 < L.card →
      ¬ L.ContainsSubgraph ((r - 2) * (e + 1) + 3) (e + 1) →
      ∃ G ⊆ L, b * (n : ℝ)^2 < G.card ∧
        ¬ G.ContainsSubgraph ((r - 2) * e + 3) e

theorem main : H1 → H2 → H3 → OMA.R_Erdos1178_erdos_1178_R2.H2 := by
  classical
  intro low lin thin r e hr he ih
  let d := (r - 2) * e + 3
  let D := (r - 2) * (e + 1) + 3
  have hk : 4 ≤ e + 1 := by omega
  apply le_antisymm
  · have prev : ∃ v : ℕ, v ≤ d ∧
        (fun n => (configurationExtremalNumber n r v e : ℝ)) =o[atTop]
          (fun n => (n : ℝ)^2) := by
      by_contra! hn
      have h : ((d + 1 : ℕ) : ℕ∞) ≤ sparseConfigurationThreshold r e := by
        refine le_iInf fun v => le_iInf fun hv => ?_
        exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge fun hle => hn v hle hv)
      rw [ih] at h
      exact (Nat.not_succ_le_self d) (by exact_mod_cast h)
    obtain ⟨v, hv, hp⟩ := prev
    unfold sparseConfigurationThreshold
    refine iInf_le_of_le D (iInf_le_of_le ?_ le_rfl)
    rw [isLittleO_iff]
    intro c hc
    obtain ⟨B, hB, hl⟩ := lin r (e+1) hr hk
    obtain ⟨b, hb, ht⟩ := thin r e hr he (c / B) (by positivity)
    filter_upwards [hl, ht, isLittleO_iff.mp hp hb, eventually_ge_atTop d]
      with n hL hT hP hn
    simp only [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg
      (sq_nonneg _)] at hP ⊢
    unfold configurationExtremalNumber extremalNumber
    apply (Nat.le_floor_iff (by positivity : 0 ≤ c * (n : ℝ)^2)).mp
    apply Finset.sup_le
    intro F hF
    apply Nat.le_floor
    obtain ⟨hm, hf⟩ := filtered.mp hF
    have hu : F.IsUniform r := fun x hx =>
      (Finset.mem_powersetCard.mp (Finset.mem_powerset.mp hm hx)).2
    obtain ⟨L, hs, hi, hcard⟩ := hL F hu hf
    by_contra! hbig
    have hdense : c / B * (n : ℝ)^2 < L.card := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hB, mul_comm (L.card : ℝ)]
      exact hbig.trans_le hcard
    obtain ⟨G, hg, hlarge, hfree⟩ := hT L (fun x hx => hu x (hs hx)) hi hdense
      (inheritFree hs hf)
    have hvfree : ¬ G.ContainsSubgraph v e := by
      rintro ⟨S, hS, hcount⟩
      obtain ⟨T, hst, _, hsize⟩ := Finset.exists_subsuperset_card_eq
        (Finset.subset_univ S) (hS.trans_le hv) (by simpa using hn : d ≤ (Finset.univ : Finset (Fin n)).card)
      apply hfree
      refine ⟨T, hsize, hcount.trans (Finset.card_le_card ?_)⟩
      intro x hx
      obtain ⟨hx, hsub⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx, hsub.trans hst⟩
    have hgU : G.IsUniform r := fun x hx => hu x (hs (hg hx))
    exact (not_lt_of_ge ((Nat.cast_le.mpr (bound hgU hvfree)).trans hP)) hlarge
  · refine le_iInf fun v => le_iInf fun hv => ?_
    by_contra! h
    have hlt : v < D := by exact_mod_cast h
    obtain ⟨c, hc, hf⟩ := low r (e+1) hr hk
    obtain ⟨n, ⟨F, hu, hF, ha⟩, hn⟩ :=
      (hf.and_eventually (isLittleO_iff.mp hv hc)).exists
    simp only [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg
      (sq_nonneg _)] at hn
    exact (not_lt_of_ge ((Nat.cast_le.mpr (bound hu (ha v (by unfold D at hlt; omega)))).trans hn)) hF

end OMA.R_Erdos1178_erdos_1178_R2_H2_R1
