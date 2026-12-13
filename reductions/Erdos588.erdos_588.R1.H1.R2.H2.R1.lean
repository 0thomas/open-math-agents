import OMAReductions.R_Erdos588_erdos_588_R1_H1_R2

namespace OMA.R_Erdos588_erdos_588_R1_H1_R2_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Open lifting problem. Find a bounded number of representatives per point
so that a positive proportion of lines admit an additive triple. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ ρ : ℝ, 0 < ρ → ∃ n : ℕ, 0 < n ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor (k + 1) (S : Set ℝ²) →
    ∀ V0 V1 V2 V3 : Finset ℝ²,
      V0 ⊆ S → V1 ⊆ S → V2 ⊆ S → V3 ⊆ S →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
      Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
      ∀ A : Finset (AffineSubspace ℝ ℝ²), ρ * (S.card : ℝ) ^ 2 ≤ A.card →
        (∀ L ∈ A, L ∈ linesWithPointsFor k (S : Set ℝ²) ∧
          (V0.filter (fun p => p ∈ L)).card = 1 ∧
          (V1.filter (fun p => p ∈ L)).card = 1 ∧
          (V2.filter (fun p => p ∈ L)).card = 1 ∧
          (V3.filter (fun p => p ∈ L)).card = 1) →
        ∃ D ⊆ A, δ * (S.card : ℝ) ^ 2 ≤ D.card ∧
          ∃ f : Fin n → ℝ² → ℝˣ, ∀ L ∈ D, ∃ i j l : Fin n,
            ∀ x ∈ V0, ∀ y ∈ V1, ∀ z ∈ V2, x ∈ L → y ∈ L → z ∈ L →
              (f i x : ℝ) + (f j y : ℝ) = (f l z : ℝ) ∧
              (f i x : ℝ) • x + (f j y : ℝ) • y = (f l z : ℝ) • z

/-- Finite covering pigeonhole principle, allowing overlapping classes. -/
def H2 : Prop :=
  ∀ (α I : Type) [Fintype I] [Nonempty I] (D : Finset α) (P : I → α → Prop),
    (∀ x ∈ D, ∃ i, P i x) →
    ∃ i, D.card ≤ Fintype.card I * (D.filter (P i)).card

lemma coefficients {x y z : ℝ²} {a b c : ℝˣ} {t : ℝ}
    (hxy : x ≠ y) (hs : (a : ℝ) + b = c)
    (hv : (a : ℝ) • x + (b : ℝ) • y = (c : ℝ) • z)
    (ht : z = (1 - t) • x + t • y) :
    1 - t = (a : ℝ) / c ∧ t = (b : ℝ) / c := by
  have ha : 1 - (b : ℝ) / c = (a : ℝ) / c := by
    field_simp
    linarith
  have he : t = (b : ℝ) / c := by
    apply R_Erdos588_erdos_588_R1_H1_R2.affine_param_unique hxy ht
    rw [ha, div_eq_mul_inv, div_eq_mul_inv, mul_comm (a : ℝ), mul_comm (b : ℝ),
      mul_smul, mul_smul, ← smul_add, hv, inv_smul_smul₀ c.ne_zero]
  exact ⟨he ▸ ha, he⟩

theorem main : H1 → H2 → OMA.R_Erdos588_erdos_588_R1_H1_R2.H2 := by
  intro lift cover k hk ρ hρ
  obtain ⟨n, hn, δ, hδ, N, hN⟩ := lift k hk ρ hρ
  letI : NeZero n := ⟨hn.ne'⟩
  let I := Fin n × Fin n × Fin n
  have hI : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨1, δ / Fintype.card I, div_pos hδ hI, N, ?_⟩
  intro S hS cap V0 V1 V2 V3 v0 v1 v2 v3 d01 d02 d03 d12 d13 d23 A hA hr
  obtain ⟨D, sub, size, f, hf⟩ :=
    hN S hS cap V0 V1 V2 V3 v0 v1 v2 v3 d01 d02 d03 d12 d13 d23 A hA hr
  let P := fun (i : I) (L : AffineSubspace ℝ ℝ²) =>
    ∀ x ∈ V0, ∀ y ∈ V1, ∀ z ∈ V2, x ∈ L → y ∈ L → z ∈ L →
              (f i.1 x : ℝ) + (f i.2.1 y : ℝ) = (f i.2.2 z : ℝ) ∧
              (f i.1 x : ℝ) • x + (f i.2.1 y : ℝ) • y = (f i.2.2 z : ℝ) • z
  letI dec (j : I) : DecidablePred (P j) := fun _ => Classical.propDecidable _
  obtain ⟨i, hi⟩ := cover _ I D P (by
    intro L hL
    obtain ⟨a,b,c,h⟩ := hf L hL
    exact ⟨(a,b,c), h⟩)
  refine ⟨D.filter (P i), (Finset.filter_subset _ _).trans sub, ?_, {1}, by simp, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ hI, mul_comm _ (Fintype.card I : ℝ)]
    exact size.trans (by exact_mod_cast hi)
  intro L1 h1 L2 h2 L3 h3 x hx y hy z hz u hu v hv w hw
    x1 y1 u1 x2 v2 z2 w3 y3 z3 t1 t2 t3 e1 e2 e3
  have fit (L : AffineSubspace ℝ ℝ²) (h : L ∈ D.filter (P i)) :
      ∀ x ∈ V0, ∀ y ∈ V1, ∀ z ∈ V2, x ∈ L → y ∈ L → z ∈ L →
              (f i.1 x : ℝ) + (f i.2.1 y : ℝ) = (f i.2.2 z : ℝ) ∧
              (f i.1 x : ℝ) • x + (f i.2.1 y : ℝ) • y = (f i.2.2 z : ℝ) • z := (Finset.mem_filter.mp h).2
  obtain ⟨s1,r1⟩ := fit L1 h1 x hx y hy u hu x1 y1 u1
  obtain ⟨s2,r2⟩ := fit L2 h2 x hx v hv z hz x2 v2 z2
  obtain ⟨s3,r3⟩ := fit L3 h3 w hw y hy z hz w3 y3 z3
  have ne : ∀ a ∈ V0, ∀ b ∈ V1, a ≠ b := by
    rintro a ha _ hb rfl
    exact Finset.disjoint_left.mp d01 ha hb
  obtain ⟨a1,b1⟩ := coefficients (ne x hx y hy) s1 r1 e1
  have a2 := (coefficients (ne x hx v hv) s2 r2 e2).1
  have b3 := (coefficients (ne w hw y hy) s3 r3 e3).2
  refine ⟨1, by simp, ?_⟩
  rw [a2, a1, b1, b3, Units.val_one]
  field_simp

end OMA.R_Erdos588_erdos_588_R1_H1_R2_H2_R1
