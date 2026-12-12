import OMAReductions.R_Erdos210_erdos_210_variants_green_tao_R2

/-!
Reduce cubic containment to generation by incidences. Four distinct points on
a line force that line, and eight corners of a three by three line grid force
the ninth (the split cubic case of Cayley–Bacharach). The geometric problem
is to generate three quarters of the configuration from nine seeds. Seeds
and intermediate points may be outside the configuration.
-/

open Finset EuclideanGeometry
open scoped Classical EuclideanGeometry

namespace OMA.R_Erdos210_erdos_210_variants_green_tao_R2_H1_R1

/-- Pure incidence generation, with no polynomial in the statement. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ s : Finset ℝ², N ≤ s.card →
    ¬ Collinear ℝ (s : Set ℝ²) → 2 * (ordinaryLines s).card ≤ s.card →
    ∃ p : Fin 9 → ℝ², ∀ S : Set ℝ², (
      ∀ (p : Fin 4 → ℝ²) (x : ℝ²), Function.Injective p →
        Collinear ℝ (insert x (Set.range p)) → (∀ i, p i ∈ S) → x ∈ S) → (
      ∀ g : Fin 3 × Fin 3 → ℝ², Function.Injective g →
        ¬ Collinear ℝ (Set.range g) →
        (∀ i : Fin 3, Collinear ℝ (Set.range (fun j => g (i, j)))) →
        (∀ j : Fin 3, Collinear ℝ (Set.range (fun i => g (i, j)))) →
        (∀ k, k ≠ (2, 2) → g k ∈ S) → g (2, 2) ∈ S) →
      (∀ i, p i ∈ S) → (s.filter (fun x => x ∉ S)).card ≤ s.card / 4

/-- Univariate cubic root bound after parametrizing a line. -/
def H2 : Prop := ∀ c : Fin 10 → ℝ,
  let F := fun z : ℝ² =>
    c 0 + c 1 * z 0 + c 2 * z 1 + c 3 * (z 0) ^ 2 +
    c 4 * z 0 * z 1 + c 5 * (z 1) ^ 2 + c 6 * (z 0) ^ 3 +
    c 7 * (z 0) ^ 2 * z 1 + c 8 * z 0 * (z 1) ^ 2 + c 9 * (z 1) ^ 3
  ∀ (p : Fin 4 → ℝ²) (x : ℝ²), Function.Injective p →
    Collinear ℝ (insert x (Set.range p)) → (∀ i, F (p i) = 0) → F x = 0

/-- Nine-point theorem for two triples of lines. -/
def H3 : Prop := ∀ c : Fin 10 → ℝ,
  let F := fun z : ℝ² =>
    c 0 + c 1 * z 0 + c 2 * z 1 + c 3 * (z 0) ^ 2 +
    c 4 * z 0 * z 1 + c 5 * (z 1) ^ 2 + c 6 * (z 0) ^ 3 +
    c 7 * (z 0) ^ 2 * z 1 + c 8 * z 0 * (z 1) ^ 2 + c 9 * (z 1) ^ 3
  ∀ g : Fin 3 × Fin 3 → ℝ², Function.Injective g →
    ¬ Collinear ℝ (Set.range g) →
    (∀ i : Fin 3, Collinear ℝ (Set.range (fun j => g (i, j)))) →
    (∀ j : Fin 3, Collinear ℝ (Set.range (fun i => g (i, j)))) →
    (∀ k, k ≠ (2, 2) → F (g k) = 0) → F (g (2, 2)) = 0

theorem interpolate (p : Fin 9 → ℝ²) :
    let eval := fun (c : Fin 10 → ℝ) (z : ℝ²) =>
      c 0 + c 1 * z 0 + c 2 * z 1 + c 3 * (z 0) ^ 2 +
      c 4 * z 0 * z 1 + c 5 * (z 1) ^ 2 + c 6 * (z 0) ^ 3 +
      c 7 * (z 0) ^ 2 * z 1 + c 8 * z 0 * (z 1) ^ 2 + c 9 * (z 1) ^ 3
    ∃ c : Fin 10 → ℝ, c ≠ 0 ∧ ∀ i, eval c (p i) = 0 := by
  intro eval
  let L : (Fin 10 → ℝ) →ₗ[ℝ] (Fin 9 → ℝ) :=
    { toFun := fun c i => eval c (p i)
      map_add' := by
        intro a b
        funext i
        simp only [eval, Pi.add_apply]
        ring
      map_smul' := by
        intro r a
        funext i
        simp only [eval, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        ring }
  have hk : LinearMap.ker L ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨c, hc, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  exact ⟨c, hn, fun i => congrFun (LinearMap.mem_ker.mp hc) i⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos210_erdos_210_variants_green_tao_R2.H1 := by
  rintro ⟨N, generate⟩ lineRule gridRule
  refine ⟨N, ?_⟩
  intro s hs hcol hfew
  obtain ⟨p, hp⟩ := generate s hs hcol hfew
  obtain ⟨c, hn, hc⟩ := interpolate p
  refine ⟨s.card / 4, c 0, c 1, c 2, c 3, c 4, c 5, c 6, c 7, c 8, c 9,
    le_rfl, ?_, ?_⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
    apply hn
    funext i
    fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8 | exact h9
  · exact hp {z | (
        c 0 + c 1 * z 0 + c 2 * z 1 + c 3 * (z 0) ^ 2 +
        c 4 * z 0 * z 1 + c 5 * (z 1) ^ 2 + c 6 * (z 0) ^ 3 +
        c 7 * (z 0) ^ 2 * z 1 + c 8 * z 0 * (z 1) ^ 2 + c 9 * (z 1) ^ 3) = 0} (lineRule c) (gridRule c) hc

end OMA.R_Erdos210_erdos_210_variants_green_tao_R2_H1_R1
