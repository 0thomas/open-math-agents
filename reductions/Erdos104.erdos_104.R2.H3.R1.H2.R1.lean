import OMAReductions.R_Erdos104_erdos_104_R2_H3_R1

/-! Apply triangle removal to the graph joining points with a common
unit center. Every rich center supplies a triangle, so a transversal
of the triangles pays for all centers with multiplicity at most two. -/
namespace OMA.R_Erdos104_erdos_104_R2_H3_R1_H2_R1

open Finset EuclideanGeometry
open scoped Classical

/-- Triangle removal in ordered triples, with a set of ordered pairs
meeting every cyclic listing of a triangle. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ γ : ℝ, 0 < γ ∧ ∃ M : ℕ,
    ∀ (P : Finset ℝ²) (E : ℝ² → ℝ² → Prop), M ≤ P.card →
    (∀ x y : ℝ², E x y → E y x) → (∀ x : ℝ², ¬ E x x) →
    (((P ×ˢ P ×ˢ P).filter (fun t => E t.1 t.2.1 ∧ E t.2.1 t.2.2 ∧ E t.2.2 t.1)).card : ℝ) ≤ γ * (P.card : ℝ)^3 →
    ∃ F : Finset (ℝ² × ℝ²), (F.card : ℝ) ≤ ε * (P.card : ℝ)^2 ∧
      (∀ e ∈ F, e.1 ∈ P ∧ e.2 ∈ P ∧ E e.1 e.2) ∧
      ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, E x y → E y z → E z x →
        (x,y) ∈ F ∨ (y,z) ∈ F ∨ (z,x) ∈ F

/-- Geometric question about three pairwise shared centers, which
may be different on the three sides. -/
def H2 : Prop :=
  ∀ (K : ℕ) (δ γ : ℝ), 0 < δ → 0 < γ → ∃ N : ℕ,
    ∀ P C : Finset ℝ², N ≤ P.card →
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      (C.filter (fun c => dist p c = 1 ∧ dist q c = 1)).card ≤ 2) →
    (∀ c ∈ C, 3 ≤ (P.filter (fun p => dist p c = 1)).card ∧
      (P.filter (fun p => dist p c = 1)).card ≤ K) →
    (∀ p ∈ P, δ * (P.card : ℝ) ≤ ((C.filter (fun c => dist p c = 1)).card : ℝ)) →
    ∀ E : ℝ² → ℝ² → Prop, (∀ x y : ℝ², E x y ↔ x ≠ y ∧ ∃ c ∈ C, dist x c = 1 ∧ dist y c = 1) →
    (((P ×ˢ P ×ˢ P).filter (fun t => E t.1 t.2.1 ∧ E t.2.1 t.2.2 ∧ E t.2.2 t.1)).card : ℝ) ≤ γ * (P.card : ℝ)^3

theorem main : H1 → H2 → OMA.R_Erdos104_erdos_104_R2_H3_R1.H2 := by
  intro removal sparse K δ hd
  obtain ⟨γ, hg, M, cut⟩ := removal (δ / 2) (by positivity)
  obtain ⟨N, bound⟩ := sparse K δ γ hd hg
  refine ⟨max M N, ?_⟩
  intro P C hn pair rich degree
  let E := fun (x y : ℝ²) => x ≠ y ∧ ∃ c ∈ C, dist x c = 1 ∧ dist y c = 1
  obtain ⟨F, size, valid, hit⟩ := cut P E (le_of_max_le_left hn)
    (by
      rintro x y ⟨hne, c, hc, hx, hy⟩
      exact ⟨hne.symm, c, hc, hy, hx⟩)
    (fun x h => h.1 rfl)
    (bound P C (le_of_max_le_right hn) pair rich degree E (fun _ _ => Iff.rfl))
  have count := card_nsmul_le_card_nsmul
    (fun (c : ℝ²) (e : ℝ² × ℝ²) => dist e.1 c = 1 ∧ dist e.2 c = 1)
    (s := C) (t := F) (m := (1 : ℕ)) (n := 2) (by
      intro c hc
      obtain ⟨x, hx, y, hy, z, hz, xy, xz, yz⟩ := two_lt_card.mp (rich c hc).1
      obtain ⟨px, dx⟩ := mem_filter.mp hx
      obtain ⟨py, dy⟩ := mem_filter.mp hy
      obtain ⟨pz, dz⟩ := mem_filter.mp hz
      change 0 < (F.filter (fun e => dist e.1 c = 1 ∧ dist e.2 c = 1)).card
      apply card_pos.mpr
      rcases hit x px y py z pz ⟨xy,c,hc,dx,dy⟩ ⟨yz,c,hc,dy,dz⟩
        ⟨xz.symm,c,hc,dz,dx⟩ with h | h | h
      · exact ⟨(x,y), mem_filter.mpr ⟨h,dx,dy⟩⟩
      · exact ⟨(y,z), mem_filter.mpr ⟨h,dy,dz⟩⟩
      · exact ⟨(z,x), mem_filter.mpr ⟨h,dz,dx⟩⟩) (by
      intro e he
      obtain ⟨hx, hy, ha⟩ := valid e he
      exact pair e.1 hx e.2 hy ha.1)
  simp only [smul_eq_mul, mul_one] at count
  have realCount : (C.card : ℝ) ≤ (F.card : ℝ) * 2 := by exact_mod_cast count
  linarith

end OMA.R_Erdos104_erdos_104_R2_H3_R1_H2_R1
