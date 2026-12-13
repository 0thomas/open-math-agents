import OMAReductions.R_Erdos588_erdos_588_R1_H1_R1

/-!
# Additive lifts of rich-line triples

Seek one representative of the homogeneous point (p,1) in each of the three
roles, so that the first two representatives sum to the third on many edges.
The choice can differ between roles. This sufficient condition concerns only
original edges and does not inspect any triangles in their pair graph.
It gives the stronger conclusion that every triangle ratio is one.
-/

namespace OMA.R_Erdos588_erdos_588_R1_H1_R1_H2_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Open geometric step: realize many of the prescribed incidences by vector addition. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ η₀ : ℝ, 0 < η₀ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor (k + 1) (S : Set ℝ²) →
    ∀ T₀ : Finset (S × S × S), ExplicitDisjoint T₀ → η₀*(S.card : ℝ)^2 ≤ T₀.card →
      (T₀ : Set (S × S × S)).InjOn (fun e => line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)]) →
      (∀ e ∈ T₀, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∈ linesWithPointsFor k (S : Set ℝ²)) →
    ∃ u v w : S → ℝˣ, η * (S.card : ℝ)^2 ≤
      ((T₀.filter fun e =>
        (u e.1 : ℝ) • ((e.1 : ℝ²), (1 : ℝ)) +
        (v e.2.1 : ℝ) • ((e.2.1 : ℝ²), (1 : ℝ)) =
        (w e.2.2 : ℝ) • ((e.2.2 : ℝ²), (1 : ℝ))).card : ℝ)

/-- Local uniqueness of the normalized coefficients of a homogeneous relation.
Subtracting the two expressions for the third point after scaling leaves a
scalar multiple of x - y equal to zero. -/
def H2 : Prop :=
  ∀ x y z : ℝ², x ≠ y → ∀ a b u v w : ℝˣ,
    (a : ℝ) + (b : ℝ) = 1 →
    (a : ℝ) • x + (b : ℝ) • y = z →
    (u : ℝ) • (x, (1 : ℝ)) + (v : ℝ) • (y, (1 : ℝ)) = (w : ℝ) • (z, (1 : ℝ)) →
    a = u / w ∧ b = v / w

theorem main : H1 → H2 → OMA.R_Erdos588_erdos_588_R1_H1_R1.H2 := by
  intro lift unique k hk δ hδ
  obtain ⟨η, hη, N, hN⟩ := lift k hk δ hδ
  refine ⟨1, η, hη, N, ?_⟩
  intro S hS cap T₀ disj dense inj rich a b d bary
  obtain ⟨u, v, w, size⟩ := hN S hS cap T₀ disj dense inj rich
  let T := T₀.filter fun e =>
    (u e.1 : ℝ) • ((e.1 : ℝ²), (1 : ℝ)) +
    (v e.2.1 : ℝ) • ((e.2.1 : ℝ²), (1 : ℝ)) =
    (w e.2.2 : ℝ) • ((e.2.2 : ℝ²), (1 : ℝ))
  have coeff : ∀ x y z : S, (x,y,z) ∈ T →
      a x z = u x / w z ∧ b y z = v y / w z ∧ d x y = v y / u x := by
    intro x y z he
    obtain ⟨h, eq⟩ := Finset.mem_filter.mp he
    obtain ⟨hs, hp, hd⟩ := bary (x,y,z) h
    have ne : (x : ℝ²) ≠ (y : ℝ²) :=
      fun hxy => (rich (x,y,z) h).1 (Subtype.ext hxy)
    obtain ⟨ha, hb⟩ := unique x y z ne (a x z) (b y z) (u x) (v y) (w z) hs hp eq
    refine ⟨ha, hb, ?_⟩
    change d x y = b y z / a x z at hd
    rw [hd, ha, hb]
    simp [div_eq_mul_inv, mul_inv_rev, mul_assoc]
  refine ⟨T, Finset.filter_subset _ _, size, {1}, by simp, ?_⟩
  rintro x y z ⟨r, hr⟩ ⟨s, hs⟩ ⟨t, ht⟩
  rw [Finset.mem_singleton, (coeff x s z hs).1, (coeff x y r hr).2.2,
    (coeff t y z ht).2.1]
  rw [mul_comm]
  simp [div_eq_mul_inv, mul_inv_rev, mul_assoc]

end OMA.R_Erdos588_erdos_588_R1_H1_R1_H2_R1
