import OMAReductions.R_Erdos588_erdos_588_R3_H2_R1

/-!
# Separating the anchors of a rich line

Discard lines through anchors (at most |B||T|). For each anchor a, at most
k|B| points lie on joins from a to other anchors. Thus at most k²|B|³ lines
contain two distinct points using a common anchor in their constructions.
On every remaining line order the k points and fix four witnesses per point.
A uniform independent k-colouring of B gives each point's witnesses its
prescribed colour simultaneously with probability at least k^(-4k).
This explains the finite extraction problem H1.

H2 concerns only transversal lines between k separately generated sets.
Even if the union has many rich lines internal to one colour, these do
not enter H2. The argument works without the clean-subfamily assumption.
-/

namespace OMA.R_Erdos588_erdos_588_R3_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Finite extraction by counting collisions and averaging over colourings. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ T B : Finset ℝ²,
    NonCollinearFor (k + 1) (T : Set ℝ²) → B ⊆ T →
    (∀ p ∈ T, p ∈ B ∨ (∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
    a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
    p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d])) →
    ∃ G : Fin k → Finset ℝ², (∀ i, G i ⊆ B) ∧
      (∀ i j, i ≠ j → Disjoint (G i) (G j)) ∧
      (linesWithPointsFor k (T : Set ℝ²)).ncard ≤
        B.card * T.card + k^2 * B.card^3 +
          k^(4*k) * ({L ∈ linesWithPointsFor k (T : Set ℝ²) |
    ∃ x : Fin k → ℝ², Function.Injective x ∧
      ∀ i, x i ∈ T ∧ x i ∈ L ∧ (∃ a ∈ G i, ∃ b ∈ G i, ∃ c ∈ G i, ∃ d ∈ G i,
    a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
    x i ∈ line[ℝ,a,b] ∧ x i ∈ line[ℝ,c,d])} : Set (AffineSubspace ℝ ℝ²)).ncard

/-- Sparsity for independent anchor groups, counting only lines with a
different representative constructed inside each group. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ r C : ℕ, 0 < r → ∃ N : ℕ,
    ∀ (T : Finset ℝ²) (G : Fin k → Finset ℝ²), N ≤ T.card →
    NonCollinearFor (k + 1) (T : Set ℝ²) →
    (∀ i, G i ⊆ T) → (∀ i, (G i).card ^ 2 ≤ C * T.card) →
    (∀ i j, i ≠ j → Disjoint (G i) (G j)) →
    r * ({L ∈ linesWithPointsFor k (T : Set ℝ²) |
    ∃ x : Fin k → ℝ², Function.Injective x ∧
      ∀ i, x i ∈ T ∧ x i ∈ L ∧ (∃ a ∈ G i, ∃ b ∈ G i, ∃ c ∈ G i, ∃ d ∈ G i,
    a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
    x i ∈ line[ℝ,a,b] ∧ x i ∈ line[ℝ,c,d])} : Set (AffineSubspace ℝ ℝ²)).ncard < T.card ^ 2

lemma error_bound (n b k s C : ℕ) (cheap : b^2 ≤ C*n)
    (large : (2*s*(1+k^2*C))^2*C < n) :
    2*s*(b*n + k^2*b^3) ≤ n^2 := by
  let D := 2*s*(1+k^2*C)
  have small : D*b ≤ n := by
    have sq : (D*b)^2 ≤ n^2 := calc
      _ = D^2*b^2 := mul_pow _ _ _
      _ ≤ D^2*(C*n) := Nat.mul_le_mul_left _ cheap
      _ = D^2*C*n := by ring
      _ ≤ n^2 := by rw [pow_two n]; exact Nat.mul_le_mul_right n large.le
    nlinarith
  calc
    _ = 2*s*(b*n + k^2*b*b^2) := by ring
    _ ≤ 2*s*(b*n + k^2*b*(C*n)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ cheap) _)
    _ = D*b*n := by unfold D; ring
    _ ≤ n^2 := by rw [pow_two n]; exact Nat.mul_le_mul_right n small

theorem main : H1 → H2 → OMA.R_Erdos588_erdos_588_R3_H2_R1.H2 := by
  intro extract sparse k hk s C hs
  have kp : 0 < k := by omega
  obtain ⟨N, bound⟩ := sparse k hk (2*s*k^(4*k)) C (by positivity)
  refine ⟨max N ((2*s*(1+k^2*C))^2*C + 1), ?_⟩
  intro T B large cap sub cheap gen _far
  obtain ⟨G, inside, sep, count⟩ := extract k hk T B cap sub gen
  have trans := bound T G ((le_max_left ..).trans large) cap
    (fun i => Finset.Subset.trans (inside i) sub)
    (fun i => (Nat.pow_le_pow_left (Finset.card_le_card (inside i)) 2).trans cheap) sep
  have err := error_bound T.card B.card k s C cheap ((le_max_right ..).trans large)
  have total := Nat.mul_le_mul_left (2*s) count
  linarith

end OMA.R_Erdos588_erdos_588_R3_H2_R1_H2_R1
