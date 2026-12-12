import OMAReductions.R_Erdos210_erdos_210_variants_green_tao_R1

open Finset EuclideanGeometry
open scoped Classical

namespace OMA.R_Erdos210_erdos_210_variants_green_tao_R1_H1_R1

/-- Structural input for configurations with a four-point line. The
off-line part has at most three points per secant. Mixed ordinary lines
pay for the triple secants, with a bounded deficit. No lower bound on
the number of points on the chosen line is assumed. -/
def H1 : Prop := ∃ C D N : ℕ, ∀ s : Finset ℝ², N ≤ s.card →
  ¬ Collinear ℝ (s : Set ℝ²) → (ordinaryLines s).card + C ≤ s.card →
  (∃ x y : ℝ², 4 ≤ (s.filter (· ∈ line[ℝ,x,y])).card) →
  ∃ a b : ℝ², ∃ p ∈ s, p ∉ line[ℝ,a,b] ∧
  let A := s.filter (· ∈ line[ℝ,a,b])
  let T := s.filter (· ∉ line[ℝ,a,b])
  let F := ((s ×ˢ s).filter fun p => p.1 ≠ p.2).image fun p => line[ℝ,p.1,p.2]
  let c := fun (i j : ℕ) => (F.filter fun L =>
    (T.filter (· ∈ L)).card = i ∧ (A.filter (· ∈ L)).card = j).card
  (∀ L ∈ F, (T.filter (· ∈ L)).card ≤ 3) ∧
    T.card + 2*c 3 0 + c 3 1 ≤ c 1 1 + D

/-- Count ordered outside pairs and mixed pairs by their unique line.
The indices count outside points first and core points second. -/
def H2 : Prop := ∀ (s : Finset ℝ²) (a b : ℝ²),
  let A := s.filter (· ∈ line[ℝ,a,b])
  let T := s.filter (· ∉ line[ℝ,a,b])
  let F := ((s ×ˢ s).filter fun p => p.1 ≠ p.2).image fun p => line[ℝ,p.1,p.2]
  let c := fun (i j : ℕ) => (F.filter fun L =>
    (T.filter (· ∈ L)).card = i ∧ (A.filter (· ∈ L)).card = j).card
  (∀ L ∈ F, (T.filter (· ∈ L)).card ≤ 3) →
  T.card * (T.card - 1) = 2*c 2 0 + 2*c 2 1 + 6*c 3 0 + 6*c 3 1 ∧
  T.card * A.card = c 1 1 + 2*c 2 1 + 3*c 3 1 ∧
  c 2 0 + c 1 1 ≤ (ordinaryLines s).card

/-- The ordinary-line form of the orchard estimate in the absence
of four collinear points. -/
def H3 : Prop := ∃ B : ℕ, ∀ s : Finset ℝ²,
  (∀ x y : ℝ², (s.filter (· ∈ line[ℝ,x,y])).card ≤ 3) →
  s.card ≤ (ordinaryLines s).card + B

theorem main : H1 → H2 → H3 → OMA.R_Erdos210_erdos_210_variants_green_tao_R1.H1 := by
  rintro ⟨C,D,N,structureCase⟩ count ⟨B,orchard⟩
  refine ⟨C + B + 3*D + 1, N, ?_⟩
  intro s hs hn few
  by_cases h : ∃ x y : ℝ², 4 ≤ (s.filter (· ∈ line[ℝ,x,y])).card
  · obtain ⟨a,b,p,hp,hoff,cap,budget⟩ := structureCase s hs hn (by omega) h
    refine ⟨a,b,p,hp,hoff,?_⟩
    obtain ⟨pairs,mixed,ordinary⟩ := count s a b cap
    let m := (s.filter (· ∈ line[ℝ,a,b])).card
    let t := (s.filter (· ∉ line[ℝ,a,b])).card
    have split : m + t = s.card := card_filter_add_card_filter_not _
    change s.card ≤ 2*m + 1
    by_contra! small
    have gap := Nat.mul_le_mul_left t (show m + 1 ≤ t - 1 by omega)
    rw [Nat.mul_add, Nat.mul_one] at gap
    dsimp only [m,t] at gap split small
    omega
  · push Not at h
    have bound := orchard s (fun x y => Nat.le_of_lt_succ (h x y))
    omega

end OMA.R_Erdos210_erdos_210_variants_green_tao_R1_H1_R1
