import OMAReductions.R_Erdos210_erdos_210_variants_green_tao_odd_R3

open Finset EuclideanGeometry
open scoped Classical

namespace OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R3_H1_R1

/-- Coarse stability, with no parity assumption. After deleting boundedly many
exceptional points off the line, the remaining off-line points form an arc.
We ask only for bounded deficit in the line size and in the mixed ordinary
count, and bounded concurrency of base ordinary lines at deleted points.
In the polygon model the latter lines are tangents or belong to pencils
through missing vertices or missing direction points. -/
def H1 : Prop := ∃ C N K : ℕ, ∀ s : Finset ℝ², N ≤ s.card →
    ¬ Collinear ℝ (s : Set ℝ²) → (ordinaryLines s).card + C ≤ s.card →
    ∃ a b : ℝ², ∃ p ∈ s, p ∉ line[ℝ,a,b] ∧ ∃ t : Finset ℝ², t ⊆ s ∧
      let L := line[ℝ,a,b]
      let A := t.filter (· ∈ L)
      let U := t.filter (· ∉ L)
      A = s.filter (· ∈ L) ∧ (s \ t).card ≤ K ∧ U.card ≤ A.card + K ∧
      (∀ x y : ℝ², (U.filter (· ∈ line[ℝ,x,y])).card ≤ 2) ∧
      U.card ≤ ((ordinaryLines t).filter (fun l => (U.filter (· ∈ l)).card = 1)).card + K ∧
      ∀ q ∈ s \ t, ((ordinaryLines t).filter (fun l => q ∈ l)).card ≤ K

/-- Pair counting on a line and an arc. Each line containing two arc
points and one line point absorbs two mixed pairs and two ordered arc
pairs. Eliminating those triples leaves the displayed inequality. -/
def H2 : Prop := ∀ (t : Finset ℝ²) (a b : ℝ²),
    let A := t.filter (· ∈ line[ℝ,a,b])
    let U := t.filter (· ∉ line[ℝ,a,b])
    let X := (ordinaryLines t).filter (fun l => (U.filter (· ∈ l)).card = 1)
    (∀ x y : ℝ², (U.filter (· ∈ line[ℝ,x,y])).card ≤ 2) →
    3 * X.card + U.card * U.card ≤
      2 * (ordinaryLines t).card + U.card * A.card + U.card

/-- Insertion estimate. Each new point destroys at most K old ordinary
lines. Of the rays to A, at most K meet just one old off-line point,
the others meeting U consume at least two points each, and other new
points obstruct at most E.card further rays. -/
def H3 : Prop := ∀ (s t : Finset ℝ²) (a b : ℝ²) (K : ℕ), t ⊆ s →
    let A := t.filter (· ∈ line[ℝ,a,b])
    let U := t.filter (· ∉ line[ℝ,a,b])
    let E := s \ t
    A = s.filter (· ∈ line[ℝ,a,b]) →
    (∀ q ∈ E, ((ordinaryLines t).filter (fun l => q ∈ l)).card ≤ K) →
    2 * (ordinaryLines t).card + 2 * E.card * A.card ≤
      2 * (ordinaryLines s).card + E.card * (U.card + 3*K + 2*E.card)

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R3.H1 := by
  rintro ⟨C,N,K,stable⟩ pairs insertBound
  refine ⟨C + 7*K*K + 7*K + 1,N,?_⟩
  intro s hn ho hc hf
  obtain ⟨a,b,p,hp,hout,t,ht,ha,he,hu,arc,hx,hq⟩ :=
    stable s hn hc (by omega)
  refine ⟨a,b,p,hp,hout,?_⟩
  rw [← ha]
  let A := (t.filter (· ∈ line[ℝ,a,b])).card
  let U := (t.filter (· ∉ line[ℝ,a,b])).card
  let E := (s \ t).card
  have split : A + U = t.card := card_filter_add_card_filter_not _
  have total : E + t.card = s.card := card_sdiff_add_card_eq_card ht
  change E ≤ K at he
  change U ≤ A + K at hu
  change s.card ≤ 2*A + 1
  by_contra bad
  obtain ⟨m,hm⟩ := ho
  have gap : A + 3 ≤ U + E := by omega
  have size : s.card ≤ 2*U + 2*K := by omega
  have base : U*U + 2*U ≤ 2*(ordinaryLines t).card + U*A + 3*K := by
    have h := pairs t a b arc
    dsimp only [U,A] at *
    omega
  have ins : 2*(ordinaryLines t).card + 2*E*A ≤
      2*(ordinaryLines s).card + E*(U + 3*K + 2*E) :=
    insertBound s t a b K ht ha hq
  have bound : 5*U ≤ 2*(ordinaryLines s).card + 3*K + 7*K*K := by
    nlinarith only [base, ins, Nat.mul_le_mul_left U gap,
      Nat.mul_le_mul_left E hu, Nat.mul_le_mul_right K he, Nat.mul_le_mul he he]
  omega

end OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R3_H1_R1
