import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2

/-! # Neighborhood cuts on 25 vertices

Enlarge to a maximal triangle-free graph. Each neighborhood is independent,
so its cut size is the sum of the degrees of its members. Summing over all
centers gives the second degree moment. If every such cut misses the target,
integrality leaves at least 26 uncut edges each time. The tangent bound
at degree ten then limits the graph to at most 123 edges.
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R2
open Finset SimpleGraph Filter
open scoped Classical
-- A degree sequence obstruction from the average neighborhood cut.
def H1 : Prop := ∀ a : (Fin 25) → ℕ, 2*(∑ i, a i ^ 2) + 25*52 ≤ 25*(∑ i, a i) →
    (∑ i, a i) ≤ 246

lemma arithmetic : H1 := by
  intro a h
  have b := sum_le_sum (s := (univ : Finset (Fin 25))) (fun i _ =>
    show 20*a i ≤ a i ^ 2 + 100 by nlinarith [sq_nonneg ((a i : ℤ)-10)])
  simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul] at b
  omega

-- Finite residual search. A witness counts only edges leaving the chosen set.
def H2 : Prop := ∀ G : SimpleGraph (Fin 25), Maximal (fun F : SimpleGraph (Fin 25) => F.CliqueFree 3) G →
    200 ≤ (∑ u, ∑ v, if G.Adj u v then (1:ℕ) else 0) → (∑ u, ∑ v, if G.Adj u v then (1:ℕ) else 0) ≤ 246 →
    (∀ x, 2*(∑ i, (if G.Adj x i then (1:ℕ) else 0) * (∑ v, if G.Adj i v then (1:ℕ) else 0)) + 52 ≤ (∑ u, ∑ v, if G.Adj u v then (1:ℕ) else 0)) →
    ∃ S : Finset (Fin 25), (∑ u, ∑ v, if G.Adj u v then (1:ℕ) else 0) ≤ 2*(∑ i ∈ S, ∑ j ∈ univ \ S, (if G.Adj i j then (1:ℕ) else 0)) + 50

lemma average (G : SimpleGraph (Fin 25)) : (∑ x, (∑ i, (if G.Adj x i then (1:ℕ) else 0) * (∑ v, if G.Adj i v then (1:ℕ) else 0))) = ∑ i, (∑ v, if G.Adj i v then (1:ℕ) else 0) ^ 2 := by
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_mul, sq]
  have e : (∑ x, (if G.Adj x i then (1:ℕ) else 0)) = (∑ v, if G.Adj i v then (1:ℕ) else 0) := by
    apply sum_congr rfl
    intro x _
    simp only [G.adj_comm x i]
  rw [e]

lemma partition (G : SimpleGraph (Fin 25)) (S : Finset (Fin 25)) :
    (∑ i, ∑ j, if G.Adj i j ∧ decide (i ∈ S) = decide (j ∈ S) then (1:ℕ) else 0) + 2*(∑ i ∈ S, ∑ j ∈ univ \ S, (if G.Adj i j then (1:ℕ) else 0)) = (∑ u, ∑ v, if G.Adj u v then (1:ℕ) else 0) := by
  let p (i j : (Fin 25)) := if i ∈ S then (if j ∈ S then 0 else (if G.Adj i j then (1:ℕ) else 0)) else 0
  have ep : (∑ i, ∑ j, p i j) = ∑ i ∈ S, ∑ j ∈ univ \ S, (if G.Adj i j then (1:ℕ) else 0) := by
    have eS : S = univ.filter (fun i => i ∈ S) := by ext; simp
    conv_rhs => arg 1; rw [eS]
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ S
    · rw [if_pos hi, sdiff_eq_filter, sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases hj : j ∈ S <;> simp [p,hi,hj]
    · simp [p,hi]
  rw [← ep, two_mul]
  conv_lhs => rhs; rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp [p, hi, hj, G.adj_comm j i]

lemma neighborhood (G : SimpleGraph (Fin 25)) (h : G.CliqueFree 3) (x : (Fin 25)) :
    (∑ i ∈ univ.filter (G.Adj x), ∑ j ∈ univ \ univ.filter (G.Adj x), (if G.Adj i j then (1:ℕ) else 0)) = (∑ i, (if G.Adj x i then (1:ℕ) else 0) * (∑ v, if G.Adj i v then (1:ℕ) else 0)) := by
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : G.Adj x i
  · rw [if_pos hi, show (if G.Adj x i then (1:ℕ) else 0) = 1 from if_pos hi, one_mul]
    apply sum_subset (sdiff_subset)
    intro j hj hn
    have hx : G.Adj x j := by simpa using hn
    exact if_neg (fun hij => h {x,i,j} (is3Clique_triple_iff.mpr ⟨hi,hx,hij⟩))
  · simp [hi]

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R2.H1 := by
  intro bound search
  filter_upwards [eventually_ge_atTop 10] with r hr
  intro F tf dens
  change 3197*(25*r)*(25*r-1) ≤ 10000*r^2*(∑ u, ∑ v, if F.Adj u v then (1:ℕ) else 0) at dens
  have many : 200 ≤ (∑ u, ∑ v, if F.Adj u v then (1:ℕ) else 0) := by
    by_contra! h
    have q := dens.trans (Nat.mul_le_mul_left (10000*r^2) (show (∑ u, ∑ v, if F.Adj u v then (1:ℕ) else 0) ≤ 199 by omega))
    rw [Nat.mul_sub, mul_one] at q
    have k : 8125*r*r > 79925*r := by nlinarith [Nat.mul_le_mul_right r hr]
    nlinarith [Nat.sub_add_cancel (show 3197*(25*r) ≤ 3197*(25*r)*(25*r) by nlinarith)]
  obtain ⟨G, fg, hm⟩ := (Set.toFinite {G : SimpleGraph (Fin 25) | G.CliqueFree 3}).exists_le_maximal
    (show F ∈ {G : SimpleGraph (Fin 25) | G.CliqueFree 3} from tf)
  have mg : 200 ≤ (∑ u, ∑ v, if G.Adj u v then (1:ℕ) else 0) := by
    refine many.trans (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_)
    by_cases e : F.Adj i j
    · simp [e,fg e]
    · simp [e]
  obtain ⟨S,hs⟩ : ∃ S : Finset (Fin 25), (∑ u, ∑ v, if G.Adj u v then (1:ℕ) else 0) ≤ 2*(∑ i ∈ S, ∑ j ∈ univ \ S, (if G.Adj i j then (1:ℕ) else 0))+50 := by
    by_cases low : ∀ x, 2*(∑ i, (if G.Adj x i then (1:ℕ) else 0) * (∑ v, if G.Adj i v then (1:ℕ) else 0)) + 52 ≤ (∑ u, ∑ v, if G.Adj u v then (1:ℕ) else 0)
    · refine search G hm mg (bound (fun i => (∑ v, if G.Adj i v then (1:ℕ) else 0)) ?_) low
      have b := sum_le_sum (s := (univ : Finset (Fin 25))) (fun x _ => low x)
      rw [sum_add_distrib, ← mul_sum, average, sum_const, sum_const] at b
      simpa  using b
    · push Not at low
      obtain ⟨x,hx⟩ := low
      refine ⟨univ.filter (G.Adj x),?_⟩
      rw [neighborhood G hm.1]
      have even := OMA.R_Erdos23_erdos_23_variants_n5_R2.edge_sum G
      omega
  let c (i : (Fin 25)) := decide (i ∈ S)
  have bg : (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 50 := by
    have eq := partition G S
    unfold c
    omega
  have bf : (∑ i, ∑ j, if F.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 50 := by
    refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) bg
    by_cases e : F.Adj i j ∧ c i = c j
    · rw [if_pos e, if_pos ⟨fg e.1,e.2⟩]
    · rw [if_neg e]; exact Nat.zero_le _
  refine ⟨fun i _ => c i,?_⟩
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum]
  change 25*(r*(r*(∑ i, ∑ j, if F.Adj i j ∧ c i = c j then (1:ℕ) else 0))) ≤ 2*(25*r)^2
  nlinarith [Nat.mul_le_mul_left (r^2) bf]

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R2
