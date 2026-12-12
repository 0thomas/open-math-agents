import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1

open Filter
open scoped Classical

namespace OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R3

/-- Elementary encoding problem. Each point needs at most four labels
and a subset of the at most 24 permutations of those labels. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    let actionAt := fun (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n) =>
      let O : Set (Fin n) := {j | ∃ g : G, g.val i = j}
      (O, Set.range fun g : G => {p : Fin n × Fin n | p.1 ∈ O ∧ g.val p.1 = p.2})
    let S := (Set.univ : Set (Subgroup (Equiv.Perm (Fin n)))).toFinite.toFinset
    let small := fun (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n) =>
      if Nat.card (actionAt G i).1 ≤ 4 then some (actionAt G i) else none
    ((S.image small).card : ℝ) ≤ 2 ^ (δ * (n : ℝ)^2)

/-- Count the choices of transitive constituents on larger orbits.
This only counts the individual actions, ignoring all relations between orbits. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    let actionAt := fun (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n) =>
      let O : Set (Fin n) := {j | ∃ g : G, g.val i = j}
      (O, Set.range fun g : G => {p : Fin n × Fin n | p.1 ∈ O ∧ g.val p.1 = p.2})
    let S := (Set.univ : Set (Subgroup (Equiv.Perm (Fin n)))).toFinite.toFinset
    let large := fun (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n) =>
      if 4 < Nat.card (actionAt G i).1 then some (actionAt G i) else none
    ((S.image large).card : ℝ) ≤ 2 ^ (δ * (n : ℝ)^2)

/-- With all projections fixed, bound the number of subdirect products. -/
def H3 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    let actionAt := fun (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n) =>
      let O : Set (Fin n) := {j | ∃ g : G, g.val i = j}
      (O, Set.range fun g : G => {p : Fin n × Fin n | p.1 ∈ O ∧ g.val p.1 = p.2})
    let S := (Set.univ : Set (Subgroup (Equiv.Perm (Fin n)))).toFinite.toFinset
    ∀ G : Subgroup (Equiv.Perm (Fin n)),
    ((S.filter fun K => ∀ i, actionAt K i = actionAt G i).card : ℝ)
      ≤ 2 ^ ((1 / 16 + δ) * (n : ℝ)^2)

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1.H2 := by
  intro h1 h2 h3 ε he
  let δ := ε / 3
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [h1 δ hd, h2 δ hd, h3 δ hd] with n hs hl hf
  let actionAt := fun (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n) =>
    let O : Set (Fin n) := {j | ∃ g : G, g.val i = j}
    (O, Set.range fun g : G => {p : Fin n × Fin n | p.1 ∈ O ∧ g.val p.1 = p.2})
  let S := (Set.univ : Set (Subgroup (Equiv.Perm (Fin n)))).toFinite.toFinset
  let small := fun (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n) =>
    if Nat.card (actionAt G i).1 ≤ 4 then some (actionAt G i) else none
  let large := fun (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n) =>
    if 4 < Nat.card (actionAt G i).1 then some (actionAt G i) else none
  let key := fun G : Subgroup (Equiv.Perm (Fin n)) => (small G, large G)
  let T := S.image key
  have ht : (T.card : ℝ) ≤ 2 ^ (δ * (n : ℝ)^2) * 2 ^ (δ * (n : ℝ)^2) := by
    have sub : T ⊆ (S.image small) ×ˢ (S.image large) := by
      intro p hp
      obtain ⟨G,hG,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hG, Finset.mem_image_of_mem _ hG⟩
    have b := Finset.card_le_card sub
    rw [Finset.card_product] at b
    exact le_trans (by exact_mod_cast b : (T.card : ℝ) ≤
      ((S.image small).card : ℝ) * (S.image large).card)
      (mul_le_mul hs hl (by positivity) (by positivity))
  have count : Erdos1162.f n = S.card := by
    letI := Fintype.ofFinite (Subgroup (Equiv.Perm (Fin n)))
    unfold Erdos1162.f
    rw [Nat.card_eq_fintype_card]
    simp [S]
  apply (Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast Erdos1162.f_pos n)).mpr
  let B := (2 : ℝ) ^ ((1 / 16 + δ) * (n : ℝ)^2)
  rw [count, Finset.card_eq_sum_card_fiberwise (f := key) (t := T)
    (fun G hG => Finset.mem_image_of_mem _ hG), Nat.cast_sum]
  calc
    _ ≤ ∑ _p ∈ T, B := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨G,_,rfl⟩ := Finset.mem_image.mp hp
      refine le_trans ?_ (hf G)
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro K hK
      obtain ⟨hk,heq⟩ := Finset.mem_filter.mp hK
      refine Finset.mem_filter.mpr ⟨hk, fun i => ?_⟩
      have a := congrFun (congrArg Prod.fst heq) i
      have b := congrFun (congrArg Prod.snd heq) i
      simp only [key, small, large] at a b
      by_cases h : Nat.card (actionAt K i).1 ≤ 4
      · rw [if_pos h] at a
        split at a
        · exact Option.some.inj a
        · contradiction
      · rw [if_pos (lt_of_not_ge h)] at b
        split at b
        · exact Option.some.inj b
        · contradiction
    _ = T.card * B := by simp
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right ht (by unfold B; positivity)).trans ?_
      unfold B δ
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact le_of_eq (congrArg (fun x : ℝ => (2 : ℝ) ^ x) (by ring))

end OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R3
