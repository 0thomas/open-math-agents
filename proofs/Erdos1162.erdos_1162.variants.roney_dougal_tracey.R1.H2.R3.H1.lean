import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R3

open Filter
open scoped Classical Topology

private abbrev Patterns := Set (Set (Fin 4 × Fin 4))

private def decode {n : ℕ} (c : (Fin 4 → Fin n) × Patterns) :
    Set (Fin n) × Set (Set (Fin n × Fin n)) :=
  (Set.range c.1, Set.image (Prod.map c.1 c.1) '' c.2)

private theorem encode {n : ℕ} (O : Set (Fin n)) (A : Set (Set (Fin n × Fin n)))
    (hne : O.Nonempty) (hc : Nat.card O ≤ 4)
    (ha : ∀ R ∈ A, ∀ p ∈ R, p.1 ∈ O ∧ p.2 ∈ O) :
    ∃ c, decode c = (O, A) := by
  haveI : Nonempty O := hne.to_subtype
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := O) (β := Fin 4) (by simpa [Nat.card_eq_fintype_card] using hc)
  let f : Fin 4 → Fin n := fun j => (Function.invFun e j).val
  have hf : Set.range f = O := by
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      exact (Function.invFun e j).property
    · intro hx
      obtain ⟨j,hj⟩ := Function.invFun_surjective e.injective (⟨x,hx⟩ : O)
      exact ⟨j, congrArg Subtype.val hj⟩
  refine ⟨(f, Set.image (Prod.map f f) ⁻¹' A), Prod.ext hf ?_⟩
  apply Set.image_preimage_eq_of_subset
  intro R hR
  refine ⟨Prod.map f f ⁻¹' R, Set.image_preimage_eq_of_subset ?_⟩
  rintro ⟨x,y⟩ hp
  obtain ⟨hx,hy⟩ := ha R hR (x,y) hp
  rw [← hf] at hx hy
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  exact ⟨(i,j), Prod.ext hi hj⟩

theorem OMA.solution : OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R3.H1 := by
  intro δ hd
  let r := (2 : ℝ) ^ δ
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hd
  let C := Fintype.card Patterns
  have lim := ((tendsto_pow_const_div_const_pow_of_one_lt 4 hr).mul_const (C : ℝ)).add
    (tendsto_pow_const_div_const_pow_of_one_lt 0 hr)
  filter_upwards [lim.eventually (gt_mem_nhds (show (0 : ℝ) * C + 0 < 1 by rw [zero_mul, add_zero]; exact zero_lt_one))] with n hn
  have bound : (n : ℝ)^4 * C + 1 ≤ r ^ n := by
    simp only [pow_zero, div_mul_eq_mul_div, ← add_div] at hn
    exact (div_lt_one (pow_pos (by linarith : 0 < r) n)).mp hn |>.le
  intro actionAt S small
  let D := Option ((Fin 4 → Fin n) × Patterns)
  let F := fun c : Fin n → D => fun i => (c i).map decode
  have sub : S.image small ⊆ Finset.univ.image F := by
    intro a ha
    obtain ⟨G,_,rfl⟩ := Finset.mem_image.mp ha
    have ex : ∀ i, ∃ d : D, d.map decode = small G i := by
      intro i
      unfold small
      split
      · rename_i hc
        obtain ⟨c,he⟩ := encode (actionAt G i).1 (actionAt G i).2
          ⟨i, 1, rfl⟩ hc (by
            rintro R ⟨g,rfl⟩ p ⟨hp,eq⟩
            refine ⟨hp, ?_⟩
            obtain ⟨k,hk⟩ := hp
            exact ⟨g * k, by change g.val (k.val i) = p.2; rw [hk,eq]⟩)
        exact ⟨some c, congrArg some he⟩
      · exact ⟨none,rfl⟩
    choose c h using ex
    exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, funext h⟩
  have b := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at b
  have dc : Fintype.card D = n^4 * C + 1 := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  rw [dc] at b
  refine (Nat.cast_le (α := ℝ) |>.mpr b).trans ?_
  push_cast
  rw [sq, ← mul_assoc, Real.rpow_mul_natCast (by norm_num),
    Real.rpow_mul_natCast (by norm_num)]
  exact pow_le_pow_left₀ (by positivity) bound n
