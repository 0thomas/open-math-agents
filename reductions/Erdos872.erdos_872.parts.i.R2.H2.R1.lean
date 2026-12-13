import OMAReductions.R_Erdos872_erdos_872_parts_i_R2

namespace OMA.R_Erdos872_erdos_872_parts_i_R2_H2_R1

open Erdos872 Filter

/-- Find a family of positions containing the start. At short positions,
many upper-half numbers escape small claimed divisors. Prolonger can stay
in the family and Shortener cannot leave it. -/
def H1 : Prop :=
  ∃ c d : ℕ, 0 < c ∧ 0 < d ∧ ∀ᶠ n in atTop, ∃ W : Bool → GamePos n → Prop,
    W true (startPos n) ∧
    ∀ (b : Bool) (p : GamePos n), W b p → d * p.claimed.card < n →
      n ≤ d * ((Finset.Icc 2 n).filter fun y =>
        n < 2 * y ∧ ∀ a ∈ p.claimed, c * a ≤ n → ¬ a ∣ y).card ∧
      ((legalMoves p).Nonempty →
        if b then ∃ x ∈ legalMoves p, W false (applyMove p x)
        else ∀ x ∈ legalMoves p, W true (applyMove p x))

/-- Static counting problem. Each survivor of a maximal primitive set is a
multiple of a claimed a > n/c, so charge it to (a, y/a) in A × [1,c]. -/
def H2 : Prop :=
  ∀ (n c : ℕ) (A : Finset ℕ), Maximal (IsPrimitive n) A →
    ((Finset.Icc 2 n).filter fun y =>
      n < 2 * y ∧ ∀ a ∈ A, c * a ≤ n → ¬ a ∣ y).card ≤ c * A.card

lemma terminal {n : ℕ} {p : GamePos n}
    (hp : IsPrimitive n p.claimed)
    (pool : ∀ y ∈ Finset.Icc 2 n, y ∉ p.claimed → y ∈ p.pool)
    (ht : ¬ (legalMoves p).Nonempty) :
    Maximal (IsPrimitive n) p.claimed := by
  refine ⟨hp, ?_⟩
  intro B hB hsub y hy
  by_contra hn
  have hs : insert y p.claimed ⊆ B := Finset.insert_subset hy hsub
  exact ht ⟨y, mem_legalMoves.mpr ⟨pool y (hB.1 hy) hn, hs.trans hB.1,
    fun a ha z hz => hB.2 a (hs ha) z (hs hz)⟩⟩

theorem main : H1 → H2 → OMA.R_Erdos872_erdos_872_parts_i_R2.H2 := by
  rintro ⟨c, d, hc, hd, he⟩ count
  refine ⟨d * c, Nat.mul_pos hd hc, ?_⟩
  filter_upwards [he] with n hn
  obtain ⟨W, start, good⟩ := hn
  have lower (fuel : ℕ) (b : Bool) (p : GamePos n) (hf : p.pool.card = fuel)
      (h : W b p) (hp : IsPrimitive n p.claimed)
      (pool : ∀ y ∈ Finset.Icc 2 n, y ∉ p.claimed → y ∈ p.pool) :
      n ≤ d * c * gameValueAux fuel b p := by
    induction fuel generalizing b p with
    | zero =>
      have ht : ¬ (legalMoves p).Nonempty := by
        rintro ⟨x, hx⟩
        have := Finset.card_pos.mpr (show p.pool.Nonempty from ⟨x, (mem_legalMoves.mp hx).1⟩)
        omega
      rw [gameValueAux]
      by_cases hs : d * p.claimed.card < n
      · rw [Nat.mul_assoc]
        exact (good b p h hs).1.trans (Nat.mul_le_mul_left d (count n c _ (terminal hp pool ht)))
      · exact (le_of_not_gt hs).trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right d hc))
    | succ fuel ih =>
      have nextMove (x : ℕ) (hx : x ∈ legalMoves p) (hr : W (!b) (applyMove p x)) :
          n ≤ d * c * gameValueAux fuel (!b) (applyMove p x) := by
        refine ih _ _ ?fuel hr (mem_legalMoves.mp hx).2 ?_
        case fuel => simp [applyMove, Finset.card_erase_of_mem (mem_legalMoves.mp hx).1, hf]
        ·
          intro y hy hn
          simp only [applyMove, Finset.mem_insert, not_or] at hn
          exact Finset.mem_erase.mpr ⟨hn.1, pool y hy hn.2⟩
      by_cases hs : d * p.claimed.card < n
      · simp only [gameValueAux]
        split_ifs with hm hb
        · have moves := (good b p h hs).2 hm
          simp only [hb, ↓reduceIte] at moves
          obtain ⟨x, hx, hw⟩ := moves
          exact (nextMove _ hx (by simpa [hb] using hw)).trans
            (Nat.mul_le_mul_left _ (Finset.le_max' _ _ (Finset.mem_image_of_mem (fun z => gameValueAux fuel (!b) (applyMove p z)) hx)))
        · obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hm.image
            (fun x => gameValueAux fuel (!b) (applyMove p x))))
          rw [← heq]
          have moves := (good b p h hs).2 hm
          have hb' : b = false := by cases b with | false => rfl | true => exact (hb rfl).elim
          simp only [hb', Bool.false_eq_true, ↓reduceIte] at moves
          exact nextMove x hx (by simpa [hb'] using moves x hx)
        · rw [Nat.mul_assoc]
          exact (good b p h hs).1.trans (Nat.mul_le_mul_left d (count n c _ (terminal hp pool hm)))
      · have base : n ≤ d * c * p.claimed.card :=
          (le_of_not_gt hs).trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right d hc))
        suffices p.claimed.card ≤ gameValueAux (fuel + 1) b p from
          base.trans (Nat.mul_le_mul_left _ this)
        clear nextMove ih
        generalize fuel + 1 = m
        clear hf h hs base hp pool
        induction m generalizing b p with
        | zero => simp [gameValueAux]
        | succ m ih =>
          have key : ∀ v ∈ (legalMoves p).image
              (fun x => gameValueAux m (!b) (applyMove p x)), p.claimed.card ≤ v := by
            intro v hv
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
            exact (Finset.card_le_card (Finset.subset_insert x p.claimed)).trans
              (ih (!b) (applyMove p x))
          simp only [gameValueAux]
          split_ifs
          · exact key _ (Finset.max'_mem _ _)
          · exact key _ (Finset.min'_mem _ _)
          · exact le_rfl
  exact lower _ true (startPos n) rfl start (by simp [startPos, IsPrimitive]) (by simp [startPos])

end OMA.R_Erdos872_erdos_872_parts_i_R2_H2_R1
