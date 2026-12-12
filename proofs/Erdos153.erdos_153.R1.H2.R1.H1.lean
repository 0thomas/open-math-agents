import OMAReductions.R_Erdos153_erdos_153_R1_H2_R1

open scoped Pointwise
open Finset

theorem OMA.solution : OMA.R_Erdos153_erdos_153_R1_H2_R1.H1 := by
  intro S h k
  have hp := card_pos.mpr h
  let e := S.orderIsoOfFin (show S.card = S.card from rfl)
  let f (i : ℕ) := if hi : i < S.card then (e ⟨i, hi⟩ : ℕ) else 0
  have monoF : ∀ {i j : ℕ}, i ≤ j → j < S.card → f i ≤ f j := by
    intro i j hij hj
    simp only [f, dif_pos hj, dif_pos (hij.trans_lt hj)]
    exact e.monotone (Fin.mk_le_mk.mpr hij)
  let U (n : ℕ) := (range (n+1)).image f + range k
  have mem (n x : ℕ) : x ∈ U n ↔ ∃ i ≤ n, f i ≤ x ∧ x < f i + k := by
    unfold U
    rw [mem_add]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
      rw [mem_range] at hi hb
      exact ⟨i, by omega, by omega, by omega⟩
    · rintro ⟨i, hi, hl, hu⟩
      exact ⟨f i, mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩,
        x - f i, mem_range.mpr (by omega), by omega⟩
  have count (n : ℕ) (hn : n < S.card) :
      (U n).card + (∑ i ∈ range n, (f (i+1) - f i - k)) = f n - f 0 + k := by
    induction n with
    | zero =>
      have eq : U 0 = Ico (f 0) (f 0 + k) := by
        ext x
        simp [mem]
      rw [eq, Nat.card_Ico]
      simp
    | succ n ih =>
      specialize ih (by omega)
      have h₀ := monoF (Nat.zero_le n) (by omega)
      have h₁ := monoF (Nat.le_succ n) hn
      change f n ≤ f (n+1) at h₁
      let J := Ico (max (f (n+1)) (f n + k)) (f (n+1) + k)
      have bound (x : ℕ) (hx : x ∈ U n) : x < f n + k := by
        obtain ⟨i, hi, _, hu⟩ := (mem n x).mp hx
        have := monoF hi (by omega)
        omega
      have dis : Disjoint (U n) J := by
        refine disjoint_left.mpr fun x hx hj => ?_
        have := bound x hx
        have := (mem_Ico.mp hj).1
        omega
      have eq : U (n+1) = U n ∪ J := by
        ext x
        simp only [mem, mem_union, J, mem_Ico]
        constructor
        · rintro ⟨i, hi, hl, hu⟩
          by_cases a : i ≤ n
          · exact Or.inl ⟨i, a, hl, hu⟩
          have : i = n+1 := by omega
          subst i
          by_cases b : x < f n + k
          · exact Or.inl ⟨n, le_rfl, by omega, b⟩
          exact Or.inr ⟨by omega, hu⟩
        · rintro (⟨i, hi, hl, hu⟩ | ⟨hl, hu⟩)
          · exact ⟨i, by omega, hl, hu⟩
          · exact ⟨n+1, le_rfl, by omega, hu⟩
      rw [eq, card_union_of_disjoint dis, sum_range_succ]
      unfold J
      rw [Nat.card_Ico]
      omega
  let m := S.card - 1
  have hm : m < S.card := by unfold m; omega
  have enumS : (range (m+1)).image f = S := by
    ext x
    rw [mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [mem_range] at hi
      simp only [f, dif_pos (show i < S.card by omega)]
      exact (e _).property
    · intro hx
      obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
      refine ⟨i.val, mem_range.mpr (by unfold m; omega), ?_⟩
      simp [f, i.isLt, hi]
  have ends (x : ℕ) (hx : x ∈ S) : f 0 ≤ x ∧ x ≤ f m := by
    rw [← enumS] at hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    rw [mem_range] at hi
    exact ⟨monoF (Nat.zero_le _) (by omega), monoF (by omega) hm⟩
  have atS (i : ℕ) (hi : i ≤ m) : f i ∈ S := by
    rw [← enumS]
    exact mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩
  have c := count m hm
  unfold U at c
  rw [enumS] at c
  rw [show S.max' h = f m from le_antisymm (ends _ (max'_mem S h)).2
        (le_max' _ _ (atS m le_rfl)),
      show S.min' h = f 0 from le_antisymm (min'_le _ _ (atS 0 (Nat.zero_le _)))
        (ends _ (min'_mem S h)).1, ← c, Nat.add_sub_cancel_left,
      ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  simp only [f, dif_pos (show i.val + 1 < S.card by unfold m at i; omega),
    dif_pos (show i.val < S.card by unfold m at i; omega)]
  <;> rfl
