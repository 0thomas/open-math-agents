import OMAReductions.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H4_R1
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Moment bounds through 31 blocks or nine layers

The positive moment L(z) on a row sums the loads times the positive
parts of the pressure offsets. At a cut, at most one block can have
interior on both sides. Splitting by that block gives a transfer
estimate to the next row. Retaining L(z)+2L(z+1) as well as L(z)
strengthens it enough for sizes 29 through 31.

The integer tables are certificates for upper bounds on all rows.
Convex interpolation and exact quadratic tests cover the full continuum
of positions. The last row of each long table is invariant or meets
the decreasing mass bound. For low targets only seven transfers are
needed. The exponential bound treats the remaining large sizes.
-/

open OMA.S_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049
open Finset

namespace BlockStack

variable {N : ℕ}

structure Balance (s : Stack N) (F p : Fin N → Option (Fin N) → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ F i j
  contact : ∀ i j, F i j ≠ 0 →
    s.layer i = supportLayer s.layer j + 1 ∧
    p i j ∈ supportInterval s.x (some i) ∧ p i j ∈ supportInterval s.x j
  force : ∀ i, ∑ j, F i j = 1 + ∑ k, F k (some i)
  moment : ∀ i, ∑ j, F i j * p i j = s.x i + ∑ k, F k (some i) * p k (some i)

variable {s : Stack N} {F p : Fin N → Option (Fin N) → ℝ}

lemma balance_iff : IsBalanced s ↔ IsValidPlacement s ∧ ∃ F p, Balance s F p := by
  constructor
  · rintro ⟨hv, F, p, a, b, c, d⟩
    exact ⟨hv, F, p, a, b, c, d⟩
  · rintro ⟨hv, F, p, h⟩
    exact ⟨hv, F, p, h.nn, h.contact, h.force, h.moment⟩

lemma Balance.support (w : Balance s F p) (i : Fin N) : ∃ j, F i j ≠ 0 := by
  by_contra hf
  have hz : ∀ j, F i j = 0 := fun j => by
    by_contra hn
    exact hf ⟨j, hn⟩
  have hs : 0 ≤ ∑ k, F k (some i) := sum_nonneg fun k _ => w.nn k _
  have h := w.force i
  simp only [hz, sum_const_zero] at h
  linarith

lemma Balance.right_bound (w : Balance s F p) (i : Fin N) :
    s.x i + 1/2 ≤ (s.layer i : ℝ) := by
  suffices ∀ n : ℕ, ∀ j, s.layer j = n → s.x j + 1/2 ≤ (n : ℝ) from this _ i rfl
  intro n
  induction n with
  | zero =>
    intro j hj
    obtain ⟨k, hk⟩ := w.support j
    have := (w.contact j k hk).1
    omega
  | succ n ih =>
    intro j hj
    obtain ⟨k, hk⟩ := w.support j
    obtain ⟨h, h₁, h₂⟩ := w.contact j k hk
    have hlo : s.x j - 1/2 ≤ p j k := h₁.1
    rw [Nat.cast_succ]
    cases k with
    | none =>
      have hup : p j none ≤ 0 := h₂
      linarith [Nat.cast_nonneg (α := ℝ) n]
    | some k =>
      change s.layer j = s.layer k + 1 at h
      have hup : p j (some k) ≤ s.x k + 1/2 := h₂.2
      linarith [ih k (by omega)]

lemma overhang_le (hN : 0 < N) (hs : IsBalanced s) : overhang hN s ≤ (N : ℝ) := by
  obtain ⟨hv, F, p, w⟩ := balance_iff.mp hs
  unfold overhang
  apply Finset.sup'_le
  intro i _
  exact (w.right_bound i).trans (Nat.cast_le.mpr (hv.1 i).2)

lemma compare (hN : 0 < N)
    (improve : ∀ s : Stack N, IsBalanced s →
      ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ overhang hN s ≤ overhang hN t) :
    D N hN = D1 N hN := by
  let A := {d : ℝ | ∃ s : Stack N, IsBalanced s ∧ d = overhang hN s}
  let B := {d : ℝ | ∃ s : Stack N, IsBalanced s ∧ HasSingleBase s ∧ d = overhang hN s}
  change sSup A = sSup B
  have hs : B ⊆ A := by
    rintro d ⟨s, h, _, rfl⟩
    exact ⟨s, h, rfl⟩
  have hu : BddAbove A := by
    refine ⟨(N : ℝ), ?_⟩
    rintro d ⟨s, h, rfl⟩
    exact overhang_le hN h
  by_cases ha : A.Nonempty
  · have hb : B.Nonempty := by
      obtain ⟨d, s, h, _⟩ := ha
      obtain ⟨t, ht, ht', _⟩ := improve s h
      exact ⟨_, t, ht, ht', rfl⟩
    refine le_antisymm (csSup_le ha ?_) (csSup_le_csSup hu hb hs)
    rintro d ⟨s, h, rfl⟩
    obtain ⟨t, ht, ht', hle⟩ := improve s h
    exact le_csSup_of_le (hu.mono hs) ⟨t, ht, ht', rfl⟩ hle
  · have he : A = B := Set.Subset.antisymm (fun x hx => (ha ⟨x, hx⟩).elim) hs
    rw [he]

end BlockStack

namespace BlockStack

/-- Level zero reserves a label for later use. The table reactions are implicit. -/
structure Layout (N : ℕ) where
  x : Fin N → ℝ
  level : Fin N → ℕ
  f : Fin N → Fin N → ℝ
  p : Fin N → Fin N → ℝ

namespace Layout

variable {N : ℕ} (a : Layout N)

def load (i : Fin N) : ℝ := 1 + ∑ k, a.f k i

def torque (i : Fin N) : ℝ := a.x i + ∑ k, a.f k i * a.p k i

noncomputable def pivot (i : Fin N) : ℝ := a.torque i / a.load i

structure Good : Prop where
  sep : ∀ i j, i ≠ j → 0 < a.level i → a.level i = a.level j → 1 ≤ |a.x i - a.x j|
  nn : ∀ i j, 0 ≤ a.f i j
  edge : ∀ i j, a.f i j ≠ 0 →
    0 < a.level j ∧ a.level i = a.level j + 1 ∧
    a.p i j ∈ Set.Icc (a.x i - 1/2) (a.x i + 1/2) ∧
    a.p i j ∈ Set.Icc (a.x j - 1/2) (a.x j + 1/2)
  floor : ∀ i, a.level i = 1 → a.torque i ≤ 0
  wt : ∀ i, 1 < a.level i → ∑ j, a.f i j = a.load i
  mom : ∀ i, 1 < a.level i → ∑ j, a.f i j * a.p i j = a.torque i

variable {a : Layout N} {i j : Fin N}

lemma Good.pos (h : a.Good) (i : Fin N) : 0 < a.load i :=
  add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun k _ => h.nn k i)

lemma Good.pivot_mem (h : a.Good) (i : Fin N) :
    a.pivot i ∈ Set.Icc (a.x i - 1/2) (a.x i + 1/2) := by
  constructor
  · apply (le_div_iff₀ (h.pos i)).mpr
    unfold load torque
    rw [mul_add, mul_one, mul_sum]
    refine add_le_add (by linarith) (sum_le_sum fun k _ => ?_)
    by_cases hz : a.f k i = 0
    · simp [hz]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (h.edge k i hz).2.2.2.1 (h.nn k i)
  · apply (div_le_iff₀ (h.pos i)).mpr
    unfold load torque
    rw [mul_add, mul_one, mul_sum]
    refine add_le_add (by linarith) (sum_le_sum fun k _ => ?_)
    by_cases hz : a.f k i = 0
    · simp [hz]
    rw [mul_comm (a.x i + 1/2)]
    exact mul_le_mul_of_nonneg_left (h.edge k i hz).2.2.2.2 (h.nn k i)

lemma Good.bottom_zero (h : a.Good) (hi : a.level i ≤ 1) (j : Fin N) : a.f i j = 0 := by
  by_contra hn
  obtain ⟨hl, he, _⟩ := h.edge i j hn
  omega

lemma Good.unused (h : a.Good) (hi : a.level i = 0) (k : Fin N) : a.f k i = 0 := by
  by_contra hn
  have := (h.edge k i hn).1
  omega

lemma Good.below (h : a.Good) (hi : 1 < a.level i) : ∃ j, a.f i j ≠ 0 := by
  by_contra hn
  have hz : ∀ j, a.f i j = 0 := fun j => by
    by_contra hne
    exact hn ⟨j,hne⟩
  have hp := h.pos i
  rw [← h.wt i hi] at hp
  simp [hz] at hp

lemma Good.level_range (h : a.Good) (i : Fin N) (k : ℕ) (hk : k < a.level i) :
    ∃ j, a.level j = k + 1 := by
  suffices ∀ n : ℕ, ∀ b, a.level b = n → k < n → ∃ j, a.level j = k + 1 from
    this _ i rfl hk
  intro n
  induction n with
  | zero => intro b hb hkb; omega
  | succ n ih =>
    intro b hb hkb
    by_cases e : k = n
    · exact ⟨b, by omega⟩
    obtain ⟨c, hc⟩ := h.below (i := b) (by omega)
    have hbc := (h.edge b c hc).2.1
    exact ih c (by omega) (by omega)

lemma Good.height (h : a.Good) (i : Fin N) : a.level i ≤ N := by
  have sub : range (a.level i) ⊆ univ.image (fun j => a.level j - 1) := by
    intro k hk
    obtain ⟨j,hj⟩ := h.level_range i k (mem_range.mp hk)
    exact mem_image.mpr ⟨j,mem_univ _,by simp [hj]⟩
  have he := (card_le_card sub).trans card_image_le
  simpa using he

def stack (a : Layout N) : Stack N := ⟨a.x,a.level⟩

lemma Good.balanced (h : a.Good) (hall : ∀ i, 0 < a.level i) : IsBalanced a.stack := by
  let F : Fin N → Option (Fin N) → ℝ := fun i j =>
    Option.elim j (if a.level i = 1 then a.load i else 0) (a.f i)
  let p : Fin N → Option (Fin N) → ℝ := fun i j => Option.elim j (a.pivot i) (a.p i)
  apply balance_iff.mpr
  refine ⟨⟨fun i => ⟨hall i, h.height i⟩, fun i j ne e => h.sep i j ne (hall i) e⟩,
    F, p, ?_, ?_, ?_, ?_⟩
  · intro i j
    cases j with
    | none =>
      change 0 ≤ if a.level i = 1 then a.load i else 0
      split
      · exact (h.pos i).le
      · exact le_rfl
    | some j => exact h.nn i j
  · intro i j hij
    cases j with
    | none =>
      have e : a.level i = 1 := by
        by_contra hn
        exact hij (if_neg hn)
      exact ⟨e, h.pivot_mem i, div_nonpos_of_nonpos_of_nonneg (h.floor i e) (h.pos i).le⟩
    | some j => exact (h.edge i j hij).2
  · intro i
    rw [Fintype.sum_option]
    change (if a.level i = 1 then a.load i else 0) + ∑ j, a.f i j = a.load i
    split
    next ht => simp [h.bottom_zero ht.le]
    next ht => rw [zero_add, h.wt i (by have := hall i; omega)]
  · intro i
    rw [Fintype.sum_option]
    change (if a.level i = 1 then a.load i else 0) * a.pivot i +
      ∑ j, a.f i j * a.p i j = a.torque i
    split
    next ht =>
      simp only [h.bottom_zero ht.le, zero_mul, sum_const_zero, add_zero, pivot]
      exact mul_div_cancel₀ _ (h.pos i).ne'
    next ht => rw [zero_mul, zero_add, h.mom i (by have := hall i; omega)]

end Layout

end BlockStack

namespace BlockStack

variable {N : ℕ}

lemma of_balanced {s : Stack N} (hs : IsBalanced s) :
    ∃ a : Layout N, a.Good ∧ a.x = s.x ∧ a.level = s.layer := by
  obtain ⟨hv, F, p, w⟩ := balance_iff.mp hs
  let a : Layout N := ⟨s.x, s.layer, fun i j => F i (some j), fun i j => p i (some j)⟩
  have empty : ∀ i, 1 < a.level i → F i none = 0 := by
    intro i hi
    by_contra hn
    have e : a.level i = 1 := (w.contact i none hn).1
    omega
  refine ⟨a, ?_, rfl, rfl⟩
  constructor
  · intro i j ne _ he
    exact hv.2 i j ne he
  · exact fun i j => w.nn i (some j)
  · intro i j hn
    exact ⟨(hv.1 j).1, w.contact i (some j) hn⟩
  · intro i hi
    have hz : ∀ j, F i (some j) = 0 := by
      intro j
      by_contra hn
      have e : a.level i = s.layer j + 1 := (w.contact i (some j) hn).1
      have := (hv.1 j).1
      omega
    have e := w.moment i
    rw [Fintype.sum_option] at e
    simp only [hz, zero_mul, sum_const_zero, add_zero] at e
    change s.x i + ∑ k, F k (some i) * p k (some i) ≤ 0
    rw [← e]
    by_cases hf : F i none = 0
    · simp [hf]
    exact mul_nonpos_of_nonneg_of_nonpos (w.nn i none) (w.contact i none hf).2.2
  · intro i hi
    have e := w.force i
    rw [Fintype.sum_option, empty i hi, zero_add] at e
    exact e
  · intro i hi
    have e := w.moment i
    rw [Fintype.sum_option, empty i hi, zero_mul, zero_add] at e
    exact e

end BlockStack

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j b : Fin N}

lemma Good.all_loads (h : a.Good) :
    ∑ i, (if a.level i = 1 then a.load i else 0) =
      ((univ.filter fun i => 0 < a.level i).card : ℝ) := by
  have one : ∀ i, (if a.level i = 1 then a.load i else 0) + ∑ j, a.f i j =
      (if 0 < a.level i then (1 : ℝ) else 0) + ∑ j, a.f j i := by
    intro i
    by_cases hz : a.level i = 0
    · simp [hz, h.bottom_zero (i := i) (by omega), h.unused hz]
    have hp := Nat.pos_of_ne_zero hz
    by_cases he : a.level i = 1
    · simp only [if_pos he, if_pos hp, h.bottom_zero he.le, sum_const_zero, add_zero, load]
    rw [if_neg he, if_pos hp, zero_add, h.wt i (by omega)]
    rfl
  have e := sum_congr (s₁ := univ) rfl (fun i _ => one i)
  rw [sum_add_distrib, sum_add_distrib, sum_comm (f := fun i j => a.f i j)] at e
  simpa only [← sum_filter, sum_const, nsmul_eq_mul, mul_one] using add_right_cancel e

lemma Good.load_bound (h : a.Good) (hb : a.level b = 1) :
    a.load b ≤ (N : ℝ) := by
  calc
    _ = (if a.level b = 1 then a.load b else 0) := (if_pos hb).symm
    _ ≤ ∑ i, (if a.level i = 1 then a.load i else 0) := by
      exact single_le_sum (f := fun i => if a.level i = 1 then a.load i else 0)
        (fun i _ => by split; exact (h.pos i).le; exact le_rfl) (mem_univ b)
    _ = _ := h.all_loads
    _ ≤ (N : ℝ) := Nat.cast_le.mpr (by simpa using
      (card_filter_le (s := (univ : Finset (Fin N))) (fun i => 0 < a.level i)))

lemma Good.base_bound (h : a.Good) (hb : a.level b = 1) :
    (N : ℝ) * (a.x b - 1/2) + 1/2 ≤ 0 := by
  have le : a.x b - 1/2 ≤ 0 := (h.pivot_mem b).1.trans
    (div_nonpos_of_nonpos_of_nonneg (h.floor b hb) (h.pos b).le)
  calc
    _ ≤ a.load b * (a.x b - 1/2) + 1/2 :=
      add_le_add_left (mul_le_mul_of_nonpos_right (h.load_bound hb) le) _
    _ = a.x b + ∑ k, a.f k b * (a.x b - 1/2) := by
      unfold load
      rw [add_mul, sum_mul]
      ring
    _ ≤ a.torque b := by
      unfold torque
      refine add_le_add le_rfl (sum_le_sum fun k _ => ?_)
      by_cases hn : a.f k b = 0
      · simp [hn]
      exact mul_le_mul_of_nonneg_left (h.edge k b hn).2.2.2.1 (h.nn k b)
    _ ≤ _ := h.floor b hb

end BlockStack.Layout

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j b : Fin N}

lemma Good.load_one (h : a.Good) (i : Fin N) : 1 ≤ a.load i :=
  le_add_of_nonneg_right (sum_nonneg fun k _ => h.nn k i)

lemma Good.total_bound (h : a.Good) :
    ∑ i, (if a.level i = 1 then a.load i else 0) ≤ (N : ℝ) := by
  rw [h.all_loads]
  exact Nat.cast_le.mpr (by simpa using
    (card_filter_le (s := (univ : Finset (Fin N))) (fun i => 0 < a.level i)))

lemma Good.other_load (h : a.Good) (hb : a.level b = 1) (hj : a.level j = 1)
    (ne : j ≠ b) : a.load b ≤ (N : ℝ) - 1 := by
  have aux : ∀ i, (if i = b then a.load b else 0) + (if i = j then (1:ℝ) else 0) ≤
      if a.level i = 1 then a.load i else 0 := by
    intro i
    by_cases eb : i = b
    · subst i; simp [hb, ne.symm]
    by_cases ej : i = j
    · subst i; simpa [ne,hj] using h.load_one j
    rw [if_neg eb, if_neg ej, zero_add]
    split
    · exact (h.pos i).le
    · exact le_rfl
  have e := (sum_le_sum (s := univ) (fun i _ => aux i)).trans h.total_bound
  exact le_sub_iff_add_le.mpr
    (show a.load b + 1 ≤ (N : ℝ) by simpa [sum_add_distrib] using e)

end BlockStack.Layout

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j b : Fin N}

lemma Good.pivot_mul (h : a.Good) (i : Fin N) :
    a.load i * a.pivot i = a.torque i := mul_div_cancel₀ _ (h.pos i).ne'

lemma Good.left_weight (h : a.Good) (i : Fin N) :
    (a.x i - 1/2) * a.load i + 1/2 ≤ a.torque i := by
  unfold load torque
  rw [mul_add, mul_one, mul_sum, add_right_comm, sub_add_cancel]
  refine add_le_add le_rfl (sum_le_sum fun k _ => ?_)
  by_cases hn : a.f k i = 0
  · simp [hn]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (h.edge k i hn).2.2.2.1 (h.nn k i)

lemma Good.lowpoint (h : a.Good) (i : Fin N) :
    a.x i + 1/2 ≤ a.pivot i + 1 - 1/(2*a.load i) := by
  have e := h.left_weight i
  rw [← h.pivot_mul i] at e
  apply le_sub_iff_add_le.mpr
  rw [add_comm, ← le_sub_iff_add_le]
  apply (div_le_iff₀ (mul_pos (by norm_num) (h.pos i))).mpr
  linarith

lemma Good.relative (h : a.Good) (hi : 1 < a.level i) (z : ℝ) :
    ∑ j, a.f i j * (a.p i j - z) = a.load i * (a.pivot i - z) := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, h.wt i hi, h.mom i hi, h.pivot_mul i]

lemma Good.input_relative (a : Layout N) (b : Fin N) (z : ℝ) :
    ∑ k, a.f k b * (a.p k b - z) = a.torque b - a.x b - (a.load b - 1)*z := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, load, torque]
  ring

end BlockStack.Layout

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j b : Fin N}

lemma Good.base_right (h : a.Good) (hi : 0 < a.level i) :
    ∃ b, a.level b = 1 ∧ ∀ j, a.level j = 1 → a.x j ≤ a.x b := by
  obtain ⟨j,hj⟩ := h.level_range i 0 hi
  let S := univ.filter fun k => a.level k = 1
  obtain ⟨b,hb,hr⟩ := exists_max_image S a.x ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  exact ⟨b,(mem_filter.mp hb).2,fun j e => hr j (mem_filter.mpr ⟨mem_univ _,e⟩)⟩

lemma Good.pivot_two (h : a.Good) (hr : ∀ j, a.level j = 1 → a.x j ≤ a.x b)
    (hi : a.level i = 2) : a.pivot i ≤ a.x b + 1/2 := by
  apply (div_le_iff₀ (h.pos i)).mpr
  rw [← h.wt i (by omega), ← h.mom i (by omega), mul_sum]
  apply sum_le_sum
  intro j _
  by_cases e : a.f i j = 0
  · simp [e]
  obtain ⟨_, eq, _, _, hp⟩ := h.edge i j e
  rw [mul_comm (a.x b + 1/2)]
  exact mul_le_mul_of_nonneg_left (hp.trans (by linarith [hr j (by omega)])) (h.nn i j)

end BlockStack.Layout

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j b : Fin N}

/-- The entire weight of the blocks at and above one layer is transmitted
through that layer. The statement includes the case of unused labels. -/
lemma Good.mass_at (h : a.Good) (k : ℕ) :
    ∑ i, (if a.level i = k+1 then a.load i else 0) =
      ((univ.filter fun i => k < a.level i).card : ℝ) := by
  have one : ∀ i, (if a.level i = k+1 then a.load i else 0) +
      (if k+1 < a.level i then a.load i else 0) =
      (if k < a.level i then (1:ℝ) else 0) +
        ∑ j, (if k < a.level i then a.f j i else 0) := by
    intro i
    by_cases hi : k < a.level i
    · simp only [if_pos hi]
      by_cases he : a.level i = k+1
      · rw [if_pos he, if_neg (by omega : ¬k+1 < a.level i), add_zero]; rfl
      · rw [if_neg he, if_pos (by omega : k+1 < a.level i), zero_add]; rfl
    simp [hi, show a.level i ≠ k+1 by omega, show ¬k+1 < a.level i by omega]
  have two : ∀ j, (∑ i, if k < a.level i then a.f j i else 0) =
      if k+1 < a.level j then a.load j else 0 := by
    intro j
    have e : ∀ i, (if k < a.level i then a.f j i else 0) =
        if k+1 < a.level j then a.f j i else 0 := by
      intro i
      by_cases hz : a.f j i = 0
      · simp [hz]
      have := (h.edge j i hz).2.1
      split_ifs <;> first | rfl | omega
    simp only [e]
    by_cases hi : k+1 < a.level j
    · simp only [if_pos hi, h.wt j (by omega)]
    · simp [hi]
  have e := sum_congr (s₁ := univ) rfl (fun i _ => one i)
  rw [sum_add_distrib, sum_add_distrib,
    sum_comm (f := fun i j => if k < a.level i then a.f j i else 0)] at e
  simp only [two] at e
  simpa only [← sum_filter, sum_const, nsmul_eq_mul, mul_one] using add_right_cancel e

end BlockStack.Layout

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j b : Fin N} {k : ℕ}

/-- The number of blocks remaining at a given cut, including the row at the cut. -/
def stock (a : Layout N) (k : ℕ) : ℕ := (univ.filter fun j => k ≤ a.level j).card

lemma stock_succ (a : Layout N) (k : ℕ) :
    a.stock (k+1) = (univ.filter fun j => k < a.level j).card := rfl

lemma Good.row_load (h : a.Good) (hk : 0 < k) :
    (∑ j, if a.level j = k then a.load j else 0) = (a.stock k : ℝ) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact h.mass_at m

lemma Good.in_stock (h : a.Good) (hi : 0 < a.level i) :
    a.load i ≤ (a.stock (a.level i) : ℝ) := by
  rw [← h.row_load hi]
  refine le_trans (b := if a.level i = a.level i then a.load i else 0) (by simp) ?_
  exact single_le_sum (f := fun j => if a.level j = a.level i then a.load j else 0)
    (fun j _ => by split; exact (h.pos _).le; exact le_rfl) (mem_univ i)

lemma stock_falls (a : Layout N) (i : Fin N) :
    a.stock (a.level i+1) < a.stock (a.level i) := by
  unfold stock
  apply card_lt_card
  constructor
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _,le_trans (Nat.le_succ _) (mem_filter.mp hj).2⟩
  intro rev
  have := (mem_filter.mp (rev (mem_filter.mpr ⟨mem_univ i,le_rfl⟩))).2
  omega

lemma stock_two (eq : a.level j = a.level i) (ne : j ≠ i) :
    a.stock (a.level i+1) + 2 ≤ a.stock (a.level i) := by
  let S := univ.filter fun l => a.level i+1 ≤ a.level l
  have nj : j ∉ S := fun e => by have := (mem_filter.mp e).2; omega
  have ni : i ∉ insert j S := by
    intro e
    have := (mem_filter.mp ((mem_insert.mp e).resolve_left ne.symm)).2
    omega
  have sub : insert i (insert j S) ⊆ univ.filter (fun l => a.level i ≤ a.level l) := by
    intro l hl
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [mem_insert, mem_insert] at hl
    rcases hl with rfl|rfl|hl
    · exact le_rfl
    · omega
    · have := (mem_filter.mp hl).2
      omega
  have bd := card_le_card sub
  rw [card_insert_of_notMem ni,card_insert_of_notMem nj] at bd
  exact bd

end BlockStack.Layout

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j b : Fin N}

lemma Good.highpoint (h : a.Good) (i : Fin N) :
    a.pivot i ≤ a.x i + 1/2 - 1/(2*a.load i) := by
  have e : a.torque i + 1/2 ≤ (a.x i + 1/2) * a.load i := by
    unfold load torque
    rw [mul_add,mul_one,mul_sum,add_right_comm]
    refine add_le_add le_rfl (sum_le_sum fun k _ => ?_)
    by_cases hn : a.f k i = 0
    · simp [hn]
    rw [mul_comm (a.x i + 1/2)]
    exact mul_le_mul_of_nonneg_left (h.edge k i hn).2.2.2.2 (h.nn k i)
  rw [← h.pivot_mul] at e
  rw [le_sub_comm, div_le_iff₀ (mul_pos (by norm_num) (h.pos i))]
  linarith

lemma Good.pivot_strict (h : a.Good) (i : Fin N) :
    a.x i - 1/2 < a.pivot i ∧ a.pivot i < a.x i + 1/2 := by
  have hp := one_div_pos.mpr (mul_pos (show (0:ℝ) < 2 by norm_num) (h.pos i))
  constructor <;> linarith [h.highpoint i,h.lowpoint i]

lemma Good.right_iff (h : a.Good) (hi : 0 < a.level i) (e : a.level i = a.level j) :
    a.pivot i < a.pivot j ↔ a.x i < a.x j := by
  constructor
  · intro hp
    by_contra hn
    have ne : i ≠ j := by intro eq; rw [eq] at hp; exact (lt_irrefl _ hp)
    have he := h.sep _ _ ne hi e
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hn))] at he
    linarith [h.pivot_strict i,h.pivot_strict j]
  · intro hx
    have he := h.sep _ _ (ne_of_apply_ne a.x hx.ne) hi e
    rw [abs_of_nonpos (sub_nonpos.mpr hx.le)] at he
    linarith [h.pivot_strict i,h.pivot_strict j]

/-- Force moment counting only the part to the right of a vertical line. -/
noncomputable def lever (a : Layout N) (k : ℕ) (z : ℝ) : ℝ :=
  ∑ i, if a.level i = k then a.load i * max (a.pivot i-z) 0 else 0

lemma Good.lever_nn (h : a.Good) (k : ℕ) (z : ℝ) : 0 ≤ a.lever k z := by
  apply sum_nonneg
  intro i _
  split
  · exact mul_nonneg (h.pos _).le (le_max_right _ _)
  · exact le_rfl

lemma Good.lever_contact (h : a.Good) (k : ℕ) (z : ℝ) :
    a.lever (k+2) z ≤
      ∑ j, if a.level j = k+1 then ∑ i, a.f i j * max (a.p i j-z) 0 else 0 := by
  calc
    _ ≤ ∑ i, ∑ j, (if a.level j = k+1 then a.f i j * max (a.p i j-z) 0 else 0) := by
      apply sum_le_sum
      intro i _
      have hn : ∀ j, 0 ≤ (if a.level j = k+1 then a.f i j * max (a.p i j-z) 0 else 0) := by
        intro j
        split
        · exact mul_nonneg (h.nn _ _) (le_max_right _ _)
        · exact le_rfl
      split
      next he =>
        rw [mul_max_of_nonneg _ _ (h.pos i).le, mul_zero,
          ← h.relative (i := i) (by omega)]
        refine max_le (sum_le_sum fun j _ => ?_) (sum_nonneg fun j _ => hn j)
        by_cases f : a.f i j = 0
        · simp [f]
        have := (h.edge i j f).2.1
        rw [if_pos (show a.level j = k+1 by omega)]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (h.nn i j)
      next => exact sum_nonneg fun j _ => hn j
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      by_cases hj : a.level j = k+1 <;> simp [hj]

lemma Good.lever_base (h : a.Good) (hb : a.level b = 1)
    (hr : ∀ j, a.level j = 1 → a.x j ≤ a.x b) :
    a.lever 2 (a.x b - 1/2) + 1/2 ≤ a.load b * (1/2-a.x b) := by
  let z := a.x b - 1/2
  have e := h.lever_contact 0 z
  have he : a.lever 2 z ≤ ∑ i, a.f i b * (a.p i b-z) := by
    refine e.trans ?_
    rw [sum_eq_single b]
    · rw [if_pos hb]
      exact le_of_eq (sum_congr rfl (fun i _ => by
        by_cases hn : a.f i b = 0
        · simp [hn]
        rw [max_eq_left (sub_nonneg.mpr (show z ≤ a.p i b from (h.edge i b hn).2.2.2.1))]))
    · intro j _ ne
      split
      next hj =>
        apply sum_eq_zero
        intro i _
        by_cases hn : a.f i j = 0
        · simp [hn]
        have hs := h.sep j b ne (by omega) (by omega)
        rw [abs_of_nonpos (sub_nonpos.mpr (hr j hj))] at hs
        have le : a.p i j ≤ z := by dsimp [z]; linarith [(h.edge i j hn).2.2.2.2]
        rw [max_eq_right (sub_nonpos.mpr le),mul_zero]
      next => rfl
    · simp
  rw [Good.input_relative] at he
  dsimp only [z] at he
  linarith [h.floor b hb]

end BlockStack.Layout

namespace BlockStack

variable {N : ℕ} {a : Layout N} {i j b : Fin N} {hN : 0 < N}

namespace Layout

lemma Good.lever_shift (h : a.Good) (k : ℕ) {z t : ℝ} (e : z ≤ t) :
    a.lever (k+1) z ≤ a.lever (k+1) t +
      ((univ.filter fun i => k < a.level i).card : ℝ) * (t-z) := by
  rw [← h.mass_at, sum_mul]
  unfold lever
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases he : a.level i = k+1
  · rw [if_pos he, if_pos he, if_pos he, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (h.pos i).le
    exact max_le (by linarith [le_max_left (a.pivot i-t) 0])
      (add_nonneg (le_max_right _ _) (sub_nonneg.mpr e))
  simp [he]

lemma Good.budget (h : a.Good) (hb : a.level b = 1)
    (hr : ∀ j, a.level j = 1 → a.x j ≤ a.x b)
    {z m : ℝ} (hz : z ≤ a.x b - 1/2) (hm : a.load b ≤ m)
    (hm' : ((univ.filter fun i => 1 < a.level i).card : ℝ) ≤ m) :
    m*z + 1/2 + a.lever 2 z ≤ 0 := by
  have hn := (h.pivot_mem b).1.trans
    (div_nonpos_of_nonpos_of_nonneg (h.floor b hb) (h.pos b).le)
  linarith [h.lever_base hb hr,h.lever_shift 1 hz,
    mul_le_mul_of_nonneg_right hm (show 0 ≤ 1/2-a.x b by linarith),
    mul_le_mul_of_nonneg_right hm' (sub_nonneg.mpr hz)]

lemma Good.peak (h : a.Good) (hi : 0 < a.level i)
    (hr : ∀ j, a.level j = a.level i → a.x j ≤ a.x i) :
    ∀ j, a.level j = a.level i → a.pivot j ≤ a.pivot i := by
  intro j hj
  exact le_of_not_gt fun he => (hr j hj).not_gt ((h.right_iff hi hj.symm).mp he)

end Layout

end BlockStack

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j b : Fin N}

lemma Good.base_budget (h : a.Good) (hb : a.level b = 2)
    (many : ¬ ∃! k, a.level k = 1) :
    (a.stock 2 : ℝ) ≤ (N:ℝ)-2 ∧
    ((N:ℝ)-1)*(a.pivot b-1) + 1/2 + a.lever 2 (a.pivot b-1) ≤ 0 := by
  obtain ⟨u,hu,hr⟩ := h.base_right (i := b) (by omega)
  have ex : ∃ v, a.level v = 1 ∧ v ≠ u := by
    by_contra hn
    exact many ⟨u,hu,fun j hj => by_contra fun ne => hn ⟨j,hj,ne⟩⟩
  obtain ⟨v,hv,ne⟩ := ex
  have two := stock_two (hv.trans hu.symm) ne
  rw [hu] at two
  have sz : a.stock 1 ≤ N := by
    unfold stock
    simpa using card_le_univ (univ.filter fun i => 1 ≤ a.level i)
  have cap : (a.stock 2 : ℝ)+2 ≤ (N:ℝ) := by
    exact_mod_cast (show a.stock 2 + 2 ≤ N from two.trans sz)
  refine ⟨by linarith,h.budget hu hr (by linarith [h.pivot_two hr hb])
    (h.other_load hu hv ne) ?_⟩
  change (a.stock 2 : ℝ) ≤ (N:ℝ)-1
  linarith

end BlockStack.Layout

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j : Fin N} {k : ℕ} {z : ℝ}

def countRow (a : Layout N) (k : ℕ) : ℕ := (univ.filter fun i => a.level i = k).card

lemma count_stock (a : Layout N) (k : ℕ) :
    a.countRow k + a.stock (k+1) = a.stock k := by
  let S := univ.filter fun i => k ≤ a.level i
  have e : (S.filter fun i => a.level i = k) = univ.filter fun i => a.level i = k := by
    ext i
    simp only [S,mem_filter,mem_univ,true_and]
    omega
  have l : (S.filter fun i => a.level i ≠ k) = univ.filter fun i => k+1 ≤ a.level i := by
    ext i
    simp only [S,mem_filter,mem_univ,true_and]
    omega
  rw [countRow,stock,← e,← l]
  exact card_filter_add_card_filter_not (s := S) (fun i => a.level i = k)

end BlockStack.Layout

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i : Fin N} {k : ℕ}

lemma Good.lever_one (h : a.Good) (hi : a.level i = k) (z : ℝ) :
    a.load i * (a.pivot i-z) ≤ a.lever k z := by
  refine le_trans (mul_le_mul_of_nonneg_left (le_max_left _ 0) (h.pos i).le) ?_
  unfold lever
  refine le_trans (b := if a.level i = k then a.load i * max (a.pivot i-z) 0 else 0)
    (by rw [if_pos hi]) ?_
  apply single_le_sum (f := fun j => if a.level j = k then
    a.load j * max (a.pivot j-z) 0 else 0) _ (mem_univ i)
  intro j _
  split
  · exact mul_nonneg (h.pos _).le (le_max_right _ _)
  exact le_rfl

end BlockStack.Layout

namespace BlockStack.Layout

variable {N k : ℕ} {a : Layout N} {i j b : Fin N} {z t : ℝ}

/-- Positive moment arriving at one block from above, about z. -/
noncomputable def incident (a : Layout N) (j : Fin N) (z : ℝ) :=
  ∑ i, a.f i j * max (a.p i j-z) 0

noncomputable def hinge (a : Layout N) (j : Fin N) (z : ℝ) :=
  a.load j * max (a.pivot j-z) 0

lemma Good.hinge_nn (h : a.Good) (i : Fin N) (z : ℝ) :
    0 ≤ a.hinge i z := mul_nonneg (h.pos i).le (le_max_right _ _)

lemma Good.incident_left (h : a.Good) (lo : a.x j+1/2 ≤ z) :
    a.incident j z = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases zero : a.f i j = 0
  · rw [zero,zero_mul]
  have hi := (h.edge i j zero).2.2.2.2
  rw [max_eq_right (by linarith : a.p i j-z ≤ 0),mul_zero]

lemma Good.incident_right (h : a.Good) (hi : z ≤ a.x j-1/2) :
    a.incident j z = a.load j*(a.pivot j-z)-(a.x j-z) := by
  trans ∑ i, a.f i j*(a.p i j-z)
  · apply sum_congr rfl
    intro i _
    by_cases zero : a.f i j = 0
    · rw [zero,zero_mul,zero_mul]
    have low := (h.edge i j zero).2.2.2.1
    rw [max_eq_left (by linarith : 0 ≤ a.p i j-z)]
  rw [Good.input_relative,← h.pivot_mul]
  ring

lemma Good.incident_at (h : a.Good) (ht : 0 ≤ t) (ht' : t ≤ 1) (eq : a.x j+1/2 = z+t) :
    a.incident j z ≤ t*(a.hinge j (z-1+t)-1/2) := by
  trans t*∑ i, a.f i j*(a.p i j-(z-1+t))
  · rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_left_comm t]
    by_cases zero : a.f i j = 0
    · rw [zero,zero_mul,zero_mul]
    obtain ⟨_,_,_,lo,hi⟩ := h.edge i j zero
    apply mul_le_mul_of_nonneg_left _ (h.nn i j)
    apply max_le
    · linarith only [mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ z+t-a.p i j by linarith)]
    exact mul_nonneg ht (by linarith)
  rw [Good.input_relative,← h.pivot_mul]
  have hit := mul_le_mul_of_nonneg_left (le_max_left (a.pivot j-(z-1+t)) 0) (h.pos j).le
  apply mul_le_mul_of_nonneg_left _ ht
  unfold hinge
  linarith

lemma Good.incident_first (h : a.Good) (lo : z < a.x j+1/2)
    (tdef : t = min 1 (a.x j+1/2-z)) :
    a.incident j z ≤ t*(a.hinge j (z-1+t)-1/2) := by
  rcases le_total 1 (a.x j+1/2-z) with left|right
  · rw [min_eq_left left] at tdef
    subst t
    rw [sub_add_cancel,one_mul,h.incident_right (by linarith)]
    unfold hinge
    linarith only [left,mul_le_mul_of_nonneg_left (le_max_left (a.pivot j-z) 0) (h.pos j).le]
  rw [min_eq_right right] at tdef
  exact h.incident_at (by linarith) (by linarith) (by linarith)

lemma Good.incident_later (h : a.Good) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (lo : z+t+1/2 ≤ a.x j) :
    a.incident j z + (t+1/2) ≤ t*a.hinge j (z-1+t)+(1-t)*a.hinge j (z+t) := by
  rw [h.incident_right (by linarith)]
  unfold hinge
  linarith only [lo,
    mul_le_mul_of_nonneg_left (le_max_left (a.pivot j-(z-1+t)) 0)
      (mul_nonneg ht (h.pos j).le),
    mul_le_mul_of_nonneg_left (le_max_left (a.pivot j-(z+t)) 0)
      (mul_nonneg (sub_nonneg.mpr ht') (h.pos j).le)]

end BlockStack.Layout

namespace BlockStack.Layout

variable {N k : ℕ} {a : Layout N} {i j b : Fin N} {z t : ℝ}

lemma Good.active_seam (h : a.Good) (hk : 0 < k)
    (some : ∃ b, a.level b = k ∧ z < a.x b+1/2) :
    ∃ b t, a.level b = k ∧ 0 ≤ t ∧ t ≤ 1 ∧
      a.incident b z ≤ t*(a.hinge b (z-1+t)-1/2) ∧
      ∀ j, a.level j = k → j ≠ b → a.x j+1/2 ≤ z ∨ z+t+1/2 ≤ a.x j := by
  let S := univ.filter (fun b => a.level b = k ∧ z < a.x b+1/2)
  obtain ⟨i,hi⟩ := some
  obtain ⟨b,hb,minb⟩ := exists_min_image S a.x ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨eq,hz⟩ := (mem_filter.mp hb).2
  let t := min 1 (a.x b+1/2-z)
  refine ⟨b,t,eq,le_min zero_le_one (by linarith),min_le_left _ _,
    h.incident_first hz rfl,?_⟩
  intro j hj ne
  rcases le_or_gt (a.x j+1/2) z with lo|lo
  · exact Or.inl lo
  right
  have cmp := minb j (mem_filter.mpr ⟨mem_univ _,hj,lo⟩)
  have f := h.sep _ _ ne (by omega) (hj.trans eq.symm)
  rw [abs_of_nonneg (sub_nonneg.mpr cmp)] at f
  linarith only [f,show t ≤ a.x b+1/2-z from min_le_right _ _]

/-- At each cut, a line can meet at most one block interior. All blocks
beyond that one pay at least another t+1/2 together. -/
theorem Good.lever_lift (h : a.Good) (hk : 0 < k) (z : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ a.lever (k+1) z ≤
      t*(a.lever k (z-1+t)-1/2)+max 0 ((1-t)*a.lever k (z+t)-t-1/2) := by
  let S := univ.filter fun j => a.level j=k
  have up : a.lever (k+1) z ≤ ∑ j ∈ S, a.incident j z := by
    unfold S
    rw [sum_filter]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact h.lever_contact m z
  have defn (w : ℝ) : a.lever k w = ∑ j ∈ S, a.hinge j w := (sum_filter ..).symm
  by_cases some : ∃ b, a.level b=k ∧ z < a.x b+1/2
  · obtain ⟨b,t,eq,ht,ht',atb,after⟩ := h.active_seam hk some
    refine ⟨t,ht,ht',up.trans ?_⟩
    have mem : b ∈ S := mem_filter.mpr ⟨mem_univ _,eq⟩
    rw [defn,defn,← add_sum_erase _ _ mem,← add_sum_erase _ (fun j => a.hinge j (z-1+t)) mem,
      ← add_sum_erase _ (fun j => a.hinge j (z+t)) mem]
    have low (j : Fin N) (hj : j ∈ S.erase b) :=
      after j (mem_filter.mp (mem_of_mem_erase hj)).2 (ne_of_mem_erase hj)
    by_cases east : ∃ i ∈ S.erase b, z+t+1/2 ≤ a.x i
    · obtain ⟨i,mi,ie⟩ := east
      have pay : (∑ j ∈ S.erase b, (a.incident j z + (if j=i then t+1/2 else 0))) ≤
          ∑ j ∈ S.erase b, (t*a.hinge j (z-1+t)+(1-t)*a.hinge j (z+t)) := by
        apply sum_le_sum
        intro j hj
        by_cases e : j=i
        · subst j
          rw [if_pos rfl]
          exact h.incident_later ht ht' ie
        rw [if_neg e,add_zero]
        rcases low j hj with l|r
        · rw [h.incident_left l]
          exact add_nonneg (mul_nonneg ht (h.hinge_nn _ _))
            (mul_nonneg (sub_nonneg.mpr ht') (h.hinge_nn _ _))
        linarith only [h.incident_later ht ht' r,ht]
      rw [sum_add_distrib,sum_ite_eq' _ i,if_pos mi,sum_add_distrib,← mul_sum,← mul_sum] at pay
      apply le_trans _ (add_le_add le_rfl (le_max_right _ _))
      linarith only [atb,pay,mul_nonneg (sub_nonneg.mpr ht') (h.hinge_nn b (z+t))]
    have zero : ∑ j ∈ S.erase b, a.incident j z = 0 := by
      exact sum_eq_zero fun j hj => h.incident_left ((low j hj).resolve_right
        (fun e => east ⟨j,hj,e⟩))
    apply le_trans _ (add_le_add le_rfl (le_max_left _ _))
    linarith only [atb,zero,mul_nonneg ht (sum_nonneg
      (s := S.erase b) (fun j _ => h.hinge_nn j (z-1+t)))]
  refine ⟨0,le_rfl,zero_le_one,up.trans ?_⟩
  have zero : ∑ j ∈ S, a.incident j z = 0 := sum_eq_zero fun j hj =>
    h.incident_left (le_of_not_gt (fun e => some ⟨j,(mem_filter.mp hj).2,e⟩))
  rw [zero,zero_mul,zero_add]
  exact le_max_left _ _

end BlockStack.Layout

namespace BlockStack.Layout

variable {N k : ℕ} {a : Layout N} {i j b : Fin N} {x y z t : ℝ}

lemma Good.lever_segment (h : a.Good) (k : ℕ) (ht : 0 ≤ t) (ht' : t ≤ 1) (x y : ℝ) :
    a.lever k ((1-t)*x+t*y) ≤ (1-t)*a.lever k x + t*a.lever k y := by
  unfold lever
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  split
  next =>
    rw [mul_left_comm (1-t),mul_left_comm t,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (h.pos _).le
    apply max_le
    · linarith only [
        mul_le_mul_of_nonneg_left (le_max_left (a.pivot j-x) 0) (sub_nonneg.mpr ht'),
        mul_le_mul_of_nonneg_left (le_max_left (a.pivot j-y) 0) ht]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (le_max_right _ _))
      (mul_nonneg ht (le_max_right _ _))
  next => simp

lemma Good.lever_away (h : a.Good) (k : ℕ) (le : x ≤ y) :
    a.lever k y ≤ a.lever k x := by
  apply sum_le_sum
  intro i _
  split
  · exact mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) (h.pos _).le
  exact le_rfl

lemma Good.lever_near (h : a.Good) (hk : 0 < k) (le : x ≤ y) :
    a.lever k x ≤ a.lever k y + (a.stock k:ℝ)*(y-x) := by
  unfold lever
  rw [← h.row_load hk,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split
  · rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (h.pos _).le
    exact max_le (by linarith only [le_max_left (a.pivot i-y) 0])
      (add_nonneg (le_max_right _ _) (sub_nonneg.mpr le))
  simp

lemma Good.lever_end (_h : a.Good) (k : ℕ) (x : ℝ)
    (bound : ∀ i, a.level i = k → a.pivot i ≤ x) : a.lever k x = 0 := by
  apply sum_eq_zero
  intro i _
  split
  next hi => rw [max_eq_right (sub_nonpos.mpr (bound i hi)),mul_zero]
  exact rfl

lemma Good.lever_fades (h : a.Good) (k : ℕ) (le : x ≤ y) :
    a.lever k y ≤ max 0 (a.lever k x + x-y) := by
  by_cases some : ∃ i, a.level i = k ∧ y < a.pivot i
  · obtain ⟨i,hi,hy⟩ := some
    have d : a.lever k y + (y-x) ≤ a.lever k x := by
      have add : y-x = ∑ j : Fin N, if j=i then y-x else 0 := by simp
      unfold lever
      rw [add,← sum_add_distrib]
      apply sum_le_sum
      intro j _
      by_cases ji : j=i
      · subst j
        rw [if_pos hi,if_pos hi,if_pos rfl,max_eq_left (sub_nonneg.mpr hy.le),
          max_eq_left (sub_nonneg.mpr (le.trans hy.le))]
        linarith only [mul_le_mul_of_nonneg_right (h.load_one i) (sub_nonneg.mpr le)]
      rw [if_neg ji,add_zero]
      split
      · exact mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) (h.pos _).le
      exact le_rfl
    exact le_trans (by linarith : a.lever k y ≤ a.lever k x+x-y) (le_max_right _ _)
  rw [h.lever_end k y (fun i hi => le_of_not_gt fun e => some ⟨i,hi,e⟩)]
  exact le_max_left _ _

end BlockStack.Layout

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j b : Fin N} {r m : ℝ}

lemma Good.hinge_start (h : a.Good) (hm : 0 < m)
    (size : (a.stock 2:ℝ) ≤ m) (cost : m*(r-1)+1/2+a.lever 2 (r-1) ≤ 0)
    (end0 : a.lever 2 r = 0) (z : ℝ) :
    ∃ w, 0 ≤ w ∧ w ≤ (a.stock 2:ℝ) ∧
      m*a.lever 2 z ≤ w*(m*(1-z)-1/2-w) := by
  let L := a.lever 2 (r-1)
  let W := (a.stock 2:ℝ)
  have LW : L ≤ W := by
    have e := h.lever_near (k:=2) (by decide) (by linarith : r-1 ≤ r)
    rw [end0] at e
    unfold L W
    linarith
  have P : 0 ≤ L := h.lever_nn _ _
  have W0 : 0 ≤ W := by unfold W; positivity
  rcases le_total r z with far|notfar
  · have e := h.lever_away 2 far
    rw [end0] at e
    exact ⟨0,le_rfl,W0,by rw [zero_mul]; exact mul_nonpos_of_nonneg_of_nonpos hm.le e⟩
  rcases le_total (r-1) z with mid|west
  · have seg := h.lever_segment 2 (t:=z-r+1) (by linarith) (by linarith) (r-1) r
    rw [show (1-(z-r+1))*(r-1)+(z-r+1)*r=z by ring,end0] at seg
    refine ⟨L,P,LW,?_⟩
    change a.lever 2 z ≤ (1-(z-r+1))*L+(z-r+1)*0 at seg
    change m*(r-1)+1/2+L ≤ 0 at cost
    linarith only [mul_le_mul_of_nonneg_left seg hm.le,mul_le_mul_of_nonneg_right cost P]
  refine ⟨W,W0,le_rfl,?_⟩
  have step : a.lever 2 z ≤ L+W*(r-1-z) := h.lever_near (by decide) west
  change W ≤ m at size
  change m*(r-1)+1/2+L ≤ 0 at cost
  linarith only [mul_le_mul_of_nonneg_left step hm.le,
    mul_le_mul_of_nonneg_right cost W0,mul_le_mul_of_nonneg_right LW (sub_nonneg.mpr size)]

/-- A common quadratic envelope for the entire second layer. The weight
w is allowed to be real and depends on the cut position. -/
theorem Good.lever_start (h : a.Good) (hi : a.level i = 2)
    (many : ¬∃! j, a.level j=1) (z : ℝ) :
    ∃ w, 0 ≤ w ∧ w ≤ (a.stock 2:ℝ) ∧
      ((N:ℝ)-1)*a.lever 2 z ≤ w*(((N:ℝ)-1)*(1-z)-1/2-w) := by
  let S := univ.filter fun j => a.level j=2
  obtain ⟨b,hb,hr⟩ := exists_max_image S a.pivot ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨size,cost⟩ := h.base_budget (mem_filter.mp hb).2 many
  have p := Nat.cast_nonneg (α:=ℝ) (a.stock 2)
  exact h.hinge_start (by linarith : 0 < (N:ℝ)-1) (by linarith) cost
    (h.lever_end 2 _ fun j hj => hr _ (mem_filter.mpr ⟨mem_univ _,hj⟩)) z

end BlockStack.Layout

namespace BlockStack.Moment

variable {A B C D i d z P Q R s : ℝ}

def quadTest (P Q R z : ℕ) : Bool :=
  decide (P ≤ z ∧ R ≤ z ∧ (Q-2*z)^2 ≤ 4*(z-P)*(z-R))

lemma quad_real (p : P ≤ z) (r : R ≤ z)
    (test : Q ≤ 2*z ∨ (Q-2*z)^2 ≤ 4*(z-P)*(z-R)) (hs : 0 ≤ s) (ht : s ≤ 1) :
    (1-s)^2*P + s*(1-s)*Q + s^2*R ≤ z := by
  let L := (1-s)^2*(z-P)
  let H := s^2*(z-R)
  let J := s*(1-s)*(Q-2*z)
  have L0 : 0 ≤ L := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr p)
  have H0 : 0 ≤ H := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr r)
  have pay : J ≤ L+H := by
    rcases test with low|sq
    · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs (sub_nonneg.mpr ht))
        (sub_nonpos.mpr low)).trans (add_nonneg L0 H0)
    have cmp : J^2 ≤ 4*L*H := by
      unfold J L H
      linarith only [mul_le_mul_of_nonneg_left sq (sq_nonneg (s*(1-s)))]
    nlinarith only [cmp,sq_nonneg (L-H),add_nonneg L0 H0]
  unfold J L H at pay
  linarith only [pay]

lemma quad_ok {P Q R z : ℕ} (test : quadTest P Q R z = true) (hs : 0 ≤ s) (ht : s ≤ 1) :
    (1-s)^2*P+s*(1-s)*Q+s^2*R ≤ (z:ℝ) := by
  simp only [quadTest,decide_eq_true_eq] at test
  obtain ⟨p,r,t⟩ := test
  apply quad_real (by exact_mod_cast p) (by exact_mod_cast r) _ hs ht
  rcases le_total Q (2*z) with low|high
  · exact Or.inl (by exact_mod_cast low)
  right
  have q : (((Q-2*z)^2 : ℕ):ℝ) ≤ ((4*(z-P)*(z-R):ℕ):ℝ) := by exact_mod_cast t
  push_cast [Nat.cast_sub high,Nat.cast_sub p,Nat.cast_sub r] at q
  exact q

def mixTest (d i A B C D z : ℕ) : Bool :=
  quadTest (i*A+(d-i)*C)
    ((i+1)*A+i*B+(d-(i+1))*C+(d-i)*D)
    ((i+1)*B+(d-(i+1))*D) z

lemma mix_ok {d i A B C D z : ℕ} (lt : i < d)
    (test : mixTest d i A B C D z = true) (hs : 0 ≤ s) (ht : s ≤ 1) :
    (i+s)*((1-s)*A+s*B)+((d:ℝ)-i-s)*((1-s)*C+s*D) ≤ (z:ℝ) := by
  have q := quad_ok test hs ht
  push_cast [Nat.cast_sub (show i+1 ≤ d from lt),Nat.cast_sub lt.le] at q
  linarith only [q]

end BlockStack.Moment

namespace BlockStack.Moment

variable {d i L A B C D z : ℕ} {u w s t : ℝ}

def window (d i L A B C D z : ℕ) : Bool :=
  mixTest d i (2*A) (2*B) L L (d*(2*z+L)) &&
  mixTest d i (2*A) (2*B) (2*C+3*L) (2*D+3*L) (d*(2*z+4*L))

lemma window_ok (lt : i < d) 
    (test : window d i L A B C D z = true)
    (hs : 0 ≤ s) (ht : s ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (link : d*t = (i:ℝ)+s)
    (lo : L*u ≤ (1-s)*A+s*B) (hi : L*w ≤ (1-s)*C+s*D) :
    L*(t*(u-1/2)+max 0 ((1-t)*w-t-1/2)) ≤ (z:ℝ) := by
  obtain ⟨m,n⟩ := Bool.and_eq_true _ _ |>.mp test
  have b1 := mix_ok lt m hs ht
  have b2 := mix_ok lt n hs ht
  push_cast at b1 b2
  have d0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have pay := mul_le_mul_of_nonneg_left lo (mul_nonneg d0.le t0)
  have pay' := mul_le_mul_of_nonneg_left hi (mul_nonneg d0.le (sub_nonneg.mpr t1))
  have eq : (i:ℝ) = d*t-s := by linarith
  rw [eq] at b1 b2
  apply le_of_mul_le_mul_left _ d0
  rcases le_total ((1-t)*w-t-1/2) 0 with l|r
  · rw [max_eq_left l]
    linarith only [b1,pay]
  rw [max_eq_right r]
  linarith only [b2,pay,pay']

/-- Split the closed unit interval into d subintervals, allowing t = 1. -/
lemma piece (hd : 0 < d) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    ∃ i : ℕ, i < d ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ d*t = (i:ℝ)+s := by
  have aux (n : ℕ) (hn : 0 < n) (le : d*t ≤ (n:ℝ)) :
      ∃ i : ℕ, i < n ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ d*t = (i:ℝ)+s := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [Nat.cast_succ] at le
      rcases le_or_gt (n:ℝ) (d*t) with low|low
      · exact ⟨n,Nat.lt_succ_self _,_,sub_nonneg.mpr low,by linarith, by ring⟩
      have np : 0 < n := by
        by_contra e
        have : n=0 := by omega
        subst n
        simp at low
        exact (not_lt_of_ge (by positivity)) low
      obtain ⟨i,ii,r⟩ := ih np low.le
      exact ⟨i,by omega,r⟩
  exact aux d hd (mul_le_of_le_one_right (Nat.cast_nonneg _) t1)

end BlockStack.Moment

namespace BlockStack.Moment

/-- All position and moment samples use the same integer denominator.
d is the number of grid intervals in a unit block. -/
structure Net where
  d : ℕ
  s : ℕ
  p : ℕ
  last : ℕ
  val : ℕ → ℕ → ℕ
  via : ℕ → ℕ → ℕ

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => every f n && f n

lemma every_ok {n : ℕ} {f : ℕ → Bool} (q : every f n = true) {i : ℕ} (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at q
    rcases (show i=n ∨ i<n by omega) with rfl|e
    · exact q.2
    exact ih q.1 e

def reserve (n y : ℕ) := n-2-y-min y 2

namespace Net

variable {N y i j : ℕ} {a : Layout N}

def unit (g : Net) := g.d*g.s

noncomputable def axis (g : Net) (j : ℕ) : ℝ :=
  ((j:ℝ)*g.s-g.p-g.unit)/g.unit

noncomputable def cut (g : Net) (j : ℕ) : ℝ :=
  ((j:ℝ)*g.s-g.p)/g.unit

def box (g : Net) (a : Layout N) (y : ℕ) : Prop :=
  ∀ j ≤ g.last, (g.unit:ℝ)*a.lever (y+2) (g.cut j) ≤ g.val y j

def first (g : Net) (n j : ℕ) : Bool :=
  let m := n-1
  decide ((2*m*(g.unit+g.p)-(2*m*j*g.s+g.unit))^2 ≤ 16*m*g.unit*g.val 0 j)

def ext (g : Net) (n y i : ℕ) : ℕ :=
  if i < g.d then g.val y 0 + (g.d-i)*g.s*reserve n y
  else g.val y (min (i-g.d) g.last)

def raw (g : Net) (n y j i : ℕ) : Bool :=
  window g.d i g.unit
    (g.ext n y (j+i)) (g.ext n y (j+i+1))
    (g.ext n y (j+g.d+i)) (g.ext n y (j+g.d+i+1))
    (g.val (y+1) j)

/-- Each bound can be certified at a different grid point, followed by
one use of monotonicity of the available mass. -/
def cell (g : Net) (n y j : ℕ) : Bool :=
  let k := g.via (y+1) j
  decide (k ≤ g.last ∧ g.val (y+1) k + reserve n (y+1)*(k-j)*g.s ≤
      g.val (y+1) j + (j-k)*g.s) &&
    every (g.raw n y k) g.d

def safe (g : Net) (y : ℕ) : Bool := decide (2*g.val y g.last ≤ g.unit)

def test (g : Net) (n : ℕ) : Bool :=
  decide (0 < g.unit) && every (g.first n) (g.last+1) && g.safe 0 &&
    every (fun y => g.safe (y+1) && every (g.cell n y) (g.last+1)) (n-5)

lemma width {g : Net} (pos : 0 < (g.unit:ℝ)) : 0 < g.d ∧ 0 < g.s := by
  have p : 0 < g.d*g.s := by exact_mod_cast pos
  exact ⟨Nat.pos_of_mul_pos_right p,Nat.pos_of_mul_pos_left p⟩

end Net
end BlockStack.Moment

namespace BlockStack.Moment.Net

variable {N y i j : ℕ} {a : Layout N} {g : Net} {t u : ℝ}

lemma unit_real (g : Net) : (g.unit:ℝ) = g.d*(g.s:ℝ) := by simp [unit]

lemma cut_le (g : Net) (le : i ≤ j) : g.cut i ≤ g.cut j := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sub_le_sub_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast le) (Nat.cast_nonneg _)) _

lemma cut_gap (pos : 0 < (g.unit:ℝ)) (le : i ≤ j) :
    (g.unit:ℝ)*(g.cut j - g.cut i) = ((j-i:ℕ):ℝ)*g.s := by
  unfold cut
  rw [Nat.cast_sub le]
  field_simp
  ring

lemma axis_gap (pos : 0 < (g.unit:ℝ)) (le : i ≤ g.d) :
    (g.unit:ℝ)*(g.cut 0 - g.axis i) = ((g.d-i:ℕ):ℝ)*g.s := by
  unfold axis cut
  rw [Nat.cast_sub le]
  push_cast
  field_simp
  linarith [g.unit_real]

lemma axis_cut (g : Net) (le : g.d ≤ i) : g.axis i = g.cut (i-g.d) := by
  unfold axis cut
  rw [Nat.cast_sub le,g.unit_real]
  ring

lemma blend_axes (pos : 0 < (g.unit:ℝ)) (link : g.d*t = (i:ℝ)+u) (j : ℕ) :
    (1-u)*g.axis (j+i) + u*g.axis (j+i+1) = g.cut j - 1 + t := by
  unfold axis cut
  push_cast
  field_simp
  linarith only [congrArg (· * (g.s:ℝ)) link,congrArg (· * t) g.unit_real]

lemma other_axes (pos : 0 < (g.unit:ℝ)) (link : g.d*t = (i:ℝ)+u) (j : ℕ) :
    (1-u)*g.axis (j+g.d+i) + u*g.axis (j+g.d+i+1) = g.cut j + t := by
  rw [blend_axes pos link (j+g.d)]
  unfold cut
  push_cast
  field_simp
  linarith [g.unit_real]

lemma box.sample (b : g.box a y) (h : a.Good) (pos : 0 < (g.unit:ℝ))
    (cap : a.stock (y+2) ≤ reserve N y) (i : ℕ) :
    (g.unit:ℝ)*a.lever (y+2) (g.axis i) ≤ g.ext N y i := by
  unfold ext
  split
  next small =>
    have gap := axis_gap pos small.le
    have le : g.axis i ≤ g.cut 0 := by
      have u : 0 ≤ (g.unit:ℝ)*(g.cut 0 - g.axis i) := by rw [gap]; positivity
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right u pos)
    have t := h.lever_near (k:=y+2) (by omega) le
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
    apply (mul_le_mul_of_nonneg_left t pos.le).trans
    rw [mul_add,mul_left_comm _ (a.stock (y+2):ℝ),gap]
    apply add_le_add (b 0 (Nat.zero_le _))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr cap) (by positivity)
  next large =>
    rw [g.axis_cut (le_of_not_gt large)]
    let j := min (i-g.d) g.last
    have e := h.lever_away (y+2) (g.cut_le (min_le_left (i-g.d) g.last))
    exact (mul_le_mul_of_nonneg_left e pos.le).trans (b j (min_le_right _ _))

end BlockStack.Moment.Net

namespace BlockStack.Moment.Net

variable {N y i j k : ℕ} {a : Layout N} {g : Net} {t u : ℝ}

lemma box.between (b : g.box a y) (h : a.Good) (pos : 0 < (g.unit:ℝ))
    (cap : a.stock (y+2) ≤ reserve N y) (i : ℕ) (u0 : 0 ≤ u) (u1 : u ≤ 1) :
    (g.unit:ℝ)*a.lever (y+2) ((1-u)*g.axis i+u*g.axis (i+1)) ≤
      (1-u)*g.ext N y i + u*g.ext N y (i+1) := by
  apply (mul_le_mul_of_nonneg_left (h.lever_segment (y+2) u0 u1 _ _) pos.le).trans
  rw [mul_add,mul_left_comm _ (1-u),mul_left_comm _ u]
  exact add_le_add (mul_le_mul_of_nonneg_left (b.sample h pos cap _) (by linarith))
    (mul_le_mul_of_nonneg_left (b.sample h pos cap _) u0)

lemma box.lift (b : g.box a y) (h : a.Good) (pos : 0 < (g.unit:ℝ))
    (cap : a.stock (y+2) ≤ reserve N y) (test : every (g.raw N y j) g.d = true) :
    (g.unit:ℝ)*a.lever (y+1+2) (g.cut j) ≤ g.val (y+1) j := by
  obtain ⟨t,t0,t1,le⟩ := h.lever_lift (k:=y+2) (by omega) (g.cut j)
  obtain ⟨i,lt,u,u0,u1,link⟩ := piece (width pos).1 t0 t1
  have lo := b.between h pos cap (j+i) u0 u1
  have hi := b.between h pos cap (j+g.d+i) u0 u1
  rw [blend_axes pos link j] at lo
  rw [other_axes pos link j] at hi
  have win := every_ok test lt
  unfold raw at win
  apply (mul_le_mul_of_nonneg_left le pos.le).trans
  exact window_ok lt win u0 u1 t0 t1 link lo hi

end BlockStack.Moment.Net

namespace BlockStack.Moment.Net

variable {N y i j k : ℕ} {a : Layout N} {g : Net} {t u : ℝ}

lemma box.step (b : g.box a y) (h : a.Good) (pos : 0 < (g.unit:ℝ))
    (cap : a.stock (y+2) ≤ reserve N y) (cap' : a.stock (y+1+2) ≤ reserve N (y+1))
    (cells : every (g.cell N y) (g.last+1) = true) : g.box a (y+1) := by
  intro j hj
  let k := g.via (y+1) j
  have cc := every_ok cells (Nat.lt_succ_iff.mpr hj)
  simp only [cell,Bool.and_eq_true,decide_eq_true_eq] at cc
  have up : (g.unit:ℝ)*a.lever (y+1+2) (g.cut k) ≤ g.val (y+1) k :=
    b.lift h pos cap cc.2
  have e : (g.val (y+1) k:ℝ)+(reserve N (y+1):ℝ)*((k-j:ℕ):ℝ)*g.s ≤
      (g.val (y+1) j:ℝ)+((j-k:ℕ):ℝ)*g.s := by exact_mod_cast cc.1.2
  rcases le_total j k with le|le
  · rw [Nat.sub_eq_zero_of_le le,Nat.cast_zero,zero_mul,add_zero] at e
    have d := h.lever_near (k:=y+1+2) (by omega) (g.cut_le le)
    apply (mul_le_mul_of_nonneg_left d pos.le).trans
    rw [mul_add,mul_left_comm _ (a.stock (y+1+2):ℝ),cut_gap pos le]
    apply le_trans _ e
    rw [mul_assoc]
    exact add_le_add up (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap') (by positivity))
  · rw [Nat.sub_eq_zero_of_le le,Nat.cast_zero,mul_zero,zero_mul,add_zero] at e
    have d := h.lever_fades (y+1+2) (g.cut_le le)
    rcases max_choice 0 (a.lever (y+1+2) (g.cut k)+g.cut k-g.cut j) with z|z
    · rw [z] at d
      exact (mul_nonpos_of_nonneg_of_nonpos pos.le d).trans (Nat.cast_nonneg _)
    · rw [z] at d
      apply (mul_le_mul_of_nonneg_left d pos.le).trans
      linarith only [up,e,cut_gap pos le]

end BlockStack.Moment.Net

namespace BlockStack.Moment.Net

variable {N y i j k : ℕ} {a : Layout N} {g : Net} {t u : ℝ}

lemma square_open {L m w U z b q : ℝ} (pos : 0 < L) (hm : 0 < m)
    (wp : 0 ≤ w) (op : m*b ≤ w*(m*(1-z)-1/2-w))
    (lim : 2*L*(m*(1-z)-1/2) ≤ q) (quad : q^2 ≤ 16*m*L*U) :
    L*b ≤ U := by
  apply le_of_mul_le_mul_left _ (show 0 < 16*m*L by positivity)
  have e := mul_le_mul_of_nonneg_left op (show 0 ≤ 16*L^2 by positivity)
  have f := mul_le_mul_of_nonneg_left lim (show 0 ≤ 8*L*w by positivity)
  linarith only [e,f,quad,sq_nonneg (q-4*L*w)]

lemma box.zero (h : a.Good) (pos : 0 < (g.unit:ℝ)) (size : 2 ≤ N)
    {r : Fin N} (hr : a.level r = 2) (many : ¬∃! j, a.level j=1)
    (check : every (g.first N) (g.last+1) = true) : g.box a 0 := by
  intro j hj
  have b := every_ok check (Nat.lt_succ_iff.mpr hj)
  simp only [first,decide_eq_true_eq] at b
  let m := N-1
  let q := 2*m*(g.unit+g.p)-(2*m*j*g.s+g.unit)
  have quad : (q:ℝ)^2 ≤ 16*(m:ℝ)*g.unit*g.val 0 j := by exact_mod_cast b
  have lim : 2*(g.unit:ℝ)*((m:ℝ)*(1-g.cut j)-1/2) ≤ q := by
    have e : 2*m*(g.unit+g.p) ≤ q+(2*m*j*g.s+g.unit) := by unfold q; omega
    have f : 2*(m:ℝ)*((g.unit:ℝ)+g.p) ≤ (q:ℝ)+(2*(m:ℝ)*j*g.s+g.unit) := by
      exact_mod_cast e
    unfold cut
    field_simp
    linarith only [f]
  obtain ⟨w,wp,_,op⟩ := h.lever_start hr many (g.cut j)
  have me : (m:ℝ) = (N:ℝ)-1 := by unfold m; rw [Nat.cast_sub (by omega),Nat.cast_one]
  rw [← me] at op
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by unfold m; omega)
  exact square_open pos hm wp op lim quad

end BlockStack.Moment.Net

namespace BlockStack.Moment

variable {N y : ℕ} {a : Layout N} {i : Fin N}

lemma supply (h : a.Good) (one : 2 ≤ a.countRow 1) (two : 2 ≤ a.countRow 2)
    (three : 2 ≤ a.countRow 3) (top : y+2 ≤ a.level i) :
    a.stock (y+2) ≤ reserve N y := by
  induction y with
  | zero =>
    have sm : a.stock 1 ≤ N := by
      unfold Layout.stock
      exact (card_filter_le _ _).trans (by simp)
    have c := a.count_stock 1
    norm_num [reserve] at c ⊢
    omega
  | succ y ih =>
    specialize ih (by omega)
    obtain ⟨j,hj⟩ := h.level_range i (y+1) (by omega)
    have plus := a.stock_falls j
    rw [hj] at plus
    have e := a.count_stock (y+2)
    have cases : y = 0 ∨ y = 1 ∨ 2 ≤ y := by omega
    unfold reserve at ih ⊢
    change a.stock (y+3) < a.stock (y+2) at plus
    change a.countRow (y+2) + a.stock (y+3) = _ at e
    change a.stock (y+3) ≤ N-2-(y+1)-min (y+1) 2
    rcases cases with rfl|rfl|lt
    · norm_num at ih e ⊢; omega
    · norm_num at ih e ⊢; omega
    rw [min_eq_right lt] at ih
    rw [min_eq_right (by omega : 2 ≤ y+1)]
    omega

lemma many_of_two (one : 2 ≤ a.countRow 1) : ¬∃! j, a.level j=1 := by
  rintro ⟨j,hj,only⟩
  have sm : a.countRow 1 ≤ 1 := by
    refine card_le_one.mpr ?_
    intro u hu v hv
    exact (only u (mem_filter.mp hu).2).trans (only v (mem_filter.mp hv).2).symm
  omega

lemma available (h : a.Good) (one : 2 ≤ a.countRow 1) (two : 2 ≤ a.countRow 2)
    (three : 2 ≤ a.countRow 3) (size : 6 ≤ N) (top : y+2 ≤ a.level i) : y ≤ N-5 := by
  have cap := supply h one two three top
  have atLeast : 0 < a.stock (y+2) := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,top⟩⟩
  unfold reserve at cap
  rcases le_total 2 y with le|le
  · rw [min_eq_right le] at cap; omega
  · rw [min_eq_left le] at cap; omega

end BlockStack.Moment

namespace BlockStack.Moment.Net

variable {N y i j k : ℕ} {a : Layout N} {g : Net} {t u : ℝ}

lemma box.finish (b : g.box a y) (h : a.Good) (pos : 0 < (g.unit:ℝ))
    {r : Fin N} (hr : a.level r = y+2) (sm : g.safe y = true) :
    a.x r + 1/2 ≤ g.cut g.last + 1 := by
  let z := g.cut g.last
  have one : a.load r * (a.pivot r-z) ≤ a.lever (y+2) z := by
    refine le_trans (mul_le_mul_of_nonneg_left (le_max_left _ 0) (h.pos r).le) ?_
    unfold Layout.lever
    refine le_trans (b := if a.level r = y+2 then a.load r * max (a.pivot r-z) 0 else 0)
      (by rw [if_pos hr]) ?_
    apply single_le_sum (f := fun j => if a.level j = y+2 then
      a.load j * max (a.pivot j-z) 0 else 0) _ (mem_univ r)
    intro j _
    split
    · exact mul_nonneg (h.pos _).le (le_max_right _ _)
    exact le_rfl
  have half : a.lever (y+2) z ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ pos
    apply (b _ le_rfl).trans
    simp only [safe,decide_eq_true_eq] at sm
    have d : 2*(g.val y g.last:ℝ) ≤ g.unit := by exact_mod_cast sm
    linarith
  apply (h.lowpoint r).trans
  change _ ≤ z + 1
  have pr := h.pos r
  field_simp
  linarith only [one,half]

theorem bound (test : g.test N = true) (h : a.Good) (size : 6 ≤ N)
    (one : 2 ≤ a.countRow 1) (two : 2 ≤ a.countRow 2)
    (three : 2 ≤ a.countRow 3) {r : Fin N} (top : 2 ≤ a.level r) :
    a.x r + 1/2 ≤ g.cut g.last + 1 := by
  simp only [Net.test,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨⟨p,op⟩,s⟩,e⟩ := test
  have pos : 0 < (g.unit:ℝ) := by exact_mod_cast p
  have loop (x : ℕ) (xt : x+2 ≤ a.level r) : g.box a x ∧ g.safe x = true := by
    induction x with
    | zero =>
      obtain ⟨j,hj⟩ := h.level_range r 1 (by omega)
      exact ⟨box.zero h pos (by omega) hj (many_of_two one) op,s⟩
    | succ x ih =>
      have lo : x+2 ≤ a.level r := by omega
      obtain ⟨b,_⟩ := ih lo
      have lim := available h one two three size xt
      have stepCheck := every_ok e (Nat.succ_le_iff.mp lim)
      rw [Bool.and_eq_true] at stepCheck
      exact ⟨b.step h pos (supply h one two three lo)
        (supply h one two three xt) stepCheck.2,stepCheck.1⟩
  have eq : a.level r = a.level r - 2 + 2 := by omega
  obtain ⟨b,sm⟩ := loop _ eq.ge
  exact b.finish h pos eq sm

end BlockStack.Moment.Net

namespace BlockStack.Diffusion
open Real

set_option maxHeartbeats 600000 in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/Erdos743.erdos_743.variants.bounded_degree.R1.H1.R2.H4.R1.H3.lean#L20-L112 (via LTS Wiki)
lemma hoeffding_bernoulli {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : ℝ) :
    p * exp ((1 - p) * a) + (1 - p) * exp (-p * a) ≤ exp (a ^ 2 / 8) := by
  by_cases h0 : p = 0
  · subst h0; simp only [zero_mul, zero_add, sub_zero, neg_zero, exp_zero, mul_one]
    exact Real.one_le_exp (by positivity)
  by_cases h1 : p = 1
  · subst h1; simp only [sub_self, zero_mul, exp_zero, mul_one, add_zero]
    exact Real.one_le_exp (by positivity)
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
  have hq_pos : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 h1)
  have hden_pos : ∀ x : ℝ, 0 < p * exp x + (1 - p) := fun x => by positivity
  let f (x : ℝ) : ℝ := x ^ 2 / 8 + p * x - log (p * exp x + (1 - p))
  let df (x : ℝ) : ℝ := x / 4 + p - (p * exp x) / (p * exp x + (1 - p))
  have hdf : ∀ x : ℝ, HasDerivAt f (df x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 8) (x / 4) x := by
      have h0 := (hasDerivAt_pow 2 x).div_const 8
      have heq : ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 8 = x / 4 := by norm_num; ring
      rwa [heq] at h0
    have h2 : HasDerivAt (fun t : ℝ => p * t) p x := by
      simpa using (hasDerivAt_id x).const_mul p
    have h3 : HasDerivAt (fun t : ℝ => p * exp t + (1 - p)) (p * exp x) x := by
      simpa using ((Real.hasDerivAt_exp x).const_mul p).add_const (1 - p)
    have h4 : HasDerivAt (fun t : ℝ => log (p * exp t + (1 - p)))
        ((p * exp x) / (p * exp x + (1 - p))) x :=
      h3.log (ne_of_gt (hden_pos x))
    exact (h1.add h2).sub h4
  have hddf : ∀ x : ℝ, HasDerivAt df
      (1 / 4 - (p * exp x * (1 - p)) / (p * exp x + (1 - p)) ^ 2) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => t / 4 + p) (1 / 4) x := by
      simpa using ((hasDerivAt_id x).div_const 4).add_const p
    have hnum : HasDerivAt (fun t : ℝ => p * exp t) (p * exp x) x :=
      (Real.hasDerivAt_exp x).const_mul p
    have hden : HasDerivAt (fun t : ℝ => p * exp t + (1 - p)) (p * exp x) x := by
      simpa using hnum.add_const (1 - p)
    have hq := hnum.div hden (ne_of_gt (hden_pos x))
    have hsimp : (p * exp x * (p * exp x + (1 - p)) - p * exp x * (p * exp x)) /
        (p * exp x + (1 - p)) ^ 2 = (p * exp x * (1 - p)) / (p * exp x + (1 - p)) ^ 2 := by
      ring
    rw [hsimp] at hq
    exact h1.sub hq
  have hdf_mono : Monotone df := by
    apply monotone_of_deriv_nonneg (fun x => (hddf x).differentiableAt)
    intro x
    rw [(hddf x).deriv]
    have hd := hden_pos x
    have hsq : 0 ≤ (p * exp x - (1 - p)) ^ 2 := sq_nonneg _
    have hle : p * exp x * (1 - p) / (p * exp x + (1 - p)) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hdf0 : df 0 = 0 := by
    dsimp only [df]; simp [exp_zero]
  have hf0 : f 0 = 0 := by
    dsimp only [f]; simp [exp_zero]
  have hf_nonneg : 0 ≤ f a := by
    rcases le_total 0 a with ha | ha
    · have hmono : MonotoneOn f (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact fun x _ => (hdf x).differentiableAt.continuousAt.continuousWithinAt
        · exact fun x _ => (hdf x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [(hdf x).deriv]
          have hx0 : (0 : ℝ) ≤ x := le_of_lt (by simpa using hx)
          rw [← hdf0]
          exact hdf_mono hx0
      simpa [hf0] using hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ha) ha
    · have hanti : AntitoneOn f (Set.Iic 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic 0)
        · exact fun x _ => (hdf x).differentiableAt.continuousAt.continuousWithinAt
        · exact fun x _ => (hdf x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [(hdf x).deriv]
          have hx0 : x ≤ (0 : ℝ) := le_of_lt (by simpa using hx)
          rw [← hdf0]
          exact hdf_mono hx0
      simpa [hf0] using hanti (Set.mem_Iic.mpr ha) (Set.mem_Iic.mpr le_rfl) ha
  have hlog : log (p * exp a + (1 - p)) ≤ a ^ 2 / 8 + p * a := by
    dsimp only [f] at hf_nonneg; linarith
  have hexp_le : p * exp a + (1 - p) ≤ exp (a ^ 2 / 8 + p * a) := by
    calc p * exp a + (1 - p) = exp (log (p * exp a + (1 - p))) := (exp_log (hden_pos a)).symm
      _ ≤ exp (a ^ 2 / 8 + p * a) := exp_le_exp.mpr hlog
  have hmul := mul_le_mul_of_nonneg_left hexp_le (le_of_lt (exp_pos (-p * a)))
  have hlhs : exp (-p * a) * (p * exp a + (1 - p)) =
      p * exp ((1 - p) * a) + (1 - p) * exp (-p * a) := by
    have : exp (-p * a) * exp a = exp ((1 - p) * a) := by rw [← exp_add]; ring_nf
    calc exp (-p * a) * (p * exp a + (1 - p))
        = p * (exp (-p * a) * exp a) + (1 - p) * exp (-p * a) := by ring
      _ = p * exp ((1 - p) * a) + (1 - p) * exp (-p * a) := by rw [this]
  have hrhs : exp (-p * a) * exp (a ^ 2 / 8 + p * a) = exp (a ^ 2 / 8) := by
    rw [← exp_add]; ring_nf
  linarith

end BlockStack.Diffusion

open Finset Real

namespace BlockStack.Layout

variable {N M : ℕ} {a : Layout N} {i : Fin N}

lemma Good.lever_budget (h : a.Good) (hi : a.level i = 2) (many : ¬∃! j, a.level j=1)
    (le : N ≤ M) (z : ℝ) :
    ∃ w, 0 ≤ w ∧ w ≤ (a.stock 2:ℝ) ∧
      ((M:ℝ)-1)*a.lever 2 z ≤ w*(((M:ℝ)-1)*(1-z)-1/2-w) := by
  let S := univ.filter fun j => a.level j=2
  obtain ⟨b,hb,hr⟩ := exists_max_image S a.pivot ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨size,cost⟩ := h.base_budget (mem_filter.mp hb).2 many
  have p := Nat.cast_nonneg (α:=ℝ) (a.stock 2)
  have f : (N:ℝ) ≤ M := by exact_mod_cast le
  have neg : a.pivot b - 1 ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (show 0 < (N:ℝ)-1 by linarith)
    linarith [h.lever_nn 2 (a.pivot b-1)]
  refine h.hinge_start (by linarith : 0 < (M:ℝ)-1) (by linarith) ?_
    (h.lever_end 2 _ fun j hj => hr _ (mem_filter.mpr ⟨mem_univ _,hj⟩)) z
  linarith only [cost,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr f) neg]

lemma Good.lever_exp_zero (h : a.Good) (hi : a.level i = 2)
    (many : ¬∃! j, a.level j=1) (z : ℝ) :
    a.lever 2 z ≤ ((N:ℝ)-1)/4 * exp (-2*z) := by
  obtain ⟨size,_⟩ := h.base_budget hi many
  have m : 0 < (N:ℝ)-1 := by linarith [Nat.cast_nonneg (α:=ℝ) (a.stock 2)]
  obtain ⟨w,wp,_,e⟩ := h.lever_start hi many z
  have s : 1-z ≤ exp (-z) := by linarith [add_one_le_exp (-z)]
  have l := mul_le_mul_of_nonneg_left s (mul_nonneg wp m.le)
  rw [show -2*z = -z + -z by ring,exp_add]
  apply le_of_mul_le_mul_left _ m
  linarith only [wp,e,l,sq_nonneg (2*w-((N:ℝ)-1)*exp (-z))]

lemma moment_step {t z q : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (q0 : 0 ≤ q) :
    t*(q*exp (z+2-2*t)-1/2)+max 0 ((1-t)*(q*exp (z-2*t))-t-1/2)
      ≤ q*exp (z+1/2) := by
  have e := Diffusion.hoeffding_bernoulli t0 t1 2
  rw [show (2:ℝ)^2/8 = 1/2 by norm_num] at e
  have d : 0 ≤ (1-t)*(q*exp (z-2*t)) :=
    mul_nonneg (sub_nonneg.mpr t1) (mul_nonneg q0 (exp_pos _).le)
  apply le_trans (b := t*(q*exp (z+2-2*t))+(1-t)*(q*exp (z-2*t)))
  · exact add_le_add (by linarith) (max_le d (by linarith))
  rw [show z+2-2*t = z+(1-t)*2 by ring,show z-2*t=z+(-t)*2 by ring,
    exp_add,exp_add,exp_add]
  linarith only [mul_le_mul_of_nonneg_left e (mul_nonneg q0 (exp_pos z).le)]

theorem Good.lever_exp (h : a.Good) (hi : a.level i = 2)
    (many : ¬∃! j, a.level j=1) (y : ℕ) (z : ℝ) :
    a.lever (y+2) z ≤ ((N:ℝ)-1)/4 * exp ((y:ℝ)/2-2*z) := by
  have m : 0 ≤ ((N:ℝ)-1)/4 := by
    linarith [(h.base_budget hi many).1,Nat.cast_nonneg (α:=ℝ) (a.stock 2)]
  induction y generalizing z with
  | zero => simpa [neg_mul] using h.lever_exp_zero hi many z
  | succ y ih =>
    obtain ⟨t,t0,t1,up⟩ := h.lever_lift (k:=y+2) (by omega) z
    apply up.trans
    have d := moment_step (z := (y:ℝ)/2-2*z) t0 t1 m
    rw [Nat.cast_succ,show ((y:ℝ)+1)/2-2*z=(y:ℝ)/2-2*z+1/2 by ring]
    apply le_trans _ d
    rw [show (y:ℝ)/2-2*z+2-2*t=(y:ℝ)/2-2*(z-1+t) by ring,
      show (y:ℝ)/2-2*z-2*t=(y:ℝ)/2-2*(z+t) by ring]
    exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_right (ih _) _) t0)
      (max_le_max le_rfl (sub_le_sub_right (sub_le_sub_right
        (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr t1)) _) _))

end BlockStack.Layout

namespace BlockStack.Moment.Net

variable {N M y i j k : ℕ} {a : Layout N} {g : Net} {t u : ℝ}

/- Use a common upper bound for several sizes and a separate height cutoff. -/
lemma box.sample_cap (b : g.box a y) (h : a.Good) (pos : 0 < (g.unit:ℝ))
    (cap : a.stock (y+2) ≤ reserve M y) (i : ℕ) :
    (g.unit:ℝ)*a.lever (y+2) (g.axis i) ≤ g.ext M y i := by
  unfold ext
  split
  next small =>
    have gap := axis_gap pos small.le
    have le : g.axis i ≤ g.cut 0 := by
      have u : 0 ≤ (g.unit:ℝ)*(g.cut 0 - g.axis i) := by rw [gap]; positivity
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right u pos)
    have t := h.lever_near (k:=y+2) (by omega) le
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
    apply (mul_le_mul_of_nonneg_left t pos.le).trans
    rw [mul_add,mul_left_comm _ (a.stock (y+2):ℝ),gap]
    apply add_le_add (b 0 (Nat.zero_le _))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr cap) (by positivity)
  next large =>
    rw [g.axis_cut (le_of_not_gt large)]
    let j := min (i-g.d) g.last
    have e := h.lever_away (y+2) (g.cut_le (min_le_left (i-g.d) g.last))
    exact (mul_le_mul_of_nonneg_left e pos.le).trans (b j (min_le_right _ _))

lemma box.between_cap (b : g.box a y) (h : a.Good) (pos : 0 < (g.unit:ℝ))
    (cap : a.stock (y+2) ≤ reserve M y) (i : ℕ) (u0 : 0 ≤ u) (u1 : u ≤ 1) :
    (g.unit:ℝ)*a.lever (y+2) ((1-u)*g.axis i+u*g.axis (i+1)) ≤
      (1-u)*g.ext M y i + u*g.ext M y (i+1) := by
  apply (mul_le_mul_of_nonneg_left (h.lever_segment (y+2) u0 u1 _ _) pos.le).trans
  rw [mul_add,mul_left_comm _ (1-u),mul_left_comm _ u]
  exact add_le_add (mul_le_mul_of_nonneg_left (b.sample_cap h pos cap _) (by linarith))
    (mul_le_mul_of_nonneg_left (b.sample_cap h pos cap _) u0)

lemma box.lift_cap (b : g.box a y) (h : a.Good) (pos : 0 < (g.unit:ℝ))
    (cap : a.stock (y+2) ≤ reserve M y) (test : every (g.raw M y j) g.d = true) :
    (g.unit:ℝ)*a.lever (y+1+2) (g.cut j) ≤ g.val (y+1) j := by
  obtain ⟨t,t0,t1,le⟩ := h.lever_lift (k:=y+2) (by omega) (g.cut j)
  obtain ⟨i,lt,u,u0,u1,link⟩ := piece (width pos).1 t0 t1
  have lo := b.between_cap h pos cap (j+i) u0 u1
  have hi := b.between_cap h pos cap (j+g.d+i) u0 u1
  rw [blend_axes pos link j] at lo
  rw [other_axes pos link j] at hi
  have win := every_ok test lt
  unfold raw at win
  apply (mul_le_mul_of_nonneg_left le pos.le).trans
  exact window_ok lt win u0 u1 t0 t1 link lo hi

lemma box.step_cap (b : g.box a y) (h : a.Good) (pos : 0 < (g.unit:ℝ))
    (cap : a.stock (y+2) ≤ reserve M y) (cap' : a.stock (y+1+2) ≤ reserve M (y+1))
    (cells : every (g.cell M y) (g.last+1) = true) : g.box a (y+1) := by
  intro j hj
  let k := g.via (y+1) j
  have cc := every_ok cells (Nat.lt_succ_iff.mpr hj)
  simp only [cell,Bool.and_eq_true,decide_eq_true_eq] at cc
  have up : (g.unit:ℝ)*a.lever (y+1+2) (g.cut k) ≤ g.val (y+1) k :=
    b.lift_cap h pos cap cc.2
  have e : (g.val (y+1) k:ℝ)+(reserve M (y+1):ℝ)*((k-j:ℕ):ℝ)*g.s ≤
      (g.val (y+1) j:ℝ)+((j-k:ℕ):ℝ)*g.s := by exact_mod_cast cc.1.2
  rcases le_total j k with le|le
  · rw [Nat.sub_eq_zero_of_le le,Nat.cast_zero,zero_mul,add_zero] at e
    have d := h.lever_near (k:=y+1+2) (by omega) (g.cut_le le)
    apply (mul_le_mul_of_nonneg_left d pos.le).trans
    rw [mul_add,mul_left_comm _ (a.stock (y+1+2):ℝ),cut_gap pos le]
    apply le_trans _ e
    rw [mul_assoc]
    exact add_le_add up (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap') (by positivity))
  · rw [Nat.sub_eq_zero_of_le le,Nat.cast_zero,mul_zero,zero_mul,add_zero] at e
    have d := h.lever_fades (y+1+2) (g.cut_le le)
    rcases max_choice 0 (a.lever (y+1+2) (g.cut k)+g.cut k-g.cut j) with z|z
    · rw [z] at d
      exact (mul_nonpos_of_nonneg_of_nonpos pos.le d).trans (Nat.cast_nonneg _)
    · rw [z] at d
      apply (mul_le_mul_of_nonneg_left d pos.le).trans
      linarith only [up,e,cut_gap pos le]

lemma box.zero_cap (h : a.Good) (pos : 0 < (g.unit:ℝ)) (size : 2 ≤ N) (le : N ≤ M)
    {r : Fin N} (hr : a.level r = 2) (many : ¬∃! j, a.level j=1)
    (check : every (g.first M) (g.last+1) = true) : g.box a 0 := by
  intro j hj
  have b := every_ok check (Nat.lt_succ_iff.mpr hj)
  simp only [first,decide_eq_true_eq] at b
  let m := M-1
  let q := 2*m*(g.unit+g.p)-(2*m*j*g.s+g.unit)
  have quad : (q:ℝ)^2 ≤ 16*(m:ℝ)*g.unit*g.val 0 j := by exact_mod_cast b
  have lim : 2*(g.unit:ℝ)*((m:ℝ)*(1-g.cut j)-1/2) ≤ q := by
    have e : 2*m*(g.unit+g.p) ≤ q+(2*m*j*g.s+g.unit) := by unfold q; omega
    have f : 2*(m:ℝ)*((g.unit:ℝ)+g.p) ≤ (q:ℝ)+(2*(m:ℝ)*j*g.s+g.unit) := by
      exact_mod_cast e
    unfold cut
    field_simp
    linarith only [f]
  obtain ⟨w,wp,_,op⟩ := h.lever_budget hr many le (g.cut j)
  have me : (m:ℝ) = (M:ℝ)-1 := by unfold m; rw [Nat.cast_sub (by omega),Nat.cast_one]
  rw [← me] at op
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by unfold m; omega)
  exact square_open pos hm wp op lim quad

end BlockStack.Moment.Net

namespace BlockStack.Moment.Net

variable {N M y J : ℕ} {a : Layout N} {g : Net} {i : Fin N}

def short (g : Net) (M J : ℕ) : Bool :=
  decide (0 < g.unit) && every (g.first M) (g.last+1) && g.safe 0 &&
    every (fun y => g.safe (y+1) && every (g.cell (M+2) y) (g.last+1)) J

lemma cap_supply (h : a.Good) (many : ¬∃! j, a.level j=1)
    (top : y+2 ≤ a.level i) (le : N ≤ M) :
    a.stock (y+2) ≤ reserve (M+2) y := by
  have sm : a.stock (y+2)+y+2 ≤ N := by
    induction y with
    | zero =>
      obtain ⟨j,hj⟩ := h.level_range i 1 top
      have e : (a.stock 2:ℝ)+2 ≤ (N:ℝ) := by linarith [(h.base_budget hj many).1]
      simpa using (show a.stock 2 + 2 ≤ N by exact_mod_cast e)
    | succ y ih =>
      specialize ih (by omega)
      obtain ⟨j,hj⟩ := h.level_range i (y+1) (by omega)
      have e := a.stock_falls j
      rw [hj] at e
      change a.stock (y+3) < a.stock (y+2) at e
      change a.stock (y+3) + (y+1) + 2 ≤ N
      omega
  unfold reserve
  omega

lemma bound_short (test : g.short M J = true) (h : a.Good) (size : 2 ≤ N)
    (le : N ≤ M) (many : ¬∃! j, a.level j=1) (top : 2 ≤ a.level i) (low : a.level i ≤ J+2) :
    a.x i + 1/2 ≤ g.cut g.last + 1 := by
  simp only [short,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨⟨p,op⟩,s⟩,e⟩ := test
  have pos : 0 < (g.unit:ℝ) := by exact_mod_cast p
  have loop (x : ℕ) (xt : x+2 ≤ a.level i) : g.box a x ∧ g.safe x = true := by
    induction x with
    | zero =>
      obtain ⟨j,hj⟩ := h.level_range i 1 top
      exact ⟨box.zero_cap h pos size le hj many op,s⟩
    | succ x ih =>
      have lo : x+2 ≤ a.level i := by omega
      obtain ⟨b,_⟩ := ih lo
      have stepCheck := every_ok e (show x < J by omega)
      rw [Bool.and_eq_true] at stepCheck
      exact ⟨b.step_cap h pos (cap_supply h many lo le)
        (cap_supply h many xt le) stepCheck.2,stepCheck.1⟩
  have eq : a.level i = a.level i - 2 + 2 := by omega
  obtain ⟨b,sm⟩ := loop _ eq.ge
  exact b.finish h pos eq sm

end BlockStack.Moment.Net

open Finset Real

namespace BlockStack

variable {N : ℕ} {a : Layout N} {i : Fin N}

/-- The extensive part of this bound is logarithmic in the number of blocks
and costs a quarter of a block per layer. -/
theorem Layout.Good.roof (h : a.Good) (many : ¬∃! j, a.level j=1)
    (top : 2 ≤ a.level i) :
    a.x i + 1/2 ≤ 1 + ((a.level i:ℝ)-2)/4 + (log N - log 2)/2 := by
  obtain ⟨j,hj⟩ := h.level_range i 1 top
  have pos : 0 < (N:ℝ) := by exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  let z := ((a.level i:ℝ)-2)/4 + (log N - log 2)/2
  have bound := h.lever_exp hj many (a.level i-2) z
  rw [Nat.sub_add_cancel top,Nat.cast_sub top,Nat.cast_ofNat] at bound
  have e : ((a.level i:ℝ)-2)/2-2*z = log 2 - log N := by unfold z; ring
  rw [e,exp_sub,exp_log (by norm_num),exp_log pos] at bound
  have half : ((N:ℝ)-1)/4*(2/N) ≤ 1/2 := by field_simp; linarith
  have one := (h.lever_one (i:=i) rfl z).trans (bound.trans half)
  apply (h.lowpoint i).trans
  have pr := h.pos i
  have eq : 1+((a.level i:ℝ)-2)/4+(log N-log 2)/2 = z+1 := by unfold z; ring
  rw [eq]
  field_simp
  linarith only [one]

end BlockStack

namespace BlockStack.Layout

variable {N k : ℕ} {a : Layout N} {i j b : Fin N} {z t : ℝ}

/-- The moment of the weights whose right endpoints are more than
one full unit beyond z. -/
noncomputable def feeAt (a : Layout N) (z : ℝ) (i : Fin N) :=
  if z+1 < a.x i+1/2 then a.x i-z else 0

noncomputable def eastFee (a : Layout N) (k : ℕ) (z : ℝ) :=
  ∑ i ∈ univ.filter (fun i => a.level i=k), a.feeAt z i

lemma feeAt_nn (a : Layout N) (z : ℝ) (i : Fin N) : 0 ≤ a.feeAt z i := by
  unfold feeAt
  split
  · linarith
  exact le_rfl

lemma Good.joint_after (h : a.Good) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (lo : z+t+1/2 ≤ a.x j) :
    a.incident j z + a.feeAt z j ≤ t*a.hinge j (z-1+t)+(1-t)*a.hinge j (z+t) := by
  rw [h.incident_right (by linarith)]
  have up : a.feeAt z j ≤ a.x j-z := by unfold feeAt; split <;> linarith
  unfold hinge
  linarith only [up,
    mul_le_mul_of_nonneg_left (le_max_left (a.pivot j-(z-1+t)) 0)
      (mul_nonneg ht (h.pos j).le),
    mul_le_mul_of_nonneg_left (le_max_left (a.pivot j-(z+t)) 0)
      (mul_nonneg (sub_nonneg.mpr ht') (h.pos j).le)]

lemma Good.joint_before (h : a.Good) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (lo : a.x j+1/2 ≤ z ∨ z+t+1/2 ≤ a.x j) :
    a.incident j z + a.feeAt z j ≤ t*a.hinge j (z-1+t)+(1-t)*a.hinge j (z+t) := by
  rcases lo with l|r
  · have e : a.feeAt z j = 0 := if_neg (by linarith)
    rw [h.incident_left l,e,zero_add]
    exact add_nonneg (mul_nonneg ht (h.hinge_nn _ _))
      (mul_nonneg (sub_nonneg.mpr ht') (h.hinge_nn _ _))
  exact h.joint_after ht ht' r

lemma Good.inbound (h : a.Good) (hk : 0 < k) (z : ℝ) :
    a.lever (k+1) z ≤ ∑ j ∈ univ.filter (fun j => a.level j=k), a.incident j z := by
  rw [sum_filter]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact h.lever_contact m z

theorem Good.joint_fee (h : a.Good) (hk : 0 < k) (z : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ a.lever (k+1) z + a.eastFee k z ≤
      t*(a.lever k (z-1+t)-1/2)+(1-t)*a.lever k (z+t) := by
  let S := univ.filter fun j => a.level j=k
  have up : a.lever (k+1) z + a.eastFee k z ≤
      ∑ j ∈ S, (a.incident j z + a.feeAt z j) := by
    rw [sum_add_distrib]
    exact add_le_add (h.inbound hk z) le_rfl
  have defn (w : ℝ) : a.lever k w = ∑ j ∈ S, a.hinge j w := (sum_filter ..).symm
  by_cases some : ∃ b, a.level b=k ∧ z < a.x b+1/2 ∧ a.x b+1/2 ≤ z+1
  · obtain ⟨b,hb,hz,hz'⟩ := some
    let t := a.x b+1/2-z
    have t0 : 0 ≤ t := sub_nonneg.mpr hz.le
    have t1 : t ≤ 1 := by unfold t; linarith
    have fee : a.feeAt z b = 0 := if_neg (not_lt.mpr hz')
    have mem : b ∈ S := mem_filter.mpr ⟨mem_univ _,hb⟩
    have atb := h.incident_at (j:=b) (z:=z) t0 t1 (by unfold t; ring)
    have pay : (∑ j ∈ S.erase b, (a.incident j z + a.feeAt z j)) ≤
        ∑ j ∈ S.erase b, (t*a.hinge j (z-1+t)+(1-t)*a.hinge j (z+t)) := by
      apply sum_le_sum
      intro j hj
      apply h.joint_before t0 t1
      have hjk : a.level j = k := (mem_filter.mp (mem_of_mem_erase hj)).2
      have sep := h.sep _ _ (ne_of_mem_erase hj) (hjk.symm ▸ hk : 0 < a.level j)
        (hjk.trans hb.symm)
      unfold t
      rcases le_or_gt (a.x j) (a.x b) with l|r
      · rw [abs_of_nonpos (sub_nonpos.mpr l)] at sep
        left; linarith
      rw [abs_of_nonneg (sub_nonneg.mpr r.le)] at sep
      right; linarith
    refine ⟨t,t0,t1,up.trans ?_⟩
    rw [defn,defn,← add_sum_erase _ _ mem,← add_sum_erase _ (fun j => a.hinge j (z-1+t)) mem,
      ← add_sum_erase _ (fun j => a.hinge j (z+t)) mem,fee]
    conv_rhs at pay => rw [sum_add_distrib,← mul_sum,← mul_sum]
    linarith only [pay,atb,mul_nonneg (sub_nonneg.mpr t1) (h.hinge_nn b (z+t))]
  refine ⟨0,le_rfl,zero_le_one,up.trans ?_⟩
  rw [zero_mul,zero_add,sub_zero,one_mul,add_zero,defn]
  apply sum_le_sum
  intro j hj
  have alt : a.x j+1/2 ≤ z ∨ z+0+1/2 ≤ a.x j := by
    rcases le_or_gt (a.x j+1/2) z with l|r
    · exact Or.inl l
    right
    have := lt_of_not_ge (fun e => some ⟨j,(mem_filter.mp hj).2,r,e⟩)
    linarith
  simpa using h.joint_before le_rfl zero_le_one alt

end BlockStack.Layout

namespace BlockStack.Layout

variable {N k : ℕ} {a : Layout N} {i j b : Fin N} {z t : ℝ}

lemma Good.fee_seam (h : a.Good) (hk : 0 < k)
    (some : ∃ b, a.level b = k ∧ z < a.x b+1/2) :
    ∃ b t, a.level b = k ∧ 0 ≤ t ∧ t ≤ 1 ∧ z < a.x b+1/2 ∧ z+t ≤ a.x b+1/2 ∧
      a.incident b z ≤ t*(a.hinge b (z-1+t)-1/2) ∧
      ∀ j, a.level j = k → j ≠ b → a.x j+1/2 ≤ z ∨ z+t+1/2 ≤ a.x j := by
  let S := univ.filter (fun b => a.level b = k ∧ z < a.x b+1/2)
  obtain ⟨i,hi⟩ := some
  obtain ⟨b,hb,minb⟩ := exists_min_image S a.x ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨eq,hz⟩ := (mem_filter.mp hb).2
  let t := min 1 (a.x b+1/2-z)
  refine ⟨b,t,eq,le_min zero_le_one (by linarith),min_le_left _ _,hz,
    by linarith only [show t ≤ a.x b+1/2-z from min_le_right _ _],
    h.incident_first hz rfl,?_⟩
  intro j hj ne
  rcases le_or_gt (a.x j+1/2) z with lo|lo
  · exact Or.inl lo
  right
  have cmp := minb j (mem_filter.mpr ⟨mem_univ _,hj,lo⟩)
  have f := h.sep _ _ ne (by omega) (hj.trans eq.symm)
  rw [abs_of_nonneg (sub_nonneg.mpr cmp)] at f
  linarith only [f,show t ≤ a.x b+1/2-z from min_le_right _ _]


theorem Good.joint_right (h : a.Good) (hk : 0 < k) {u z : ℝ} (uz : u = z+1)
    (reach : 0 < a.lever (k+1) u) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ 2*a.lever (k+1) u + 1/2 ≤ a.eastFee k z +
      2*t*(a.lever k (u-1+t)-1)+max 0 (2*(1-t)*a.lever k (u+t)-3*t-5/2) := by
  let S := univ.filter fun j => a.level j=k
  have up : a.lever (k+1) u ≤ ∑ j ∈ S, a.incident j u := h.inbound hk u
  have defn (w : ℝ) : a.lever k w = ∑ j ∈ S, a.hinge j w := (sum_filter ..).symm
  have some : ∃ b, a.level b=k ∧ u < a.x b+1/2 := by
    by_contra nf
    have zero : ∑ j ∈ S, a.incident j u = 0 := sum_eq_zero fun j hj =>
      h.incident_left (le_of_not_gt (fun e => nf ⟨j,(mem_filter.mp hj).2,e⟩))
    linarith only [zero,up,reach]
  obtain ⟨b,t,eq,ht,ht',far,cover,atb,after⟩ := h.fee_seam hk some
  refine ⟨t,ht,ht',?_⟩
  have mem : b ∈ S := mem_filter.mpr ⟨mem_univ _,eq⟩
  have base : t+1/2 ≤ a.feeAt z b := by
    unfold feeAt
    rw [if_pos (by linarith)]
    linarith
  have paybase : a.eastFee k z = a.feeAt z b + ∑ j ∈ S.erase b, a.feeAt z j :=
    (add_sum_erase _ _ mem).symm
  rw [← add_sum_erase _ _ mem] at up
  rw [defn,defn,← add_sum_erase _ (fun j => a.hinge j (u-1+t)) mem,
    ← add_sum_erase _ (fun j => a.hinge j (u+t)) mem]
  have low (j : Fin N) (hj : j ∈ S.erase b) :=
    after j (mem_filter.mp (mem_of_mem_erase hj)).2 (ne_of_mem_erase hj)
  by_cases east : ∃ i ∈ S.erase b, u+t+1/2 ≤ a.x i
  · obtain ⟨i,mi,ie⟩ := east
    have pay : (∑ j ∈ S.erase b, (a.incident j u + (if j=i then t+1/2 else 0))) ≤
        ∑ j ∈ S.erase b, (t*a.hinge j (u-1+t)+(1-t)*a.hinge j (u+t)) := by
      apply sum_le_sum
      intro j hj
      by_cases e : j=i
      · subst j
        rw [if_pos rfl]
        exact h.incident_later ht ht' ie
      rw [if_neg e,add_zero]
      rcases low j hj with l|r
      · rw [h.incident_left l]
        exact add_nonneg (mul_nonneg ht (h.hinge_nn _ _))
          (mul_nonneg (sub_nonneg.mpr ht') (h.hinge_nn _ _))
      linarith only [h.incident_later ht ht' r,ht]
    rw [sum_add_distrib,sum_ite_eq' _ i,if_pos mi,sum_add_distrib,← mul_sum,← mul_sum] at pay
    have extra : t+3/2 ≤ a.feeAt z i := by
      unfold feeAt
      rw [if_pos (by linarith)]
      linarith
    have charge : a.feeAt z i ≤ ∑ j ∈ S.erase b, a.feeAt z j :=
      single_le_sum (f:=a.feeAt z) (fun j _ => a.feeAt_nn z j) mi
    apply le_trans _ (add_le_add le_rfl (le_max_right _ _))
    linarith only [base,paybase,extra,charge,up,atb,pay,
      mul_nonneg (sub_nonneg.mpr ht') (h.hinge_nn b (u+t))]
  have zero : ∑ j ∈ S.erase b, a.incident j u = 0 := by
    exact sum_eq_zero fun j hj => h.incident_left ((low j hj).resolve_right
      (fun e => east ⟨j,hj,e⟩))
  have charge : 0 ≤ ∑ j ∈ S.erase b, a.feeAt z j :=
    sum_nonneg fun j _ => a.feeAt_nn z j
  apply le_trans _ (add_le_add le_rfl (le_max_left _ _))
  linarith only [base,paybase,up,atb,charge,zero,mul_nonneg ht (sum_nonneg
    (s := S.erase b) (fun j _ => h.hinge_nn j (u-1+t)))]

end BlockStack.Layout

namespace BlockStack.Moment

variable {d i L A B C D S T : ℕ} {u v s t : ℝ}

/-- Two values P,Q and a bound W for P+2Q give two affine estimates
for t P+(1-t) Q, meeting at one third. We store twice each coefficient. -/
def west (d i A C S : ℕ) : ℕ :=
  if 3*(i+1) ≤ d then 2*(S-2*C) else 2*A

def east (d i A C S : ℕ) : ℕ :=
  if d ≤ 3*i then S-A else 2*C

lemma sub_nat (a b : ℕ) : (a:ℝ) ≤ ((a-b:ℕ):ℝ)+b := by
  exact_mod_cast (show a ≤ a-b+b by omega)

lemma affine_pair (lt : i < d) (hs : 0 ≤ s) (ht : s ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (link : d*t = (i:ℝ)+s)
    (lo : L*u ≤ (1-s)*A+s*B) (hi : L*v ≤ (1-s)*C+s*D)
    (both : L*(u+2*v) ≤ (1-s)*S+s*T) :
    2*L*(t*u+(1-t)*v) ≤
      t*((1-s)*west d i A C S+s*west d i B D T)+
        (1-t)*((1-s)*east d i A C S+s*east d i B D T) := by
  have pos : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  unfold west east
  by_cases small : 3*(i+1) ≤ d
  · have c : 3*((i:ℝ)+1) ≤ d := by exact_mod_cast small
    have low : 0 ≤ 1-3*t := by apply nonneg_of_mul_nonneg_left _ pos; linarith
    simp only [if_pos small,if_neg (by omega : ¬d ≤ 3*i)]
    push_cast
    have f := sub_nat S (2*C)
    have g := sub_nat T (2*D)
    push_cast at f g
    linarith only [mul_le_mul_of_nonneg_left both t0,mul_le_mul_of_nonneg_left hi low,
      mul_le_mul_of_nonneg_left f (mul_nonneg t0 (sub_nonneg.mpr ht)),
      mul_le_mul_of_nonneg_left g (mul_nonneg t0 hs)]
  by_cases big : d ≤ 3*i
  · have c : (d:ℝ) ≤ 3*(i:ℝ) := by exact_mod_cast big
    have large : 0 ≤ 3*t-1 := by apply nonneg_of_mul_nonneg_left _ pos; linarith
    simp only [if_pos big,if_neg small]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left both (sub_nonneg.mpr t1),
      mul_le_mul_of_nonneg_left lo large,
      mul_le_mul_of_nonneg_left (sub_nat S A) (mul_nonneg (sub_nonneg.mpr t1) (sub_nonneg.mpr ht)),
      mul_le_mul_of_nonneg_left (sub_nat T B) (mul_nonneg (sub_nonneg.mpr t1) hs)]
  simp only [if_neg big,if_neg small]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left lo t0,
    mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr t1)]

end BlockStack.Moment

namespace BlockStack.Moment

variable {d i L A B C D S T G P Q : ℕ} {u v s t : ℝ}

def leadTest (d i L A B C D S T G P : ℕ) : Bool :=
  mixTest d i (2*A) (2*B) L L (d*(2*G+L)) &&
  mixTest d i (west d i A C S) (west d i B D T)
    (east d i A C S+3*L) (east d i B D T+3*L) (d*(2*G+4*L)) &&
  mixTest d i (west d i A C S) (west d i B D T)
    (east d i A C S+L) (east d i B D T+L) (d*(2*P+L))

def trailTest (d i L A B C D S T Q : ℕ) : Bool :=
  mixTest d i (2*A) (2*B) (2*L) (2*L) (d*(Q+2*L)) &&
  mixTest d i (2*west d i A C S) (2*west d i B D T)
    (2*east d i A C S+10*L) (2*east d i B D T+10*L) (d*(2*Q+15*L))

lemma lead_ok (lt : i < d) (test : leadTest d i L A B C D S T G P = true)
    (hs : 0 ≤ s) (ht : s ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (link : d*t = (i:ℝ)+s)
    (lo : L*u ≤ (1-s)*A+s*B) (hi : L*v ≤ (1-s)*C+s*D)
    (both : L*(u+2*v) ≤ (1-s)*S+s*T) :
    L*(t*(u-1/2)+max 0 ((1-t)*v-t-1/2)) ≤ (G:ℝ) ∧
    L*(t*(u-1/2)+(1-t)*v) ≤ (P:ℝ) := by
  simp only [leadTest,Bool.and_eq_true] at test
  obtain ⟨⟨a,b⟩,c⟩ := test
  have b1 := mix_ok lt a hs ht
  have b2 := mix_ok lt b hs ht
  have b3 := mix_ok lt c hs ht
  push_cast at b1 b2 b3
  have d0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have pay := mul_le_mul_of_nonneg_left lo (mul_nonneg d0.le t0)
  have pair := mul_le_mul_of_nonneg_left (affine_pair lt hs ht t0 t1 link lo hi both) d0.le
  have eq : (i:ℝ) = d*t-s := by linarith
  rw [eq] at b1 b2 b3
  constructor
  · apply le_of_mul_le_mul_left _ d0
    rcases le_total ((1-t)*v-t-1/2) 0 with l|r
    · rw [max_eq_left l]
      linarith only [b1,pay]
    rw [max_eq_right r]
    linarith only [b2,pair]
  apply le_of_mul_le_mul_left _ d0
  linarith only [b3,pair]

lemma trail_ok (lt : i < d) (test : trailTest d i L A B C D S T Q = true)
    (hs : 0 ≤ s) (ht : s ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (link : d*t = (i:ℝ)+s)
    (lo : L*u ≤ (1-s)*A+s*B) (hi : L*v ≤ (1-s)*C+s*D)
    (both : L*(u+2*v) ≤ (1-s)*S+s*T) :
    L*(2*t*(u-1)+max 0 (2*(1-t)*v-3*t-5/2)) ≤ (Q:ℝ) := by
  simp only [trailTest,Bool.and_eq_true] at test
  have b1 := mix_ok lt test.1 hs ht
  have b2 := mix_ok lt test.2 hs ht
  push_cast at b1 b2
  have d0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have pay := mul_le_mul_of_nonneg_left lo (mul_nonneg d0.le t0)
  have pair := mul_le_mul_of_nonneg_left (affine_pair lt hs ht t0 t1 link lo hi both) d0.le
  have eq : (i:ℝ) = d*t-s := by linarith
  rw [eq] at b1 b2
  apply le_of_mul_le_mul_left _ d0
  rcases le_total (2*(1-t)*v-3*t-5/2) 0 with l|r
  · rw [max_eq_left l]
    linarith only [b1,pay]
  rw [max_eq_right r]
  linarith only [b2,pair]

end BlockStack.Moment

namespace BlockStack.Moment

/-- At each abscissa retain an ordinary moment bound and a bound
on the sum of that moment and twice the moment a unit further right.
After the last stage the same bounds are used at every height. -/
structure Twin extends Net where
  stop : ℕ
  pair : ℕ → ℕ → ℕ
  ceil : ℕ → ℕ → ℕ
  front : ℕ → ℕ → ℕ
  rear : ℕ → ℕ → ℕ

namespace Twin
variable {N k y j : ℕ} {a : Layout N} {g : Twin}

def next (g : Twin) (k : ℕ) := min (k+1) g.stop

def ready (g : Twin) (a : Layout N) (y k : ℕ) : Prop :=
  ∀ j ≤ g.last, (g.unit:ℝ)*a.lever (y+2) (g.cut j) ≤ g.val k j ∧
    (g.unit:ℝ)*(a.lever (y+2) (g.cut j)+2*a.lever (y+2) (g.cut j+1)) ≤ g.pair k j

def far (g : Twin) (N k i : ℕ) :=
  if g.d ≤ i ∧ i ≤ g.last then g.pair k (i-g.d)
  else g.ext N k i + 2*g.ext N k (i+g.d)

def raw (g : Twin) (N k j i : ℕ) : Bool :=
  let u := j+i
  let v := u+g.d
  let w := v+g.d
  leadTest g.d i g.unit
    (g.ext N k u) (g.ext N k (u+1)) (g.ext N k v) (g.ext N k (v+1))
    (g.far N k u) (g.far N k (u+1)) (g.ceil k j) (g.front k j) &&
  trailTest g.d i g.unit
    (g.ext N k v) (g.ext N k (v+1)) (g.ext N k w) (g.ext N k (w+1))
    (g.far N k v) (g.far N k (v+1)) (g.rear k j)

def cheap (g : Twin) (k j : ℕ) : Bool :=
  decide (g.val k j + 2*g.val k (min (j+g.d) g.last) ≤ g.pair k j)

def fromIndex (g : Twin) (N k j U : ℕ) : Bool :=
  let i := g.via k j
  decide (i ≤ g.last ∧ U + reserve N k*(i-j)*g.s ≤ g.val k j+(j-i)*g.s)

def entry (g : Twin) (N j : ℕ) : Bool :=
  let i := g.via 0 j
  g.first N i && g.fromIndex N 0 j (g.val 0 i) && g.cheap 0 j

def cell (g : Twin) (N k j : ℕ) : Bool :=
  let n := g.next k
  let i := g.via n j
  every (g.raw N k j) g.d && g.fromIndex N n j (g.ceil k i) &&
    (g.cheap n j || decide (g.val n j ≤ g.pair n j ∧
      2*(g.front k j + g.rear k j) ≤ 2*g.pair n j+g.unit))

def test (g : Twin) (N : ℕ) : Bool :=
  decide (0 < g.unit) && every (g.entry N) (g.last+1) &&
    every (fun k => g.safe k && every (g.cell N k) (g.last+1)) (g.stop+1)

end Twin
end BlockStack.Moment

namespace BlockStack.Moment.Twin

open Net
variable {N k y i j : ℕ} {a : Layout N} {g : Twin} {u t : ℝ}

lemma ready.sample (b : g.ready a y k) (h : a.Good) (pos : 0 < (g.unit:ℝ))
    (cap : a.stock (y+2) ≤ reserve N k) (i : ℕ) :
    (g.unit:ℝ)*a.lever (y+2) (g.axis i) ≤ g.ext N k i := by
  unfold Net.ext
  split
  next small =>
    have gap := axis_gap pos small.le
    have le : g.axis i ≤ g.cut 0 := by
      have u : 0 ≤ (g.unit:ℝ)*(g.cut 0 - g.axis i) := by rw [gap]; positivity
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right u pos)
    have t := h.lever_near (k:=y+2) (by omega) le
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
    apply (mul_le_mul_of_nonneg_left t pos.le).trans
    rw [mul_add,mul_left_comm _ (a.stock (y+2):ℝ),gap]
    apply add_le_add (b 0 (Nat.zero_le _)).1
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr cap) (by positivity)
  next large =>
    rw [g.axis_cut (le_of_not_gt large)]
    let j := min (i-g.d) g.last
    have e := h.lever_away (y+2) (g.cut_le (min_le_left (i-g.d) g.last))
    exact (mul_le_mul_of_nonneg_left e pos.le).trans (b j (min_le_right _ _)).1


lemma axis_shift (g : Twin) (pos : 0 < (g.unit:ℝ)) (i : ℕ) :
    g.axis (i+g.d) = g.axis i + 1 := by
  unfold axis
  push_cast
  field_simp
  linarith only [unit_real g.toNet]

lemma ready.sample_pair (b : g.ready a y k) (h : a.Good) (pos : 0 < (g.unit:ℝ))
    (cap : a.stock (y+2) ≤ reserve N k) (i : ℕ) :
    (g.unit:ℝ)*(a.lever (y+2) (g.axis i)+2*a.lever (y+2) (g.axis i+1)) ≤
      g.far N k i := by
  unfold far
  split
  next ok =>
    rw [g.toNet.axis_cut ok.1]
    exact (b _ (by omega)).2
  next =>
    have e := b.sample h pos cap (i+g.d)
    rw [axis_shift g pos] at e
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [b.sample h pos cap i,e]

lemma ready.between (b : g.ready a y k) (h : a.Good) (pos : 0 < (g.unit:ℝ))
    (cap : a.stock (y+2) ≤ reserve N k) (i : ℕ) (u0 : 0 ≤ u) (u1 : u ≤ 1) :
    (g.unit:ℝ)*a.lever (y+2) ((1-u)*g.axis i+u*g.axis (i+1)) ≤
      (1-u)*g.ext N k i + u*g.ext N k (i+1) := by
  apply (mul_le_mul_of_nonneg_left (h.lever_segment (y+2) u0 u1 _ _) pos.le).trans
  rw [mul_add,mul_left_comm _ (1-u),mul_left_comm _ u]
  exact add_le_add (mul_le_mul_of_nonneg_left (b.sample h pos cap _) (by linarith))
    (mul_le_mul_of_nonneg_left (b.sample h pos cap _) u0)

lemma ready.between_pair (b : g.ready a y k) (h : a.Good) (pos : 0 < (g.unit:ℝ))
    (cap : a.stock (y+2) ≤ reserve N k) (i : ℕ) (u0 : 0 ≤ u) (u1 : u ≤ 1) :
    let z := (1-u)*g.axis i+u*g.axis (i+1)
    (g.unit:ℝ)*(a.lever (y+2) z+2*a.lever (y+2) (z+1)) ≤
      (1-u)*g.far N k i + u*g.far N k (i+1) := by
  dsimp only
  have l := mul_le_mul_of_nonneg_left (h.lever_segment (y+2) u0 u1
    (g.axis i) (g.axis (i+1))) pos.le
  have r := mul_le_mul_of_nonneg_left (h.lever_segment (y+2) u0 u1
    (g.axis i+1) (g.axis (i+1)+1)) pos.le
  rw [show (1-u)*(g.axis i+1)+u*(g.axis (i+1)+1) =
    (1-u)*g.axis i+u*g.axis (i+1)+1 by ring] at r
  linarith only [l,r,
    mul_le_mul_of_nonneg_left (b.sample_pair h pos cap i) (sub_nonneg.mpr u1),
    mul_le_mul_of_nonneg_left (b.sample_pair h pos cap (i+1)) u0]

end BlockStack.Moment.Twin

namespace BlockStack.Moment.Twin

open Net
variable {N k y i j : ℕ} {a : Layout N} {g : Twin} {u t : ℝ}

lemma ready.lead (b : g.ready a y k) (h : a.Good) (pos : 0 < (g.unit:ℝ))
    (cap : a.stock (y+2) ≤ reserve N k) (test : every (g.raw N k j) g.d = true)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    let l := a.lever (y+2) (g.cut j-1+t)
    let r := a.lever (y+2) (g.cut j+t)
    (g.unit:ℝ)*(t*(l-1/2)+max 0 ((1-t)*r-t-1/2)) ≤ g.ceil k j ∧
    (g.unit:ℝ)*(t*(l-1/2)+(1-t)*r) ≤ g.front k j := by
  obtain ⟨i,lt,u,u0,u1,link⟩ := piece (width pos).1 t0 t1
  have lo := b.between h pos cap (j+i) u0 u1
  have hi := b.between h pos cap (j+i+g.d) u0 u1
  have joint := b.between_pair h pos cap (j+i) u0 u1
  rw [blend_axes pos link j] at lo
  dsimp only at joint
  rw [blend_axes pos link j,show g.cut j-1+t+1=g.cut j+t by ring] at joint
  rw [show j+i+g.d=j+g.d+i by omega,other_axes pos link j,
    show j+g.d+i=j+i+g.d by omega] at hi
  have e := every_ok test lt
  simp only [raw,Bool.and_eq_true] at e
  exact lead_ok lt e.1 u0 u1 t0 t1 link lo hi joint

lemma ready.trail (b : g.ready a y k) (h : a.Good) (pos : 0 < (g.unit:ℝ))
    (cap : a.stock (y+2) ≤ reserve N k) (test : every (g.raw N k j) g.d = true)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    (g.unit:ℝ)*(2*t*(a.lever (y+2) (g.cut j+t)-1)+
      max 0 (2*(1-t)*a.lever (y+2) (g.cut j+1+t)-3*t-5/2)) ≤ g.rear k j := by
  obtain ⟨i,lt,u,u0,u1,link⟩ := piece (width pos).1 t0 t1
  have lo := b.between h pos cap (j+i+g.d) u0 u1
  have hi := b.between h pos cap (j+i+g.d+g.d) u0 u1
  have joint := b.between_pair h pos cap (j+i+g.d) u0 u1
  have co : (1-u)*g.axis (j+i+g.d)+u*g.axis (j+i+g.d+1) = g.cut j+t := by
    rw [show j+i+g.d=j+g.d+i by omega,other_axes pos link j]
  have co' : (1-u)*g.axis (j+i+g.d+g.d)+u*g.axis (j+i+g.d+g.d+1) =
      g.cut j+1+t := by
    rw [show j+i+g.d+g.d+1 = j+i+g.d+1+g.d by omega,axis_shift g pos (j+i+g.d),
      axis_shift g pos (j+i+g.d+1)]
    linarith only [co]
  dsimp only at joint
  rw [co] at lo joint
  rw [show g.cut j+t+1=g.cut j+1+t by ring] at joint
  rw [co'] at hi
  have e := every_ok test lt
  simp only [raw,Bool.and_eq_true] at e
  exact trail_ok lt e.2 u0 u1 t0 t1 link lo hi joint

lemma ready.up (b : g.ready a y k) (h : a.Good) (pos : 0 < (g.unit:ℝ))
    (cap : a.stock (y+2) ≤ reserve N k) (test : every (g.raw N k j) g.d = true) :
    (g.unit:ℝ)*a.lever (y+1+2) (g.cut j) ≤ g.ceil k j := by
  obtain ⟨t,t0,t1,e⟩ := h.lever_lift (k:=y+2) (by omega) (g.cut j)
  exact (mul_le_mul_of_nonneg_left e pos.le).trans (b.lead h pos cap test t0 t1).1

lemma ready.up_pair (b : g.ready a y k) (h : a.Good) (pos : 0 < (g.unit:ℝ))
    (cap : a.stock (y+2) ≤ reserve N k) (test : every (g.raw N k j) g.d = true)
    (reach : 0 < a.lever (y+1+2) (g.cut j+1)) :
    (g.unit:ℝ)*(a.lever (y+1+2) (g.cut j)+2*a.lever (y+1+2) (g.cut j+1)+1/2) ≤
      (g.front k j:ℝ) + g.rear k j := by
  obtain ⟨t,t0,t1,e⟩ := h.joint_fee (k:=y+2) (by omega) (g.cut j)
  obtain ⟨v,v0,v1,f⟩ := h.joint_right (k:=y+2) (z:=g.cut j) (by omega) rfl reach
  rw [add_sub_cancel_right] at f
  apply le_trans _ (add_le_add (b.lead h pos cap test t0 t1).2 (b.trail h pos cap test v0 v1))
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ pos.le
  change a.lever (y+2+1) (g.cut j)+2*a.lever (y+2+1) (g.cut j+1)+1/2 ≤ _
  linarith only [e,f]

end BlockStack.Moment.Twin

namespace BlockStack.Moment.Twin

open Net
variable {N k y i j : ℕ} {a : Layout N} {g : Twin}

lemma transfer (h : a.Good) (pos : 0 < (g.unit:ℝ))
    (cap' : a.stock (y+2) ≤ reserve N k) {U : ℕ}
    (src : g.fromIndex N k j U = true)
    (start : (g.unit:ℝ)*a.lever (y+2) (g.cut (g.via k j)) ≤ U) :
    (g.unit:ℝ)*a.lever (y+2) (g.cut j) ≤ g.val k j := by
  let i := g.via k j
  have up : (g.unit:ℝ)*a.lever (y+2) (g.cut i) ≤ U := start
  simp only [fromIndex,decide_eq_true_eq] at src
  have e : (U:ℝ)+(reserve N k:ℝ)*((i-j:ℕ):ℝ)*g.s ≤
      (g.val k j:ℝ)+((j-i:ℕ):ℝ)*g.s := by exact_mod_cast src.2
  rcases le_total j i with le|le
  · rw [Nat.sub_eq_zero_of_le le,Nat.cast_zero,zero_mul,add_zero] at e
    have d := h.lever_near (k:=y+2) (by omega) (g.cut_le le)
    apply (mul_le_mul_of_nonneg_left d pos.le).trans
    rw [mul_add,mul_left_comm _ (a.stock (y+2):ℝ),cut_gap pos le]
    apply le_trans _ e
    rw [mul_assoc]
    exact add_le_add up (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap') (by positivity))
  · rw [Nat.sub_eq_zero_of_le le,Nat.cast_zero,mul_zero,zero_mul,add_zero] at e
    have d := h.lever_fades (y+2) (g.cut_le le)
    rcases max_choice 0 (a.lever (y+2) (g.cut i)+g.cut i-g.cut j) with z|z
    · rw [z] at d
      exact (mul_nonpos_of_nonneg_of_nonpos pos.le d).trans (Nat.cast_nonneg _)
    · rw [z] at d
      apply (mul_le_mul_of_nonneg_left d pos.le).trans
      linarith only [up,e,cut_gap pos le]


lemma cheap_bound (h : a.Good) (pos : 0 < (g.unit:ℝ))
    (all : ∀ j ≤ g.last, (g.unit:ℝ)*a.lever (y+2) (g.cut j) ≤ g.val k j)
    (hj : j ≤ g.last) (ok : g.cheap k j = true) :
    (g.unit:ℝ)*(a.lever (y+2) (g.cut j)+2*a.lever (y+2) (g.cut j+1)) ≤ g.pair k j := by
  have eq : g.cut (j+g.d) = g.cut j+1 := by
    unfold cut
    push_cast
    field_simp
    linarith only [g.toNet.unit_real]
  have e := g.toNet.cut_le (min_le_left (j+g.d) g.last)
  rw [eq] at e
  have p := (mul_le_mul_of_nonneg_left (h.lever_away (y+2) e) pos.le).trans (all _ (min_le_right _ _))
  simp only [cheap,decide_eq_true_eq] at ok
  have b : (g.val k j:ℝ) + 2*g.val k (min (j+g.d) g.last) ≤ g.pair k j := by exact_mod_cast ok
  linarith only [p,b,all j hj]

lemma ready.step (b : g.ready a y k) (h : a.Good) (pos : 0 < (g.unit:ℝ))
    (cap : a.stock (y+2) ≤ reserve N k) (cap' : a.stock (y+1+2) ≤ reserve N (g.next k))
    (cells : every (g.cell N k) (g.last+1) = true) : g.ready a (y+1) (g.next k) := by
  have ok (j : ℕ) (hj : j ≤ g.last) := every_ok cells (Nat.lt_succ_iff.mpr hj)
  simp only [cell,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  have all (j : ℕ) (hj : j ≤ g.last) :
      (g.unit:ℝ)*a.lever (y+1+2) (g.cut j) ≤ g.val (g.next k) j := by
    have e := (ok j hj).1.2
    have small := e
    simp only [fromIndex,decide_eq_true_eq] at small
    exact transfer h pos cap' e (b.up h pos cap (ok _ small.1).1.1)
  intro j hj
  refine ⟨all j hj,?_⟩
  rcases (ok j hj).2 with low|⟨sm,fee⟩
  · exact cheap_bound h pos all hj low
  rcases le_or_gt (a.lever (y+1+2) (g.cut j+1)) 0 with zero|reach
  · have c := (all j hj).trans (Nat.cast_le.mpr sm : (g.val (g.next k) j:ℝ) ≤ _)
    linarith only [c,mul_nonpos_of_nonneg_of_nonpos pos.le zero]
  have c : 2*((g.front k j:ℝ)+g.rear k j) ≤ 2*(g.pair (g.next k) j:ℝ)+g.unit := by
    exact_mod_cast fee
  linarith only [c,b.up_pair h pos cap (ok j hj).1.1 reach]

end BlockStack.Moment.Twin

namespace BlockStack.Moment.Twin

open Net
variable {N k y i j : ℕ} {a : Layout N} {g : Twin}

lemma first_point (h : a.Good) (pos : 0 < (g.unit:ℝ)) (size : 2 ≤ N)
    {r : Fin N} (hr : a.level r = 2) (many : ¬∃! j, a.level j=1)
    (b : g.first N j = true) :
    (g.unit:ℝ)*a.lever 2 (g.cut j) ≤ g.val 0 j := by
  simp only [first,decide_eq_true_eq] at b
  let m := N-1
  let q := 2*m*(g.unit+g.p)-(2*m*j*g.s+g.unit)
  have quad : (q:ℝ)^2 ≤ 16*(m:ℝ)*g.unit*g.val 0 j := by exact_mod_cast b
  have lim : 2*(g.unit:ℝ)*((m:ℝ)*(1-g.cut j)-1/2) ≤ q := by
    have e : 2*m*(g.unit+g.p) ≤ q+(2*m*j*g.s+g.unit) := by unfold q; omega
    have f : 2*(m:ℝ)*((g.unit:ℝ)+g.p) ≤ (q:ℝ)+(2*(m:ℝ)*j*g.s+g.unit) := by
      exact_mod_cast e
    unfold cut
    field_simp
    linarith only [f]
  obtain ⟨w,wp,_,op⟩ := h.lever_start hr many (g.cut j)
  have me : (m:ℝ) = (N:ℝ)-1 := by unfold m; rw [Nat.cast_sub (by omega),Nat.cast_one]
  rw [← me] at op
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by unfold m; omega)
  exact square_open pos hm wp op lim quad


lemma begin_ready (h : a.Good) (pos : 0 < (g.unit:ℝ)) (size : 2 ≤ N)
    {r : Fin N} (hr : a.level r = 2) (many : ¬∃! j, a.level j=1)
    (cap : a.stock 2 ≤ reserve N 0)
    (check : every (g.entry N) (g.last+1) = true) : g.ready a 0 0 := by
  have ok (j : ℕ) (hj : j ≤ g.last) := every_ok check (Nat.lt_succ_iff.mpr hj)
  simp only [entry,Bool.and_eq_true] at ok
  have all (j : ℕ) (hj : j ≤ g.last) : (g.unit:ℝ)*a.lever (0+2) (g.cut j) ≤ g.val 0 j :=
    transfer (y:=0) h pos cap (ok j hj).1.2 (first_point h pos size hr many (ok j hj).1.1)
  exact fun j hj => ⟨all j hj,cheap_bound h pos all hj (ok j hj).2⟩

lemma cover (test : g.test N = true) (h : a.Good) (size : 2 ≤ N)
    (one : 2 ≤ a.countRow 1) (two : 2 ≤ a.countRow 2)
    (three : 2 ≤ a.countRow 3) {r : Fin N} (top : 2 ≤ a.level r) :
    a.x r + 1/2 ≤ g.cut g.last + 1 := by
  simp only [Twin.test,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨p,op⟩,e⟩ := test
  have pos : 0 < (g.unit:ℝ) := by exact_mod_cast p
  have ordinary (x : ℕ) (xt : x+2 ≤ a.level r) :
      a.stock (x+2) ≤ reserve N (min x g.stop) := by
    apply le_trans (supply h one two three xt)
    unfold reserve
    omega
  have loop (x : ℕ) (xt : x+2 ≤ a.level r) : g.ready a x (min x g.stop) := by
    induction x with
    | zero =>
      obtain ⟨j,hj⟩ := h.level_range r 1 top
      rw [Nat.zero_min]
      exact begin_ready h pos size hj (many_of_two one) (supply h one two three top) op
    | succ x ih =>
      have lo : x+2 ≤ a.level r := by omega
      have stepCheck := every_ok e (Nat.lt_succ_iff.mpr (min_le_right x g.stop))
      rw [Bool.and_eq_true] at stepCheck
      have q : g.next (min x g.stop) = min (x+1) g.stop := by unfold Twin.next; omega
      rw [← q]
      exact (ih lo).step h pos (ordinary _ lo) (by rw [q]; exact ordinary _ xt) stepCheck.2
  have eq : a.level r = a.level r - 2 + 2 := by omega
  let k := min (a.level r-2) g.stop
  have safe := (Bool.and_eq_true _ _).mp (every_ok e (Nat.lt_succ_iff.mpr
    (min_le_right (a.level r-2) g.stop)))
  have d := (loop _ eq.ge g.last le_rfl).1
  rw [← eq] at d
  have half : a.lever (a.level r) (g.cut g.last) ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ pos
    apply d.trans
    have sn : 2*g.val k g.last ≤ g.unit := of_decide_eq_true safe.1
    have dn : 2*(g.val k g.last:ℝ) ≤ g.unit := by exact_mod_cast sn
    change (g.val k g.last:ℝ) ≤ _
    linarith
  have single : a.load r * (a.pivot r-g.cut g.last) ≤ a.lever (a.level r) (g.cut g.last) := by
    refine le_trans (mul_le_mul_of_nonneg_left (le_max_left _ 0) (h.pos r).le) ?_
    unfold Layout.lever
    refine le_trans (b := if a.level r = a.level r then a.load r * max (a.pivot r-g.cut g.last) 0 else 0)
      (by rw [if_pos rfl]) ?_
    apply single_le_sum (f := fun j => if a.level j = a.level r then
      a.load j * max (a.pivot j-g.cut g.last) 0 else 0) _ (mem_univ r)
    intro j _
    split
    · exact mul_nonneg (h.pos _).le (le_max_right _ _)
    exact le_rfl
  apply (h.lowpoint r).trans
  have pr := h.pos r
  field_simp
  linarith only [single,half]

end BlockStack.Moment.Twin

namespace BlockStack.Moment

def samples12 : ℕ → ℕ
  | 0 => 817018024074050055583453406875052686497705
  | 1 => 115710977276357113998930512143786778390519097
  | 2 => 158136702229062387094638273864988388881908147
  | 3 => 169493626226988292956781063415809574071545466
  | 4 => 167674136406435427210175531752735104247015146
  | 5 => 154825754786921679109832288806848643558797294
  | 6 => 133174608613316424072533956188239688600769004
  | 7 => 102380755798954214039021214157438867453713350
  | _ => 0

def paths12 : ℕ → ℕ
  | 1 => 21542142466
  | 2 => 21542142466
  | 3 => 21542142466
  | 4 => 21542142723
  | 5 => 21542142723
  | 6 => 21542208516
  | 7 => 21559051525
  | _ => 0

def net12 : Net where
  d := 2
  s := 500000
  p := 1075000
  last := 4
  val y j := ((samples12 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths12 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified12 : net12.test 12 = true := by decide +kernel

def samples13 : ℕ → ℕ
  | 0 => 708440996841730645986459872802399093934041414895747175
  | 1 => 2888370702805102763512323737936175176669875727295122414510019845
  | 2 => 4234746254372067179334970012097983174092869531578068847304925072
  | 3 => 4620141469648108346108129037340292611945102996299084046321466559
  | 4 => 4532481743845530521626248093096189545515087790489591004672437480
  | 5 => 4254701160601714691190050669144928031035328894551037101842414384
  | 6 => 3780723485451564791362228700889570703377106818189995859523614165
  | 7 => 3169986594746747662406371354957645733748623150460554317533924271
  | 8 => 2002012551579373265959966832667684223105339418513087821583131803
  | _ => 0

def paths13 : ℕ → ℕ
  | 1 => 1976943448883714
  | 2 => 1976943448883971
  | 3 => 1976943448883971
  | 4 => 1976943448883971
  | 5 => 1976943448883971
  | 6 => 1976943448949764
  | 7 => 1976943465792773
  | 8 => 1695472800892422
  | _ => 0

def net13 : Net where
  d := 3
  s := 500000
  p := 1554808
  last := 6
  val y j := ((samples13 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths13 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified13 : net13.test 13 = true := by decide +kernel

def samples14 : ℕ → ℕ
  | 0 => 2019142763500238141819370221816624068777653315399166833993638604
  | 1 => 10607957182392404930488717120888613838108740017241409645683876443880168703
  | 2 => 16811117392976486733526481914800393049919215653548804388826011408685182195
  | 3 => 19120128985540367473006595109384370948064369383429877813727160303910614644
  | 4 => 19124307777097734503876472525195361077988664342884351445819287267808859952
  | 5 => 18302325962728785242823512299213824639394280461607746785764588864469751373
  | 6 => 16857218900804307064010209641711061147241918900408173672644035171163813718
  | 7 => 14853744383259779001464176251375625234641268078335334895067129883405552078
  | 8 => 12393784048562509514809153004476055681171885255844333040929929015020973023
  | 9 => 7116805846149985795419629307188008889284441788306127328059559291899178761
  | _ => 0

def paths14 : ℕ → ℕ
  | 1 => 578437695752307459
  | 2 => 578437695752307459
  | 3 => 578437695752307459
  | 4 => 578437695752373252
  | 5 => 578437695752373252
  | 6 => 578437695752373252
  | 7 => 578437695769216261
  | 8 => 578437700081026566
  | 9 => 506381209866536711
  | _ => 0

def net14 : Net where
  d := 3
  s := 500000
  p := 1943000
  last := 7
  val y j := ((samples14 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths14 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified14 : net14.test 14 = true := by decide +kernel

def samples15 : ℕ → ℕ
  | 0 => 16563942602449392490740353115363986275330079894376564277973064137152292482886304061
  | 1 => 242740487894481057417771137727456465165287741608406554678866819646953632089316114857205966345
  | 2 => 420587753189102820590954181039755190992959267107089802780218424819720133547245951614224570089
  | 3 => 481033911324415544956524270552082161083709758144090052392683914719758429265085393655846882771
  | 4 => 487425509556058598834394882642659339803264748575796504821262518676725433128698847733807958024
  | 5 => 468471029038334399411664859392171525364268170352299026568130455551039926796309200131465560368
  | 6 => 437613614177028385560731451843057447728262212853665521723282460220782224208677873928215762002
  | 7 => 397036016656723078822570996271696096819576018680477545123193161825997378335211385359501047144
  | 8 => 347349446735261839976405231465035593961008517472280190829244163163787797966686232586678033411
  | 9 => 277231843612606857322836875794638701318629639945491996054709293159721664666126625777618479768
  | 10 => 156973614465120138694724759709740261460771759064911910677854538986020048192523018994253921045
  | _ => 0

def paths15 : ℕ → ℕ
  | 1 => 47390263963055590408963
  | 2 => 47390263963055590408963
  | 3 => 47390263963055590474756
  | 4 => 47390263963055590474756
  | 5 => 47390263963055590474756
  | 6 => 47390263963055607317765
  | 7 => 47390263963055607317765
  | 8 => 47390263963059919128070
  | 9 => 42667897481294097352455
  | 10 => 42667970104045735577865
  | _ => 0

def net15 : Net where
  d := 4
  s := 500000
  p := 2357334
  last := 9
  val y j := ((samples15 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths15 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified15 : net15.test 15 = true := by decide +kernel

def samples16 : ℕ → ℕ
  | 0 => 870326434689634951713115372203034186368350760854992642166970127
  | 1 => 8572912567339793752451868180845440822715336343621610080153190637916711168
  | 2 => 15713254444577481553579116761144155868365642749814442467410645216457217666
  | 3 => 19009997603517467447417292417408909190736092769050601860687909860853547579
  | 4 => 19716483005958867703620651389790514520260614890946224376251417701837263467
  | 5 => 19424102384143788058105333963546864549807863532418486880970515575850115825
  | 6 => 18570415672486109412405062460926454205549407565286180802416723326860609263
  | 7 => 17160113901752517181150920381155870480322126181651020615546658985836776024
  | 8 => 15358650264697459634153425391899383729366869649406343016166774763435298408
  | 9 => 13302576891230510682651573529855831163770847787127176619367989049970953172
  | 10 => 10997177930841925382185660651694660497030196440078792483815868120495919812
  | 11 => 5501985920251684360906463523217730806715873062681437125553281322832135440
  | _ => 0

def paths16 : ℕ → ℕ
  | 1 => 578437695752307202
  | 2 => 578437695752307459
  | 3 => 578437695752307459
  | 4 => 578437695752307459
  | 5 => 578437695752307459
  | 6 => 578437695752307459
  | 7 => 578437695752373252
  | 8 => 578437695752373252
  | 9 => 578437695769216261
  | 10 => 578437700081026566
  | 11 => 506381209866536711
  | _ => 0

def net16 : Net where
  d := 3
  s := 500000
  p := 1785500
  last := 7
  val y j := ((samples16 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths16 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified16 : net16.test 16 = true := by decide +kernel

def samples17 : ℕ → ℕ
  | 0 => 1989192319948107148083876017352896679308701651246064809952681864441828074508462955
  | 1 => 192042859832451890416133980951030779509916084617263366155574986511688964470501076740820053694
  | 2 => 389669167573929298103170475401012876292784882016035094783700121916863111780161120949329976884
  | 3 => 472634121860825034357981538709081657795089347478571966487876414318846465879424112370200680679
  | 4 => 494461638709178570036181229438870323719599565995610431953799610501803880050168704045479938520
  | 5 => 488916484619007585639919468079388060091176007259692893438651529361155166436808213183282764291
  | 6 => 468481472826182633881403991686848122793258450952015797138622708619247553186014492491705509246
  | 7 => 437006879828517780651513181953003795882042267141617667523665810256993367724672735779050095390
  | 8 => 398729899601206093474214080083910494160421629640216825520154729038516405320577804855287336390
  | 9 => 355630375948828342762039107857880108679755263438879054307789958892037649063365843816514697353
  | 10 => 308461753574513049284861747869610766064977473384043203626217691661518476519317072748620142330
  | 11 => 229195889519837733232565045310143901620379124492612230906739730662131466605764353319420088031
  | 12 => 115861394471260121704455859563454429345288380337657268210731378134607921648935866405994641450
  | _ => 0

def paths17 : ℕ → ℕ
  | 1 => 47390263963055590408706
  | 2 => 47390263963055590408963
  | 3 => 47390263963055590408963
  | 4 => 47390263963055590408963
  | 5 => 47390263963055590408963
  | 6 => 47390263963055590474756
  | 7 => 47390263963055590474756
  | 8 => 47390263963055590474756
  | 9 => 47390263963055607317765
  | 10 => 47390263963059919128070
  | 11 => 42667897481294097352455
  | 12 => 37927084536929542735880
  | _ => 0

def net17 : Net where
  d := 4
  s := 500000
  p := 2155177
  last := 9
  val y j := ((samples17 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths17 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified17 : net17.test 17 = true := by decide +kernel

def samples18 : ℕ → ℕ
  | 0 => 12826976477983113536023021584372400475520395287046131182075467786511965497
  | 1 => 155995876995302580486813971733628606020973923473847745943377203439411619601704091386273898294
  | 2 => 355925785972767378794959570579248762424402408607613909489505056522385770913015995219357483657
  | 3 => 447674463264336270665263118187675699810315781081070839613640470101213617921826581395056982945
  | 4 => 477404446342223078178278271298685836578075401857529253089553432561815393909333603703064370603
  | 5 => 479959195805864680022006930771327558523055875644189836034216890089472716182740074260171105058
  | 6 => 464471555570300718678626799968207312294463094860213286716049619302115746531392555077207311790
  | 7 => 437912505443137511580749819318522454397344331079519416590446243577386333842186712370691567179
  | 8 => 405648163146108455237234523529659047544962812645321120048703724468001806708703387358381512162
  | 9 => 368788056819923189958158292180792427153609802410977141552042139842428425545881821245031381447
  | 10 => 327925493085658771062590408348940432348529235227482015106972699432491906664645063508609331160
  | 11 => 277253725835013982787617878540555991687248583320003120867645678110932387548965148273788527713
  | 12 => 197360239856889336318676028281563912307234144214327567209617950231836217988215825528252210027
  | 13 => 85467982194235903112474856702093640349611130557969603002900383272411389760942044889804654960
  | _ => 0

def paths18 : ℕ → ℕ
  | 1 => 47390263963055590408706
  | 2 => 47390263963055590408706
  | 3 => 47390263963055590408706
  | 4 => 47390263963055590408963
  | 5 => 47390263963055590408963
  | 6 => 47390263963055590408963
  | 7 => 47390263963055590408963
  | 8 => 47390263963055590474756
  | 9 => 47390263963055590474756
  | 10 => 47390263963055607317765
  | 11 => 42667897480190273914374
  | 12 => 42667897481294097352455
  | 13 => 37927084536929542735880
  | _ => 0

def net18 : Net where
  d := 4
  s := 500000
  p := 2032000
  last := 9
  val y j := ((samples18 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths18 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified18 : net18.test 18 = true := by decide +kernel

def samples19 : ℕ → ℕ
  | 0 => 300928534100020293236820060249627111196109955795592557803659908992262523489987772569562141593201124011
  | 1 => 14178457320364945247542514685964889110938796267806919303966672021215366449945684538490172181398131765086180923496696351164
  | 2 => 35199585240235039696538949970504423862203104131590074454064624388454207425535290411249055738422198360575230965076864665245
  | 3 => 44638099414966001624078457879291077237672347657329209724675943036570715580738925766008931826274516748163281694533800448659
  | 4 => 47722961284870916997954584647319794803216693366191274033414751170036469074610273901160515012237234246993107054112171720887
  | 5 => 48451858997684204686560153625352834274741221238474001852904472049018590262924660220425359774807282357240446937141924819497
  | 6 => 47836281454488571064597881439154374343402885058448744612054913237622166759562015623287259206139660649174351660464506908660
  | 7 => 45408093419770888180536874365779948290784911872178435674064140425848638755767613317509674484898130431900603398036185068770
  | 8 => 42250692456168365561256202308246928459902669279639158869774440317805402785680476265040855074962359910972188835809167548353
  | 9 => 38808217977612125794949971685539302835570728430010151273314495587924470422870290539153471528616229366184416409857477785869
  | 10 => 35159631604567640843059104696173663822768794148499036780462984219517060063618702196890844157485461839560352580791017711879
  | 11 => 31252962090842812000998887864714025689427553811803705831022811314645677266068232769717364736881291166221386559223092375343
  | 12 => 25417958393755780625020493993272302015354472773374731488675608870405166005973804490456442806175755139438857450225104812638
  | 13 => 18272601578406965765637697631288984301967881381880508060297314079061138524882665495351724888238698257301180609808782966937
  | 14 => 7416560828648739897649358509699226470225480554874523072138839689251498580256539078040494131263658839800002585739418037444
  | _ => 0

def paths19 : ℕ → ℕ
  | 1 => 1033693278377572253517280903939
  | 2 => 1033693278377572253517280903939
  | 3 => 1033693278377572253517280903939
  | 4 => 1033693278377572253517280969732
  | 5 => 1033693278377572253517280969732
  | 6 => 1033693278377572253517280969732
  | 7 => 1033693278377572253517280969732
  | 8 => 1033693278377572253517297812741
  | 9 => 1033693278377572253517297812741
  | 10 => 1033693278377572253521609623046
  | 11 => 1033693278377572254625433061127
  | 12 => 954465115863308199610689259528
  | 13 => 954465115863380539783527336201
  | 14 => 874927473098699508483999075083
  | _ => 0

def net19 : Net where
  d := 5
  s := 500000
  p := 2849211
  last := 12
  val y j := ((samples19 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths19 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified19 : net19.test 19 = true := by decide +kernel

def samples20 : ℕ → ℕ
  | 0 => 78651315022762720875590556080902610134686808488985091001659678324719869365151497527589275720186967742
  | 1 => 11094028871987465804965287251209432261189508112905017604592037596782616233813951371500995185345491718398062627622590530689
  | 2 => 31896042235675034044829667916129318406168427977484917301936162471389343796994501681826949382317248340415053000906741361968
  | 3 => 42039812919525868146782497183046976922393672271929908025786580406707110402354717205227841647291685440083631142767663774620
  | 4 => 45755776722900141818482843436659629485952019529960767699122689755321173147483361616697200927532345495933577518261879379477
  | 5 => 47080078151524791711330232654499625340002917756409837145761946220804077390473455746857734842591775692037394034243503478772
  | 6 => 47057658409861249855689978367219476931692238108975571525785406786203815489334192205184135466071448779583309111071628719565
  | 7 => 45229681135716678092836006022065938661339892814793258323164515292545597246274329215910665156853990321735790000679154047095
  | 8 => 42655587471998730007429604017029419205203716041001194279160238822419101916720429075009115256790525393448269310453350343339
  | 9 => 39349286326881439732670345774188081681371629498205849499682539879113842768262628289290472175538351320879745246408257861052
  | 10 => 35692110316495892740441738805010331474168181871188846414728703512449979429107195871507667784724436523858579308508214631866
  | 11 => 32083950401831797640423079762616180708926677158464736732070936943716455760164059023179377566278459337585722096184087387602
  | 12 => 27490188704119037792775231690217202204952249171225469186984122890533542271316891931539086205018059393966031912405590667908
  | 13 => 21457820358058915609434363503185990803763842386014647037358297980308480897795842030900202415228419176911326627776281653764
  | 14 => 14839307767684756811618366573403530773345228239356637225293236475696113291298218952039616522037797264490239784024468296763
  | 15 => 4111796362169095304822985867101037142587512310599133629738974990875754451648229331609840523763762507755491281049554330915
  | _ => 0

def paths20 : ℕ → ℕ
  | 1 => 1033693278377572253517280903682
  | 2 => 1033693278377572253517280903939
  | 3 => 1033693278377572253517280903939
  | 4 => 1033693278377572253517280903939
  | 5 => 1033693278377572253517280903939
  | 6 => 1033693278377572253517280969732
  | 7 => 1033693278377572253517280969732
  | 8 => 1033693278377572253517280969732
  | 9 => 1033693278377572253517297812741
  | 10 => 1033693278377572253517297812741
  | 11 => 1033693278377572253521609623046
  | 12 => 954465115863307915928065672710
  | 13 => 954465115863307917031889110791
  | 14 => 954465115863380539783527336201
  | 15 => 874927473098699508483999075083
  | _ => 0

def net20 : Net where
  d := 5
  s := 500000
  p := 2705000
  last := 12
  val y j := ((samples20 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths20 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified20 : net20.test 20 = true := by decide +kernel

def samples21 : ℕ → ℕ
  | 0 => 11296970575197984752628948225562958463405483875145585900497843034463810101318604586364339484086648852137415426154696577594596737180
  | 1 => 4412710709451346394838531629294974047024801029743019539208846709934661704432402561169449548926822322903198780448786359034511219394182232998005301598270785199287
  | 2 => 14828686973031171171738382464099006812774277219449303771360698262745303068257886383158693313409756995183493169248026008634940310697914964414402945175947849203306
  | 3 => 20219202297950376341644776743779160642610162112675553596078373532814669992141609424719432628797367130128271733001845049233419462922224302605590486352500247061110
  | 4 => 22296567835655553333762486607070821374403622830412916932333761136008311639130248584595888952013388446212462785190550782048154457614633325867685883915353079898979
  | 5 => 23095632965094678429745929904218122986563563925866179830759045389116099094135574726541539106081944462569217020453370886609485842425175214648253132203322341818624
  | 6 => 23376070675801692863577136931790830775482605784870616826252484633287628024220208694718393105819747911752849018969372462674706169243956074011902986809435328506124
  | 7 => 22675150700422640399876089940137058214371874932462398445722035695607645451080091663533874928970383770299951989037323245956528813127249237619171460626370991603748
  | 8 => 21727915885479358572737743923431742539228181649216414702739933639893637308258007751364997703779364780162237646746085321734823135861723246024661212010837478118451
  | 9 => 20303778750136718523985529073074763424475527997344447468051699958320088668301420129520067044572913950517792630717197862026131767108612996826140546981209775533645
  | 10 => 18609112274118150097906726462261194391359775266071533063264379818564650896249601212908632405560888892021229020060990436893227987238228634300671394516349224372465
  | 11 => 16716037056295409739598479022650189961033549723838543420501408602381855389450414447091142003891154568864860816087336626262604809208571882074627545609708074978645
  | 12 => 14662912835239373322945957290416185943637562464653364812058096789668401769559612061094597666860546143991223460876685736756933874818409110126345343466342134439760
  | 13 => 12380139679979637025470839780560082313422551113973244322632599246118533149341564396116624861862479947253862899581533047950710662305562450349750784946537382944521
  | 14 => 9940977852988638200323254546779776279180100244880177560627559714934221978763711132202018647711782789920319165881539213717534346834074034958241439210508408299084
  | 15 => 6501097465297515808882032254115855939147614179117725477503598155046619913306040653752632328220901655313680248498994639068327413242982254356270494305293688390234
  | 16 => 1287136155327118393998402394973315880543260475463541727645316605744390404009292832057649907801887944998429361802862425226725452162720192367897293256233395652863
  | _ => 0

def paths21 : ℕ → ℕ
  | 1 => 5465863688107879821295840778096514105858
  | 2 => 5806146055028818284759215385528282317314
  | 3 => 5806146055028818284759215385528282317314
  | 4 => 5806146055028818284759215385528282317571
  | 5 => 5806146055028818284759215385528282317571
  | 6 => 5806146055028818284759215385528282317571
  | 7 => 5806146055028818284759215385528282383364
  | 8 => 5806146055028818284759215385528282383364
  | 9 => 5806146055028818284759215385528299226373
  | 10 => 5806146055028818284759215385528299226373
  | 11 => 5806146055028818284759215385532611036678
  | 12 => 5465863688107879821295840779204666263303
  | 13 => 5465863688107879821295841061783466412040
  | 14 => 5465863688107879821295913401956304488713
  | 15 => 5124252093191156446719039638826996402955
  | 16 => 4782635306057425306089155266805714783758
  | _ => 0

def net21 : Net where
  d := 7
  s := 500000
  p := 3303667
  last := 16
  val y j := ((samples21 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths21 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified21 : net21.test 21 = true := by decide +kernel

def samples22 : ℕ → ℕ
  | 0 => 214293598850390793740837502482610075540189915697635167147950552710853179659153770345655310040
  | 1 => 5722195757796884393276015544233938371967379917307751178814743175302165853301168937309171716952511840845727760462382800711
  | 2 => 28914531827937080885829943024053515443960076722651684372376829769842392308301675114784794700259597662871198467198713242908
  | 3 => 40610938566423483843713177604157626410609194996973692012337465635613035793578388416119751972176563926628406831150073388738
  | 4 => 45460655696458047327968103555048502463865546324523267319287172125116896115610084393001429588677374635764733046384354487068
  | 5 => 47877023129241750245494302214566101854676214065704245572957160844008067101810333908628333556154285307719847167640845596461
  | 6 => 49148801683485720572416247115741977785955028869080071522656918855523195808416229395694142166152891433786446517577246740399
  | 7 => 48498353364906347768041473980983631527721513229741000896454707145822046590821131268111046860852131355651802789113909291529
  | 8 => 47089928652884117081501593833072501414346895683622791495434739909246002467985817426622487711104657777090061217050485267109
  | 9 => 44790939796547381992802775042905327307743805557182626734203893097067542728473099642850367734710888011447317338463685154116
  | 10 => 41901275465102550679677194175277887994817254676807736800242675404091336427199056615076344222191144623424315084856014524167
  | 11 => 38363132915450962278297272851107823016722225425390977172125210071797239666946552616477214963239067563381848012180450970727
  | 12 => 34526401962765080864516482813324205098492198277242492347438833933810082781824827104633432928921213822461731570833850285783
  | 13 => 30789752105855177757534606852960043684567628302619805247100211808672149069554876373834444251702668165672061788031177357660
  | 14 => 25594991607637399777285599400480613418499172467046444624525786021981636303983317968759612455652002994975551730486037335459
  | 15 => 19729451355851654511502438996427251693805236527507574335791757027569632758412142231891946853563614683892317137894820356622
  | 16 => 13418707835949191061588372613062562920156218141927359319777133482547009601621469860793820630423659942000587274790694667539
  | 17 => 2552264956552695116632890971317694069275352460487418129754633846983060108888140867339750390051532149686485075958228093575
  | _ => 0

def paths22 : ℕ → ℕ
  | 1 => 954465115863307915923736953346
  | 2 => 1033693278377572253517280903682
  | 3 => 1033693278377572253517280903682
  | 4 => 1033693278377572253517280903682
  | 5 => 1033693278377572253517280903682
  | 6 => 1033693278377572253517280903939
  | 7 => 1033693278377572253517280903939
  | 8 => 1033693278377572253517280903939
  | 9 => 1033693278377572253517280969732
  | 10 => 1033693278377572253517280969732
  | 11 => 1033693278377572253517297812741
  | 12 => 1033693278377572253517297812741
  | 13 => 1033693278377572253521609623046
  | 14 => 954465115863307915928065672710
  | 15 => 954465115863307917031889110791
  | 16 => 954465115863308199610689259528
  | 17 => 874927473098699508483999075083
  | _ => 0

def net22 : Net where
  d := 5
  s := 500000
  p := 2512500
  last := 12
  val y j := ((samples22 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths22 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified22 : net22.test 22 = true := by decide +kernel

def samples23 : ℕ → ℕ
  | 0 => 659181471105931178197566799017396690698345077873261349021465489309573997365109376034054517038223955740020071708917925097636686886826396090894074951096694931468
  | 1 => 533732553867322172471740852185480468161151816140063876935055374534775422557300320975218971611359197728227419506016290217386373565243704808587970914225402755926283767406060100674976328225261714518438
  | 2 => 4959596512739491265159105211374883654509131226196580367666704676657616606328206424620504088009502793638491756648642507797584838718434898942781541156403566128772511892380503887920692279464295501490088
  | 3 => 7194380301513047385834876654084254523768465748609415972802301097424726285110756286366898311525047548156695900451291711516331808207898051668047437456621263077225705776326367391021124191735335952567029
  | 4 => 8165486662355600139753871121591199237431763851168238379497109207798757736297046900703113298734045934010709106967370310812322200708189046976062408017466978846958913626868547855092961201210925138969654
  | 5 => 8735034374582884720533225245413606806474873325021471014331963633227285079458714234178539222970712632212527292064876473221483517753837032970259067455744185933027591825114918020943140642265502742854372
  | 6 => 9085156067644333748644224410511637683307054124586307182905401942484515886310239643624540037981889721493296930430319061157455852291145878659087997938615416597414002671701900761323870484868168622072357
  | 7 => 9028312619968075935792437010453557193823214528988648585951105299896578695745017872435469843902113847603378114363362766713199532128170595702100892198063420932708228417915894825110322352167381144405799
  | 8 => 8868248515718589106526368407653350620724397535515221352071512204315796102537915159321128611650661427235881081601779980863289532932594811919911299636703257856673184090448615414865782939458966038798274
  | 9 => 8504252440693877550385703604423961730085873032565103634382632498146993088339522684410768858776736295678863112419579916506730091090233636449929732643205702879288989255402809537481877624816001953976546
  | 10 => 8044353863857280977174265242263244973012566370003156652662277800538860703040588292005741213019276692969655588557964418904535434259455205161978901051666426459157663780333368263359481924199168013030195
  | 11 => 7450538529979221129988361324864344602403266940430873045227372748402198194559994385811344868307048871553411305422296503821935874703543226170755030824938559362946470390412192082391198305636963563041988
  | 12 => 6797931586283140816338177029366326698770780625134091407842855000240381562939338826670849888459311356652322511746539704646854961398939416716804031537158342829026931113597790174842555175394525513681127
  | 13 => 6050202318122787022131083014145575099594663806253134235213184790506389453462026484890781695695262072083091530072805319487186545420439757199480054828488341166167759808864644726908360621204054213202487
  | 14 => 5143417245158271076315404178561150042379859505322304786066042025944228062820084574571568670829432653295228342128054230159975944563059206665530632128653086817975226509772950477102604135240640790683312
  | 15 => 4297312632423235891426195940690154155912298756933997055467324428358122273064562311285661668153957869960307283858045690454304373291121658453283048490926656049252288000066353765879302728059060246910253
  | 16 => 3295437172085075490676750684734734021170901809780922228153347703817996140354746906361305608804850254580834372668886769919090222778015435584428687034814412672298763061144512131283264487277860474401091
  | 17 => 2056406048387696276722292268572280414603198167960797849054335842931214583674480903815366056589370972747114357476796875580282545696579503296762392087990922454515744626984361759757038713799355376242439
  | 18 => 527676035626111762521224628799438142146152819674752200993170771084450389473084159724751164650576239647815810890641906192031725632424183784473998121292979233573370526297857306927326522018245
  | _ => 0

def paths23 : ℕ → ℕ
  | 1 => 29344637850020600063111306634518206754014084923906
  | 2 => 30806139487351502981314991467234489773670017467139
  | 3 => 30806139487351502981314991467234489773670017467139
  | 4 => 30806139487351502981314991467234489773670017467139
  | 5 => 30806139487351502981314991467234489773670017532932
  | 6 => 30806139487351502981314991467234489773670017532932
  | 7 => 30806139487351502981314991467234489773670017532932
  | 8 => 30806139487351502981314991467234489773670034375941
  | 9 => 30806139487351502981314991467234489773674346186246
  | 10 => 30806139487351502981314991467234489773674346186246
  | 11 => 30806139487351502981314991467234489774778169624327
  | 12 => 30806139487351502981314991467234490057356969773064
  | 13 => 30806139487351502981314991467234490057356969773064
  | 14 => 29344637850020600063111306634518279377873875306761
  | 15 => 29344637850020600063111306634536798462120422935050
  | 16 => 27877427221918873305383389876350308210780519795724
  | 17 => 27877427221918873305463239436217625602002248404494
  | 18 => 24942961277114076470676221145024563535461248733457
  | _ => 0

def net23 : Net where
  d := 8
  s := 500000
  p := 4280000
  last := 20
  val y j := ((samples23 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths23 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified23 : net23.test 23 = true := by decide +kernel

end BlockStack.Moment

namespace BlockStack.Moment

def samples24 : ℕ → ℕ
  | 0 => 666708092046225860903112720982068268939618661267694729534863683871046382266315826029265916289523230238840935878459627365777778403613577851578317121511837401879611462045728681404224345676618550132503919036983955730155234896910531609792911818887244
  | 1 => 4287138609945730707719308045953606402716240546834223566546821675671100278876168035867746002785032284632642951626588892221432385352368940384418036020485008115773887814423494619608164277261878596431950882367234747612019918864898968888362882915931470122154875569172698580164558206922535796326678090085833677707796839
  | 2 => 298638536273743945602985360904523024414340073494595607711587003975518961494842062443019944258773179208354261126140345570733467527059556885947811801797448892616350104957183496485282386146219040908636384547281089860758185450349368303057073007916476733801890588996158508630726194514802933260995720798329344137313907241
  | 3 => 445085989618771769127285320416087290953984523220596130932794404281646322181437960735367467908899104321772301060898128117086876640268984023464028990077974981622253272747971785754352771777771806527482787001953786001621206835917604660164929734572050217434466985787279001707258109039145634416785200696513602947377734574
  | 4 => 514193807972351268406026961355954845844059597962388830659765056090728171825188922004365800202823302963060102879085127764746793716268790251297486472152399010380520703117645868219780246177529798489789021285240168162782211977514732809021710779786559873983843364048758616814014176393210356162731294942425771811283814943
  | 5 => 555927254109645660285164921143907877201547700131490120566098248746904491860793825479843787571601114789658279966633280816046136863733654382780432873089040918891042152038232493068421815891061312689414968720072763871864063167657267768788314409539273188090477486749520384514789843921789812759651734383057702147005390473
  | 6 => 580621984939759875517406711774039461457982363499698987023796325210945063369169209897228423639032638047814348844344408333979998328067775672270348612578080169641728338477941983882015062587783813932214105595867794741450150205820725709985226790813705775020691727974869926058580232182984297176028534072268147122853651418
  | 7 => 584038860281855675314031630198233339884387159727746563087417926880366585466369804848104361117314697031041338520638839738852837263078874804839531056580907848983050280043448177409056367503219534538641024223301403404973129970431110710915670568979080007304477307803543201949055378846607324062432579229919435068944643581
  | 8 => 577842571582335414619668100229664765108398530564023619663832380633320157497523027328545179419417532230599758055952723942244428190153608873278844023643145130188998941543534376325103920725581331687512666797459371263447566216712360270151018387742101500471077957155994908171208720264956315128771990129985058510802172398
  | 9 => 559441923956717794936080933437379521922641524293089142841442434152873787794621555323502552003049178377610944086995198469234357857068492021860156500177372364230164754289240671052875659809872841480197234401015863843286083901221901164735693392594019046078272158589750398923000534026862793977635502567630968838160364519
  | 10 => 533438292753667348614386991640967977885258716155168436848743029992215191174178529168473169429732412987388673854556243804883868901807197183057021851248351020457079831874909958393157633068729883309463107751747318596506970894997779552729669312392055892216366222645869676548498005743391841706125401692994921164638700059
  | 11 => 501399625926237179323878285262726100669464888758041529565361975752227623521704066618662573708276954172006489951102866381936696411881365034030055123104859468794083399567928182747323199401447204872614210715797625934485079730184828991614462715962770009649212324596422734924516043769063609520324105823345501004709258220
  | 12 => 464810098926696647446033441296083028550672526150467833517710909774859343500609671819923823337192084622863496139263719072270389975592059534462247014017631570186352173823915769955278826385665615087992477194535982077417435061784729324673038478820193254286073097634790277115079610330486881311448399185632231045353730205
  | 13 => 421863749231190357440432609633528216195138955752536721793834542760495440034302951347379601439312932889409155276536345492571274414104108152516160839862898874192134941653751730955098950603021983580079244203158088989710645495656028663650637103108342710824266953985441169873513614743780369593670361344070084435067423051
  | 14 => 369133274878723774481984184878209334889624627109863716015780862489682600249590033102667222441283960512762022840894015393215716883006699803658466812318507416853485516378677710290361419319137845723777755567095556199433031750303750650535216938846642139858393284321309019125200121444234793692071662897556506316090972678
  | 15 => 313478313334249669543733767001600121851462810724690152060525158415114393466515271878729266249875398496628221148786496276731332902694655842782884633721990943946334007455009646742957043037981498502290076819309285610874290676789380418348050069255856116019746637116683099466421445767813286614690819180777765896131162213
  | 16 => 258373445889171512036817888232899618817649523039727052050192650061640449464729393414423095507300582810872777924348299941010434687779411228285864893613134443082764395160978400572220706707280144676864572749800038701943734590111265561830034314786993779782787381729201461442896287396221204858921963216160851380858541179
  | 17 => 194933214683736526251120520639746421109678272404438262947956146599845291902562292905237581637954779033183452020573668839832517120272689183954468055945771275674193084116464123212009697877544584898009526703378944118864713113325987943454050058790403333400618288301378969629866719684184952616530829782606982513008869984
  | 18 => 114120796096201286889640204957590498574185675416978051520402715441344196423104249290436413793274617726775788463124626229133063059148730672756502838067387885445844101188461107317110584726824889039439530255418224468222088635860516190941133358810406017504671129705410090195433156381737069687766078235183705676619977219
  | 19 => 17421516143433548269108296384306407140359059988991103878640806505966020479366695218854986716884771265116294469371694624022796227394435958214803166196751890950278507157881399515103649440288110460776797535188898810882596663217658261672466912979128098453440295366743916457564277193924149567671359486733507779
  | _ => 0

def paths24 : ℕ → ℕ
  | 1 => 3603631444759080196409161746544519572077174356268014133567259828158438364611074
  | 2 => 3835667936082295853644677040722085574923766161476895420099454127361795534553859
  | 3 => 3835667936082295853644677040722085574923766161476895420099454127361795534553859
  | 4 => 3835667936082295853644677040722085574923766161476895420099454127361795534553859
  | 5 => 3835667936082295853644677040722085574923766161476895420099454127361795534619652
  | 6 => 3835667936082295853644677040722085574923766161476895420099454127361795534619652
  | 7 => 3835667936082295853644677040722085574923766161476895420099454127361795551462661
  | 8 => 3835667936082295853644677040722085574923766161476895420099454127361799863272966
  | 9 => 3835667936082295853644677040722085574923766161476895420099454127362903686711047
  | 10 => 3835667936082295853644677040722085574923766161476895420099454127645482486859784
  | 11 => 3835667936082295853644677040722085574923766161476895420099454199985655324936457
  | 12 => 3835667936082295853644677040722085574923766161476895420099472719069901872564746
  | 13 => 3835667936082295853644677040722085574923766161476895420104213604637018065406731
  | 14 => 3719875846844979658221106055713397667070496176811254857278422725810850303314956
  | 15 => 3603631444759080196409161746544519572077174356268093984345553328006627991621134
  | 16 => 3603631444759080196409161746544519572077174356288455932810395789294982879186703
  | 17 => 3487385275826115956212887854078140734165679664722207263992920404171443525521938
  | 18 => 3371139099991405369226050174177011787831439493362738541003044158692170294170901
  | 19 => 3022400572406182732310935200854222410475941246801974879398547761398705062287898
  | _ => 0

def net24 : Net where
  d := 13
  s := 500000
  p := 6477500
  last := 32
  val y j := ((samples24 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths24 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified24 : net24.test 24 = true := by decide +kernel

end BlockStack.Moment

namespace BlockStack.Moment

def samples25 : ℕ → ℕ
  | 0 => 2335818255588404246944662075079703117346142783523159448978670645607815824655648462277193800586138982063216709941
  | 1 => 274337281422032637550288356455379584582553314121074630155714136631802580524440377856548506149700776800101816857665546597109784383736694972595
  | 2 => 2074685991693170641871824824790496443833813537475152228882554539968879088218600743172278445091317188950807072909070391825389450397528637162035083602066
  | 3 => 3245953561113438906480241577171231681419364019251215973732687344951059334180434709019926002662814544141570771058889502766217956877030561268866042518102
  | 4 => 3864144061452908026174854945922330640371422388164671710228033884364983285865487719424343011198911504715272672502057440624604729718152762965409523578336
  | 5 => 4266047335189220926204927837108151032774964433725787905169792088582338443724939101575197321795050463235303443133450710124689297164162673178456309806111
  | 6 => 4548793466704158457104522622539949565866747678653492308988503851328841744518038616963704177711749558252537151192706363088248882757869314665809863520575
  | 7 => 4654864238971299881898184149672691315208635072481549184376280616128279841501596291995179429940148697350739235197912252226926892299465576203609487813824
  | 8 => 4667010962576490939842870626283064509678660996343966337500589495772227380279920782328163996757097473973962987366464716309380197943210714393009055616899
  | 9 => 4583491701830296509114185275128336898311576653174761007401724083751076546505178049501416735147395681405826606190809359875514598036559337872946228767204
  | 10 => 4432861090729985566160029305267742849170325490621867509888350481882053441644427001502029261129512884596421725788043983270590896225520837977924998002408
  | 11 => 4230078548333208546232952194091728847835487403987938048694577131142571355192865600031447390365190522702817405539126217433688360768061892496991943070430
  | 12 => 3983707030913957568549023959718024427228052022081915851298465299114551145945398730243590832485174779891056245557745452424196300069035343465012028187501
  | 13 => 3685854758138323943484836406243413625256960802083791622220121351574105326412527286931756764754257555835733950654648262444249476128795514172786605058141
  | 14 => 3354824541757796653640475503434030181210388409141202224925165331399630638698087281449354972728876075456126981759650331428827007346791941459520081536973
  | 15 => 2983970179111392102965637557791351038221547070466963403660572963931432783670796200465099073889708723049187889855337869885815807235248215789864793252217
  | 16 => 2529752643180692027038544347227218129379590662519832869709480004903064172280762489837735463715983023763630579204116864440755679898173566025874626867756
  | 17 => 2069884742378021556094210339037843709899903452011316004817541386103350144480397906052715633218230791176224139093905766578470443980955859413143134582725
  | 18 => 1588542333292727451003325434700229321260212225282988143892935965328287633528698589939402411956279682587917573608532664158497415816537768879042498083220
  | 19 => 884219668703546016405757098681232014085018366214018226230405939884892552509931458703946899633478269955784508368963326003114985944674933847673218545025
  | 20 => 321328858621999514852217357854410719788108459841742005881251525187811158124533321081124348665123491056080461618182794985446811536772123692715
  | _ => 0

def paths25 : ℕ → ℕ
  | 1 => 20016589377079490008943252127942377985
  | 2 => 21345817372864405881847059188222722562
  | 3 => 21345817372864405881847059188222722562
  | 4 => 21345817372864405881847059188222722562
  | 5 => 21345817372864405881847059188222722562
  | 6 => 21345817372864405881847059188222722562
  | 7 => 21345817372864405881847059188222722562
  | 8 => 21345817372864405881847059188222722819
  | 9 => 21345817372864405881847059188222722819
  | 10 => 21345817372864405881847059188222788612
  | 11 => 21345817372864405881847059188222788612
  | 12 => 21345817372864405881847059188239631621
  | 13 => 21345817372864405881847059188239631621
  | 14 => 21345817372864405881847059192551441926
  | 15 => 21345817372864405881847059192551441926
  | 16 => 20016589377079490008943253236094535431
  | 17 => 20016589377079490008943535814894684168
  | 18 => 20016589377079490009015875987732760841
  | 19 => 18682169084436039327002622677670824458
  | 20 => 17347728509694902058917136849462693133
  | _ => 0

def net25 : Net where
  d := 6
  s := 500000
  p := 2919300
  last := 15
  val y j := ((samples25 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths25 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified25 : net25.test 25 = true := by decide +kernel

def samples26 : ℕ → ℕ
  | 0 => 58200002168042243675416093595447339148204570237574769775254304100584919784742938035415678679920939959428192639121911979473585040200
  | 1 => 14618460968827127398271220646092248434552080741918995043827996716687912875968900533797663745057542574112539909649717445841975670563943390861356927767855098548982747838297
  | 2 => 171913673533867758461924796138782789623114711918954882034154985690236491007559739416958307873746107963200712047212367042243664282046704407041316003364702449690659778983232886989734
  | 3 => 282454286548307164741902324585135997625969325485393300631140729435464841956368117008360424646828090447733945316744068241999075582286884620785007836948217474014673537043260583803431
  | 4 => 342656979586066809242700295703437831357173897045327453113501462701206982459963330316007357987899906460437647044522467103208261733989166571444687388457068737139972220366629556596646
  | 5 => 382114340536139079391269527342950365485353075379578820123122789481418069625025134656117765157486689709924457634865202316982369864686794773502717770278727412904818723072186343488741
  | 6 => 411901577444636838311116524325549544946781169281506975116972123454231502253425016505814488614441863921588437352346563479786497806128799160132908704152712971143362369561487659083734
  | 7 => 425491146357415371305596589146930750103076037735199097369029574307601185818904657030664605163834752634992001088902615261690763518935552099091424972313656192155183126627713617124098
  | 8 => 431086007370542648349511612867607721766308738640606504976542308027462298709414963169517138559941383246545947292019592346480165809113403177819202780585558371394685024472711711188179
  | 9 => 427562785800306640452400983014926214180297246301386090760091024928470847970957353350721794439573218193663567953468165748999100640588944924894244135290534150694426138665193138660715
  | 10 => 417340372973656886159268734653862327762099104570150882677861339371088850486767581946470729320857735325929016978192010531108992964957517861354512922282938136826511022767898574992970
  | 11 => 401298028468229919599059666702881609742869346882271297995028269079701445896823909241822940772218128315510097100233711930905811807949424871186726506286062231583863188277028649425305
  | 12 => 380674877595730492141668734080956665306781815118742400057827131018133772358165357899974631247788317825257274453625139399138735514155939845223781071303678143856335843701006707187444
  | 13 => 357064964794178408398750059124624621922302903366014051820237254869896133874808290006116555634393728212320880609617455702415958281450150888165656548681323317719549197149609355133134
  | 14 => 330790314246312669398846070585099280555416402171061734067893033798919227043187416094024227694545086722671896044734968089338961919243611253430676677590966231705338836194233905183528
  | 15 => 300310304881148614985266050749034817518264761942049751711579697627140616624906157368411728974779736589295607028287819726233335042110573831829327820980244480622714349326291253828717
  | 16 => 261692877976370883865555793639525518498405935509868200793606385833952868318897209287777259402227268061103437039413906959158281470764750304143747602643003672209645646141831057347858
  | 17 => 220055299539482177577240043330092294850314435047631371106247080410357080204421870986103594964778825101952429086386466839244277464674708043520628266676086020182627260208838031916570
  | 18 => 180823009257479437671952958878403464995832787984300648583225157163642335174172364356271925825023536687923300289987005858749527136120962774819671022599009093285429793343051236335365
  | 19 => 132659123515400397713256601867069550844957043186041752647001435960835625910680822753086529815543242066555757084682046505078070143577757248557875922819901224287440623030853182994727
  | 20 => 73857309873084823040153142179123363790403806419045032638347856244867958383950367690614218775316149814211088576439195369227705872775824031984648142474052866518197372556065235079845
  | 21 => 23552886267669989798170994785448856122299655147952680278893620626252337236621747805854270013261110599015751760124761207426018844408528867413716629339363560118617075347659
  | _ => 0

def paths26 : ℕ → ℕ
  | 1 => 358298638183384923275848857869302367634260481
  | 2 => 425287986064908552947102636586749984814334466
  | 3 => 425287986064908552947102636586749984814334466
  | 4 => 425287986064908552947102636586749984814334466
  | 5 => 425287986064908552947102636586749984814334466
  | 6 => 425287986064908552947102636586749984814334466
  | 7 => 425287986064908552947102636586749984814334723
  | 8 => 425287986064908552947102636586749984814334723
  | 9 => 425287986064908552947102636586749984814400516
  | 10 => 425287986064908552947102636586749984814400516
  | 11 => 425287986064908552947102636586749984831243525
  | 12 => 425287986064908552947102636586749984831243525
  | 13 => 425287986064908552947102636586749989143053830
  | 14 => 425287986064908552947102636586751092966491911
  | 15 => 425287986064908552947102636586751092966491911
  | 16 => 402987240866377929805566918314385310260660232
  | 17 => 402987240866377929805566918314385310260660232
  | 18 => 402987240866377929805566918386725483098736905
  | 19 => 380599383381915546417389335619225951671094027
  | 20 => 380599383381915546418603002324407697038642188
  | 21 => 335822986519049383778420228105763561501822735
  | _ => 0

def net26 : Net where
  d := 7
  s := 500000
  p := 3508850
  last := 18
  val y j := ((samples26 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths26 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified26 : net26.test 26 = true := by decide +kernel

def samples27 : ℕ → ℕ
  | 0 => 12004923065539511769444559944341239258815383368503566287488792929197815742379341523997496249443782882969673606146253577104897415026440594294766257686121066525264876336851479346798
  | 1 => 17651849472827571980795019003188959062325593539605583668817803527101631627409266478947964988196686617837937371807931851471133321834554946251522288777508228911794599293619380203426807015746608723342205686478833882394249040867721
  | 2 => 1205833040160990902674926826081374066026229224534317879099829961004027259524993503696096727414720791183342138180837480558927696967749673568090455843958020575091378505904651745801290264647474186343102364853209866866735341402217559145673465
  | 3 => 2150816647790890395193883188678739335242081050417322730252388559609378396520648742474824195753273218453283544835614323149581057666714512459606075412504406483878383704261488078974481090645219691779972299458952815120229200825537463747837130
  | 4 => 2642908992529516638556113553159255460648951485121741258392060782451851785495728594421631974090502701580941391221149060403055221947250879075436414825225336170744268271074221526741541695021370626304368812455615151619695853392559358002169499
  | 5 => 2995470326212027106523458908133384037839925465377164936763489816484285509986396658402779004451200836329168186624098089480818978162231177870611110134970357461155429239678149914896100044393051888908816091208099444848207097052339107763793060
  | 6 => 3255742221858062473844008716345790858454359072611684917999296254323243218729599931635179414635041652079104460876847844967064155231457335256215365520941111856823788880874303235052563246190484379064325230161867309233742831597830929353229356
  | 7 => 3401804676539143578969526568247676051117860548997786783925595689406522545867455331541623070994141374599454693176344741887678687392183664195529619205873763246904056248997208055069548239348024695334647564732582478052026635750020040638967005
  | 8 => 3476729199690266844285227485077757742417756951877236653778193559804715153660352191307598951917025215727213131912180548640254583210615609995782727631209443130595529264673464023828985680598662014232727679299227341039187582841109801820042090
  | 9 => 3483271510931636280697265853396755034654896731948178457022851148544425942089922394075224175299545196575518831659370096923445477671840741947462965012572302724265600721149012015934681454373116868042354961020583317624273383944252329771137787
  | 10 => 3433145359269520846765237302602486026812991599509861294826836562230285242381585443519134887463831945435802637318876346671895509405530240962243887958548563249552066533566814814645015705930977083172732183312644406457701718376125789159783025
  | 11 => 3337545952671415354258142726207891679237922376725478847968316475345544399698900903795517972223488222348244877113605682145889122940518082107849437615736101830343587213732924149769388848344572823730753979927011048948242653999785253721267341
  | 12 => 3202843272871564068161841173514108588487391009937317357901726707134685219417468011095871082131036114205987880885904241828750288998264510518346367940250688648621375603019189780793596614029483847645566497548127398210209692276126708545153951
  | 13 => 3035756618175249295365271327651531365254982358720903452816912628873344449738849515488185121208099146355841174872180192895610710278552616429363011620805779570410529252774455597199736422397048031692355794262710682647222619785588468421642151
  | 14 => 2843640266788318371679689360921997675506222751473411616232292525498080815961529372593076300454592618368448046870724760084004386827527238075171971015485491154309008604200419757268991000495000376945708066420750602610166723364712027944856507
  | 15 => 2624067632931793185679493800673664504445059127257674835617711828277159663617840148076032111548195673064429531862130067892861370007292773692898582378207652521640242204345195103200333818821329273084913791218324880682229345537760111408972655
  | 16 => 2380770970099738872009910916097797638940760057177593938066108916533119981621270226336204412829061123419891720531834651222837661137105395676164340444102883338272297476886615808244815950845782014194542011294088884214164147738083462158012019
  | 17 => 2059848402644975023089283647925616843831190210281614930864379977043275935333982530703687447958151072444056383223049490976837584758197934131132452863138070143258853221766772711300795198280113746555651646903051777036006176049187748599343869
  | 18 => 1729307985608640348487099870177900005711316174193647067660473276711821604961073850975644821421430605429245048594525312983197101881485158194504747358074194454741013551876382999216434086439578115460962633040656123006404508611516791939314149
  | 19 => 1400057711107307947728564379242441376743737516057324073438650289004624468100967648465294085130036105189006662569528208666759419621278727889192910222002125333202727637125944548096581598792540623396781092670235757735689199501647381350173734
  | 20 => 1023070610292798752637035317579883287820206743157321549214339004054204172607046565199107128875678118755966463774521168162090683260889375160175244265571197171260961359348033231832514014056771780049124571435466292933239441462332029089095609
  | 21 => 531052786438670453128228391936153141788316106412169361321564891982702839180318077281944009968492193674405406786162915321677729975243574515104475362398477451146652514099727788215669999559790245958292079271449939739344619357716333296293476
  | 22 => 124333969644548350762002854272361566259376964474020063345278831167738902908358569496936732702461816525560340554980134933021507567393525007852869568929255946701131319138780329128823804186004553216246587874733287681586552701761916
  | _ => 0

def paths27 : ℕ → ℕ
  | 1 => 132385306026482298790658078021671806412513068744078528807426
  | 2 => 151241131161296195303899179843729210607758034903425569980930
  | 3 => 157518232896682876067734969266936877023860390347889604493826
  | 4 => 157518232896682876067734969266936877023860390347889604493826
  | 5 => 157518232896682876067734969266936877023860390347889604494083
  | 6 => 157518232896682876067734969266936877023860390347889604494083
  | 7 => 157518232896682876067734969266936877023860390347889604494083
  | 8 => 157518232896682876067734969266936877023860390347889604559876
  | 9 => 157518232896682876067734969266936877023860390347889604559876
  | 10 => 157518232896682876067734969266936877023860390347889621402885
  | 11 => 157518232896682876067734969266936877023860390347893933213190
  | 12 => 157518232896682876067734969266936877023860390348997756651271
  | 13 => 157518232896682876067734969266936877023860390631576556800008
  | 14 => 157518232896682876067734969266936877023860390631576556800008
  | 15 => 157518232896682876067734969266936877023860462971749394876681
  | 16 => 157518232896682876067734969266936877023878982055995942504970
  | 17 => 151241131161296195303899179843729210607776626611531907992074
  | 18 => 151241131161296195303899179843729210612517512178648100834059
  | 19 => 144939509497255660318329656868087451161820488616788588563725
  | 20 => 144939509497255660318329656868166990023011279481196224843278
  | 21 => 138637792052243821214706491728856477230159599146788220571664
  | 22 => 126034356412469825532702909203228439413506117159434732180500
  | _ => 0

def net27 : Net where
  d := 9
  s := 500000
  p := 4769850
  last := 24
  val y j := ((samples27 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths27 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified27 : net27.test 27 = true := by decide +kernel

def samples28 : ℕ → ℕ
  | 0 => 22062086142676165609204142102149390636387499981436900113222396239841649011935178638090636618851835361080156119102036284499771093336421042792793233821205032797542222341895568346914968571482110839220149614291523995566751424020500781794773001665528687435369923378885047308260012364335850357108941344214620339220821631425660859239459025542379914
  | 1 => 2203612880584454956436353928081654482576624970897072565506178788689194892353699504643519107623288739915943174445030598658298690786189032684833544178470002956590147530526935396043580754459156358629844171958260755635836572785614530130707821898448309740262127980633717582779249374461750548249522013960477251112142595564219211468838997217446202761734860197643139834754229484831544729056415004882488022176484149618655413838313949296807
  | 2 => 749193099334856527610763538523460513215273238496023662972034525800868526000223046078485484032082125298112352486434457107130917480568136466560383991598055822985609973495877423703524994700508240393898780828392860406621523451128806873702154335519906334830942429284553437209879763382551057213500819000189019376734681933320965942565740159149816305192598737073592566878504010784545581046050220640881642822252773315566632197661763379808966902743850345444788345507446
  | 3 => 1463566318834520734200897789602436128488836723322884848290728752683885194255132869236166720068832213768730665823995809920505021388832990363421637285964605430018959276828697135550236618176176900296641733186531398274995574168332506822505588079503307744715070843647783526658361917514511714763138881071888445608796770082210340205498727893705180391483156777469024978056115925490790591853323544319944881665330871589346585798994037125733218053628882554466091920806641
  | 4 => 1828108225533396614686835342170498749439424177952977894887330595155159588345983722975723550331926374462139835445273472073917884602891460255555735279419137759756098995332702404682510364537604496044299982811540840505593011361912158593797445436908666293461144079447380774773738264356274609931396424004999352255371225350983037374655877066467649627717750797547477992307695270805210593347053312073040998520138938599525631284149763208603945870568471802847820585871570
  | 5 => 2090611486392893342049020589421254084463503337490941886214554545556973269869606523131872188132812791733777994548738425079055938304045602626031008426601995037196911016285364479786250460961349319119554298636386924935780153283712668757954651848995430040753692388580997250193893193398329435005036388543668066148997081043499860635004821296941447059532928829434740206446091045984625019219629764025683845386037618395738717313998591206398524326442351876472596404584693
  | 6 => 2293504096288723522515940125691398064604728918116294682357356628714809670274665269471264233342688296195313186748821252714273918814677217653411077228781101659019100086630924984144007571254626698804421209717678010626039867565866740454445876506341030348238507484289265088739233032826913148282859011709733742082673989117521478543814520114006485939752812411471098450034811777741496021264900283175631775335620570384844019476683723986287786177914635557155813275399606
  | 7 => 2421558601116533637532729878006687477056157638382374064924702135796271629902081548603603062915573051535299934967120652235855479416491217898151084390997384958738345728327878445356428439251341982023938387704300611425954910017498934673250898671069184605921124568249225052120122007480261430763477722160992141797079087456734797401636021787659125031495934125965911883633484151733438500413365912228483590728694568496085770249334948768722144671259632571267310364484209
  | 8 => 2490189893977720740238133535402394527120868316922870845331272767367477786969455337313202859410872333059797844401137010752842291423053198991038066748721848630024046846396187631300300086536678120056084006133664431119343582942081749331235600540402888994711054451415596367843883725548108665678310836561751630259003073222431596850516332390223249052534811932539302108112901142718949968612421118699539758176216392745747004723549289592734540850174265939421081246491842
  | 9 => 2522422105478400235976964342589861975057203666444169982514169636797517237643672336205536437733878172433612538668010620458545983655045448051252984823926446234150380437959682694266998192186783804282851945876421839401258402714955517363050401949673057449801133208085604972034046880502151758877587466950220488510185696432400791674904409966495991371089359035513788466008926509472052511140006791832342073363223958428987970901874814545806302670522120765327455534231367
  | 10 => 2502614181090807979851177468895200199263129668989450060240245415990452868906712634062917156865724243605105775849819228110554995423850098949865065100183310511818238404965600396640082594967206469526101618206628804322651053230529796043981395624909543119080820823563795960843074282242808258930317851119218697331088663154110487370423584552473935277152207586330576006200815468076918016074242780785421758487372248179152341943099775615753621326290458182609624124870690
  | 11 => 2456435722735756367735708262431232738415385895356473478680311231592144746478179392724740531394649875513140928778198509513710323559309417294788502348368988703666920023520400736517093270626385732085302865085406058389343579571719276241263592598893390279688093484921105273600464556766644661437099975603652753290453480334208052293281253470194554949328570966146717149065663377775438967357370692949709206829403867722575794145284148142743518042020754128514389508677190
  | 12 => 2375464321947463151937767786068548925650414740778670458440207701030024523008993582209047999548441263391233618417406771966989909233428445125795408879720190303673343516999988994264225263015528219618861028986843078340246898032484270683485386935165174609759946132651299547347931544607499393215143493551231463157514724108246148804359467716792315743713736434403684692711427039998021526225819827328372149977040373215201874269884630220934087063056662597697224593355676
  | 13 => 2269973206961840155773699196862293375329174457906468693867132183158224080458210206997030539659571790870925100114395142116738747507341447904994276136503952319093033377973030683410389241634185058683192420186543784208093963074761078285287132563554411334661938587409593952402301836598189017196509944508314897281759925966425133551152790967788457253331813270746518186753352010307115818954659825922868239603976863419017427675279919183193399106442830585774128782566389
  | 14 => 2142808756759024329485700110008218645877359936943994935399838110724067500804132483135439293484638474126058468053343243534148997775093961703044702791958454788760050385341678123683074702090774945387483097298308742013042951347452568571134312352107917942544315839624841868478379859937731986997500400856967979821817685300705314215267096135464572691226982214275045292926866786432906496924341457961782329960790572444566489055755539139700413350423360510957443238611766
  | 15 => 2003634181052535720963171572761256790399749881570208651445698780625919280029307443056408983033461041032219445528859670372146104797130903959104623652174585267461731867854265046187946366136943713786573836265570295553261118338288812289770586725594226744986813951749694822068104269389232870111346770993937403705858398701349318960024977499320293957313466146006173974729066710412552907374179945771876852628236441511856156281456907233827247279732498520405612747470543
  | 16 => 1848673201418961444922716838413993472117747731682016494829138367996415322875296944494648940077950608610539402352675895759800742462974901840927327984805571082933237925758998955519521973851692921773787676464258757340201425012553489722079388043613410118611920821246047902746093926327806125303232430722398337718649937565196082119944501196839312606815640522743960048613872209265277234680253824318160079504968811567906669731530681098135855799254715764483784191332619
  | 17 => 1657477009250038684327448426889902423523069763373109027976344414555075468946811513000851502100867403663828562534649164344401316874957024550531149482872584359971930997119629451443149815176138057052918856893609324487140678081103349773800412725674753205088257702577110370578868196947926181762699131673102746333816975248545384007055215282952970726760945825651462244250380684371593356297943477953047326807536570098517803639715378118190966634834607647986587267185859
  | 18 => 1429680828057278961315137530263230187857923217415799597629551725797223284223147835862031629533874550009693911357717694249242694992771572434938792691212832128687633677304192055733660614711832032221086925162467028642596536460719505456506901098933503953392395138618313878635215771609249852891749413530208173032549625721250353386537706575808219179432699219555040326988815963504786248186630718604155262691618885715611903644139075006045934521176452855179124822207563
  | 19 => 1180132744405047955383418045178491236026692509580209316403765774891458852385704502574418779135857218216770105286660242168377901264573473906256128453745324378086736792710378184471715559292714972908288828214050545530935187084029465971629178920351171231176840301474104529516282133726334634435280674698225294921476794768425111613604107760345784118086121512716145882238436383932417762051297095408244096120241835247082570249134566075914696316963315209939116462976023
  | 20 => 944448412000463455469687505137881904754521147831103872932205887394112606110911448866525164055866505517823313080952487574107980865131440572100234471459716980071172903427846692857467018020790723668761629903025425978389593348828604224380940777213048762324377566883421928377227486353530478838043269993474814747432941107451290619062662648175140390817581996922444152038890764855318172580713265329583923042894525135097315902015626669373805966381742121890554297389512
  | 21 => 671753857322925610940495787283819331009586839348707569226141743337571258695749864251106630912050668911874994918275915777756885812170848139909726081702837517905661369829136422189734011750687002524710099183954501136478357065701432594043457222121089149759971168744415018601839899945682744625357768942990102640741292503203357490658077461864257415723802077125065752101195397771377819028023566309264402305880333925819225088522355446995278665697624523431439456587680
  | 22 => 324675204002635427249210371656295848429013466554844986015546765338254602967158466425123000023062429021047615966767608011030065202747507269521083828886860100225814211779850372945444541995641456351866433873829870176178597475160037500505929611434701530351231961730884424125153293221570986671443638486509617692362867433238718115761338283938358360449617771603354049313946326814047218764293786264202020602505727807624451272982991460830613839413186772935781671219205
  | 23 => 10527280649746331397205148321550716428064576283466791664935216163177763046865535753070440672200868625614055286236555674845144665687692092005390357357920893815735120288840768469199063494031515697554615421774658742504928143911971814402320689254944820515267689100032061950584666607389273415963554451683872609605245151720676103337247397239669912316503969675096469470347116103330693114212780314327376292537182024275907918379841251175078578037916077928056
  | _ => 0

def paths28 : ℕ → ℕ
  | 1 => 6026795143804217922859901543638432688515773973738781238535932604442711220433167761623481705932945643354926262452737
  | 2 => 7107812873240758784620251196231873235763399656045904758085407070061296849941049904537479148682708448752955914650113
  | 3 => 7416242273551280754772520904047023288894593293828936590065654178770678796791301202200679810742583352984733871178242
  | 5 => 7416242273551280754772520904047023288894593293828936590065654178770678796791301202200679810742583352984733871178242
  | 6 => 7416242273551280754772520904047023288894593293828936590065654178770678796791301202200679810742583352984733871178242
  | 7 => 7416242273551280754772520904047023288894593293828936590065654178770678796791301202200679810742583352984733871178499
  | 8 => 7416242273551280754772520904047023288894593293828936590065654178770678796791301202200679810742583352984733871244292
  | 9 => 7416242273551280754772520904047023288894593293828936590065654178770678796791301202200679810742583352984733888087301
  | 10 => 7416242273551280754772520904047023288894593293828936590065654178770678796791301202200679810742583352985842023335687
  | 11 => 7416242273551280754772520904047023288894593293828936590065654178770678796791301202200679810742583353268420823484424
  | 12 => 7416242273551280754772520904047023288894593293828936590065654178770678796791301202200679810742601944692840209189386
  | 13 => 7416242273551280754772520904047023288894593293828936590065654178770678796791301202200679810747342830259956402031371
  | 14 => 7416242273551280754772520904047023288894593293828936590065654178770678796791301202200680122659686061968515861908749
  | 15 => 7416242273551280754772520904047023288894593293828936590065654178770678796791301202200759661520876852832923498188302
  | 16 => 7416242273551280754772520904047023288894593293828936590065654178770678796791301207433780416985389403940129602539536
  | 17 => 7262328186846614820349555903655837297468500562303680939018981157660343946121391562923598031342788195844140209082641
  | 18 => 7107812873240758784620251196231873235763399656045904758085407070061296850028846763758145654245694129303482335957779
  | 19 => 6953295211092319975057718599327312384721271374105579668831962275171283975406650356816780576311539920773922635978005
  | 20 => 6798777539769886701534899955979467952470795328978994622905392985707988874658906222257551186081990316855636316854039
  | 21 => 6644259868411617512137236445262704443731224175402463249029395733371658321186928738625556758607976284103239962073626
  | 22 => 6489742197053208338693186821782781094849117501014533102874121755565247895911925365472444094443919118890662514073375
  | 23 => 5871671511619569451241582446295911076835412126579164601498177056318970303203505895034282814453438409218242602477094
  | _ => 0

def net28 : Net where
  d := 18
  s := 500000
  p := 8712100
  last := 47
  val y j := ((samples28 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths28 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified28 : net28.test 28 = true := by decide +kernel

end BlockStack.Moment

namespace BlockStack.Moment

def valTwo29 : ℕ → ℕ
  | 0 => 27157743783199687844353381494686679716795371833090419454186967238022042329937943409015042376193761525358164767494396988881299794755983466531455520252477471923090213671382793399578592770133826097555416914852147750380790925677661515485672684864467694186131577131122257
  | 1 => 56428868460140423672003135205118966203079280791473378789311444866800436060095589367813015956299079131206319209701673969588478449531199121213475378056389959814162681515662781381132956240179771867915036911642223322998635779117837397856623854616368796011221713392346524851266303534798881871573027634424838850739133927
  | 2 => 1981875609973794445624025861861801465973374599429950149708987048729629908500702383589444821703774107553127956851388244391571398123580580049367112663255247113228256417526097493222396731602876576174985844726222370371492557279082278981287813856968391948895673547777309037454745676166365943259337553500744567491442619414366399362291051486
  | 3 => 4195142812569443842883739261514555303424840794126497331101072888839313075185027137609736615765344865157848138503681351851179317656862889969375861036168107663894843305095107108464872739144446351211913888669483303451363147114818898134580440351590613079656892955722266446176593392271412082163251656520392915702240603234489217355577552000
  | 4 => 5316700785312882050780214675183663466700855256556409492764179209658856854984375712534912933643056130032550295628201071231418432147656518611963352545060288507034873991111785873418417516749077011321076526587793396097733068854978061858000372271069380266577843344937369465998503552811419128595495740730240139375457512345682894552523451153
  | 5 => 6160235343987218548601522261796341673596989938939880750566879182956672967806694644183348938017687540423923642102486588327574480525445578689320089283979592738881224416202382921041028602257964308325233192152471339739486467881451070820835914083528742865063167148895825217466865635122688266022332566668178126444098304508811475946821611173
  | 6 => 6835537864794148404962662665531450048705965808316511760544480551466708796362002321682777089152833803479378332623213262603388637153611463200475636440052721434557540586368916403673641099770408434875467425561633608227444681002226237847659456705677589115409162245359644281083773742238739137480434625186657423059287315486051849681077349686
  | 7 => 7131640975117608481399225646194336766969157131319947160697293560858968094679647623493906605836196816913589548955292198852338724416057016044139206200329837689405010151324666467808026142109016950579413938642269393633599564688529605801109048872303844937436959207460994370524668033224589826398348775647373118750523841275195203204588712176
  | 8 => 7354214902595820305452201513836741230703964826679536895976672065400977524133677833064256334667104564389231494088853612967350752198500912528556631937590676524656988069347851103080560432352607057724901514890649005447069899762792523036935156502816576909272290915332322759195172470508286217319153403888184803335901338583909380627874795105
  | _ => 0

def viaTwo29 : ℕ → ℕ
  | 0 => 258992643240366709970024071822423458695625142448950365393801800684530120258193328650
  | 1 => 236167590817817704211934335686525889611680709801674631769779882267306276230439504394
  | 2 => 251404092880109955786744923748894087966553240733902945388913122125692707139478031115
  | 3 => 258992643240366709970024071822423458695625142448950365393803014351235302003560876811
  | 4 => 258992643240366709970024071822423458695625142448950365393803014351235302003560876811
  | 5 => 258992643240366709970024071822423458695625142448950365393803014351235302003560876811
  | 6 => 258992643240366709970024071822423458695625142448950365393803014351235302003560876811
  | 7 => 258992643240366709970024071822423458695625142448950365394113713027761828817653206028
  | 8 => 258992643240366709970024071822423458695625142448950365394113713027761828817653206028
  | _ => 0

def pairTwo29 : ℕ → ℕ
  | 0 => 27157743783199687844353381494686679716795371833090419454186967238022042329937943409015151591857920929837311312887924941922376142019985244511996834352637561625886378698149994597996610287200977646978339515946821244709756267479360676407879790811313577803857353048774707
  | 1 => 56428868460140423672003135205118966203079280791473378789311444866800436060095589367813015956299079131206332992905837312628950868408677576625504148065762444003771313587158377834168257471111875818176755354005331677007358224100557709730287571751363361983019784203022566514046865060060509573309288650465486853819916149
  | 2 => 1981875609973794445624025861861801465973374599429950149708987048729629908500702383589444821703774783660785229977155981041926067868107726783316248067209440962751335753391543033204066434036997803965687081858026085403875072356671124562933112582144418282815200666861392586836658348423086791172916020310550962730891320985250958887699247578
  | 3 => 4195142812569443842883739261514555303424840794126497331101072888839313075185040915013173043572844962040350883584341418958861495146348604671933565438726256773419621718352337413052514288061946507301326872644857295150730212265800284670924864095733612655458386520925566138959531011758505449347486682061474439606986296484445061258101819392
  | 4 => 5316700785312882050780214675183663466700855256556409492764179209658875782094993969432423012514149257433694665858461287083998785655450291456734230256923365416574692667228245752424353452104821007706961368885866945094706820381450060619072725655806680562832476796791261664883820396377912089559958283292054041441546432021118015330700564467
  | 5 => 6160235343987218548601522261796341673596989938939880750566879182956720512339521496749455092719908548664134051169024772811227882878160502468252105470534501354026302353434800018882425657272814002080839093097713174796445184054456266975409996081677857980517616674199860754805329981370489043341978087636754044977514098066499816928027064047
  | 6 => 6835537864794148404962662665531450048705965808316511760544485192534267014080017573617533064438505390218649059809946329016898519658626892688206780834690039168247122580570157370595813764143014450791784037414587974029373652475946793184780079691030719459211571868763186287923670124527545266882601605997738428004795343735394906822298453730
  | 7 => 7131640975117608481399225646194336766969157131319947160697315369385614021268189846153296110070925124335262437096329938654139886908315435832467997507070401023169309912219149240819778066159234842539027950060630394765941176182119344529806194400111791681297509444449390508677484960915449921531188041252469847224825334755547975560134239824
  | 8 => 7354214902595820305452201513836741230703964826679536895976752388886498558713174179759350515007426834087887642335523635449677467736598544873908405617307234212998048585664192711885707534047382427725397220114893141299764948707119360446583201017997992075429546988292177182833731935273688771059812219351536940395053722078118448226946339555
  | _ => 0

def ceilTwo29 : ℕ → ℕ
  | 0 => 25640537750987388576914138361556822775974311821352597097811154588424757625729544028977109723430125399742781585638964840683523670139131159191905520162737757912432438076124598947841556210134576142604584401557931228226282776770417817537271466262419842433356892976662523909245786438096471728513754808192849527551282429231726636563949890
  | 1 => 2200015833458651990915318474920641622133815099295714525263204266489310750918834178146783175372103341762598849604163399355529289335728904494785223777888491292416334398179039818030748437234540849405106283021284745072222145634435423676997664984456629762533289691826572614368967081550106854621881929928332516848266671821098316830466705624
  | 2 => 4195142812569443842883739261514555303424840794126497331101072888839313075185027137609736615765344865157848138503681351851179317656862889969375861036168107663894843305095107108464872739144446351211913888669483303451363147114818898135017375724021952087462657470990524997347755081617956854411908733809660419680830018761409117839123502799
  | 3 => 5316700785312882050780214675183663466700855256556409492764179209658856854984375712534912933643056130032550295628201071231418432147656518611963352545060288507034873991111785873418417516749077011321076526587793396097733068854978061859068365789527158544358828974087421957932027165535418763143081671024719531873871421838640644783568951153
  | 4 => 6160235343987218548601522261796341673596989938939880750566879182956672967806694644183348938017687540423923642102486588327574480525445578689320089283979592738881224416202382921041028602257964308325233192152471339739486467881451070821901167130618796549495977647684450752322671157440504349240449920433314310474591597615558691549206763010
  | 5 => 6835537864794148404962662665531450048705965808316511760544480551466708796362002321682777089152833803479378332623213262603388637153611463200475636440052721434557540586368916403673641099770408434875467425561633608227444681002226237848727450224135367393190147874509696773017297354962738772028020555481136815557701224979009599912122849686
  | 6 => 7131640975117608481399225646194336766969157131319947160697293560858968094679647623493906605836196816913589548955292198852338724416057016044139206200329837689405010151324666467808026142109016950579413938642269393633599564690772087835475149286863209544768564805860402086601593026160173328534016068527177311642672024611514988704201103399
  | 7 => 7354214902595820305452201513836741230703964826679536895976672065400977524133677833064256334667104564389231494088853612967350752198500912528556631937590676524656988069347851103080560432352607057724901514890649005447069899767379520271051286562705113637117750644870110481888520375206119543683678044014820276479658818135986247015848795105
  | 8 => 7352762425154797763674490868110523329100499185691016542602123074642114823322343797377093272426371799483509169782842877950114740853274563683074472536704393838803727191120008218551698758901011882960204089910735829511669066953684316560238542056057235159795899764349662284795961738760281851832835321321913980476858077796520337751609112914
  | _ => 0

def frontTwo29 : ℕ → ℕ
  | 0 => 25640537750987388576914138361556822775974311821352597097811154588424757625729544028977109723430135874582376055213261439413409606488333698967493830855699711106394176034342553070094354795097092155465390254526506346540013927222478976892514152517592509509397519500937277952972690998230338837761442282254161614272089224048767220963753554
  | 1 => 2200015833458651990915318474920641622133815099295714525263204266489311263595994264948224168358782207390928820120367043607625580830770461289902058504523200340078293606271194215048439442096502941085954931330722377180968670387745733359628039655903159253830717519850996639044305777740203733704900686055524171172117864244174907930105044456
  | 2 => 5625600951294400497820547567290825174604350661301655272620503527790397111368333280803737724525941470020206699468907112185492530538469967279476952727590958007937868391245702066409285649425454641413510750701739147348681076513601823295551044228203199378133386661563335301855156810218558250574309114278235813140672746833506910319172234207
  | 3 => 8243300214525915613045513356615924733181628325206361392844595616725612749349574386199332647556048283918488411377873504299455134669478421823981913926574468561370638737152670555466789875197493786524695159551600473839216483185906630737248529990136048321250154475715549579973217705913543744470024283245608866499942647784871535999024360577
  | 4 => 9809826969652700499936719643575005398617525673545968714875634391978528758138963651442385477680965561766541161604227688402734390453875780291145530244478242603051597672373121881322299590496972550769111171194115380585967575304684586036919052714695744995681659204371341552581057926042889911371849995106825205132055576555739782607988697874
  | 5 => 10921764766492112256130302211598212564137206545689087355415232449919605473829586342916064509870201199850517955316699755344587277685604925837543029336464550708366317303607764955238255085730343986685816340611666938739396144485915449647828086412890189043929888726998393330617950072522751673302686836177666412931228996541707028243629174438
  | 6 => 11634951082219245368491672418112602239008869005645782163190443551559090860128575551127219434599228704352663756225164145064049633337693172441496851197303065616209457307569966149511719201244947832280682817585158590746062747790432087080130735463244486088730785318045997008421715156080067857969928068381731527513587440414426336401971555639
  | 7 => 12009909125958973953104405972900154004558862446214993930720001239437311808496293137073824225944963165056458883556491297753633504988994442998667568314071766850993349129413044756521514979394204472111896078892086921335324060195049964296100145550043645257605313844922549073649830956840553999583140502354268501708936917054223881147847487729
  | 8 => 12131814429264147383282409222976377040626709210328901334129343435757927136779519048459821309609346681986868454918953707305910347003834685255287093177667596197123610654865920690815726485535478459314386070242894925255555610615469505394128300432767251041860187497691596062699625512652782892317356240481973203011361464453219840952957750882
  | _ => 0

def rearTwo29 : ℕ → ℕ
  | 0 => 3316158518959080493514789502822620495975015716715256089038749621502091883910077365941824059729361162391698588882263405690063619122241856277712926378398341092726062994402282187582109691172441877932571457473860524467881774381178529534593974607229024091054339300734377622631974349357430574134433348952423935131109188351485048472995
  | 1 => 3316158518959080493514789502822620495975015716715256089038749623507043327819157603296496350306032949303964428809314935367669220035410958123399324838277196861614226789421868233179739278579416666782441159274473323668827296905007894882083142469429249858473306790880119799901168001399472867691855217906939860899831059540640149548367
  | 2 => 3316158518959080493514789502822620495975015716869548658681377329309246458859473734167186218046936881591428284909717093942265489394918394022238680174793295822676039522264743200716766825090119536239578477135382791080595333654051878283280306036680647502964784437961322722966212929795014540725035297527834383444582329770943172538813
  | 3 => 3316158518959080493514789502822620495975015837263099104869302688575828772587871664407895262701699311969362513506083210636996513843172614253035309960985117391610345580416443250722142293827554003951394652417400216088331954203907018589877619951063486529411512155370244241305067157218391627205018604188910822938301173228885376583489
  | 4 => 3316158518959080493514789502822620558949235127366110176041751435969912092517411290434159501032334872456137764861706983579197756597911329786015280478331868317154670310136886014909108020075494285186650287218404408109208457185290875321250475933214572463958322245939536305619951323870960311200726035622718421158382660044174198708387
  | 5 => 3316158518959080493514789502822620886947269016801689404498836414517289459897173191514206503953297526273328254245113858225584842383991123761424699096370762798352669446366561954716526478362814722424630672082945744939631963280526903521342903359886116148825621454072778816262956458220094756233455335808675552546192605613125512918027
  | 6 => 3316158518959080493514789502948188538633804360603655852538844843337833304788779558246141370553959781496731233490121562495614048124673500534504507190426261821035255453649071828254769478796423909604836551861606476023227446784926878541624051473189102709861543904736366819569231683646542006257732569818026202704306731991206025217389
  | 7 => 3316158518959080493514789550412671537693099650427769353249689254275424887289935894690865259786095350374884096064683918626727598306431337048401602722177859202564266079775370264701165015387093457588105872110100896132083166156802372921186220762651996108432791033026618689785134677142773337897892870655476860862901229329483746844961
  | 8 => 3316158518959080493514789607294710563949536582855662823728847071792160286673304983398038926008835179770570539498167203089426044450123329318937402839120087823839139936446204374013258360515897533117243725587116614070035226958364530156779371476512208562270805592407480316260482455971722327609244315013804386983439917049444915392579
  | _ => 0

def dual29 : Twin where
  d := 9
  s := 500000
  p := 9457100
  last := 34
  stop := 8
  val k j := ((valTwo29 k >>> (32*j)) % 4294967296)
  via k j := ((viaTwo29 k >>> (8*j)) % 256)
  pair k j := ((pairTwo29 k >>> (32*j)) % 4294967296)
  ceil k j := ((ceilTwo29 k >>> (32*j)) % 4294967296)
  front k j := ((frontTwo29 k >>> (32*j)) % 4294967296)
  rear k j := ((rearTwo29 k >>> (32*j)) % 4294967296)

def pass29 (k : ℕ) : Bool :=
  dual29.safe k && every (dual29.cell 29 k) (dual29.last+1)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma start29 : (decide (0 < dual29.unit) && every (dual29.entry 29) (dual29.last+1)) = true := by
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma pass29_0 : pass29 0 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma pass29_1 : pass29 1 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma pass29_2 : pass29 2 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma pass29_3 : pass29 3 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma pass29_4 : pass29 4 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma pass29_5 : pass29 5 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma pass29_6 : pass29 6 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma pass29_7 : pass29 7 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma pass29_8 : pass29 8 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma joint29 : dual29.test 29 = true := by
  refine (Bool.and_eq_true _ _).mpr ⟨start29,?_⟩
  change every pass29 9 = true
  refine (Bool.and_eq_true _ _).mpr ⟨?_,pass29_8⟩
  refine (Bool.and_eq_true _ _).mpr ⟨?_,pass29_7⟩
  refine (Bool.and_eq_true _ _).mpr ⟨?_,pass29_6⟩
  refine (Bool.and_eq_true _ _).mpr ⟨?_,pass29_5⟩
  refine (Bool.and_eq_true _ _).mpr ⟨?_,pass29_4⟩
  refine (Bool.and_eq_true _ _).mpr ⟨?_,pass29_3⟩
  refine (Bool.and_eq_true _ _).mpr ⟨?_,pass29_2⟩
  refine (Bool.and_eq_true _ _).mpr ⟨?_,pass29_1⟩
  refine (Bool.and_eq_true _ _).mpr ⟨?_,pass29_0⟩
  rfl

end BlockStack.Moment

namespace BlockStack.Moment

def valTwo30 : ℕ → ℕ
  | 0 => 274908446938258036427180195658640542425162332272206764415559528826859293718229701637286757718622246815105046378630135135354784708701667918041645025897215037440382585119819189847359320932285707029630509088374044614507628252803752645172039278885557980421747523848230979383689102283586223747223925563815926745979571437523701654438150433161479182989777822
  | 1 => 162899459933335360536730423460811237714102909887659354880520383895359910086362061704179393128671714053191457336480502464359069673615899209473257394520079661031594658672567356940331984348278143451953496425279393134793931655351915622824764341937964367392725883678726922152007379100653393693471831282624003461292315211417206320966829341383516086636871252590740738247090066880537716093812372316357190994875360072698
  | 2 => 21151430814583443781414555061828633883116549106114521384729436156113460448258858355794758106462990761076061700338207632069686888877656758612915938190604847050904417647183702043375523821592033357053215007506040187338840961033607332707866406842786909773924661109413694333631138017693933753708694710029001828768080603846819503167957905542413323544376723077629731856158428365256226596400256143150597587570477776450056746592197812137509303558980
  | 3 => 48678883654509930352800321963342847867031708258881297575585474025603409604564394051670386575522046776660352729615707715187032406769649908852299915682452778196698020522116430743545685104559530376123749108856019472437876633677691395290808573608683023460777127873192427492755765819032238875769136324614192065670373494106709387293977580663106161223257429115872478970437013497856782365654591465518457703438793486559497966948495876200740229885413
  | 4 => 62860294688719794226029605116397905642840585963653500711620906860466435763874789293128708052335778877121771565081309271757468749948981365574462824195786950395957700741234287313486388812380716841251138843879353902166059075821902956336252418373956012201215269504027520983358104582670407584410320460666230791516542609684712616869566268658339169394944791866482117708916574228457038036570601223252520327450245987503138909184929009063171800741518
  | 5 => 73591833729418134897317358170822311345998883089323603294087345438110330782313767712103927004487744622191887229666605893535591115516596313852162883475263460387237969799461079050272765832266481339558434524430064900851961238001753365268990984682227715844492829948558507960448248465515364464354135844391451679710148138255170862190329741486856831578738151532018876590570223254599393309308431552650177592591511694562641827693051571246024437843774
  | 6 => 82535629687083102591829150396558294986938285388305243300244755145120263464368593492670680140487572834508199060755136042880285247164380062772368922326327610966252979103657700886713914785701495008865918207564929651937683553287394044910406305873233072745035513537813206728712515191681043588933904374429505408932757926818356045894683223258850959486866068339649706030255627081716285118242249153740275224515716362432920751542191825809763526783167
  | 7 => 86905566925646855352939458157344488796150576472184824053261370672796178864214818742284457359122275168148230355015648678235166202972968341773710026626186848136083601485968868755307507661688722982768850178868218416183803344048570818303560694933713177980858129576151519888509921243677116788214553116309567224210938810629354779488903492832786693962096009575577984057300978958471037483328605058294729221014605639025854322426803551766119919622720
  | 8 => 90296754071337703391065283587361558045812297956951771523469520612493224673073776136928400248735368056341823497412197050247128206216149346288573886777567764900895125773122448151180316622885132185925825707425831835271725087111024797698218404543567724796690008750931882595744592576271377403472230510290356473203848743015656651509832204421694451533857263688084391552598009944916073795585091833692701133509995325166757929496717826403767537710683
  | 9 => 90837299627954533615790643098695510232691545650564961321851348646955330837080689042594146150798141522307004614192909615007340512211084127209359561972194860238826047985695943888808492854899306295224821128177680621122818880608580720342785857797039556599112693431864741399066572806026954188999108143376007600275159946405823636120537959848813676958959145771610820331932119945770504795203394792157589566895022057550835696336839361698967137268991
  | _ => 0

def viaTwo30 : ℕ → ℕ
  | 0 => 106089618827454400445086753643246917877176327984773151484470732169520944085058329300724872765091033137814506765
  | 1 => 96667854701151390599542497730589233785281527116259244363046104942569712606227404459239818434027021329920494861
  | 2 => 101383359667442773703261846489323445261303932009247985439401300327249775691042198938542087853606067762379951373
  | 3 => 106089618827454400445087250966483327663818483367021298305310832625671741432775769764701765924588045671190039821
  | 4 => 106089618827454400445087250966483327663818483367021298305310832625671741432775790126650230767049334026077605390
  | 5 => 106089618827454400445087250966483327663818483367021298305310832625671741432775790126650230767049334026077605390
  | 6 => 106089618827454400445087250966483327663818483367021298305310832625671741432775790126650230767049334026077605390
  | 7 => 106089618827454400445087250966483327663818483367021298305310832625671741432775790126650230767049334026077605390
  | 8 => 106089618827454400445087250966483327663818483367021298305310832625671741432781002785457230437139152877294391055
  | 9 => 106089618827454400445087250966483327663818483367021298305310832625671741434115443440049145980132778788791521296
  | _ => 0

def pairTwo30 : ℕ → ℕ
  | 0 => 274908446938258036427180195658640542425162332272206764415559528826859293718229701637286757718622246815105046378630149089387763030186953868844959785405924734161973399758181255990121506216076479738831112064219403425324175552885035833270767190792562511266542056365056914966792326735998472309105078307196852787362524844338100144134050427044695090572467930
  | 1 => 162899459933335360536730423460811237714102909887659354880520383895359910086362061704179393128671714053191457336480502464359069673615899209473257602973773790484252969712128562104800960442571612947113332272925607355898011445157103920908286578073659101869300030685020966939410155335075903636575953117853884630559758839997961326198444110364523595906688668614625925227687705271439815336799994213454219386602392174062
  | 2 => 21151430814583443781414555061828633883116549106114521384729436156113460448258858355794758106462990761076061700338207632069686888877656810322581964279599302613528211142570402001000112836945386690945409861706956364658594834412366505602707535665960520927522346179653900106218379285629553582445875058885520832658221618235350530239542612685816382604003360067450808990790220360636031430187664665884401001434234187563600969464583556476817207386572
  | 3 => 48678883654509930352800321963342847867031708258881297575585474025603409604564394051670386575522046776660355458900389921433013274331923190662820225970662653568124210438503953261090087599095885361105494705115488719142456676345184089839069296696483085134933162080195019397560659150830623246145736402742501851252901466783481454763890381959116464829549735218428098775098703146793174797822486429932261049164427643847430243740631086074785756814511
  | 4 => 62860294688719794226029605116397905642840585963653500711620906860466435763874789293128708052335788761662420070031573877717464356774903583667319488726255900590756984885567416494419042715253793518481978007638909893992574849604534135166541142866831917363875660057267638428080751362895358149544863558368982354747322207393652375034310588931002491874974787841663067319564671070380097880745037958571124223569182001834756341362459372225424329920938
  | 5 => 73591833729418134897317358170822311345998883089323603294087345438110330782313767712103934746212838632468306604738348358240945071872167554121645245999443798315598898682278212536282055462659927584279369531210735009192469241750347905666968596060323160223804096143890705629540386560254760334449486153895865184141494126231178781608813672367126461829888262717131939763037098490066998545549808923522900113929526202855903616633138946755914394836666
  | 6 => 82535629687083102591829150396558294986938285388305243300244755145120263464368593492670726570284165124861556525301367571220910285678534260229843362120734019560415565155644244150098024530749251148879525064071476784682507928982046619559723809459659479283734266609718031195193311093007019087098435438000357343098787501586593001380423051614376029030557099120098424851645772654175748792885367980646383166858632051273033803276251672223532837140029
  | 7 => 86905566925646855352939458157344488796150576472184824053261370672796178864214829080308339023285654350012767158554106818208659011901825301089279875892587473634605455912240522713173297262862787181953197115295527485216890569466932883383852348189178915350281400216656525060831734138460006548344118739082814468366575654248412054674721239538104363558572412024330299830190524934414643731866030949005212052633969711465100953470376837896856133684672
  | 8 => 90296754071337703391065283587361558045812297956951771523469520612493224673073835230867665321968308979324525009031749717094607086950172588297115879026511157606829442312294690077908671671344776994175324556150712362617582565994359702598886203604008199994199009917665096697951987522929304914119201757624674767055161620970377154310751838367523838406664726239252291537042930822512628529447354506798157875162004674599542848349784354089575366245649
  | 9 => 90837299627954533615790643098695510232691545650564961321851348646955330837080755619173408476537888373409192479990055458492130342633088779858810739048906102665348827976960415195182321347438772843961254659126482934990957054404854637118023409770797294917415549020534893924913550744564064846867229077270872834961010713010450919593349312031028664475436264017374192959184447561208638406632864157685837492063023457754645847439071855204620370596861
  | _ => 0

def ceilTwo30 : ℕ → ℕ
  | 0 => 28292850919273534778397583423702863138027304969140942255129760662173614545854648666606739291559453008771927666789916487381515713183765897310768397905319113539455458239446451506395803768436646232089311804842857675731289221804958411017359143372875153827711267116347811204008655608328836395811985219647657336566050683149495381560526817954116319375462799097006127735578300188516311271459061330859498365979645777106961925152807325889941476575
  | 1 => 24427408255350210422601982100553030746236686514291691892311414299822423594961371161307764409517754846363527093721613098427664436912630512369092963401792530375419529847602422486156259953683442341403122936372757007399506153655298230876412860999056910627075563700520078643581118292473764572634249816384356573555839387683582612221471520668436799518647282733581027374523053686073003602011099417487549079854291359649586642743001449933984521260347
  | 2 => 48678883654509930352800321963342847867031708258881297575585474025603409604564394051670386575522046776660352729615707715187032406769649908852299915682452778196698020522116430743545685104559530376123749108856019472437876633677691395290808573608683023460777127873192427492755765819032238875769136324614192065670373494106729088297084951897179465009908820217952928773902171744144209684553385993422387772094459411240729525818510386178438540385413
  | 3 => 62860294688719794226029605116397905642840585963653500711620906860466435763874789293128708052335778877121771565081309271757468749948981365574462824195786950395957700741234287313486388812380716841251138843879353902166059075821902956336252418373956012201215269504027520983358104582670407584410320460666230791516592603031323449716246506735867923230027952299697556923772842196496408925493089624456905890130263307736428617331918800227595203143462
  | 4 => 73591833729418134897317358170822311345998883089323603294087345438110330782313767712103927004487744622191887229666605893535591115516596313852162883475263460387237969799461079050272765832266481339558434524430064900851961238001753365268990984682227715844492829948558507960448248465515364464354135844391451679710225510530405216665196794978135822320710355893923602309616889462184483422904882478876614066869850332968913797060745203322227564408783
  | 5 => 82535629687083102591829150396558294986938285388305243300244755145120263464368593492670680140487572834508199060755136042880285247164380062772368922326327610966252979103657700886713914785701495008865918207564929651937683553287394044910406305873233072745035513537813206728712515191681043588933904374429505408932842541982400599721559223889191645623206997806502188173524840832363570349413388228487395056123205132782731786941871758761716941783167
  | 6 => 86905566925646855352939458157344488796150576472184824053261370672796178864214818742284457359122275168148230355015648678235166202972968341773710026626186848136083601485968868755307507661688722982768850178868218416183803344048570818303560694933713177980858129576151519888509921243677116788214553116309567224211023425793399333315779493463127380098436939042430466200570192709118322714499744133041849052622094409375665357826483484718073334622720
  | 7 => 90296754071337703391065283587361558045812297956951771523469520612493224673073776136928400248735368056341823497412197050247128206216149346288573886777567764900895125773122448151180316622885132185925825707425831835271725087111024797698218404543567724796690008750931882595744592576271377403472230510290632862350975806110120109475487126535244376735411160570505518845185191460937712526749107533909708177363922891386861692058006760182293608125313
  | 8 => 90837299627954533615790643098695510232691545650564961321851348646955330837080689042594146150798141522307004614192909615007340512211084127209359561972194860238826047985695943888808492854899306295224821128177680621122818880608580720342785857797039556599112693431864741399066572806026954188999371659536810198126952845250259835095914561310827975355839131233202480983167896498932135930186897092495544693751251322110026092786468531493370698624924
  | 9 => 90247591440697693067032215829137122324860700569139563894508580942197796769055114146184712582519499190782336564230182372377481365689212514941554991376684727465353701887253058195605102495368713519444664545933654417186773829720272887884064137040099433134476158099425001506232672040152015400351964378067267232974961387613832462500962004744966367379214396387798524635962228197000006774633674540588775135827954285677844666917116265638928838946368
  | _ => 0

def frontTwo30 : ℕ → ℕ
  | 0 => 28292850919273534778397583423702863138027304969140942255129760662173614545854648666606739291559453008771927666789916487381515713183765949170111683215141038887765015066889362850000312536279383100122910883625225402688045256028967758476180686265100955252405604854324131450093834906433248401255377730992067501522014640699277040341049556372843440888275242286194599017477831216346751990933902741066763800066362643382580006809994935814907091871
  | 1 => 24427408255350210422601982100553030746236686514291691892311414299822423594961371161307764409517754846363528227111639795164028445677113009433943831756383962976287851455144926303278230763882443101620539713398521298089926552958848029175844642232095272816252810792182909922662913848859214942771965059313954758518110416205016325484470101421299172657543606827865703678816797965317489217368179581585155717133005603196615101036388387339070967501819
  | 2 => 64002321908656537015448321011597786092332087463554314600768706890874862479300508037805091502963898572402857683926825689974469650788723483334598376452550372579016900137408130004432081609098035667932751898508570421650545185554876302248868004786403220674492558183333255838490509425755626291487425725719207910645371141952773519052786659479171008929087715433321464053022414774490905936830483992649017067453653736052742363402209547909463682523973
  | 3 => 96849956272483951655657217883185723700488489233765039484907080192846439400392358906114746970549136367932518160791958537101723457652224136501072750967506279124649994501305617285685049576318854165937077322704977022580892382664426943848290853333347886672528032874207162930993748747048476838796436245763688326401333448126024524709050184981185728862730212507044084158372858658333291040559809119413548205225476103521903941483330556485700659850726
  | 4 => 116875149099405515159694077584128475940605362616054300949733569323575618741986691448901016686231476142155003740492802076672173705202782275044203461516247030703131665923427538332394288066967475925110576079247017608660889193432259789144460976877298313473529129297732010948868695005936448384916364726941753135684263399103570012964034849981380431882645600776449166915048346350404717171903054039293011970010337995512395480162768829918713193739919
  | 5 => 131676325671394174542603411258259874694204274308120293770146493014564204443288916544950148929595441887635380167920319410988192262229312848434793757765419414781072401025769665815872941371828331735623322127753418796138319479678560468871834391502467799504579520967649715323619318746459336267155452335401104566334693340421583741414127459930289287982905452316738377632662463957546041613301675319387223266356736857662283493867282030257910113945407
  | 6 => 141503923349340815143953608517588020738248182222437957966904966956374912933092147424739415747127603373347769331027837593215925743923145576178843148685636333619181571963558512799525940495348101365900525527307412383340772991981377742627646242183338542874591467752707539045167107964120825379060819682610088375736013679020657334575642312604321291686876766785955512884314169201776626239289780591126890315036752989003238113410779727037523890548928
  | 7 => 147161611199555526746187967511678769497588938105507019288342266270612780666126391623657359881874512579233593348993047166193576443052518187576258193384162718983281957137967528474283233008517179705063551406873292287115289238365168188678174317195552171542420323317713778441921949107361295038798594190404199207524003957883682449210965945063654281953299815082256737963982423447001370109446664910027773059356120450425816239851566335641269690407489
  | 8 => 149523394923173211471609018099623440743119310033928293109593055657108805347031932818288281911642165160355221639548007468241245798655260073946922642069481218411823684846925625060903477602879711782500575427243106253271395980469530172592104374305890667171151997722109214194797546888410549157411509445990337411876129765276488274774885389491324319241394572494226538425276074961844725477884788997102232029769072531444076432896421168733275026699868
  | 9 => 149373625349989567607548721004899442191315194479928564156649857240593284082429136922247721702965293748002713564928974255800391135649795763319566145980659477885915245441056088346608997646267586827341207039464487100668471415914626411253871979687458711652253930415779374743263009012920930226351195544453428623665746553456394809556939599916651846379241883029124820996564008252196576951963232746268747662967112857506373039128542814143994595095808
  | _ => 0

def rearTwo30 : ℕ → ℕ
  | 0 => 30422419894545345724626416374557040958841616265617836914221822074312742999392952505692141857947237042297028609773762858084628634025124483775613654565820614991724681770326094362264416113456248126285475033976827413934779071791733608717387322550365902067527306099750142999695636506109357760474040437724209063508982157872351270967766155606652306498768725576656028020398403068375249083814731386750001459583593875106973348704494678739626045
  | 1 => 30422419894545345724626416374557040958841616265617836914221822074312742999392952505692141858944061596618168276121146679153036742528782343090786069998120194129001707106364952753503267489297154452416555358111847970266310251934119526846552038949576366842963028106637408091766668189081360848835825824523352892529790905717840746399800158628747722438717759354245824419082609687202763930040440109550865608691849865183113286872768843347644149
  | 2 => 30422419894545345724626416374557040958841616265617836914221822076630538794575083511521083123781908145695385672961397184357486728127697759167871312714375228034972295567790560713981812631447789105057727397338615421554095801847086451975899040512921921306774332414976701041064860518632219254477582173761137600058285341353577757337786186332729174850748316992169533055567378699777271245982180364310769015765278419187060687791973908470866825
  | 3 => 30422419894545345724626416374557040958841616265617836946853785425527873744321254095628305530419902989809405090202297769065659962664055662371027454134683417045564869231378294144732003743088402353527484259852765766333903469802485784962966905329411934162343707303841143437147785828668170051842863333504711229965062983126126698001340083343729187928859298516953023833990414953348208687433591551135130669295687363607340526862259386695930827
  | 4 => 30422419894545345724626416374557040958841616265617837153589122556235358694926028239563967712782566003746455080407369981150275812558408315696063232461885353786797995189712307417205506811087641494828095778386244743121639841103901364043472121572855692607043671851466045384299718993190008603025687886805791121520799659017988066795368990889589062267634998078356798756486701065275205311055250354501895908775688007587581877833048806719356957
  | 5 => 30422419894545345724626416374557040958841616674712020385729069574719029174727433744491614703160210808079913190726043214598043707578889371666646754330946859573760883357310400006115518140711173345983673587126427845173125428107122462912923059588144494013285119405321822721430569393546218440397191408265037417057083638204385075957826071318469044330141076176592300034983285854285915414681364973342398329259551363444583602880275372170886269
  | 6 => 30422419894545345724626416374557040958841617182410953094192600245666741158599538620218402930269313962852558079127656780399005429584557209262715102696239250375016826126104386553307979777680699489966424481634570221592759032382365692474175934761650416334803942292424059860633793255140629622024594569708733784849220601815048818462822920340306361223979409164410261477014341739143160404682414519899124116870852023098737844439995157866293887
  | 7 => 30422419894545345724626416374557041084900491670200303460782570227177981742620730990027019060564278938891191049524457546708490549124864967488091869944485895194222412652211341685126951107937534517009088380122262147979036180545915104811292711476139875817605233090496933131863244752200543497859905536433285647934227221819826524095461403023261670654496280455519828583755468867385773040134312256870559881089401454693770235437460965945841793
  | 8 => 30422419894545345724626416374557041325216983799483992700491192196834319112542729348779418943826799180022749401338796495769222665125599222958618696899648549736256170466868897898389145854544489279967135930246175414230362754844610241050109307065874171227378594795310067806160620633792050760140097259312410211531272760745783039058291260609362514113276306494223156467924356729101530631992184964347731467443002455347878954341181669298629559
  | 9 => 30422419894545345724626416374557041278727186211951346062191692265497136033334986975943967964240775605006028190944856256024658265850294390414043442888981880474561817560142663412584518057344880472506576938254733608997815233522342399833141468070041569123927796748032954406095311991633955989287830613749715778046259699748814710725505157373100912824235236054041013174123675935007277825946499135969023359360672443468728157778160836890035199
  | _ => 0

def dual30 : Twin where
  d := 12
  s := 500000
  p := 12249600
  last := 45
  stop := 9
  val k j := ((valTwo30 k >>> (32*j)) % 4294967296)
  via k j := ((viaTwo30 k >>> (8*j)) % 256)
  pair k j := ((pairTwo30 k >>> (32*j)) % 4294967296)
  ceil k j := ((ceilTwo30 k >>> (32*j)) % 4294967296)
  front k j := ((frontTwo30 k >>> (32*j)) % 4294967296)
  rear k j := ((rearTwo30 k >>> (32*j)) % 4294967296)

def pass30 (k : ℕ) : Bool :=
  dual30.safe k && every (dual30.cell 30 k) (dual30.last+1)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma start30 : (decide (0 < dual30.unit) && every (dual30.entry 30) (dual30.last+1)) = true := by
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma pass30_0 : pass30 0 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma pass30_1 : pass30 1 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma pass30_2 : pass30 2 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma pass30_3 : pass30 3 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma pass30_4 : pass30 4 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma pass30_5 : pass30 5 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma pass30_6 : pass30 6 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma pass30_7 : pass30 7 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma pass30_8 : pass30 8 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma pass30_9 : pass30 9 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma joint30 : dual30.test 30 = true := by
  refine (Bool.and_eq_true _ _).mpr ⟨start30,?_⟩
  change every pass30 10 = true
  refine (Bool.and_eq_true _ _).mpr ⟨?_,pass30_9⟩
  refine (Bool.and_eq_true _ _).mpr ⟨?_,pass30_8⟩
  refine (Bool.and_eq_true _ _).mpr ⟨?_,pass30_7⟩
  refine (Bool.and_eq_true _ _).mpr ⟨?_,pass30_6⟩
  refine (Bool.and_eq_true _ _).mpr ⟨?_,pass30_5⟩
  refine (Bool.and_eq_true _ _).mpr ⟨?_,pass30_4⟩
  refine (Bool.and_eq_true _ _).mpr ⟨?_,pass30_3⟩
  refine (Bool.and_eq_true _ _).mpr ⟨?_,pass30_2⟩
  refine (Bool.and_eq_true _ _).mpr ⟨?_,pass30_1⟩
  refine (Bool.and_eq_true _ _).mpr ⟨?_,pass30_0⟩
  rfl

end BlockStack.Moment

namespace BlockStack.Moment

def valTwo31 : ℕ → ℕ
  | 0 => 23550592672201329168672051289500325764905990963229657204635508445536750564789445282055011019428703796049513702974080218969896959442270252062327128239003090979571181382776612753346517684388615467219698525670081789453357820965799853028357160147723748486709824328958826121937013028454437821259315087568092296667205494660644980805169917873346297102860416312753944142484701341827774116415129465639227156205401833417252943840510707034648440273186921285498436047482664655724800322002289058533053279200082347367759966093294752087519543949295265342550350680857772684814142669490672690388535052829961036576164894137642384423030788099297224010871541457084976016701162776428530628987372710588942327927898851596229377770777892424700
  | 1 => 239212689088071318964484154052835166387588059722864901507036175697834332265696894790334984645839420583212939207532861800304104246022959345483330943545236524197415742345705029510420163516386610357867253330072135193982275875475779545540037584638076040717941641531770632770049677926840955372296448036273195609507230339858697045507556845104651723755357439327046889241514367946639234512056222984689128793886161528032322198955090575845696378892861936219225417954427817667440838116393672317183009836662748899393936498790037995155562483504004955930108547916564863648658203883816099696470545749737133688724645526785776509340854013182439941345119076509604488147854816196903678121859595162883699788883341664799534959778255564395006847475364399177415274576801002950861822030996436704966399702601266664420660418483169243143048686984202159638540825351481016391333227041631795166082617844
  | 2 => 7453015722539838659402587067379871901112178508623389677344808581824069956319446104447425455216634651091397018870017031068925288367219074946540926463505709058539032585349543793682855704527104943885037345754536104671761768842485589438168235222513651517400405426560061443905109244445467387172298061735490341193320733663147325473417078776000366168261172486129015958581341219943031268019781768456070863371839941080299075519316014863130114032257816872519167357133969652098641943909148081943328148274601827919037364714471086115722212255251925197737384555713659659624644699251158765877111618286906198740691554541886494677881262674820367352960354941525155078284135991993619713089201464374560497463508250635350668730358781542780400918020649499900965755653453403649889497861582301058887917460222162795813268284574597048225025259140651819060896774385212677866904464317210670056056983019774106231732439063092718977103154416348833612952960970800
  | 3 => 19659933268219519581914201573935154241128183721248931680714134812903129081780708977736515769593592251052115643866303145253549383754796701769842894369791377379540180878999388333441422268862779131185982810384903316829400684443977652058546810059230927509941655176892681508112670824207595438682786962164100723404929782923640262342578557235068090525872041681579671677040075839004298437960750440848495296823947977788541599792890179360771356072815072702313330753424844887607043988166361339673016566615702009973418351015210922744837403712552361796742317741698132239672416413070324290565789793292707239614046102421356822825153798299466540010830808637169925861255684667268123872561139176980906369402794128632872573728128236174218807520107786042041321445504518845140448738483773720746032448963480893430973047181649833034676814265505928465024175384800272274755707380205936258890556591546027707023374173815230309229812075781453000129456642039704
  | 4 => 26088866502658292036068674451520977362185100047054906286378745537987602954591018150248348548262820862915180760499215227919998276560714690126315759953601879462118120192206685986347881571224302272169705124722719624337554457104286810667899880876852560652295456726176342937089118576832861315793100856250280810280437482071229350171740174538281911554854583921880815858523138812718855185467999732420373261813609202325608911963693902014875646795901998936975305419750329650325987398282241052740775962107662767709383833129393218638332618298599868481675725013614382184342210643474947754589316723516101330671056313838401770975131990868305573131087662920891551284747345781156190976784782223050541460858505305379306436738069089592278401706653668165378842625250722257758098002365068720355861442822291390299098103627213019142427638120372958623883141673641709829424238840785689050268596867309466634914486423023459884079196940278946411321365511505257
  | 5 => 30847520584274853208445658434889400029694151707550294020023678265305565382532590159966639716051257528703043210988786231439580441252860538436084502734552369783864021184843933247459323629613280559475203519643091638597878261125734871810342006467549812384186064559834304948840390889316361878307708117104671953011507368766207877913089354633144605110904466177205268835203366567848093111699118527798310066687637905626420066924118167146263662260802034367292429879520934925783424707719738229614377674948145125752118756966492714663848654627401003694668730942128808480690669196731568306132822024392036399382745358637809915839998386026388495550376367910829386484541442274761832686807276687833953618945709596541015721176611354812357721537404304726514651168154566190031087996810406923865646780871695154763764726310975625956246570596102022081618398703169840546196801430295462793621428542066405068717536562749712995493906163019557547884013831591108
  | 6 => 34889972248163852783293715582712469638712924001973497075432103710059855692963380104324495490933129052540026522838045766093160498086497097442350163700778666047396261955622983542728165081347510335151925149390897719251229791702784900823234644476260879352063276144883245192890834218065646581767446467395954201776692002242812367477013524146020787232462709220024598524887116613077163937580668231537034693110688483607475392092188549951827930695836800480079676705588372593631878824522341964665661362350011097994124446817820117932087233066259258087532817049529243146292577915900095169262743516888851286037632942790898656269944144204965759937719779431268076738736401280183326688828082563500977851431903514841805874162228174251839127731848365534543499778177306990737087310483450961032520044764039925229203671388709815076357689628178923601645033400115847695613761429244075046297123756510607511961296622217652341321398432098449202095737750051189
  | 7 => 36842923590440356825025220009941552204828627811868268385415971119519102706104167906164627475354776299147725923501612969730664862337434627872876980485272512931770132860493641146871737644362423605032819997585070892147750006865451468659988597458139037553301123124255374832692487992998777045815677105202199300747555153204680803911882770527243940749391968696157543390284500739775250425735336290132966053926311420103298359192902752088468081749451152930607019229387043106833617219715545662269155321441932665042185188019285895908679455671787276134097750563829274104679263280874218800047877482703608599482136940314224065318401338053878817198169537398511779255851797736974640670727396770591127891728692138120647331116997030667314752447616514688694970801299152887999137179477051238251824897269396444106791190995688943635833965063678191994560491882238829943321190774631706676383986394713326375610588869960242521861389227311858438751306575512211
  | 8 => 38740009761438346495800938977218428453689005834386514857366932444938986180193573894529849004363941058215436900886522346863644665562103108604226422190889190541993391854707718125778587122005563374270831249223538187908527052113658928529759547912165063580925878663117310553515211978176916811057585354102160628112933850545825870042014326451158255356473518808505037311370890356363142968663619539960620763291590891543319646436172407043048831709415904538574476852161502290478467732975709468141509692691524121297156875889385013618634261368723398175493433284583891573708348205459109971528741331496960339298862075926304165175330636120531779850668341034330730348020221027867740385201676303764613848154413343982387848661827347401536059922484101092271281695819555484947079026606582746662534224603781332565693958288405182151508379753544149939237171413102144777067218902859724821047486134296787338320246875899169362239492656084689983387194148431396
  | 9 => 39206253881082778713868063429445062867585207116189585261486188808033104826072351314679157623974450535624709415498070402193039615464715144800929868704855372036943825165796395034759117687613060351648066607119088390656355974890628829753259015676827211810572639011719779240460023228968425045640052368813736381454475510687848591173120216057199341472430357928498743577795646386629322303259316344882945214551812723819258751821161124222983926165570882350797522868936049835332978178147892551556776931074566972521101448825901674445356223134289317009747385762376323587892269414194175173281721561240891153272431563884663644705664505609440519031787234785898428175745146582450442761301012844241889071988013002274654212953098176207317248434414049401948951251171707581301387807634904794360545413591423801058198354831355345892450688265373866770655360994223516476612085968386353006128519437863592672191640643517206164579636923188375699598017980941845
  | 10 => 39190713185050296046479763492720508504914869996269493444004775737032584182649101942513709998552832489755366613515080071763289265967020559011485853273371459926961877858105030449973558209109232392088361254163373463260893902079919924430670734296754934685826533222925959112211335778482059480464022171024881565815232351151720272400526502235923392475038879701255107091302605201097787295916522749670211523929820008779630256732185989248771560564751520875947938095566257253772632011435028301897215096915088039461151577995730345502646379453436672866390646089876421896557942968569640206269618108454612055033000323898767816098560917853429320828558124429693944108731489464030328804836286391677891762555697147146623109145796456041582153668244133992565328592005833257238578461773946038300534213113547710325238770139694386049694298882579245007605034971056637085970739440629778426362772692389295641396275857920610515951427676079777566442854904776387
  | _ => 0

def viaTwo31 : ℕ → ℕ
  | 0 => 149620102078367363783453109387264000197372211920459846432301437481836161446489696769067293091320133097663018880039376414684393840799980545636590657673870713190594410762289364602450338235399861038698910643418050423416600871891363108631
  | 1 => 134040150274872187906823264379220420631600235398261318615663532857276369008551885948386240691963581073259617189850756738915101359359902524032424539761622140628196214538002992919429308822089525129308826526105854708530400334262849377814
  | 2 => 143391788666140917448226622095465118306206142328534341286420447757062774992560774165307236245356200780304160273972490147442374176020655374630814942588800495374039891988265497953600038050553613875610334966871193077842814678426237540376
  | 3 => 148067583986066654848304129898801497642115325903343153970677954324803069006211183573897565694937718862149431144999575032131033673664012130952195317502623820249276567087057697092075764446780380993547837795141776570420461840054772832280
  | 4 => 149620102078367363783453109387264000197372211920459850581817006362829119958897560460228444103766365340099918875696706105337205253708126945343639604777665001388481022063078546997626029732411979438373100794335493039171354686908588890136
  | 5 => 149620102078367363783453109387264000197372211920459850581817006362829119958897560460228444103766365340099918875696706105337205253708126945343639604777665001388481022063078547003927747553035470715008246254496915009846660544880325499161
  | 6 => 149620102078367363783453109387264000197372211920459850581817006362829119958897560460228444103766365340099918875696706105337205253708126945343639604777665001388481022063078547003927747553035470715008246254496915009846660544880325499161
  | 7 => 149620102078367363783453109387264000197372211920459850581817006362829119958897560460228444103766365340099918875696706105337205253708126945343639604777665001388481022063078548617167509632649237533605484055820939502724960185644897409562
  | 8 => 149620102078367363783453109387264000197372211920459850581817006362829119958897560460228444103766365340099918875696706105337205253708126945343639604777665001388481022063078548617167509632649237533605484055820939502724960185644897409562
  | 9 => 149620102078367363783453109387264000197372211920459850581817006362829119958897560460228444103766365340099918875696706105337205253708126945343639604777665001388481022063184686887594251581595766683074908766040374951814925368360026512412
  | 10 => 149620102078367363783453109387264000197372211920459850581817006362829119958897560460228444103766365340099918875696706105337205253708126945343639604777665001388481029019062377574554617741330106311292717706961966511773139787060910890526
  | _ => 0

def pairTwo31 : ℕ → ℕ
  | 0 => 23550592672201329168672051289500325764905990963229657204635508445536750564789445282055011019428703796049513702974080218969896959442270252062327128239003090979571181382776612753346517684388615467219698525670081789453357820965799853028357160147723748486709824329341752763676361409155187115100788207721303464509024925439748401032358098462056511016884824927825115799578429324262332480132081360051560302338213181051186057667873218248323048924676265061743016994093441770001930400766475004282183547483885498645543262045819483181429723476188130666116655330009991368734119344358622643658749897904451383789964022438721105615114124449594920960897787876673312472537992318509595168050914059477087439481568643704477696490591931522802
  | 1 => 239212689088071318964484154052835166387588059722864901507036175697834332265696894790334984645839420583212939207532861800304104246022959345483330943545236524197415742345705029510420163516386610357867253330072135193982275875475779545540037584638076040717941641531770632770049677926840955372296448036273195609507230339858697045507945070591575793910858728626643279795016366867433713781755736156597304232089167453135156502843910247631357662814412668027378757332735821871716758486606892443222583621311025721483146717949541868101324645276894009476473625160718474693963288899846854300026673635406283833572195555928682718019722021879996001670624235980480300978548223258269202542219435189810041329596642346016783206942903761385234011214849202712093037814363949390594669849416904622597124441742093965151047113467775423229368094905978703081426669730512203289444395603336007320203382585
  | 2 => 7453015722539838659402587067379871901112178508623389677344808581824069956319446104447425455216634651091397018870017031068925288367219074946540926463505709058539032585349543793682855704527104943885037345754536104671761768842485589438168235222513651517400405426560061443905109244445467387172298061735648001332178188430573901410637165451497486248243112906851806142806345879656237343745394245335268749194004889329103717598293209491286884337839748906851992681837597530241381584657171757180074045052809656314199646838822035772157216078229431518437558572148676650421062838373165751069323899549264733587319460269696933892647217087726179555354413345812024394794755558771505549345850264637154678964997582691273015244489536179733494513279278624586067141533798900298512306690482596576067830984998187437244733356791852264412678353704148039258618569570862800640946134613091823363111226932605810100150052201764405293880544237371590166803586266338
  | 3 => 19659933268219519581914201573935154241128183721248931680714134812903129081780708977736515769593592251052115643866303145253549383754796701769842894369791377379540180878999388333441422268862779131185982810384903316829400684443977652060628043007975217689595848398845375754993832166350009548165868072686854396369970208215476924808644789131547688577137729633787571880154582610234355589199592528097663711625714066642141309990878686540959071823073712981941186221101921572743258988208265179298189486210979446895170408489265677011996259381106524713730284178251954167383557409647721720925290531118818775567164829343995270063059602730435509448895167805338056911719721757451318130292354137218720662883181445482351384752194948237077774392313231104278754385846958940867899801602994824457394907210124599232060013947268127181424027296134402816650143329882284646026048578083630959061994321844367667635389977903274945459497419557269096000376084478196
  | 4 => 26088866502658292036068674451520977362185100047054906286378745537987602954591018150248348548262820862915180760499215227919998276560714690126315759953601879462118120192206685986347881571224302272169705124746105357546764992524069556139078913703609464600501969612606608002123401898200230358451674204946442618436919945473130022438501619943378662653784015797200901812230689162607418913660171591685428225636429165080476611631197475951964580357504071156471554529197133733320158840063966009211042363115090591873726047176869789295563672347052638828811989424861129730897677811727889420790030655580146272400804734437030590296068684385611326391308548565534322017352747628986595559631406809309228672386834885845263885389108648564764003524153566864118328308613452432779841605184685671794322141639382082622766583456854694659833434628677025466757654624949572462426500342143360435653904061460655036319330396407678708937725209272719971857627267240432
  | 5 => 30847520584274853208445658434889400029694151707550294020023678265305565382532590159966639716051257528703043210988786231439580441252860538436084502734552369783864021184843933247459323629613280559475203519856749168518670566342506141519229496942307762231753823850748456203149051790479143311621136052693911589909875261279527265683393996124748613892458257979157060784059874020573340522100471966063430458261571330802463658409381637710999144019365005365511015114592424709635159249091836531946938229207886510978215946685981209061490171214723672097470284072890580318649878101302908144696305276892370792169971146108553516800642873174270852358408675982045133083197429757481943320030958543948836595621454849483035874794485255718918188940206720430975047037970721492546360621314131333466408868250676293982279887969974119739195400660206500226467274886136897665871734913936566707948313157540690111515326275230138853743712237052477378870584782231213
  | 6 => 34889972248163852783293715582712469638712924001973497075432103710059855692963380104324495490933129052540026522838045766093160498086497097442350163700778666047396261955622983542728165084664753862543243814404092724553518705749815842493680046031791765872783009100844080926424812922138154733376258621697101474679870408509317256207728646752068769938378205498607825127792965008486829889031349136849039570911192365720731614982691433591846627618940460043483999523544030824789352426137139812786614538704027065208635260200680205816842724298398874918883239669329580059660948402581650651891551979432137563264550653229635567702949878350497344780566424183428737321691233666025779547430661169939890228627402520325048121838545697615879813788970930765529854850325776579233197782038850616528095859917246896758694239919212148287466865462371116492910006665971178149862925866308212767449740553924800103575981689278179966686951879517840530371815915397212
  | 7 => 36842923590440356825025220009941552204828627811868268385415971119519102706104167906164627475354776299147725923501612969730664862337434627872876980485272512931770132860493641148252952613476805703772278201162204481616110135309853164719830828470658968474980657912448861864192771791867249523870847445878215641855504058654886131525438984709622591079404273182058358962122362994383820028578777652521892544821561289234745379851854116388035570232311142568818814840572853896869555874669006697669267021255783301726063311265239728938388900951079198186828234342642443161575031519806665235924846489217399094600802610671066651987677436275222795980445841574457133716481056673010050629477065429807733654169999693588815289384979571948515543071651114258084086109152168924233830766265785247590108134423621172855710037363166448684130140301111654674252502943701440649398877137187170932428758422849723977054061460146899083073413586676790747268353693694683
  | 8 => 38740009761438346495800938977218428453689005834386514857366932444938986180193573894529849004363941058215436900886522346863644665562103108604226422190889190541993391854707718137632461370772760806177798240726163966062719989664345723820124588042538383418314656754207629988771553746726927019519307510426941616770907271431237939099351989465915523321111706830496403078573705264597562031499901199893383432428308831778172840902385465750568607561494512099069688392782983874950003650162929060585533417748891838295614359467001454642850635006088667251412348396441928634273603485931955608623309778529728146361821592683784124971322956945146657533300747377122942914152285427213330735962416185769504428277956875507923945268070936925264309947911196969994855710390180074772878266224828683713201574859531190796196581571762446525046178521648020473433870339026266869133477622066670780665618472518284165997519542000419108258169126066574045304894068045181
  | 9 => 39206253881082778713868063429445062867585207116189585261486188808033104826072351314679157623974450535624709415498070402193039615464715144800929868704855372036943825165796395049698070224432488736281326606606481619256600798652445683119342065406524211691048582546422979096154583856424996796833472047259003713598051315424440426321111997551706931829770724760283396671712529819736704027176454728621763404384552020502126206631338597736079325114447434221247425150231311951061382705696409268086166073960024683800511225948538623283228758033120139186483659542478236182439687823063846673082767092524610989700980533379689456718893107650870957864032418530980001045136741576269874739214969555677083726413438643657262026928548230890403075608493288743653277142021850266386571591942328457552344965569591627689970018305218983161229082763390950362532910076983776078935698724603504590371123020327209729534980702451218480046535512079863158871917971311807
  | 10 => 39190713185050296046479763492720508504914869996269493444004775737032584182649101942513709998552832489755366613515080071763289265967020559011485853273371459926961877858105030462651411910147642208320312656480857058043829184831793200698257091258264938517258722487144908722584322409202881325388981468408955875664865648609612358548854096278792317785642102943087578021442619930353921507804349612643776820068085375355678930602179322758342849621495700265142470360769265917870840468707885896876951479818663853022616965448746536418950037129114310793286801643097354312408822801160026496746021585023163997370554464756454646919288150899649514268056840980997931790285831084823814621692758524920695753163891245492358997188374205815375365283754862228694257184407165024601054393539707698879911768643951971488914708019661327770814747015127718439356483600953507160673712511930003671485916874773870902603521064884204878288317995077354795386298232802185
  | _ => 0

def ceilTwo31 : ℕ → ℕ
  | 0 => 5809615233998864884661201099009377990775229670578429647401981138295294506024445327763033339014262825185053359062867446638047284228568925148744069126494395325659657967700478411351451135621685115219947648908623125815115562749858129948918991551959848015240482597043789778262307999110037373798497442197194873043455796265925669731293012796051083911809267603767695465612984188153445160210409244159889886007235748455544449410191034987273567546029299194582977446150577758959098825098534834261031042359908397654899449658150995118832982312688720040255461819899878660282556725931404300896565830717286460762855139086251998551385885439595787705785837626551145248097813001551545907811992959619778671102603274239256876396214173820899873689476529186760653388734700856701167758425424855301106664858543416590526209019117432323734860150198549569151615686247426215497776981491352513977724465181027597702518975813083825856230390513807519123115213
  | 1 => 9418783055417271693077228371555873341848837009699278305352564923875775887953278098894460909383936837637357129851486657458814008644228594254389269449102858206770837423895177951849851690693173720999511852052210213945859921484446481710425793195601978195809817672630260901084986812701474604909691994345890695739716099217718221748390365610961205927207538106747361547547444952605217442360044683996453531717076682313960460541679885621369217839307300082829862407377157993370826783025787579395287299022767769826095676964579016554853523536748296069888913889189534152073423517924137403022497940125358308253456164856815271233360310389047987353349628054742218677857194526950862843431503984251150254340908014662765014824226954534762940648440970934348823160267560130844383432250814453155582014092277739907836488520341001478802576233327375711872868191956101486798612210629148444910244142342210588338899833475589189781975682383318481119717081141957
  | 2 => 19802378997619995583657453716549249100123057665598173509021837791871059030061027123361369512069499781279510909928297512560758587549925229185218946663587731226981087224293350548032579527159179688033305611797726175027507061481138503084823967931383793055028059654946080221112841976414461348144834646663671301817305896161496201592489573405032079176121909951865451872836308588803481500826571537089762594864740019079873646497644085990677678867481285568353497931417519578987152825610684598778656668822203880990556521896209019578867542641668970643601478891540838874698506010631198880879768999488754912005028175734862279451646355967563461736199018050419605899943476833767255290131294695181501228867741936760945489205216845706204583623613512416063462524629094804760582873258899858979920724462869387427235492881162859642040193614893256472984637768220474323669089517372107795479026007839140957138653198947783896237383260471076225366602007195905
  | 3 => 26088866502658292036068674451520977362185100047054906286378745537987602954591018150248348548262820862915180760499215227919998276560714690126315759953601879462118120192206685986347881571224302272169705124722719624337554457104286810667899880876852560652295456726176342937089118576832861315793100856250280810280437482071229350171740174538281911554854583921880815858523138812718855185467999732420373261813609202325608911963693902014875646795901998936975305419750329650325987398282241052740775962107662767709383833129393218638332618298599868481675725013614382184342210643474947754589316723516101330671056313838401770975131990868305573131087662920891551284747345781156190976784782223050541460858505305379306436918805983033766495965563910055399799865406614075582503963876353366051430946326960558647867344073117228770291121015502443145971731247802246452577682364324370618396461235519612845137322335254951677457543240239251547534267411505257
  | 4 => 30847520584274853208445658434889400029694151707550294020023678265305565382532590159966639716051257528703043210988786231439580441252860538436084502734552369783864021184843933247459323629613280559475203519643091638597878261125734871810342006467549812384186064559834304948840390889316361878307708117104671953011507368766207877913089354633144605110904466177205268835203366567848093111699118527798310066687637905626420066924118167146263662260802034367292429879520934925783424707719738229614377674948145125752118756966492714663848654627401003694668730942128808480690669196731568306132822024392036399382745358637809915839998386026388495550376367910829386484541442274761832686807276687833953618945709596677124982541041807487008872161923652162863397644115493031280491274244942305157749787266276561759549012172415476287118524220709143060690704749484660501988257542277490120914999512114149980815641480490212504059796957596282779664968563852858
  | 5 => 34889972248163852783293715582712469638712924001973497075432103710059855692963380104324495490933129052540026522838045766093160498086497097442350163700778666047396261955622983542728165081347510335151925149390897719251229791702784900823234644476260879352063276144883245192890834218065646581767446467395954201776692002242812367477013524146020787232462709220024598524887116613077163937580668231537034693110688483607475392092188549951827930695836800480079676705588372593631878824522341964665661362350011097994124446817820117932087233066259258087532817049529243146292577915900095169262743516888851286037632942790898656269944144204965759937719779431268076738736401280183326688828082563500977851431903515618064920674056428667223973248937605635627473077447120466055489598692869150680031506121522134795122708889111804463594223335887605437431104850370164018995404955311248454083403784796028627369880256070039054213515090313688155852000162551189
  | 6 => 36842923590440356825025220009941552204828627811868268385415971119519102706104167906164627475354776299147725923501612969730664862337434627872876980485272512931770132860493641146871737644362423605032819997585070892147750006865451468659988597458139037553301123124255374832692487992998777045815677105202199300747555153204680803911882770527243940749391968696157543390284500739775250425735336290132966053926311420103298359192902752088468081749451152930607019229387043106833617219715545662269155321441932665042185188019285895908679455671787276134097750563829274104679263280874218800047877482703608599482136940314224065318401338053878817198169537398511779255851797736974640670727396770591127891994259149777044471879060293618769904076309034416158631885843386548149877321656115069693364607449079361076490627635335566410436903239424010268803204050031488440776652263004942393075436756996200601197327750474575695797253171732110914653351570528838
  | 7 => 38740009761438346495800938977218428453689005834386514857366932444938986180193573894529849004363941058215436900886522346863644665562103108604226422190889190541993391854707718125778587122005563374270831249223538187908527052113658928529759547912165063580925878663117310553515211978176916811057585354102160628112933850545825870042014326451158255356473518808505037311370890356363142968663619539960620763291590891543319646436172407043048831709415904538574476852161502290478467732975709468141509692691524121297156875889385013618634261368723398175493433284583891573708348205459109971528741331496960339298862075926304165175330636120531779850668341034330730348020221027867740385201676303764613851488420561974833078544672858151446555270131500562372351252332196499778096550330170240978088079591221954813718089559925174242518791333514569270398750904865263848255852188462669300031324778564495723397086299315751985490753691293093400268755761431396
  | 8 => 39206253881082778713868063429445062867585207116189585261486188808033104826072351314679157623974450535624709415498070402193039615464715144800929868704855372036943825165796395034759117687613060351648066607119088390656355974890628829753259015676827211810572639011719779240460023228968425045640052368813736381454475510687848591173120216057199341472430357928498743577795646386629322303259316344882945214551812723819258751821161124222983926165570882350797522868936049835332978178147892551556776931074566972521101448825901674445356223134289317009747385762376323587892269414194175173281721561240891153272431563884663644705664505609440519031787234785898428175745146582450442799267781926195975079779055906947428865109930026422197515213591798269023649890016608396444857997698718882654550817686241779783985198097158437624488117485245325188335218156138867146526204423040945564650505542068977657383512989605284201701038129077761968089961078957813
  | 9 => 39190713185050296046479763492720508504914869996269493444004775737032584182649101942513709998552832489755366613515080071763289265967020559011485853273371459926961877858105030449973558209109232392088361254163373463260893902079919924430670734296754934685826533222925959112211335778482059480464022171024881565815232351151720272400526502235923392475038879701255107091302605201097787295916522749670211523929820008779630256732185989248771560564751520875947938095566257253772632011435028301897215096915088039461151577995730345502646379453436672866390646089876421896557942968569640206269618108454612055033000323898767816098560917853429320828558124429693944144062209074508783702468688126624742208309375552492858871938137753636737353582474420903291949919748121750347883918825170448391039706460932607000136414140886125940798929927328320453019238791547350319845564473462361766624509080614758209699623010486647741401826480359537589497584830334694
  | 10 => 38702845711842543318263580832528549314770698984968489333352013851683838762586824510077306503656571719580824966021730966115916163706887914217800378481518333240739607320613599537941430171558913429663156420041332098780975155661151392673907133153219693039664502570854011262289957860890178073957199815294150396615977573601395085691505958022955212127517143219780868832041198174611240962858443719004807512614297079784528608542779674115317967686502936527382126825734678117047923106484618500674753210248857677864153570566577343601571033196033969739286403640900315877537550526708798775669048415467922988176739832209774448948774868151703252787373455216890827009322938825296281414238442260447569861278098495513004544113449566717035333986385686533921508967627746470240154238678534035125723329864367450077495407070178114501828687461201588919170756833507418006924869392723270125226069781980100592834371936006406903515079196690365995776402803476372
  | _ => 0

def frontTwo31 : ℕ → ℕ
  | 0 => 5809615233998864884661201099009377990775229670578429647401981138295294506024445327763033339014262825185053359062867446638047284228568925148744069126494395325659657967700478411351451135621685115219947648908623125815115562749858129948918991551959848015240482597043789778262307999110037373798497442197194873043455796265925669834653857132124822775962379476523847206292349445482875658033946861045012043415082170929069782221067502414033524448423690817417970249733311980954822197244395861705794566196194683373634161981543791948596493879880154272984107954287649225058872297753916979675428260336922711769119964727823658571558013564721361805072549481395516602592414738978969518829574714648411029776767709344159984125517747386446489403167527725673854854392842281436600887746939366303586503087051272503907134958227308534904110466599673316650207400581359784032157968199075469634747215993772048955593621503348702907389544824083533678054397
  | 1 => 9418783055417271693077228371555873341848837009699278305352564923875775887953278098894460909383936837637357129851486657458814008644228594254389269449102858206770837423895177951849851690693173720999511852052210213945859921484446481710639659046295236154644325467971108191525153841422345832676246416935756671798828356908700661050709682031652075422774388345659337086207677467026847768346758130150916542035207851029209485353928763904828036789615874006910889262681955499699278705481378042292558926722410596563694937374651790731718952685465741108022164999914337484171358930695101482135332610170834382404170224524301621036498728738629834284419185352931708683504041755000503468016375892104162654211273522764043802069559454450491308688823549295005221386333833051339920571472524038224617852992149321695873133990161427829079866712570749274278286674086587133184378572508856335482484864197320688304376681051262563557808340801533592614823296618997
  | 2 => 25249912919789249739533460448838763282122934973592691650250709097880734503849418669276743363116490075727306902748789641423192151003221790639727604538995261181950466960401295067702141382162121655852137561865279104720428157823565038056116668265253828601118671296544115665994671134634419596027312546603858934544244493286158877851124618358032605988128763792597754122892727237259394249006418965942413792628792131072663791534659486233937623906779144291562035844498592755765293691238708701800593460107280917103340983048971564582214965640183767868147504495072105593457998838496874493004582141289914893034444757406748265172569598559714405892922905454527491207876766883241071696512284608665300209038106435706466955869395719833982768754568563529643323096689359335549285560232192435980171773803430286698255364858419424897909304544053076992142626707040544596219409759452767343047941652779792051516645913725590542903453526139549264452888368197681
  | 3 => 39855988596331287105370092354983837189346800222167909669411725580914296880437330133079977342927687899565246354263173574404510875646634057308828729536270013494685434998226731472722941104458928686371353116320378786629695379044581353617824633604733080530607184066675831352819148173836566899288117555548318007872035652985367927623910563560280577260408106300117444317929815631332575983059631637435621410055661178506659939829078309709597127551366509193733650365907939916800756435058964389829950903762165177089903746315321812055712608593990232506381326418130145718523714247533508817425423141738891300255159848513130780643394030251397915642374439962263821837334269663499283930246775348478603760825093294733517951451000145791052437062844728597486211457230335650560625852175663737054686749536343686802470603898298539362118542240167161740220287841102084379041796260710275928272017631611587376453133471552706081590989770134035836222859839905689
  | 4 => 48871695377688445616082409792737256852659483566441773924119841233640450128287561526397395434092759885627923395242114008544927007274581075890677785188961706914563893422515158022689551783485697648173014776944694368054386874588734739129737359600191301114998743695107835179225669538733158366426973836981078549764546905044021775950080083332076239774221617378362778540825460121022847147475538415680737162131169539958907524915657365897104164297578211962712437804390046948961799299321185379182902138564653709616144738807741368135861941522315296161798703029698703047298781668154395825112346491955701024601852918449236433115164242711058359278037075446322921525305157669693533811791987979952681988781815282004091862469051053878603760857683851978167015586741256354927549220952763152188653560968924330945623893587172355487384678997459328285166455258224541461134937130976546694423998121495979177910243073645717544008396059200377136630287279555946
  | 5 => 55571733875950629141726651991651956004734891283494338804692545544284937169063750140503134684361097090723768488042744177745185597827302625573411465819692783579603071754940789339519514186281926272629368182308198919946729844215263763186042419238021309100731321395659464898312760294102661744821056253249606521298140344895231645994605919335838582272923682947772744085549356920158566544898417893587664416568467129019511625646810119387031912876475230083534922560229326104210875147080663248045665987814128824122640907763875087950917922216389258954755656141516980699874354415493456715721250507282518800620014238912060288717091832931991154388095325769958970681315592808816558273267431715550361266129868408414122610167646489731172603477303504690677078056136726089625258058946474192855389599233895981181695713280492164191674295610971429041352227047564762466724979156949020561877955677772769946847990075605740413936702927816415484117413477225669
  | 6 => 60083328652870807944887795910060699320939675478602537220004397127292493022462062023441121961808539959905791993052007908859859421207756448883649948693833217521467343439382780586227124878040527310887579384959759843905398400989196999545515822887509321661948424427999035642769043390457309674513646895243085949231179669051835899964027790430944925643985529125742349716405456736131936083776999776994106221115283149559253321234505492340661257811612805965767307038529780846526803316196687654913428100050832337942197995508634268723907175994074159663026850603184017284779857588172567096033976740138322163438425195463752854020593076855766873650591700184945830870278526795662973707672006988333860031817787846815486997557192137410740581360099448787240307201177666873790854115489537237189995572046182372441759478976861066780087386706242931345744806266661668948129657541594994390170158351917985179657717593887284128553272815253632143214986835679606
  | 7 => 62918462856127307945822951504202352983544184887895576940647725783560677917337834489550545454921351245689048002990140364285160444976799821517117348355122979302231650941070250414703032094277449048060685232604917425459793409528265857669764170546535098148911730619156048148436975054730311275409915924795957082756776476492508894909065291715413727543242212342259451670124869853174597068258666308745562011216383154203282974265489367429680938508515684690423732605336591452847918886104737173380508658244479560739111082682293100236420341565369349798623808455538951975412692103785270937797176083462763732984714066234337616840940685537362935395543885373277914762833094978734985126750609869869588241069844948328223165360392449412523967457113719316274398841646354600099739518139624885254936266742245084936894331098313320153867596777022479160987715125600800492948210447859568955706604783892399908470582697769848360198183035970996444502430426858132
  | 8 => 64420222767845723909084526546677079606405959533962826183794769112481890600775849007879414014586844895526140890607942450753597538053417962139651888765838588704912842065206829705463320886223367759368274035845479834548782606129460914046392119139233331734752290618618140068318002624512533838355631061376785368566228559507462601728073821579277441221869665540092405349265408745454149401049448090561395929917583182953522177639288569093788115390680962024487597027316150956544594222550353847357097150636235512091410680408436980418907088788802840513260406115124096139263587380324918178661912431868043693468110688175422787070233147039878845586450966537021500889009765571299893810154262188189708899816698740303699553557465889996781805256297646325663912181098620891840429237169837409830158580553318841030103562882984054216972559571774201994716527743438088760003040988211948319802440893930441979935120122196143533022521989443286379277400278476325
  | 9 => 64779273847254225641317635979638978635874160747894373931336370762234421378515302449342745225935638206000110295272773093512374945972551527016490319264551644583627358928304305008047455749817889743849405242574306191042300082202593195426812487662480570638918584384721101643820985925289185036227975145344008680706425258391067678257150246730473836480102529135458236793972427309693178460967370230162593269340603445022859062014162460280210483001393947745302987664508037294181044675004115965597419060747828285244597391198169121995872493747388104860152901009040137983005304380798859993330946156286645716688521229691900911859146793862476248415294641349027061442415426016532698812724064443424333834344278536736481842647072593187772028085945548312115006983240268248926125216001250917865358837388712000693918365724567470102373257737269445526493289928141028737539281342622941177526490389281335252367434465955925251783275364778962296781821986096662
  | 10 => 64074893977769164723286252686902689331986816986724370065905578306423372334189930291100126844636625258762523972773423763610099493562384216633807865107579539102354853584316421350299683273209448294479052456697536478978877026745891639577895503680697655588290892116596936523836231788013344596535072198633626841294007630235438160076327776375190764386031016094434074319367347017917557322002982568399226473156231871459632461779444350497079673494582926314276957415205688885892312626977854817037455926671177499504630986886117240414124698307213969006256545019290964286015758589282578782417945284042534673979654883653920122831920582775549471989885566726485851928335935757610633902004166752115531328655034793519532962610792091635710723131254546968148366088429870873895516911308745109104780326420713667874156452732349125749420555700138683997722994450996072727724268251920357904274743128488615714776405265309311351479863311091606616230170783925956
  | _ => 0

def rearTwo31 : ℕ → ℕ
  | 0 => 5809605996722612366451809180393839932441287526880333851141761312720407018587500068507282032151479548819254769246613810021828544876561078109406424967673771531646849510727204963060171547637279504099375292760273191030184880762853666686147638225561487539193553352779459711619895426761347617008688950255897488018972615195241321056815447121151807878651709953185086102083923363138956510846378965136007113436340912071618058795392501789650958531244618315848596838993053358745242891213802507022552506608320930068729836594187530397586952034133190523389004302058753262269375549609282997839692838061913318492455365630357883560691586868665626658295622867635842568845524726569870188829120535655736682399518225954839061487847861750040184297825773605032047426251084997625704352522740660032051179080987098664735687071914018044363854832554737477570842795752762244769433674096272743904307922801313062628582603224289896548128917254041896794800748
  | 1 => 5809605996722612366451809180393839932441287526880333851141761312720407018587500068507282032151479548819254769246613810021828544876561078109406424967673771531646849510727204963060171547637279504099375572337176978501035768447636540410622560381149335398215829546190410896887482540704995101178420073632351616614857103815486249609665149625867576350540326876208654680826430872310960399810274826851268214840685852986706837873824193201287201858632662556022682878202428370799975028460245781632582375168261630713608027032224315222850675141755599520463021872664903983698963233024663155796642603314198860753506269288021357646069584495509180458636103216987975661780294664185837076785062226347105476167593572452184219228689477777403250694899044685565171823720399218027392508956415998053331476121035863721312870910161655343097911570903793985104320668606554498240997011368465267711434669451439510370769623672411873783055888277617981581369672
  | 2 => 5809605996722612366451809180393839932441287526880333851141761312720407018587500068507282032151479548819254769246613810021828544876561078109406424967674428848069739534579243017340510992864830766478707405511812383226034735307202173164622623320882949766372156849528180666472991498702047446387709757647110653927765492960930021081407221409226736641020749863850816868373178466854327767679620784519360704537751691501606437945906556287577756148705667671847707200011165476246774466667131802115828440919016077453421415936099734215382745365323107278113946867507894532465631958230021795916543589887824064031216554848672800194910496862552064523196230287752497515303326680654820193037914515932159375453234852960435875513170313432922899689021452605999801082727019755555292036394356613570222000587392496902025338814670564951717036956164108649049450701834599682397905951424527656182822204626944698157664563239743113951520066923687286867855347
  | 3 => 5809605996722612366451809180393839932441287526880333851141761312720407018587500068507282032151479548819254769246613810021828544876729546108686550440814114537901276425583520903724773554905645811784739777174651132053555058250850152640058076117573828516250290850485877551530486665352208823805782442819529946210590172431722130373899068744051177534358780994123973205123089078392800672896391316474413654179592069243092485110037364767097526678712392701078267753765052267234148261445297301639708065916721509198401067937962987834755527336962213331772509952579402564590017253908480855140345649454616263776450668886806689091196689725722661116726443536978311414931352713433334576926973160544124562293077918524459286235405360509205806368280299907346443493853073043658074800087229443989761060555516175474986506198814971292077470796176955980847601882043924452160643004168098678690506831743835037358078490792619846262292654296278884458033543
  | 4 => 5809605996722612366451809180393839932441287526880333851141761312720407018587500068507282032151479548819254769247104947390088419161616224901943215013927669041169824203332307421522721914417064644130040690011416463117514488495043668795747675306150689574691294707096953041499713321258435714078036121295044435540884912535399455461917113696706521974505627552632067125363083597711160093873768256289945289574710050116466797109088640031134321391701893738782492817459513228994157949411063231428034989124473198176381451691749210193860386702247084051535873593304144721650789726556094988958052858957478733536633838468465119882764398223692939450107176964866221882637136029816785046601475044822593855985292756369855929247442368380751002055327659509513661049177197547711997057233371912194492629328841721902729140830949189386400002628005308312597390941672273215229053260380407581036108630880036890531548674081455055797021142388191570396811379
  | 5 => 5809605996722612366451809180393839932441287526880333851141761312720407018587500068507282032151479548832429930112615979374080404030162702789782999947015361095643285878602099105637833904698641780155517342090540085474085212591561868118338822712271580669689191003965027291987223364283680061029548989803705872031444668854833754493677227188548277686354221313296650250054161655639367281829104078094880784161477060036242416698678814784905799677386795925633625585159750212457363816639560094611312348843541756685507892981996563545668939199252709053648753975701048566940354676492499325420952412839395752589298080294362171723237795241180935587730630750212756981417788485560924559185726198914555030236231066756665051220570216453590694673839311455034351466741972006685497378382739053808582894228276698769480014046495584785808617913083714316202477052176622297147013890339128946358461190741988108162069296224037553204582599669779266143980231
  | 6 => 5809605996722612366451809180393839932441287526880333851141761312720407018587500068507282032189669236537761368439712099314137426756962689928946477577609265900906002538032090470276916566371022459443858401305201984655230320136055076675338667425633935155064234590708560815610335047739763363514391277548582098296092844278314812176674874221243717029513423701828296675506190736642536126888527264504270424346152022297277699450401181452815076846527302263859745059080216041335702797807356097131473470070755930029069470857468256083728026448279506831984445580219119963137130905432862006548384390315017190495817389491840465298935032546987020837156420917824419443986031938728210772762454674449902422018145836418548159615221046001061823102046054381985408662164214626088105634999326683180783421444989278808906572524642117380462262779701409127019425964871612860768670939918709703563837478498311779941177906135005792002285622083424617227247765
  | 7 => 5809605996722612366451809180393839932441287526880333851141761312720407018587500068535727094863919734376591459848740579078169176954816338531154080443637097438490939836889895036352986587881198918579306925168262716709334805262989716909921630519397871376687584681812639150382209339435344957914476485763590748625690303264281981061268836722118178412913408055260369982862623378593676966794145455458188529443022784852167076966988433132772754139070158924331256556601979222144003552973869559128100565973747226263734907362204918470736564426485171965178049568400657153246248730875691202682101340833691430286871112354664599989306492347205635384678111410749908769446654773757709620631680963852256195866373718894833974179796295629062608635947177993513144359176800534454781367650059159170777932541180095490594948917702838305697570853668646968347141803624922136433242853883089735095664746656572363254010808415012391488495603255581134845522457
  | 8 => 5809605996722612366451809180393839932441287526880333851141761312720407018587500068622639319086857784108739110879940303806380559803200209744139127991033338508302448840652087017036212985399654044878067076416196591224211613284538037891789338894868658153705720395411497089063602256178606277359429933733764286957484729246973382329717447992792307968762760668926937502041700711625247682361854857330812151726984914697975634068018921223444842496366924462062079204920642586010808507668320017206390642258879302293476927277001115865918306176398769078250674716494786180330076015995744729690415389804594435883754921742139755762568457846484994650669862692459671845717979094067879127454271921484717260978069537559143324784293776848471741702311906691901420835251965081030037124392664954227282144701087308464036373357677804925432519958554190997337342339696426800385975064730000977302257433378246960559981924158569302571110404349120553838195643
  | 9 => 5809605996722612366451809180393839932441287526880333851141761312720407018587500068629111008899967202903667562754352668097880689878536004754201295193341905078051290832401328403916215574533031865812836304972106283695169866021520582055624661689893999784634621405905739445389974238553172460101713215340860332803780995904292640256772095492716999446738443505387356265969900895269658798984592207432579032548307666749260682372029348388507179933921302277756526855030776983774336229306651913620146550193364552644796744504490326698706964332051110078810157881009519373384567981127760218247677033544254061725801864844679911545665816392200695016561962364448193323366731054863703855721882435174343919020037167822545208789296272046795642218643724921048506744235589860693125985688086857832408924382468601414113251244614087562916116925344721139453986507446835268779010314278489528623052183274605666493827838533283201912387385835115461258824171
  | 10 => 5809605996722612366451809180393839932441287526880333851141761312720407018587500068619169839166820840655312254649244943704379760288667915199292374673596460790421033826329374305753581527372716863666762503447349863620072718847748237374619847273375748159285083259396843603577675389198166066767962787594662243628712177231365637630048167809281269078605915499946645569549932342064716242273334241544665396213536423406943448760402165339081002619994003161238513264253459854545540081723163792209183129419078813515919661995618781983067880674082178692801589466072359415143918077475963698953025469063912910537136872350632928683535208755750134298124300879331207742392506163396327103776143268514377672276427532878109272487229462192291496204553051055194019117268463079606194420655857734122254199228093718510477400016365008145350973389498741978509850196537624746197500218029252139362430571923124743763815558257645088541461491249400199317080071
  | _ => 0

def dual31 : Twin where
  d := 27
  s := 500000
  p := 24508650
  last := 96
  stop := 10
  val k j := ((valTwo31 k >>> (32*j)) % 4294967296)
  via k j := ((viaTwo31 k >>> (8*j)) % 256)
  pair k j := ((pairTwo31 k >>> (32*j)) % 4294967296)
  ceil k j := ((ceilTwo31 k >>> (32*j)) % 4294967296)
  front k j := ((frontTwo31 k >>> (32*j)) % 4294967296)
  rear k j := ((rearTwo31 k >>> (32*j)) % 4294967296)

def pass31 (k : ℕ) : Bool :=
  dual31.safe k && every (dual31.cell 31 k) (dual31.last+1)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma start31 : (decide (0 < dual31.unit) && every (dual31.entry 31) (dual31.last+1)) = true := by
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma pass31_0 : pass31 0 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma pass31_1 : pass31 1 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma pass31_2 : pass31 2 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma pass31_3 : pass31 3 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma pass31_4 : pass31 4 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma pass31_5 : pass31 5 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma pass31_6 : pass31 6 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma pass31_7 : pass31 7 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma pass31_8 : pass31 8 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma pass31_9 : pass31 9 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma pass31_10 : pass31 10 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma joint31 : dual31.test 31 = true := by
  refine (Bool.and_eq_true _ _).mpr ⟨start31,?_⟩
  change every pass31 11 = true
  refine (Bool.and_eq_true _ _).mpr ⟨?_,pass31_10⟩
  refine (Bool.and_eq_true _ _).mpr ⟨?_,pass31_9⟩
  refine (Bool.and_eq_true _ _).mpr ⟨?_,pass31_8⟩
  refine (Bool.and_eq_true _ _).mpr ⟨?_,pass31_7⟩
  refine (Bool.and_eq_true _ _).mpr ⟨?_,pass31_6⟩
  refine (Bool.and_eq_true _ _).mpr ⟨?_,pass31_5⟩
  refine (Bool.and_eq_true _ _).mpr ⟨?_,pass31_4⟩
  refine (Bool.and_eq_true _ _).mpr ⟨?_,pass31_3⟩
  refine (Bool.and_eq_true _ _).mpr ⟨?_,pass31_2⟩
  refine (Bool.and_eq_true _ _).mpr ⟨?_,pass31_1⟩
  refine (Bool.and_eq_true _ _).mpr ⟨?_,pass31_0⟩
  rfl

end BlockStack.Moment

namespace BlockStack.Moment

def samples29 : ℕ → ℕ
  | 0 => 789253492492287278575436837617016009154165827223701335592089299208279246683862175095602764747759182728418772400982256712537361296011326329212890271988506903807353959295563237784414094086336817577233006001576824909564597732695309402720157747563824225076966320958010719618668777337998375511093148
  | 1 => 382990362171272729186116907522336175693750080317486730377276541102801960297821312294912817601763900286848222630529278653785399498317967612307884221584092536949502293444645394614788949393025287811755641261797973959600580817255172302194128433389261443301198583502530630818286872156353627243716917990221268622933384477496039158766009762295189313991196922056717516545093669317
  | 2 => 88189715491696483726917563605007250271171319787816985692674811181329043020158695472584044786233902871368576961148271940487419400594959856568717028349871000213636782034982835072520455737863419527197336481449246997961108540131860950730416506771447233286992178362035172726534885924523863514799341743416157882560021815330947567306505416426210972897512327052412687439926514175316238071364395678846423170102
  | 3 => 186522610762359249569828153509685088569216879303018324808579845457097841682720686337298290732275985896635149019023577838407772379141636960324822680217201243347285059991912809252987127118822633241432324821201403665703393138552839853389925731789448511781727299426072171284063061651068199352048115979878488056463645256681544308010436633935864261069893584264150288798491524733061732192912619648395917083591
  | 4 => 236889836226992874867736990270444308761551944231353138088936689211004464054523876781870603846028609021459678999487523997140264733368236284700876188822553702341218392837091146911779197489152964533897610924363059456221726025929456022231282478444236041631709275868751316817893969663672095144379350410088384474289428582746162358426002159093860233516022856519894840063004178458209455807936210791390716368676
  | 5 => 276405627718096986069288320472333969539944158932717888782667633552057850943142673568658142148457187192815203920000641137857494093460159343900159619270835296710915352914311197675040884524105582781774592895271116191692177449982610734985190632886001710018777424344178124619362439945353729231410387204711289869805069255315389841441621199113575125755287855249706504919960376748575132162902570876041838497843
  | 6 => 310103489256205557328874884575151814540966616916223902652641515355562346741115061438811757173403493310617189423940957815695858130904831035592626922646642758618285137335797298477548554233649056433602472265686634538112349825503763352383399265136879761945124098378943477309358941236451641485239609460709970704130451557625472751654218634745633969548561925832613210027377275554676162616308147027725467570570
  | 7 => 334970256137837376015094999683439336713832960330221586546341732719978252495057221110310366290031065227589397895760428254071224751457251849492627991060918440655002400755521670946252974503102895017344378774674711292794962091583692168723973764625963921029684088854914806421678603150010076201933882918326768913016529433817276660471705610907645065513206379028477705680320104330600556381456956043500707092763
  | _ => 0

def paths29 : ℕ → ℕ
  | 1 => 18666692290744174435757928489209155334978376287947727828721761851594673758529255546092847891623379457
  | 2 => 21958281753208199128173154501612633927458621912870196941823764427795089735565288379848809718380429825
  | _ => 0

def net29 : Net where
  d := 15
  s := 500000
  p := 7928500
  last := 41
  val y j := ((samples29 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths29 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified29 : net29.short 29 7 = true := by decide +kernel

def samples30 : ℕ → ℕ
  | 0 => 114122279582741288037592589712436262028439475356075696874987529828673009331764738838565317977942301422749079553902306383143669189745184192617997728997031246588682063528637808448181768475896350456414383160634231649705852866635114537018984294370179558650737582151445979385067807985698844745322684732176399694723121092474356659249513576
  | 1 => 114114930922955621038063435611602850183941624912790137980932858773096159266784671409726797354127357778701716768678901401657908776019869026641756204189208224277248981364208128911132294790675667136980053016122589989577803806953097489038708573402619023392854662863987655585588515237385980908799719832144958400907959447612951509976154848184423208281345847396473334860238107074307018453574360043231933245955736444924098645659
  | 2 => 118246234606545416089962255398188973676781272655123680939832427822162929986873379315828999841530327532298110003234913457757483146655894683415600749938241249977403927856998605543940453707339660266235426337216000313469138777148042738883768968308678421667154510139466469353617149176397160911204861144728034291891505100027550429043854427122697389313612357834537425609137013256547102029317787720933189416463645910353028609317063304582435296214101758810317
  | 3 => 277605022758301539127003159935532373345476776691982734927265399042868077212803691029847585394446773755639778095169760950290328635481877029333115956496416742106421751739200652345867279913237812145369290501325255911081378237950883089816823396411806856744768539104397865184474735535692023624231236710866047860155220723294169492991053600235164340300535191289582497611530820087618827490177101214390641851679088011746537867292366624609759071228867399315118
  | 4 => 359241230394275850627705951462925448914743334512303863435563895677649430085624219573319610475720649594267526964440737291583916963271610026268261830136710070074459970192272859958203167598565875028609531622927522420293437783719708343109072669757390733472556349261326025607417803530387204474990619599114519596512610599706272569610979618267571733904232800868110006981519219491841647887747997123139099682447518308055182868685128748811081663402161030378956
  | 5 => 423478443864165735413154598148377617590064935839889149220704898175064065215735379625722715314166684732516878759222533257397012654780306026373023884670468691246147277505430472910927238654979467000482311283462955344885571946735122994598759020603844500847908932545905475804228726761715658341550990323501841580199471156679264876080321241895749654542742577591169524712480562253387026795150963574467901674539469280907444073237549705950635815211492628047950
  | 6 => 480762671229284196934427554905569098303531443523096113718524156726321259969595350449391069979764895757201317866659530946478723271072679097458338748143424999722391643369046285436344700732532902566073683166640267318336815167837944986068051922025512831185999783010691973458249561509506196510944839633034717906373084770071936745724462058931599100356766930209336891014417769611963083596361179818042816645409443355687490344351731867957912740778680612060719
  | 7 => 522595048902312497065297602112287116801039815812677525053805886571190957637452128291385328104204825527105766240727268734440852492983492530041743832711797065952972007533194701334026284604065281746864544053563210282177642326623314698928740167516779664120753069392969363563390828943293927416026497175360382605116170800481175841212261049784981806270283280794294347954283648033325570671380584367081441703427131301548904255124271531143868679345876102796304
  | _ => 0

def paths30 : ℕ → ℕ
  | 1 => 22938583876741438283042215893499643409412417647563170483436190574887341290425253808250207854749023030249687024130
  | 2 => 27161309382352926024293581723942770547098455469075371731676325206209941405690418429008010365490283988835740353026
  | 3 => 28366111727315902470200885270095700442142180616665339825349165474605964635574212560504887951661670333491122995714
  | 4 => 28366111727315902470200885270095700442142180616665339825349165474605964635574212560504887951661670333491122995714
  | 5 => 28366111727315902470200885270095700442142180616665339825349165474605964635574212560504887951661670333491122995714
  | 6 => 28366111727315902470200885270095700442142180616665339825349165474605964635574212560504887951661670333491122995714
  | 7 => 28366111727315902470200885270095700442142180616665339825349165474605964635574212560504887951661670333491122995714
  | _ => 0

def net30 : Net where
  d := 16
  s := 500000
  p := 9332800
  last := 46
  val y j := ((samples30 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths30 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified30 : net30.short 30 7 = true := by decide +kernel

def samples31 : ℕ → ℕ
  | 0 => 1221446413459196347578656310292472023432893777467733056718384583158478660891053727456532396547264981910262513853796826934386802319734632473148466454864585569080419800050914180277395916174151053874876879084160093842799141941338875340897323218529797782638280845219408280868000102250692484813108928507783713531628978665585127207021654417338712209293891388976670872
  | 1 => 36514904090848137380631249243963214933316932365171405625492860538643715614274625748916903232876684209813733599418144453414826417085814399045574140776593901892890737846725566034972212438846079887495931884937121148164949792778381939744662725296566747828231266955871202901417672842159101338880845061452103932645638978316735165982581317136457947969223333423349594804367218457438069717032521577173720401749053314218638860816074437044277274423081887903680
  | 2 => 36485236500943681321528761552072316675213093710868021739884522894088390042994048830171632904962108268444651693216633619078709757195804320670925503879639549852842715499510655223283334230589864345381947963538777663098410082244716586978712290809409485586039927856718871944025758329761922578107367846109632315082584314802476223034985338853034591662396659267646030335270881498628939025509859717160401558071573911846904737850164877437652149630210686500053599329954733760516058384879959352366536
  | 3 => 95391313446753343240967292343004098039498976986690970287146810903044800545294925766744318669210928266308916474141797870291584198066015412828042351398644437624804341059274671516408328057861176701217704786759578373278177306271436626342513353303186996179314789718728092886825728022177561947821973695877889411405678728678652872221094454836558694688300637898207246090939514960627550704282141563426627267073409205847444280522747614570948239332914177884778342880364409352334851642264084272605253
  | 4 => 126415320250633705479625700294927462495351318108689856053978374518530339612910813140624045373994300929461150863727503318915632407737410546995372022166865606762532357086109518448498220644183827826920940334074476954794741145364098040108117904284821689435109945483835429545301258572934097978783795257614376138692031518048964627781172717165123316480425734741969656223984075591219405517373460370196814235826631938860340009509346706776769331982323779214141860126219738049171953652545289824040499
  | 5 => 150286257952796400415212336749025724401461925878672668228052080873238408327183098399684316061908838821881396832371282254518436095223181571335486582845135829050038074593894107775069927640099196740718605124743426118773847035993662736337529410473837911388415508551743441146989724234127557051914366201661046251011008322793149384501316303037557552676731497120690770931928636561861556630975741245629268648225903854790905251752756548767962094962210855169591061400356488523523596291176192751477495
  | 6 => 172984099257917574124193772837415162954440910347504944810081322232899619848933368302167430842117384783275472681439968494920050927117317193750221179862141741214114519869792210646595860005604051640783669803402132210238790366901001762336923419256337779401773905549236631357902359882395717643151526698863378941488300274587327907545723489289873597965789388970747926872639477228320739444254743113655013591320432129637784609814371802523160233051691168020788345620748187590448968629010192570787912
  | 7 => 188917161744173311388588363622163677500463428311144441773951447288001207867989747456209485850897177947625834914020176246435680683119241357890923422982433979999864305396008643378938085676087182452324359695327812356271752588918935610337262966299599123152166120622221655477243275469400452727670628894628238133615740667359610900051962087452138178769891015088876241132852313844953835967172485614652761118343334031879877407242957477274858307330805311689779762733754532564548140415980697886371225
  | _ => 0

def paths31 : ℕ → ℕ
  | 1 => 106287470142241981585485723211452399185922261093608971483367890519349747979661897467012035288114651253730010049119426642434
  | 2 => 127026440906531990121141024152649594417826241899858217327528371394985578623772479701383364366354330225607286277680432087554
  | 3 => 129618777698205175697475286758918243057290048105940679994706025514637713150562824181929531771795718595447235946418698126083
  | 4 => 132201027576292084287131205930921254931619753898769903507536684871178360772579665376559177125075856426883139118391445619202
  | 5 => 132201027576292084287131205930921254931619753898769903507536684871178360772579665376559177125075856426883139118391445619202
  | 6 => 132201027576292084287131205930921254931619753898769903507536684871178360772579665376559177125075856426883139118391445619202
  | 7 => 132201027576292084287131205930921254931619753898769903507536684871178360772579665376559177125075856426883139118391445619202
  | _ => 0

def net31 : Net where
  d := 17
  s := 500000
  p := 10214250
  last := 50
  val y j := ((samples31 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths31 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified31 : net31.short 31 7 = true := by decide +kernel

def samples32 : ℕ → ℕ
  | 0 => 4958339358288919556116072410050434912763037614803127595641834461352077758409479800722488931103511362881492782117255542906175375012595003716607821610418093051263562312706132084937208511032529641025830427550502245969762371469754468993092738272894363740244433
  | 1 => 86352768219746117354762646533209233110106805093955871500824499979785212781875605995830540872214615775062647456944218722657728999480424655984108241428044604700298980135612412564863838678836513373435922450624456764045059211536610611862631086209550804921811348352286948217455688896723374531376759773581555559668987629796956526325355843
  | 2 => 133197823090222416758908612480452033901997539541169846057077353637451872959649136925626539723501831949868183622204285793411993279123108305572626799287354512223651746505315682924472284328657746121394297439261899144925250019874714199730264688350392156653750979612566022750862645636864320834692057695171676225527267958842448615012155132262638735298925081243425460076
  | 3 => 409330622335741405136849559811035459295356286303359095200302464325691964586300535671589325112892405488965444917538907176895707950835400434927448750171756138814298980835654376774300528617300133265420025821037234578476037771895111520710838252906141513133297605155934631276764341156197162940207253092818907265855807344177054001125065006491803248205809407167798349782
  | 4 => 553977830437514535498884457336284377626435463238768960642303726656127712860889272297154025383341857670948081955968957735064726401804317379776279174547402096031866350608485728995187021538515115958112163520013650389090754142713456795200476299908556828849364820431026311732636362086777623066785110646220950991772174365771803583746626633093495914290801845181610089688
  | 5 => 665795218274649093146860357291945427949660007406351248737567007883886377466809900162799878092949876789804039518778718412509660683361434201535023391300712012925347929363153455580231922063000097166385121224973787479921202972812225082297858479089035642121428698963035453473111203773660082430927640784406928723648089420211177380578045182312765861308786704686579164650
  | 6 => 773445132946161638646903294895043626468455347405871478281941577976862664612077614155233920608767532254761275680331817760544895599524582967077094848831800928874423685903990910066171864265565805242114011341202182628589582297889962520738157362038398397797231729210614630001472294078574179558694974419510396593870445506006758979809821318195112333018850069724192779541
  | 7 => 851326068504064871697649075843652615814336451948658104398887416705189741339272192696682838161151580876170482858561001769648720619668026135163382920554048526108641316169069988281776123604259976334064299561150323448277253943962059423776629972019808687289192359731756939641916364756453436197013344926343717955647465265275238763204277234912412200278820277370873701494
  | _ => 0

def paths32 : ℕ → ℕ
  | 1 => 3834422626859323134905013199534958991123974427751666710972804609822842194731316116289946113
  | 2 => 4601304785954418761112228536073621163374376586869612698132850315428028426237284096757924353
  | 3 => 4729116857711733928146161773847354119280193817624531061515049557489570416969505174269919745
  | _ => 0

def net32 : Net where
  d := 13
  s := 500000
  p := 6985900
  last := 37
  val y j := ((samples32 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths32 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified32 : net32.short 32 7 = true := by decide +kernel

def samples33 : ℕ → ℕ
  | 0 => 1241376219301183122450108125612182577466752207971090546423542537847063539581538489204786383124728510090050067751944970040075761211531467014999498036744195409025554115601453198803036275949732716014006
  | 1 => 7511784030571533727415419018028932500715143568120951916312756709677041243917652762411445963099862072371614131866026727608618938249356970601336909245696518623271231131874776009602339158814579398183762130572874617814709081946355220517131616961309957112697019
  | 2 => 726590733008377232058270370033547271463054782451887720222332551160689818554702458445294512625148620075405417258518893703481005492812877426133265346607405601464228126261906449904724272070802872750053728407994194853076922565652409295781365407148337731866966445792116861799465789317420110
  | 3 => 2585979039142144904074452327010790489957896097379885657078382606733284182783604941009547511854500937257472960412894654876225314712365701133911215551330240704121168642791357865037903656216342388953648206664964274288171087127267537364651883195977667651462278641519080119151655878692138171
  | 4 => 3587008526398750249348601605743807046262652067432981152207218273396960427268476893103140145426234662420925603375032130215834337055217133877052054158249733805258907410000207925508266009181598239713772663554544365442941593404455325900292145223367746134239329786407126518264668220929958766
  | 5 => 4356508464450969968007926400174795656935238683965079021361577634523279872515841232892440790032446069042921716189328646509429268196266467131239805168285487471031684583254302778237427515286270535842379829350432281962101110077076285671385695501933054001197868150964397673995096370917927970
  | 6 => 5115387177275818970119012383987085343858467557550609734389705675066884096859166886969285919974392116013064147076078835136233639392770010129698124542800423686047204412250494365968227278210710926279741239504531548792579113507431084791797087629218925787729429667490738218381513203896073711
  | 7 => 5668519075774340456768719259199314465516401573216416808720095008724906630134258636700059836952003822858508739146626537478929033858671385426217546214957474215995625094962074525059211390838927629186287552604952833142388109571241938614004066908084345699748762456964067203260643376099298295
  | _ => 0

def paths33 : ℕ → ℕ
  | 1 => 159389848241203826367208545192610584296266217133829143083035516656091649
  | 2 => 194006736110076392865422596857169136731850893503341406204501280986169857
  | 3 => 200935442403534107292652019734533181814975639619934333332144908820218369
  | _ => 0

def net33 : Net where
  d := 10
  s := 500000
  p := 5490500
  last := 29
  val y j := ((samples33 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths33 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified33 : net33.short 33 7 = true := by decide +kernel

def samples34 : ℕ → ℕ
  | 0 => 539654602166712441266986851762087351799661638701007851037123936547244888166413635064598809545588426911354955101481569506613131337886530304643142997972575012919720204122904873579101793040953723736822
  | 1 => 4339223531552045172034138241325106346393389927568416998461092201535118684671317999915189020696432471134118787635352959141616299942409286395451791929051092378086956044449133540502564455221002573329062545352133351986356961727765012898294606336234990433588252
  | 2 => 521613112297099355628954309744854507151926177441840973349188653290055551432827218164376598330240466840183129719857202294944779826949243230266060653760719841338984971210478970491087961859892798639811594163748690971712787725491993973319034689161692134492484424429150496620273560040352745
  | 3 => 2430468056048774984251022641710631731093512216654518065567616900247767427561113482864026392832386037861907982695902701144426877211339477602225020005028779491361031587281341900489077094802518176363691241285904409310227057490954541694419702722791117004000679341121636592880429971626658764
  | 4 => 3474765251788327095683962747566802790472212525379829407096869368695601949771102592054159573027198173941122285326627847462244916525695516784448105986757241514316249977315114998373351828945153499592793059419312218628800311209154179373157474356848749058945813636188283237431920371519388280
  | 5 => 4262898281356860615017726858915550639067789133919219386974833924802333414257381246014432115053742139615274815067511972254146814111856584111863257832814280717807664155442469012014843120788938046902129011066846589218097484386549076066139736675764176092026859969022102571937367005520961189
  | 6 => 5060086920771746574356540754615548938563945229144536544518797422924595537055720262766828560126976914365681750134529761325131027827628183864778778205140249357752629068237322412466217919584114727005652515027635410867855347912474690750525219993127881667290794166301027626531502838527757180
  | 7 => 5647993631808765678636480203382209972232689392383541058929746443719932653352564155997476940037918885682723254733716586559869207977449176288736247538821383747626297780995932569233259761251858761828246622052660104071028624193970234870538093122150704221930438263258507960804734881027086458
  | _ => 0

def paths34 : ℕ → ℕ
  | 1 => 159389848241203826367208545192610584296266217133829143083035516656091649
  | 2 => 194006736110076392865422596857169136731850893503341406204501280986169857
  | 3 => 200935442403534107292652019734533181814975639619934333332144908820218369
  | _ => 0

def net34 : Net where
  d := 10
  s := 500000
  p := 5343500
  last := 29
  val y j := ((samples34 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths34 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified34 : net34.short 34 7 = true := by decide +kernel

end BlockStack.Moment

namespace BlockStack.Moment

def samples35 : ℕ → ℕ
  | 0 => 294973454028137228662004033003215518575450828960881636282102655124700970835051588264720423015785426086790865217705320130939158288706865106347349282360449014
  | 1 => 1630397280525149252311349684943156235464432528133086194461428441991786613670008295220767764820958773731792604304947609163433187800487902047315731196720120713433878208358826464346987004401902944412376
  | 2 => 46707112455716242429923344427528433884609290000885649018640321334979955792045599696047435736877446423139900423173355591867410912636163215934690981961419751459895104877088576832541115255757397232593792005200361848676105574345183
  | 3 => 299784670385809501650039280461394122277614380268462561832885131869040142857795538862530979906025573859446168417204978568338960786753126568035496353378159825723857310925375876298230535106828304596970734444920205091793196430140450
  | 4 => 434823324714351241463651095530044985547994943326966143909324198845363401506652139688223827504871990341519533980259720157299321513467867144181598162943505596352271969991889313060760664911145885031635390889273406289251040197324158
  | 5 => 537173543032026155414965769955575413680304181325895205634197252388580576949963872409970391209530199960691495060279774624825092670253443331432184799130995931216399662145071551453290551657208697427874138165308343167211845337452725
  | 6 => 642466157972958343197741242566180686168223056203555775490195795564475424119931205828410772894649069577402326104143052371023481959999588605003217612912009635311873174615923786172699249862098973041614120437074351166169480448881870
  | 7 => 722501515008209983546996882407329241882595607175145761934197355724296349078776637908567613361311372958319687670423433945621625511586791539735658043762412635572411983217908167916170245735294488009390374613428580211634967181490417
  | _ => 0

def paths35 : ℕ → ℕ
  | 1 => 443186442063096012512095725238682187009747563859838960129
  | 2 => 541553873736844410319119185187209833101728413183729926657
  | 3 => 566169583362002750106500134310811674363604410333804036609
  | _ => 0

def net35 : Net where
  d := 8
  s := 500000
  p := 4062000
  last := 23
  val y j := ((samples35 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths35 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified35 : net35.short 35 7 = true := by decide +kernel

def samples36 : ℕ → ℕ
  | 0 => 1069017818342777962072101528020535391020798551083231498452960400862690848552480861778346981178144619718019433775942281024209657911469588571553068539497
  | 1 => 1263695678213125458417234271578169927327297811323750995757335232321560527553255044305011294872753510579352548405677456275168049254015100789090228041835967915256776560874116939790999612657919090203946
  | 2 => 22339803013821390928538895283016188636941926797273439524774734663864064244558772551181131401026479895863372846589790176620580938613881240180292711477950474437498704480836628552854728624423987870728639835948440361997713737699128
  | 3 => 280720542870040050548620219152164800489974193881562595817221089058084712746387128813750442671347034507092688020146120980271971527111258838587070590466371083091268865220811480316610485789543824152297877527073623778293693990260806
  | 4 => 422174995439899365132736579887626737452701976298969131118546288277025023584857818583289822246039807889028134279155304766749366812169898724568864393883926705415184885619574804757009013309124261181820756416974653260556554475178162
  | 5 => 526816596092297569311378585374851884399703522220301052018657009998462883006610644185101312528002141075981271712508532799874334905705181182053693438987258646523306327901556818058719812987253894374487673556247553107059530156853876
  | 6 => 636588955673213541738175754346819619522962995931393876055273600073345050638265409989386696997347284944603126878117678862513805889135138636667035824987196395693103309655527458512635368023942100469573847909065452206303013571269516
  | 7 => 720731377874358027551374527679786926494230344215370258528050259578717930737231562032683631404295584164887642243104508749646501380879772087306230584324059836768973800977216700512412473528782074535753473839021970000869095039787278
  | _ => 0

def paths36 : ℕ → ℕ
  | 1 => 443186066457175218470045746891680178925011512285175415297
  | 2 => 541553873736844410319119185187209833101728413183729926657
  | 3 => 566169583362002750106500134310811674363604410333804036609
  | _ => 0

def net36 : Net where
  d := 8
  s := 500000
  p := 3952800
  last := 23
  val y j := ((samples36 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths36 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified36 : net36.short 36 7 = true := by decide +kernel

def samples37 : ℕ → ℕ
  | 0 => 617260220142796134196529804843778418867500703641003787437636352451063773426046706956077798466709416716835769525811823936794427908873278160457999769389
  | 1 => 849366758308532574912043991588106237741947399071393559816128304870189138929128607785660662901145582433977249766404660504547586839799037273950564142375025474502799418059309396206661369396066183457095
  | 2 => 905130404225317523173375332690661772645060546255206510362516130046679660833706984672351620920949815661322356305481436137827361939541679822986589017546106776024869763779021206897496841435173645377426382704127830213657377929111
  | 3 => 264199383444400256036102304714815795547695902339037565944475371146195851114974855665679750266657007440150372481437142681179027024453357873094095307275857607958640964550551131417937902327300613619177382903194279869576999735401401
  | 4 => 411575499589117091620196523557960205216766913122560420986842233070029637499663574420080487158790469983126464850172835283795721693664032926161957700699360380625849978259226694704130830972280777806108853505544449117704561169724828
  | 5 => 518609333762786763464983326517768356787502721904699111098009090557960353538726467746641662546551021735089134036167298299887591673378161840815544037527049938154589963514763147689182945219306653116645875913565137158015625111375441
  | 6 => 633231587141341742514702492316616719454102143156052750089519531509752551819115037393500162151415889173774093346997837832451012307625546361911997284307209260576343037425007308613252353553792358495182588027598915316751919726126335
  | 7 => 721528789048342645743702075578816433256365132925106593998032620384769045182474257190939353995880352010793763613935907339926505935307304785572550866917388676668441985618234907156019237603147976189329567064410889214884317054415107
  | _ => 0

def paths37 : ℕ → ℕ
  | 1 => 443089911341451943705251290059166109232582309171307938305
  | 2 => 541553873736844410319119185187209833101728413183729926657
  | 3 => 566169583362002750106500134310811674363604410333804036609
  | _ => 0

def net37 : Net where
  d := 8
  s := 500000
  p := 3852000
  last := 23
  val y j := ((samples37 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths37 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified37 : net37.short 37 7 = true := by decide +kernel

def samples38 : ℕ → ℕ
  | 0 => 261558824837814507957092906384107826668076554174019521927397244651039754965534275766498689314237135036873991344353287876202011407814356105835389049976
  | 1 => 416190396208154140859644768449995766629002953529630320606880375263010740727456581717249096467948371420382856144715685168628025560562153056919848032717779806090967371315526875878007105172376824351900
  | 2 => 36715832773328409455510379324359173579455508667936654106368282145825603847474319025946536004015143503678982143455702812236517041592235477974890717779254749969978065877620789437680675659253621815322279197661623360531329
  | 3 => 244362063498668141758598610359180708765884198144658361547145147507574055098179256392633459752431029622746354884705832296160653899476264858388022607092263456235076613765357666036663300792702924052412420208356685956944238997985639
  | 4 => 397958782039683067118574602038728342081530428363017393094860995838486620266611808193408894618719864886124396503989714905591226351267909166722537752398035914852903506352246183009810004058731975652757070238441134738175331407603317
  | 5 => 506696965118361128589980497249784771608233090017413325374237363106136571081559917892651552677734118016188707493231514520955018121112247893290693107877251771932375125021895799347322274685335131568682338594968753007684463083250102
  | 6 => 625873426736867502332502958635281939297707413370723976712103115358022769529394980235454536238878699407895138760288328905063044909420080880123581776404427503016218248370634053372106463277834034937606467904546845640059109520211303
  | 7 => 717781751774379659186690940465857083371962667006596112023328645728510367634549452254434623338287569527059034960515367202788490281466480657063912611258012075797882680018715060089680465188010441290692717155823351615867496255912617
  | _ => 0

def paths38 : ℕ → ℕ
  | 1 => 443089911341451943705251290059166109232582309171307938305
  | 2 => 541553873736844410319119185187209833101728413183729926657
  | 3 => 566169583362002750106500134310811674363604410333804036609
  | _ => 0

def net38 : Net where
  d := 8
  s := 500000
  p := 3744400
  last := 23
  val y j := ((samples38 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths38 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified38 : net38.short 38 7 = true := by decide +kernel

def samples39 : ℕ → ℕ
  | 0 => 465988367464067895486977286374349520524711436566549794001366325440549489277892707831926353090968504794100955600593024255950700685572772379850246678927721759235
  | 1 => 771103831091465239787912377010209221687667702833599355613048960471217545152807879428534282305189155656550248407417445377110004673548053300943024161714023251775113847645194383918400670115557966372088852489587
  | 2 => 147059103673016190199478753960419351619414513637644411032848966871752172593750871923825853537309222365433238318615079756771476286058168289465596630600769745422009268802020839958800562396655059154317083003672242477210333272468863
  | 3 => 1023509972913022150355770166861820547594118649996860794668192926064604461247018508399962049541847937558759896506585833030840057272532331439938097459442265341501692047927295521747221613349712382041570614711458001650426595186524143237319459
  | 4 => 1700938822510260148865696239381070555208894628341477118700016677446419122389092960954254912622619020164807694820097287074873487502459346410430360177610404270936394926885078467514134696166964431102039628863937777427675992155026292428094077
  | 5 => 2175628991965275498943115211649044744484361144150759404533392023593819658002486686705455156118866023518898325294508321357514939218326084421562982128397775544780525594300074074723543459375978230441583289103798907608347809314838490762350903
  | 6 => 2706139949436190145672425560952260551936255693059104775039779874077515973646242526124454404018706972719664455782012340306283173233973923069604032109336999111022489172979701612460691973526740292441297632577060944068799341998981965251259398
  | 7 => 3099988949280724207849455842314644250821924383728967259182718963290969192117831680734474936533107090286349733656179360306626153022380904607113471666886502333524477968786453050002416919800782296928689615884471823966957604243895699707560377
  | _ => 0

def paths39 : ℕ → ℕ
  | 1 => 119732735124035188865179475715307945934216377005826568815105
  | 2 => 144939509497255660318329656868087139244717779633006597833217
  | 3 => 151241131161296195303899179843729210607758034903425569980929
  | _ => 0

def net39 : Net where
  d := 8
  s := 500000
  p := 4173600
  last := 24
  val y j := ((samples39 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths39 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified39 : net39.short 39 7 = true := by decide +kernel

def samples40 : ℕ → ℕ
  | 0 => 18703894150938227371259413824741385901390327523692957072183288599181942533177559551721044151025386860559646557069710771098552200829778116278610585868692004915
  | 1 => 2102208389901183567246922825226162416604637946986200912393938007383710714725039372903623603253230272291773165718343628168297702290915509227800314789614901906789278617433022715338697657683130091915093
  | 2 => 126276891248591976089043325521264690790349914597923756621529704880157391439884940612898134941304927149444883657196653374208804373274143070072390079210931542021049374121292261707615877710874665233437193927965292854103998691954455
  | 3 => 950016871442579744663335617804425248617661860635176177307379900774140442792445508545060808869093567649063959291831033319737395800573520823698873871873743376910309728941041756022541846914229971381696291311833631818887264064730656923002810
  | 4 => 1650202531239433187502957478267287880276685277939733008394608635447595092881088228015023698408075705813444533044929418773433407781797823534228705516747966855548857896787492693269639004944542480181500104851265192411895820635896806761746249
  | 5 => 2129550254973230689551094051247352505625505324872669364826169280425985839289406176203773167504736963327337150834093042256958077438813910322797971940348220890677866381207902403595903149830012366418560752524373812759210684117711394314182707
  | 6 => 2677950878426172171444469930288207363380689705948154625722764798040761248565225308885042771800115264737093303306356664050347439987237308092621493782946431760153170489107835078406193824892572780676846155665961919369325443856320523169575338
  | 7 => 3084401667630274799602921910696891079009447297178504075753005207110951986076634539856712214140467657902242379485629316615429837840625264891788219103327524375802809526240675592538813370252758121736643561565440475854574287054751550118333881
  | _ => 0

def paths40 : ℕ → ℕ
  | 1 => 113455633388648508101343686292100279518114021561362534302209
  | 2 => 138662407761868979554493867444879472828615424188542563320321
  | 3 => 151241131161296195303899179843729210607758034903425569980929
  | _ => 0

def net40 : Net where
  d := 8
  s := 500000
  p := 4075200
  last := 24
  val y j := ((samples40 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths40 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified40 : net40.short 40 7 = true := by decide +kernel

end BlockStack.Moment

namespace BlockStack.Moment

def samples41 : ℕ → ℕ
  | 0 => 310772814894564801570161989642486456516522571750937772833446339563203456177152098192678362435
  | 1 => 18376859290338145417175190692693686134391765754538189844445245467342019502059397383876258127630175619078350602427985212390
  | 2 => 254221292874510426757454674678251678894387307999285838079372991250735252656597929912533078547671933994056325378451932529678140226152339027704
  | 3 => 1035021975958772051424912254603085323343621966889487286129057263596238365829875789460471569317064905479731837241613777402878804642596393030267626177003
  | 4 => 1935387327832161035655223328106209339613498748638885347657541160910041425200305220292978936067827184644267059943201002108982542067979895315176489226578
  | 5 => 2558884800761034813716834821564349806720394494102366325263002318345200247887097161911076519351546187495498736403569573150034255500266048831332584120646
  | 6 => 3251525882320221672642710984268931798656124285539809554572937435524354451452471484168008907312543707541662286812701930464192841358107057142430280580234
  | 7 => 3809825636754655273673943956849619789831758871431318058226909200334490980141388134802765139003876083320824159883284683201442545467512811096553252542344
  | _ => 0

def paths41 : ℕ → ℕ
  | 1 => 16013308216739534255675815510862397953
  | 2 => 20016589377079490008943252127942377985
  | 3 => 20016589377079490008943252127942377985
  | _ => 0

def net41 : Net where
  d := 5
  s := 500000
  p := 2426500
  last := 15
  val y j := ((samples41 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths41 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified41 : net41.short 41 7 = true := by decide +kernel

def samples42 : ℕ → ℕ
  | 0 => 231930670218397143875882911917917630528416643232198252634323254508840157287612561488623427405
  | 1 => 16347458960246421800154692076599518230068314339043653501848619937228361436442434446333811400393509895749200057947510668058
  | 2 => 235545171845878120493946660326617070469379608107461110812223132753545009355188503378842845327032109316881075722348318769383605089466610808791
  | 3 => 937948083015544180019928995702129563210818717752310679644413997084287162019934091590463105140283745353191649536269549697009277599491693213092226140609
  | 4 => 1876017913883592818501623002603428007206793543677329649507855185149993289243893268258351844622406236054096901345801247148589090623271411802824398874163
  | 5 => 2507709976759806609646300409329379042228401114746900970026724267907235327034070945550389872549628128353731072007085706433602584254180816620460107470171
  | 6 => 3217976450639601535017661245185637674605859708758182450850824961140266520484803981621644481733228883377797917462815797249373985752059646086405853082453
  | 7 => 3798072253460527778362997204128076748242988704499481069537908584412268390338608962921316143431145498645071289885299481696292909095018198523641963432995
  | _ => 0

def paths42 : ℕ → ℕ
  | 1 => 16013308216739534255675815510862397953
  | 2 => 20016589377079490008943252127942377985
  | 3 => 20016589377079490008943252127942377985
  | _ => 0

def net42 : Net where
  d := 5
  s := 500000
  p := 2367750
  last := 15
  val y j := ((samples42 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths42 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified42 : net42.short 42 7 = true := by decide +kernel

def samples43 : ℕ → ℕ
  | 0 => 166977271569020910077369780519579229108823988320922648341903600286711212404115431017739318820
  | 1 => 14554510069426689620155329888073883657788184357295631425017557239444596460599499393114943526540897140494220765082519472329
  | 2 => 211013638055073310849724433557686502871629896381558901319193398739654395385178565364049474333042722484785067795289179385865330865023518734674
  | 3 => 850448592878364671156753519894049526822314074062428167978119836559795513981640118264938210676941959537998375460592790979938838579583115134601896855050
  | 4 => 1823400842051474646910573538304464020862273103127509590127157488418747681681803964216593638044925095752906002610726105066403160702962454572759483477010
  | 5 => 2464520585553423022800031494557669736542967971667009827871713036081795322747448161926332941773665140405247236429621266293389990266905468838954526437347
  | 6 => 3192184564109008241235271098192564833399695387622932452610833381167778989120129576742005125174684083462701957272174241583533764743699783784830491986373
  | 7 => 3794348007440633149322313071917072685382732230760963151739542464145400841430951615052765414980826972999066235048553353777798036596439550393344225303790
  | _ => 0

def paths43 : ℕ → ℕ
  | 1 => 16013308216739534255675815510862397953
  | 2 => 18682169084436039308410914571332813313
  | 3 => 20016589377079490008943252127942377985
  | _ => 0

def net43 : Net where
  d := 5
  s := 500000
  p := 2312500
  last := 15
  val y j := ((samples43 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths43 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified43 : net43.short 43 7 = true := by decide +kernel

def samples44 : ℕ → ℕ
  | 0 => 112811808565824886510072192914036925307674385254216090833680975146368112773899974691451027455
  | 1 => 12900295642466121510333436652828454364652410019424431588971206749438344756803128454755943720727153968162122458971815141329
  | 2 => 181763467266434866660895053064917414170954187792299930360829253602429392086418165403314823491484908388031555333897227779070614376212034736866
  | 3 => 765571371524061140296531356604639320490331542955854330422044863477657289244279022866068080254715500785916567410425234029219183911038313973616140083994
  | 4 => 1772226018049917184898092461886374101783352611030280180806348553551265347800130657419700970126086738689452887320123148800646227274810381878547071474857
  | 5 => 2422086657496537168789992722769487877771377825992221105994013342555507863842377756707741206528167637638723152827475126622818154967898324129122653452386
  | 6 => 3166832844124090908294644464334754595652952911197060198107068524707284850268219356941241166376277015085846975166842368965452686390654067582461170684318
  | 7 => 3790892231796139106324690921031813928079174466772805903876699545999233050129155966913096905361282597184399848540919780005449695803750056539688496554645
  | _ => 0

def paths44 : ℕ → ℕ
  | 1 => 16013308216739534255675815510862397953
  | 2 => 18682169084436039308410914571332813313
  | 3 => 20016589377079490008943252127942377985
  | _ => 0

def net44 : Net where
  d := 5
  s := 500000
  p := 2258750
  last := 15
  val y j := ((samples44 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths44 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified44 : net44.short 44 7 = true := by decide +kernel

def samples45 : ℕ → ℕ
  | 0 => 69207999136114669993154901076024923901769815879069872385184488156049663331258556313256141885
  | 1 => 11370788565235669935701261887702563909458347306301517812879830770268789452742652490716609259492657833761669670962396228281
  | 2 => 153557763724852393555188537698976431568105236600746524939082706136754191305353206591330796162104693654790022712611610139956138928657270567073
  | 3 => 682626512522853121798001997715150438910357690378951536528511102130495165819488228466121784023143691545430546113319518976432238484179893444563983437472
  | 4 => 1722896147441737481006868041791618870061503227510500250095925366667387852700614728371497858956617636369040079578999181551951512922240926115589083505589
  | 5 => 2379740138399107407079515742449162920718466679520439027347849269875183886430195695034103910404553371131404331317508750263720211296211857083799483342078
  | 6 => 3141250114747072365876838308844940570593431257678717854658986662812976018828883637519103078053189903763028874880943046843919403849142739821619330644401
  | 7 => 3786933854634845034767284198438883642447907810385469163033503568281708060594311621801400053286200065000416142024549593675694673927081603745395230559318
  | _ => 0

def paths45 : ℕ → ℕ
  | 1 => 14684080220954618382772008450582053377
  | 2 => 18682169084436039308410914571332813313
  | 3 => 20016589377079490008943252127942377985
  | _ => 0

def net45 : Net where
  d := 5
  s := 500000
  p := 2206250
  last := 15
  val y j := ((samples45 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths45 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified45 : net45.short 45 7 = true := by decide +kernel

def samples46 : ℕ → ℕ
  | 0 => 37081912682395395186092972892906353467758823951739918480064150166993701105611790617761752205
  | 1 => 10013231843134280823269905187189527737432799358419498196439782859734087585508569623731800463836613291294309108069709219993
  | 2 => 127738271715687981038187199704231397773326604688493860733357806518589344805299860564816931867396404440556540811919666545152559807984022625679
  | 3 => 606755535738308158245587520389298177551024520684637054004755949367108107886047056204444847301126486596136884947107654160425199506505850349075071352869
  | 4 => 1678973145324256149498513325824343229794588304988294991842882556865757387289929672473636087459210290339936859150436255007737858576923499204750350166801
  | 5 => 2342291642778808249343573318828290909863699748231910722100269026913674608115428410058937554770546993420187952485605454088540723032378085248722628180807
  | 6 => 3120924409930995544099103991175723869381869194393992885819560060737580900525570285742953014175676037211897275779426960049164386531976719621003548775878
  | 7 => 3788348006730509127168495911731232797727096176982137736786343830683897848405508257899365633790303203619834505474404387965179975384970846005818183230794
  | _ => 0

def paths46 : ℕ → ℕ
  | 1 => 14684080220954618382772008450582053377
  | 2 => 17352941088651123435507107511052468737
  | 3 => 20016589377079490008943252127942377985
  | _ => 0

def net46 : Net where
  d := 5
  s := 500000
  p := 2156500
  last := 15
  val y j := ((samples46 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths46 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified46 : net46.short 46 7 = true := by decide +kernel

def samples47 : ℕ → ℕ
  | 0 => 15317555861732870083876121706028445132629978820816972876575657228336710373863591339823826000
  | 1 => 8797443539375443994139965838711523415094973579145107270842667849665658386516461277789585571334203130051471636816337699835
  | 2 => 103793296776918383708078214662810372068472805662462498937133210325743976382391302660943968910268174809783307729094553492041532338854500345883
  | 3 => 538130137340733605341756586482182830894649284375318982340963726475700878428899012063084324959516371189128408089733878178467126818057191783399881920947
  | 4 => 1638474701367704179944821954792747462031882137544270311062499386589530218709727157508505529083295770517595881762749306321788816251429312471797242826358
  | 5 => 2309475822008646965141269005806359352718532863125457737492711907348726165476373168909757484251640094073872937910187400788787201660971665400190039225638
  | 6 => 3104669465225984453640208119474218798642384948964208344560580882890273489746687832242829387931479391797555349275687499183656300244708612479980028003992
  | 7 => 3794447903401719524198129109832518770133462975359021803778960506449637525737798194736236272695326360114325459891295773792759474782311639544238425822379
  | _ => 0

def paths47 : ℕ → ℕ
  | 1 => 14684080220954618382772008450582053377
  | 2 => 17352941088651123435507107511052468737
  | 3 => 20016589377079490008943252127942377985
  | _ => 0

def net47 : Net where
  d := 5
  s := 500000
  p := 2109000
  last := 15
  val y j := ((samples47 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths47 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified47 : net47.short 47 7 = true := by decide +kernel

end BlockStack.Moment

namespace BlockStack.Moment

def samples49 : ℕ → ℕ
  | 0 => 7722732765576628605714654265679363835389175121029967002192934559268981320168850919990312005502398094756049004599
  | 1 => 1322666131156673644798073249210027556883764748407836568265397378521933105839786529455206549086663002909970515773244843358293004712367952309854326389968
  | 2 => 13692953048736673684381346607904603670468417778617813713201756110900048733019448109262441824525595351390357193678855566186594066492393310955207831092523141100426059901427317653425
  | 3 => 235811459401400690516544385500215449178718438070026219456825504784418471847798515823130494351975234547349261862055895470310082424424056803215150771919832627301633008786593899518605185273468
  | 4 => 656355899451776176586009303901223747972239639259456812235787671112501503999062989156089885825568523454092815173416186481070158962868374991717117450649738292264593762809737108879950562291678
  | 5 => 946822520503547804614515042771514141026767341048993973404512109369777060027367527739128731308191919501661563924459984775863245427285983758034881761568384026593096941085482330972790744480263
  | 6 => 1279181057339127447645614279410391859692875996790450886464110389526024634463109425615174674751593979951324252173458564372711435607729555513480306533716472494744778603061095468419499539481694
  | 7 => 1560385694069208897323990909743306031401712134590954355480374557816721973615422342598960451130115520850248700285706919230752853473391853442939879827470803085058627912691709872238727087718271
  | _ => 0

def paths49 : ℕ → ℕ
  | 1 => 80261694119664377197966570717594769146469614081
  | 2 => 97455830344871649841769012840879770897335124481
  | 3 => 108896112631717859513376836314748380349903077889
  | 4 => 108896112631717859513376836314748380349903077889
  | _ => 0

def net49 : Net where
  d := 6
  s := 500000
  p := 2990000
  last := 19
  val y j := ((samples49 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths49 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified49 : net49.short 49 7 = true := by decide +kernel

def samples51 : ℕ → ℕ
  | 0 => 390218569902470826261884181280013623639632452617841827327036847261586445780140713256799107957145962923048196107274817980787811404549910618439865281250
  | 1 => 1555591504201422274949476535441491916515400955057447492858346678930484511802974697282845915381969461022235241613078525319670263398649100481660913257693198420420759867441246514018163078954874995430274
  | 2 => 135417117421586787249243531203637032103613333418621318973465713317576056088338264324619870804585612420418897718950760523746125283749539263516219887761053457071145967131753239536355368483458463745182547216252269018457814992738566
  | 3 => 1861169521700588389144498185571508252262019751096829448449287129785906480886992584866897018314202453927748554763626264876286833116847571052849133067076769835289116644101496230894979545760285882278958358473949110074452063094124560712740162676789652
  | 4 => 5386061988131270096297023632389515030959998874748402501499345986864003723224871859972582686702178334480766683890920960228748851127823358564709003213286241731844909664225515314706243107815361776168791142596464681477075412354815361101223696866752932
  | 5 => 7877205508907153176911084957888462820063459976037038041789638647240419652246435494787989951167738345265083599804198300253147130071839940595906551888509552357455031446255921149315974462543434666535380098483749757795847173687600733320151721543842049
  | 6 => 10900009824590486970809727314076498154217853248503684377408904058602281890011995678560676345671962965795470911744971014175603119718780070343219448618588984244814728765901738754876898948862327713694884101412112949752068876638509783605912482550172634
  | 7 => 13222019159275281127541900304035770796396236640116314251938684380429854067830648094414364440122133564183452003223204390721061941485885693234959112806184671874999272836754537532403634060309598108263770913682425099584739438954141874995603339179322438
  | _ => 0

def paths51 : ℕ → ℕ
  | 1 => 29038340334269502163738607701036337928023443933480438433251841
  | 2 => 33884361337200664765935697806609294125794878293627192104649217
  | 3 => 38717754193377062808310989396031631671140629885690453617213953
  | 4 => 40330969339371439764616787277796001940078935234917710487028225
  | _ => 0

def net51 : Net where
  d := 8
  s := 500000
  p := 3740000
  last := 25
  val y j := ((samples51 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths51 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified51 : net51.short 51 7 = true := by decide +kernel

def samples52 : ℕ → ℕ
  | 0 => 144302199620940969361271080457235666995878681981567899566878557544577518247365296305914370526495964416670062486859261655868089336508454823173
  | 1 => 62588238935779862117456755524802696717380985100758272227668525127314867439730438815227829591124753450279254011598376925473682161036662982316880789159077285711197671023244384543103160933285
  | 2 => 8481652230862734741899750730948117977169123249426964995710121029402907177681137369989486328699362399286503855835365493788225297023136198318114811990755997001329236070613540801310561102139813852121728490726058
  | 3 => 78952381607104446553689872805105478830207771874400960060099643657590123833294102107930380848854292174650779721295726349054256585230071641937185736947613143773630271233775625954188594010645563072796748023638726194865059259123667
  | 4 => 248046927281295251818747077343223556257169364127468625332872437524361051209793274689958844416659143799248110754034595781857170311122108517729838730752698404650770883182127787107710942767747560372352192521555551382531199767551816
  | 5 => 365716404684760360788854663818848282710494266044860768486411710454473409102914348757802703603720341435182151584031363257463292524154421207541200938624865832065761255709113050756719407948522208380737675541611989330813004724315194
  | 6 => 514765421520120009382236225719539681246243808979293007529279980827160347721962489148423986935025797542380010469008864853201264470878091534856951644314786809896065493639771201267368230597708777304852313789862588494401206308668705
  | 7 => 629172959471967096431230265611546652888844949283623826891739949927483821033235083985467292439132299919071993963407813855253937199367322819272231310315636014847811718397726560995932691039738322617139819873207900707132768108529049
  | _ => 0

def paths52 : ℕ → ℕ
  | 1 => 418473824643162181774093604860644283291889260245106754049
  | 2 => 492417861313412692086857623485885869533499558159987180033
  | 3 => 566169583362002750106500134310811674363604410333804036609
  | 4 => 566169583362002750106500134310811674363604410333804036609
  | _ => 0

def net52 : Net where
  d := 7
  s := 500000
  p := 3767765
  last := 23
  val y j := ((samples52 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths52 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified52 : net52.short 52 7 = true := by decide +kernel

def samples57 : ℕ → ℕ
  | 0 => 620057814119225026722664817120801137337821155819654431825741657318856227687688913017114441241493190051
  | 1 => 79901930197457956115629575940165445939553889099580651031128273321071325524042762544169940332725540601504053305941795250767982617358
  | 2 => 1381545430488585805329341204956927541235596715463673834320491999131830896936423799066540525992897241542290033167375567770406800438357220719954806197754
  | 3 => 2589761942259796741687077368998404449794300297104959604161298187566083365036804529545406088255233466672043596397853914482984887401403187581757307274393881286089373308231
  | 4 => 25370879336813001780837149771054549207784119887754330636255542378022846438043175527446489898908442723213952181802099162233765852535798673529526695496146187108576109766692
  | 5 => 39939010052026777122973628782241448077106282516634763658651964364052175593354613930517713466881937938446608153803241158242834614591805002613741363055107631228685636933882
  | 6 => 56956853315740926284842866036835044312084783203908472644813757581142695666741982882261581661022724530695529367063923277754205820304454273175718186195082672099930546771136
  | 7 => 71651558271432018187342502434499923114167604815998529228922901797069287747210731281896853714641308688785438041905517817517484599543855732195876575826962558280862073285082
  | _ => 0

def paths57 : ℕ → ℕ
  | 1 => 1136900740823944057554570070537048646943233
  | 2 => 1312150152664511579520654333316086446096897
  | 3 => 1486715006894953011277365506928583538573825
  | 4 => 1486715006894953011277365506928583538573825
  | _ => 0

def net57 : Net where
  d := 5
  s := 500000
  p := 2750000
  last := 17
  val y j := ((samples57 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths57 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified57 : net57.short 57 7 = true := by decide +kernel

def samples61 : ℕ → ℕ
  | 0 => 8972698686914694189700185049621433407906764766018403349060170578660067817544406183441511282172379111465645637106
  | 1 => 720508784267886082813928909730904154723132534169415059639612448907525142440264933693018402471577187801890097593173617499233314258615073878170974335375429599258
  | 2 => 69026205139985842955581931541758618589766403641368077392952929402152679505882615303316058041712525328015586594317294480022341206677972712410906940508893431678266440409443345073450
  | 3 => 128939134855779833777217602277570846786828206306644664317918063160064610330697517621493927291941621679647938271137341018950048519365237358678025926654775684632832756558849170052632064679071108145786
  | 4 => 2120079469662056756887157572917381684655384991836686007924978537042213477346367660744022694406702548406195256813781967734317395198557311235807647076933517209065594218098702460006431623844674159779377
  | 5 => 3630484561425792438223366275859607485682382425470396226615529088801497325507655603391035926080805240009223005755238864765657861089209471502269927596790050581536965329450710531648694241063770528192450
  | 6 => 5281536010231769822340180091935377033275611463921959977153235136610993709668425892258579968197917352313912349965653371989088672070342107404363358244017930030149620670087916996770180941212505496801253
  | 7 => 6761126378121426854879864193165896308627086946161213275638794970047562335413929087978280017732133078404059447965532815017524046070552163852715099708099560334876465076473493551420094543959153284125972
  | _ => 0

def paths61 : ℕ → ℕ
  | 1 => 20546993694635415003334034019247254527407718334977
  | 2 => 24948692655741045098828644312895489085593719341569
  | 3 => 29344637850020600063111306634518206754014084923905
  | 4 => 29344637850020600063111306634518206754014084923905
  | _ => 0

def net61 : Net where
  d := 6
  s := 500000
  p := 2967280
  last := 20
  val y j := ((samples61 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths61 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified61 : net61.short 61 7 = true := by decide +kernel

def samples64 : ℕ → ℕ
  | 0 => 24683071600106724241274481371221238937294438926988080389620843158482356238438440433854204883872921435412344561741894092946
  | 1 => 6222416178678013911273090451793332937175508559952153464444466912708456678906139121893092479710228922381744006696278135400298586621693771704873974398482408445748
  | 2 => 233068662805856298132908590274492791612432321984937701207492508254963158538062257333682901304388906887507771082576333394608117657393147698175251845714994127947667674271347845167325477877726
  | 3 => 2275439697609500370366008948779824130879796716913661024386574090055459899529439598288986097465549070795796255189314871713855790731142160483050607663585008185522737409358371388196618248608713479793637
  | 4 => 8729378962173733608452160300084745224966716966239426909277052615105305836142520050693605754483013220460300698538441090792398508141347933982151669116513774539917096169871389363157165753791697990657232485810007
  | 5 => 15425995685425605304392984997295548549888580188287584052839903967624504979651903892443402580816043394677653017398296097078067004213890501018400776768992065092776782879951939212190445052318283152579361646835142
  | 6 => 22796267651061279446794071826898519013087653865387980449765537533437977602039865748047363083136351305345750643835072116910471854714242614672554319987418109390391389435932265374965635899676427644892620315830845
  | 7 => 29382326376012277494668086272174957490736802218486988679242883466364648489555629690778366270677095509968134478743413970073223178387545043976774823388590153361957107861471411687184374088843212779127885435293938
  | _ => 0

def paths64 : ℕ → ℕ
  | 1 => 5635642015698933017410719721104889960784372015759873
  | 2 => 6761015470405388617469759412981839997308693846884865
  | 3 => 7512233020984243541265977650141887267392388704961025
  | 4 => 7887838941778285591244324652149972003443963368505857
  | _ => 0

def net64 : Net where
  d := 6
  s := 500000
  p := 3369240
  last := 21
  val y j := ((samples64 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths64 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified64 : net64.short 64 7 = true := by decide +kernel

def samples66 : ℕ → ℕ
  | 0 => 18021239588226666223074776852196030671398642558387178103592289538889562036806599674767285681737433370385858797925223975440480425754662288234
  | 1 => 54656224149207446161149145951010562555560452626610565234656303394201407265014860729441639371126860883688786476254849688582157054265957548473164756159431394972714185451576725094889417617256
  | 2 => 1963082728712685432092543761842859632787687474972558771800188927290693766337319517236795877026594602666577793975689656689209331633826412971871470313267076434629700502680272061728382332409160930474126590178793371413853
  | 3 => 152017439606535522030658157659803326753266760161304094024185428974117973355137568151706398263920266085432539238288280624390365563426275286690195302279405468671678404929180514093777433888792410696854279334023000290672170961019733
  | 4 => 735125079646743723205484473153997622033980130196949761248851449870378464356660433350338847925179660909828969858702112013942794417145056648154976987962527443539230995069456605999623457127096652788209587215687548307852672218484747052531172
  | 5 => 1361098822108622525695226257071462981830425548764003330084150850163490943481795496426675693137367454210999521633352559850946546344339120521747929116408051848657195173243297303324586837351788443675580263047733452261597558224457812734385354
  | 6 => 2080731323579459472485930436811811329840603149696907534847707168454529234050020907317543101952652621339882058978024147437267926737159625289842442079131877133340714631123242976442533938583794679018215066007445014092852806992339164187790673
  | 7 => 2696500364644822527900944858977758771587291217422786010974060362891936631840762477130816842602813243204949842340555165712644117444132989014168502200756182964467069541684327721699831500589773928905782149081489129128932667798842093382083484
  | _ => 0

def paths66 : ℕ → ℕ
  | 1 => 107129299107188039285036161196080170251355907987328829948417
  | 2 => 126034548724162751243567440544471728261273037650554544914945
  | 3 => 144939509497255660318329656868087139244717779633006597833217
  | 4 => 151241131161296195303899179843729210607758034903425569980929
  | _ => 0

def net66 : Net where
  d := 7
  s := 500000
  p := 3600000
  last := 24
  val y j := ((samples66 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths66 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified66 : net66.short 66 7 = true := by decide +kernel

def samples68 : ℕ → ℕ
  | 0 => 1265584960037657412542900842055971678412005739145384386212637897245090267485605162210834441880223319603358342355571566357693533276143229424560324120730
  | 1 => 3104187210568616565922977274821264252962705221349125938171769106213684368631156870568394075727018751289235271685064610286676308114022571585346997229313460103256019600984089925816401585222163504057766041838389
  | 2 => 559240304929045042642079802087663466996078607295784480926278090471441570574568241784648410111959456488941447813962591826662140839317206929725396863534925710822259219184453285729332702368533438868896107153705452262436625666622963162182454
  | 3 => 11131856042325306419986523695621394968612558264808046832097629791584170967085967390798959998660767006450300732085375804692131374395806846635326880044612613793468535298341206702872631102562600399383632553520958656825988136272711354055834260698316257188811562
  | 4 => 67141887597204655996154347563200883126732671551015667931622615899513875930705383053534819535576533033271863748243639103105399684406053438341827615747832718767454690125396329962759386881355011259538413709494886838872637176541671245301166902276685380039423888711294585
  | 5 => 123786808872697663861357242907807213207334152972056393706949834890035268766665877748339278530070529470485777754859290172636104398389566865106655015542113350265566599547396754779618654387617439010767283654320434639886334319852803107293125081352277940528529108455482809
  | 6 => 190317493778337436959639339208569257267326776881733688042661795064231122917557522202273758327205899808399705783398583568825353608506268542320260457152082441938032549168809690135168599967616430078265401891476719321392443263664778698738551500170688704980032748567860616
  | 7 => 245733736533338239690358671702743402274992762434273398949671770725310669971986881778018887862763356575821977784021486595358587702775387101316618719600762277465977443166425420418471227105943125445853079002299117083069639600786786672290332450871231187085948357176859247
  | _ => 0

def paths68 : ℕ → ℕ
  | 1 => 2008780346207155765822941895689286198686336921409682938687362630145
  | 2 => 2325959409527718117648857250534210970424768286702950827296876069377
  | 3 => 2643545009243901137151998150527753723419307769278574750972862726657
  | 4 => 2854580968720345812058372948190733925683343644046081368447321833985
  | _ => 0

def net68 : Net where
  d := 8
  s := 500000
  p := 3841000
  last := 27
  val y j := ((samples68 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths68 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified68 : net68.short 68 7 = true := by decide +kernel

def samples69 : ℕ → ℕ
  | 0 => 3689895788911970923831198231295357332300390360264605331051092811549846966240858063605578353598223170786694205543638232855428624070051677005131995013426662514725
  | 1 => 8436837186973588093766357713133778984315617731764123291137091518316775844867810322323401184708168030253563328856828248391843749671893815057083184185267495044449368472170281055316558274007875226166453159737996990402979
  | 2 => 2118068113815964399373445015745154613098812997601099558784093229722672772187071362157353382409095963442878709943368300021703426156712795127132008041096161979900880216318542821538334454503256358878968885931026180553397531683894005183076500030586183
  | 3 => 44231442810034775318279242240198668517164048056840719283648823536414701693147260650266181927766273161215072107074389201642494326214610653117319640208525070922347016789427926316559540499296891236956567579443170433517689917140945552533215367084110160624284000332536926
  | 4 => 275084547371483990872509328307340362969700637907339813231167670807563544794095583028755991755661488208575539805589843118099183262739921383031597772559575554959126094144090738818694586398736276859800660726114684890655745464215009390068075380091075357988807990388663330090920697
  | 5 => 520948595867778541000144466789927699502820332589742592001249167007836995787821975704343816495173593352996187213915093305929063054818017941496094672679080854507053774002068714101589256140612292598893326887940783933148398102153273614444987825729992488063487392175611808369233588
  | 6 => 806115116028410490063750646516198005123112773833160168394713795716752920603926218771387800262028222144803471595697518931058398215831334676631117240096066562683951402368405515913778150065818685650933875519707451488008011667428463371721307893052082356738694180828881312910256694
  | 7 => 1044303044995756232016395673537680730144579436917411604033216785093811568079751806098662069420293371951556263974273782376047797509334347282722390935567902262453886164209699905392388472394306813249560043543611049699530357983837699398266415827521645217502911567029121851728459048
  | _ => 0

def paths69 : ℕ → ℕ
  | 1 => 514353492303116961430851219121337988541374409683983195842201780421121
  | 2 => 622510869411154797179086156070058547336020745406774833021122766897665
  | 3 => 703813194314636980473400765210701131440249098630100965877141188313601
  | 4 => 757838399940606817249432713412424063219842282570582659950602719789569
  | _ => 0

def net69 : Net where
  d := 8
  s := 500000
  p := 4283880
  last := 28
  val y j := ((samples69 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths69 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified69 : net69.short 69 7 = true := by decide +kernel

def samples94 : ℕ → ℕ
  | 0 => 3764455011836894851591087050683130198259762996689383846750117690554020542753409623229527211188715992456
  | 1 => 802585944299256201871144043086097442565717727513328045821359092158692744222165069583152491937408435136388557032040825817862790844355034140075242527283
  | 2 => 48172047674122601052215643763735023629604404937825755722114705390663270085075042933930414543601020867091598555219964414257057243337351179140373765859682877384997061164413874148240
  | 3 => 368001898393608755971549687457321311242480252668254453141076796008518146918850295012574236392457776378778867966418117820750921563926809749143399972574676510344958488596759029826410268556567980780735
  | 4 => 3561899676156522872048185088914564372729695155821423600058971978527137779933074515503057060653518534638851366783996641951197524303896388675080694023289697601525265091071101683328877418730157900571770209886707
  | 5 => 12067438859784148514421243080221393545313228700488077787642603115687577596995467365913626920592611546896979522144014651898394416524946190494285301276469783377262553875478703545553126945313982287077933432517129
  | 6 => 20569881949996810817798238382562371908928137490041571021866498339160110450553257675668529402956240046471881091173399890689516143367523320807543545490077018048512995418015624184008201040754020282562312019955849
  | 7 => 29123880888184901559847327958573510250563465207958842092541896791254602262864821858436287280431506221616858196775567888885267552439991378958396642450551256346447161888706587035754682737872714680779477043902972
  | _ => 0

def paths94 : ℕ → ℕ
  | 1 => 5258563152810708364074055994683903899491191759241729
  | 2 => 6011259399163119398061121719118790737596293415371265
  | 3 => 7138088601827532394205834332966518814360469973959169
  | 4 => 7887838941778285591244324652149972003443963368505857
  | _ => 0

def net94 : Net where
  d := 6
  s := 500000
  p := 2493000
  last := 21
  val y j := ((samples94 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths94 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified94 : net94.short 94 7 = true := by decide +kernel

def samples130 : ℕ → ℕ
  | 0 => 1786729813299334508633376733080848347520622535
  | 1 => 8667299347869236956961559028571399409713813187110933431080348791983328539
  | 2 => 45951672475744900745274350005964952972427424723829563827372719878982928909844448546570532871
  | 3 => 183938387902781362419244298772967590811435623173112550865536400109008202941591450088525294958095340264
  | 4 => 843930614457093583226919550830744577495357216171188562351731681023419081187399326311086537996980882664
  | 5 => 1988298169727881906776132762765016340502126633078107654091891150035746500297650996636560068955490487034308921697
  | 6 => 3954762232053311689708122569431495186699164813414812510046722931091374906261783716485806385265725941598074266120
  | 7 => 6356798377742979028143062761718606242988425266677805514022230573299061356193840786191246258479033136463721151222
  | _ => 0

def paths130 : ℕ → ℕ
  | 1 => 2176104402390585757061546497
  | 2 => 2797501736852214965860499969
  | 3 => 3106986746673560034585281025
  | 4 => 3417680682314519732484768257
  | _ => 0

def net130 : Net where
  d := 3
  s := 500000
  p := 1000000
  last := 11
  val y j := ((samples130 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths130 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified130 : net130.short 130 7 = true := by decide +kernel

def samples272 : ℕ → ℕ
  | 0 => 939438970145813472853452484561920746331861136
  | 1 => 3290272785044638832761198141205915571062648461034893425973098415523214845
  | 2 => 42749905498119067442189634748196306983464724432947500672866771100567149327933954668949070558
  | 3 => 416968165712381690468060558520259409780774698379035814578042395011566724551286068567783861707906052709
  | 4 => 1506434110427792043258470587622313571362888419058168598232086713148726182746051243633555967482562937783796296943
  | 5 => 4370610227488924989444543454586274669246981983029113381291790758285943351538532486913439606876245245597456998992
  | 6 => 11579422187725809952203026264204413954343175978171308600518985419744677364992459579592860935795247683065415221405405471221
  | 7 => 24391575539077966446701526042841089765523673972924067422883565757305511433444351166758789457939557360673165831957750464519
  | _ => 0

def paths272 : ℕ → ℕ
  | 1 => 556773242002240948911869198849
  | 2 => 715850964365231253307756052993
  | 3 => 795699305824957895667924271617
  | 4 => 954465115863307915923736953345
  | 5 => 954465115863307915923736953345
  | _ => 0

def net272 : Net where
  d := 3
  s := 500000
  p := 750000
  last := 12
  val y j := ((samples272 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths272 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified272 : net272.short 272 7 = true := by decide +kernel

def samples520 : ℕ → ℕ
  | 0 => 6339276520863359419296554001814157279099866462967383780
  | 1 => 28631446846281199958557374543201691686725841804438883200165116934466656841617118774
  | 2 => 508050925276804932989487340908181554189530247522276671811373697440018002711629351559762984962823043199
  | 3 => 187750564156531012992130096995552686216340090698059815152166409430294012584399469727508132004356549379391370993927456585
  | 4 => 19115725712350807566790186782730260116879451313943498979652206683010573641244324594135006294966920963203159552037011163861
  | 5 => 61761792866423139438891564138179138742008196722938628060001056059797028414032028954594543505263675629930686869094738438776107766375
  | 6 => 177235988872522849172567465583108079211395429184383769574577939792689703051334791003168852109498912621398500031484679238921655841044930796069
  | 7 => 430693374230257869582571966561442923570631934573738279917447521697473022859899029960324510398593091136807267942334100651060172526211131579595
  | _ => 0

def paths520 : ℕ → ℕ
  | 1 => 46913929262997030735745801160688129
  | 2 => 52126667608853132211777697273283073
  | 3 => 57359608824242787266838750373806593
  | 4 => 67764564179078608458661283827483137
  | 5 => 72977143447217087757615727407989249
  | _ => 0

def net520 : Net where
  d := 3
  s := 500000
  p := 1225375
  last := 14
  val y j := ((samples520 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths520 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified520 : net520.short 520 7 = true := by decide +kernel

def samples840 : ℕ → ℕ
  | 0 => 5983492821204392668123638218541960324049113915
  | 1 => 115828296230074194758768823794322851000478314485190985560649587813905399285053
  | 2 => 46607237538785135754510956819883212742606370749759141991448672349979184726779766317961724833330805141
  | 3 => 2515105629088143947436432932053893445960949518009987271490308055456352299133223193734211919452783792552021079892
  | 4 => 13258065860556696296992220014110224450556615374281757697988292731753349250278887112622394474355407055109971116251885801811
  | 5 => 47980521098700019518583231715995812564956389643390417789486240721380823373958234427492849149812283750606114237769529243913301321667
  | 6 => 145858361131121242748872698500495373136159085974862852303838226424120070468970288687041837396194227545235298418942290625375554984678976205746
  | 7 => 411432148033236833761647983677147439757766071290816900868714408171985445689049963444731639839933698778092718898054065843718899414858600279427
  | _ => 0

def paths840 : ℕ → ℕ
  | 1 => 41701270456002101531494066136744449
  | 2 => 52126588380690617947440103729332737
  | 3 => 57339326414639135596414803122520577
  | 4 => 62572267320543780830130787498263041
  | 5 => 72977143447217087757615727407989249
  | _ => 0

def net840 : Net where
  d := 3
  s := 500000
  p := 855505
  last := 14
  val y j := ((samples840 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths840 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified840 : net840.short 840 7 = true := by decide +kernel

def samples1024 : ℕ → ℕ
  | 0 => 6051902924946049333704876013500527434223562350534757004
  | 1 => 26793594868049329243833177870385460467478781476476255597713128543221498214060590251
  | 2 => 911483341291271875811960866876858156366384051124937187901314082185672721016305970661953336367279432079
  | 3 => 5952658095217531606480704981109031394546168843668218759127087399629629738343826145842408696768840885424002801165672744496
  | 4 => 40748632261186774370658322800077064845434084317044377214592327877622348013567777006541474666938143719661053398769687742020589931935
  | 5 => 153046069286707885932915495165602496166796116140407277151392029533065764344043014945934651088689894002774811197779008566269440614810981953090
  | 6 => 467285175734816036482799552386685337205658172634631396188565411312259049142349024359777433200250663156112442391242388427685087740512501218207502509473
  | 7 => 1511432022671931990361038777395653781217361390692630780697054587957355912896374211204877164511581906347793243733244836898542713375457429600252958515219
  | _ => 0

def paths1024 : ℕ → ℕ
  | 1 => 12009965891327239886870009343683789313
  | 2 => 13349619204726150340548802743657234945
  | 3 => 16013308216739534255675815510862397953
  | 4 => 17352941088651123435507107511052468737
  | 5 => 20016589377079490008943252127942377985
  | _ => 0

def net1024 : Net where
  d := 3
  s := 500000
  p := 1156575
  last := 15
  val y j := ((samples1024 y >>> (32*j)) % 4294967296)
  via y j := let x := ((paths1024 y >>> (8*j)) % 256); if x = 0 then j else x-1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma verified1024 : net1024.short 1024 7 = true := by decide +kernel

end BlockStack.Moment

namespace BlockStack

variable {N M : ℕ} {x : ℝ}

/-- The harmonic reach of a one-block-wide stack. -/
noncomputable def credit (n : ℕ) : ℝ := ∑ k ∈ range n, (1/2)/((k:ℝ)+1)

lemma credit_succ (n : ℕ) : credit (n+1) = credit n + (1/2)/((n:ℝ)+1) := by
  rw [credit,credit,sum_range_succ]

lemma credit_mono : Monotone credit := by
  apply monotone_nat_of_le_succ
  intro n
  rw [credit_succ]
  exact le_add_of_nonneg_right (div_nonneg (by norm_num)
    (add_nonneg (Nat.cast_nonneg _) zero_le_one))

end BlockStack

namespace BlockStack

lemma log_ratio {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log x - Real.log y ≤ x/y - 1 := by
  rw [← Real.log_div hx.ne' hy.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hx hy)

lemma credit_log {n m : ℕ} (le : m ≤ n) :
    (1/2)*(Real.log ((n:ℝ)+1) - Real.log ((m:ℝ)+1)) ≤ credit n - credit m := by
  induction le with
  | refl => simp
  | @step n le ih =>
    rw [credit_succ, Nat.cast_succ]
    have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
    have d := log_ratio (show (0:ℝ) < (n:ℝ)+1+1 by positivity) hn
    have e : (1/2)*(((n:ℝ)+1+1)/((n:ℝ)+1)-1) = (1/2)/((n:ℝ)+1) := by
      field_simp
      ring
    linarith only [e,d,ih]

end BlockStack

namespace BlockStack.Charge

open Real

variable {x y : ℝ}

lemma increase {f g : ℝ → ℝ} (le : x ≤ y)
    (diff : ∀ t ∈ Set.Icc x y, HasDerivAt f (g t) t)
    (s : ∀ t ∈ Set.Icc x y, 0 ≤ g t) : f x ≤ f y := by
  rcases le.eq_or_lt with rfl|e
  · exact le_rfl
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope f g e
    (fun z hz => (diff z hz).continuousAt.continuousWithinAt)
    (fun z hz => diff z (Set.Ioo_subset_Icc_self hz))
  rw [eq_div_iff (sub_ne_zero.mpr e.ne')] at eq
  exact sub_nonneg.mp (eq ▸ mul_nonneg (s t (Set.Ioo_subset_Icc_self ht)) (sub_nonneg.mpr le) :
    0 ≤ f y-f x)

/-- A rational upper bound for a logarithm difference, with third or
fifth order error according to the sign of the difference. -/
noncomputable def cap (x y : ℝ) : ℝ :=
  if x ≤ y then 2*(x-y)/(x+y) else (x/y-y/x)/6+4/3*((x-y)/(x+y))

lemma log_cap (hx : 0 < x) (hy : 0 < y) : log x-log y ≤ cap x y := by
  have aux : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun z => (z-y)/(z+y)) (2*y/(t+y)^2) t := by
    intro t ht
    have d := ((hasDerivAt_id' t).sub_const y).div ((hasDerivAt_id' t).add_const y)
      (by dsimp; positivity)
    convert! d using 1
    ring
  unfold cap
  split
  next le =>
    have inc := increase (f := fun z => log z-2*((z-y)/(z+y)))
      (g := fun z => (z-y)^2/(z*(z+y)^2)) le (by
        intro z hz
        have h := hx.trans_le hz.1
        convert! (hasDerivAt_log h.ne').sub ((aux z h).const_mul 2) using 1
        field_simp
        ring) (by intro z hz; have := hx.trans_le hz.1; positivity)
    simp only [sub_self,zero_div,mul_zero,sub_zero] at inc
    rw [← mul_div_assoc] at inc
    linarith
  next le =>
    have inc := increase (f := fun z => (z/y-y/z)/6+4/3*((z-y)/(z+y))-log z)
      (g := fun z => (z-y)^4/(6*y*z^2*(z+y)^2)) (le_of_not_ge le) (by
        intro z hz
        have h := hy.trans_le hz.1
        have q := (hasDerivAt_const z y).div (hasDerivAt_id' z) h.ne'
        convert! ((((hasDerivAt_id' z).div_const y).sub q).div_const 6 |>.add
          ((aux z h).const_mul (4/3))).sub (hasDerivAt_log h.ne') using 1
        field_simp
        ring) (by intro z hz; have := hy.trans_le hz.1; positivity)
    simp only [sub_self,zero_div,mul_zero,add_zero] at inc
    linarith

end BlockStack.Charge

namespace BlockStack

/-- Each pair gives a number of blocks and a reach attainable with one base. -/
noncomputable def offers : List (ℕ × ℝ) := [
    (12, 77/40), (14, 1019/500), (16, 2143/1000), (18, 1117/500),
    (20, 1159/500), (22, 479/200), (23, 243/100), (24, 493/200),
    (25, 25269/10000), (26, 25689/10000), (27, 26067/10000), (28, 26431/10000),
    (29, 13381/5000), (30, 6771/2500), (31, 27401/10000), (32, 13857/5000),
    (33, 28019/10000), (34, 28313/10000), (35, 5719/2000), (36, 7217/2500),
    (37, 364/125), (38, 29389/10000), (39, 14783/5000), (40, 7453/2500),
    (41, 15147/5000), (42, 30529/10000), (43, 123/40), (44, 6193/2000),
    (45, 1247/400), (46, 15687/5000), (47, 7891/2500), (48, 317/100),
    (53, 33/10), (70, 3669/1000), (95, 4), (131, 9/2)]

/-- The harmonic extension of an explicit construction, or a logarithmic
lower bound at large sizes. -/
def quoted (n : ℕ) (x : ℝ) : Prop :=
  (70 ≤ n ∧ x ≤ Real.log n - 39/50) ∨
    ∃ b ∈ offers, b.1 ≤ n ∧ x ≤ b.2 + (credit n-credit b.1)

end BlockStack

open Real

namespace BlockStack.Moment

variable {N M K n : ℕ} {a : Layout N} {i : Fin N} {x : ℝ} {g : Net} {p : Twin}

lemma offer (h : a.Good)
    (one : 2 ≤ a.countRow 1) (two : 2 ≤ a.countRow 2)
    (three : 2 ≤ a.countRow 3) (top : 2 ≤ a.level i) (test : g.test N = true)
    (gift : (n,x) ∈ offers) (lo : n ≤ N)
    (price : g.cut g.last+1 ≤ x+(credit N-credit n)) (size : 6 ≤ N := by decide) :
    quoted N (a.x i+1/2) :=
  Or.inr ⟨(n,x),gift,lo,(Net.bound test h size one two three top).trans price⟩

lemma twin_offer (h : a.Good)
    (one : 2 ≤ a.countRow 1) (two : 2 ≤ a.countRow 2)
    (three : 2 ≤ a.countRow 3) (top : 2 ≤ a.level i) (test : p.test N = true)
    (gift : (N,x) ∈ offers) (price : p.cut p.last+1 ≤ x) (size : 2 ≤ N := by decide) :
    quoted N (a.x i+1/2) := by
  refine Or.inr ⟨(N,x),gift,le_rfl,?_⟩
  simpa only [sub_self,add_zero] using (Twin.cover test h size one two three top).trans price

lemma short_offer (h : a.Good) (one : 2 ≤ a.countRow 1)
    (top : 2 ≤ a.level i) (low : a.level i ≤ 9) (size : 2 ≤ N)
    (test : g.short M 7 = true) (le : N ≤ M) (gift : (n,x) ∈ offers)
    (base : n ≤ K) (lo : K ≤ N)
    (price : g.cut g.last+1 + Charge.cap ((n:ℝ)+1) ((K:ℝ)+1)/2 ≤ x) :
    quoted N (a.x i+1/2) := by
  refine Or.inr ⟨(n,x),gift,base.trans lo,?_⟩
  change _ ≤ x+(credit N-credit n)
  have b := Net.bound_short test h size le (many_of_two one) top low
  have l := Charge.log_cap (by positivity : 0 < (n:ℝ)+1) (by positivity : 0 < (K:ℝ)+1)
  linarith only [b,price,l,credit_mono lo,credit_log base]

lemma large_offer (h : a.Good) (one : 2 ≤ a.countRow 1)
    (top : 2 ≤ a.level i) (low : a.level i ≤ 9) (size : 1024 ≤ N) :
    quoted N (a.x i+1/2) := by
  have b := Charge.log_cap (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 2)
  norm_num [Charge.cap] at b
  have le : (2:ℝ)^10 ≤ N := by norm_num; exact_mod_cast size
  have p := log_le_log (by norm_num) le
  rw [log_pow] at p
  norm_num at p
  refine Or.inl ⟨by omega,?_⟩
  linarith only [p,b,show (a.level i:ℝ) ≤ 9 by exact_mod_cast low,
    h.roof (many_of_two one) top]

end BlockStack.Moment

namespace BlockStack.Moment

variable {N : ℕ} {a : Layout N} {i : Fin N}

lemma gift12 : (12, 77/40) ∈ offers := by
  simp only [offers,List.mem_cons]
  exact Or.inl trivial

lemma gift14 : (14, 1019/500) ∈ offers := by
  simp only [offers,List.mem_cons]
  exact Or.inr (Or.inl trivial)

lemma gift16 : (16, 2143/1000) ∈ offers := by
  simp only [offers,List.mem_cons]
  exact Or.inr (Or.inr (Or.inl trivial))

lemma gift18 : (18, 1117/500) ∈ offers := by
  simp only [offers,List.mem_cons]
  exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))

lemma gift20 : (20, 1159/500) ∈ offers := by
  simp only [offers,List.mem_cons]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))

lemma gift22 : (22, 479/200) ∈ offers := by
  simp only [offers,List.mem_cons]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))

lemma gift23 : (23, 243/100) ∈ offers := by
  simp only [offers,List.mem_cons]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))

lemma gift24 : (24, 493/200) ∈ offers := by
  simp only [offers,List.mem_cons]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))

lemma gift25 : (25, 25269/10000) ∈ offers := by
  simp only [offers,List.mem_cons]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))

lemma gift26 : (26, 25689/10000) ∈ offers := by
  simp only [offers,List.mem_cons]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))

lemma gift27 : (27, 26067/10000) ∈ offers := by
  simp only [offers,List.mem_cons]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))

lemma gift28 : (28, 26431/10000) ∈ offers := by
  simp only [offers,List.mem_cons]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))

lemma gift29 : (29, 13381/5000) ∈ offers := by
  simp only [offers,List.mem_cons]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))

lemma gift30 : (30, 6771/2500) ∈ offers := by
  simp only [offers,List.mem_cons]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))

lemma gift31 : (31, 27401/10000) ∈ offers := by
  simp only [offers,List.mem_cons]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))

lemma gift32 : (32, 13857/5000) ∈ offers := by
  simp only [offers,List.mem_cons]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))

lemma gift33 : (33, 28019/10000) ∈ offers := by
  simp only [offers,List.mem_cons]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))

lemma gift34 : (34, 28313/10000) ∈ offers := by
  simp only [offers,List.mem_cons]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))

lemma gift35 : (35, 5719/2000) ∈ offers := by
  simp only [offers,List.mem_cons]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))

lemma gift36 : (36, 7217/2500) ∈ offers := by
  simp only [offers,List.mem_cons]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))

lemma gift37 : (37, 364/125) ∈ offers := by
  simp only [offers,List.mem_cons]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))

lemma gift38 : (38, 29389/10000) ∈ offers := by
  simp only [offers,List.mem_cons]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))

lemma gift39 : (39, 14783/5000) ∈ offers := by
  simp only [offers,List.mem_cons]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))

lemma gift40 : (40, 7453/2500) ∈ offers := by
  simp only [offers,List.mem_cons]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))

lemma gift41 : (41, 15147/5000) ∈ offers := by
  simp only [offers,List.mem_cons]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))

lemma gift42 : (42, 30529/10000) ∈ offers := by
  simp only [offers,List.mem_cons]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))

lemma gift43 : (43, 123/40) ∈ offers := by
  simp only [offers,List.mem_cons]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))

lemma gift44 : (44, 6193/2000) ∈ offers := by
  simp only [offers,List.mem_cons]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))

lemma gift45 : (45, 1247/400) ∈ offers := by
  simp only [offers,List.mem_cons]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))

lemma gift46 : (46, 15687/5000) ∈ offers := by
  simp only [offers,List.mem_cons]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))

lemma gift47 : (47, 7891/2500) ∈ offers := by
  simp only [offers,List.mem_cons]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))

lemma gift48 : (48, 317/100) ∈ offers := by
  simp only [offers,List.mem_cons]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))

lemma gift53 : (53, 33/10) ∈ offers := by
  simp only [offers,List.mem_cons]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))))

lemma gift70 : (70, 3669/1000) ∈ offers := by
  simp only [offers,List.mem_cons]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))))

lemma gift95 : (95, 4) ∈ offers := by
  simp only [offers,List.mem_cons]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))))))

lemma gift131 : (131, 9/2) ∈ offers := by
  simp only [offers,List.mem_cons]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))))))


end BlockStack.Moment

namespace BlockStack.Moment

variable {N : ℕ} {a : Layout N} {i : Fin N}

set_option maxHeartbeats 3000000 in
lemma through19 (h : a.Good)
    (one : 2 ≤ a.countRow 1) (two : 2 ≤ a.countRow 2)
    (three : 2 ≤ a.countRow 3) (top : 2 ≤ a.level i)
    (lo : 12 ≤ N) (hi : N ≤ 19) : quoted N (a.x i+1/2) := by
  have sm : N = 12 ∨ N = 13 ∨ N = 14 ∨ N = 15 ∨ N = 16 ∨ N = 17 ∨ N = 18 ∨ N = 19 := by omega
  rcases sm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact offer h one two three top verified12 gift12 (by decide)
      (by norm_num [Net.cut,Net.unit,net12])
  · exact offer h one two three top verified13 gift12 (by decide)
      (by rw [credit_succ 12]; norm_num [Net.cut,Net.unit,net13])
  · exact offer h one two three top verified14 gift14 (by decide)
      (by norm_num [Net.cut,Net.unit,net14])
  · exact offer h one two three top verified15 gift14 (by decide)
      (by rw [credit_succ 14]; norm_num [Net.cut,Net.unit,net15])
  · exact offer h one two three top verified16 gift16 (by decide)
      (by norm_num [Net.cut,Net.unit,net16])
  · exact offer h one two three top verified17 gift16 (by decide)
      (by rw [credit_succ 16]; norm_num [Net.cut,Net.unit,net17])
  · exact offer h one two three top verified18 gift18 (by decide)
      (by norm_num [Net.cut,Net.unit,net18])
  · exact offer h one two three top verified19 gift18 (by decide)
      (by rw [credit_succ 18]; norm_num [Net.cut,Net.unit,net19])

set_option maxHeartbeats 3000000 in
lemma through28 (h : a.Good)
    (one : 2 ≤ a.countRow 1) (two : 2 ≤ a.countRow 2)
    (three : 2 ≤ a.countRow 3) (top : 2 ≤ a.level i)
    (lo : 20 ≤ N) (hi : N ≤ 28) : quoted N (a.x i+1/2) := by
  have sm : N = 20 ∨ N = 21 ∨ N = 22 ∨ N = 23 ∨ N = 24 ∨ N = 25 ∨ N = 26 ∨ N = 27 ∨ N = 28 := by omega
  rcases sm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact offer h one two three top verified20 gift20 (by decide)
      (by norm_num [Net.cut,Net.unit,net20])
  · exact offer h one two three top verified21 gift20 (by decide)
      (by rw [credit_succ 20]; norm_num [Net.cut,Net.unit,net21])
  · exact offer h one two three top verified22 gift22 (by decide)
      (by norm_num [Net.cut,Net.unit,net22])
  · exact offer h one two three top verified23 gift23 (by decide)
      (by norm_num [Net.cut,Net.unit,net23])
  · exact offer h one two three top verified24 gift24 (by decide)
      (by norm_num [Net.cut,Net.unit,net24])
  · exact offer h one two three top verified25 gift25 (by decide)
      (by norm_num [Net.cut,Net.unit,net25])
  · exact offer h one two three top verified26 gift26 (by decide)
      (by norm_num [Net.cut,Net.unit,net26])
  · exact offer h one two three top verified27 gift27 (by decide)
      (by norm_num [Net.cut,Net.unit,net27])
  · exact offer h one two three top verified28 gift28 (by decide)
      (by norm_num [Net.cut,Net.unit,net28])

set_option maxHeartbeats 3000000 in
lemma through31 (h : a.Good)
    (one : 2 ≤ a.countRow 1) (two : 2 ≤ a.countRow 2)
    (three : 2 ≤ a.countRow 3) (top : 2 ≤ a.level i)
    (lo : 29 ≤ N) (hi : N ≤ 31) : quoted N (a.x i+1/2) := by
  have sm : N = 29 ∨ N = 30 ∨ N = 31 := by omega
  rcases sm with rfl|rfl|rfl
  · exact twin_offer h one two three top joint29 gift29
      (by norm_num [Net.cut,Net.unit,dual29])
  · exact twin_offer h one two three top joint30 gift30
      (by norm_num [Net.cut,Net.unit,dual30])
  · exact twin_offer h one two three top joint31 gift31
      (by norm_num [Net.cut,Net.unit,dual31])


end BlockStack.Moment

namespace BlockStack.Moment

variable {N : ℕ} {a : Layout N} {i : Fin N}

set_option maxHeartbeats 3000000 in
lemma levelA (h : a.Good) (one : 2 ≤ a.countRow 1)
    (top : 2 ≤ a.level i) (low : a.level i ≤ 9)
    (start : 32 ≤ N) (stop : N ≤ 34) : quoted N (a.x i+1/2) := by
  by_cases le32 : N ≤ 32
  · exact short_offer (K:=32) h one top low (by omega) verified32 le32 gift32
      (by decide) (by omega) (by norm_num [Net.cut,Net.unit,net32,Charge.cap])
  by_cases le33 : N ≤ 33
  · exact short_offer (K:=33) h one top low (by omega) verified33 le33 gift33
      (by decide) (by omega) (by norm_num [Net.cut,Net.unit,net33,Charge.cap])
  exact short_offer (K:=34) h one top low (by omega) verified34 stop gift34
      (by decide) (by omega) (by norm_num [Net.cut,Net.unit,net34,Charge.cap])

set_option maxHeartbeats 3000000 in
lemma levelB (h : a.Good) (one : 2 ≤ a.countRow 1)
    (top : 2 ≤ a.level i) (low : a.level i ≤ 9)
    (start : 35 ≤ N) (stop : N ≤ 40) : quoted N (a.x i+1/2) := by
  by_cases le35 : N ≤ 35
  · exact short_offer (K:=35) h one top low (by omega) verified35 le35 gift35
      (by decide) (by omega) (by norm_num [Net.cut,Net.unit,net35,Charge.cap])
  by_cases le36 : N ≤ 36
  · exact short_offer (K:=36) h one top low (by omega) verified36 le36 gift36
      (by decide) (by omega) (by norm_num [Net.cut,Net.unit,net36,Charge.cap])
  by_cases le37 : N ≤ 37
  · exact short_offer (K:=37) h one top low (by omega) verified37 le37 gift37
      (by decide) (by omega) (by norm_num [Net.cut,Net.unit,net37,Charge.cap])
  by_cases le38 : N ≤ 38
  · exact short_offer (K:=38) h one top low (by omega) verified38 le38 gift38
      (by decide) (by omega) (by norm_num [Net.cut,Net.unit,net38,Charge.cap])
  by_cases le39 : N ≤ 39
  · exact short_offer (K:=39) h one top low (by omega) verified39 le39 gift39
      (by decide) (by omega) (by norm_num [Net.cut,Net.unit,net39,Charge.cap])
  exact short_offer (K:=40) h one top low (by omega) verified40 stop gift40
      (by decide) (by omega) (by norm_num [Net.cut,Net.unit,net40,Charge.cap])

set_option maxHeartbeats 3000000 in
lemma levelC (h : a.Good) (one : 2 ≤ a.countRow 1)
    (top : 2 ≤ a.level i) (low : a.level i ≤ 9)
    (start : 41 ≤ N) (stop : N ≤ 47) : quoted N (a.x i+1/2) := by
  by_cases le41 : N ≤ 41
  · exact short_offer (K:=41) h one top low (by omega) verified41 le41 gift41
      (by decide) (by omega) (by norm_num [Net.cut,Net.unit,net41,Charge.cap])
  by_cases le42 : N ≤ 42
  · exact short_offer (K:=42) h one top low (by omega) verified42 le42 gift42
      (by decide) (by omega) (by norm_num [Net.cut,Net.unit,net42,Charge.cap])
  by_cases le43 : N ≤ 43
  · exact short_offer (K:=43) h one top low (by omega) verified43 le43 gift43
      (by decide) (by omega) (by norm_num [Net.cut,Net.unit,net43,Charge.cap])
  by_cases le44 : N ≤ 44
  · exact short_offer (K:=44) h one top low (by omega) verified44 le44 gift44
      (by decide) (by omega) (by norm_num [Net.cut,Net.unit,net44,Charge.cap])
  by_cases le45 : N ≤ 45
  · exact short_offer (K:=45) h one top low (by omega) verified45 le45 gift45
      (by decide) (by omega) (by norm_num [Net.cut,Net.unit,net45,Charge.cap])
  by_cases le46 : N ≤ 46
  · exact short_offer (K:=46) h one top low (by omega) verified46 le46 gift46
      (by decide) (by omega) (by norm_num [Net.cut,Net.unit,net46,Charge.cap])
  exact short_offer (K:=47) h one top low (by omega) verified47 stop gift47
      (by decide) (by omega) (by norm_num [Net.cut,Net.unit,net47,Charge.cap])

set_option maxHeartbeats 3000000 in
lemma levelD (h : a.Good) (one : 2 ≤ a.countRow 1)
    (top : 2 ≤ a.level i) (low : a.level i ≤ 9)
    (start : 48 ≤ N) (stop : N ≤ 1024) : quoted N (a.x i+1/2) := by
  by_cases le49 : N ≤ 49
  · exact short_offer (K:=48) h one top low (by omega) verified49 le49 gift48
      (by decide) (by omega) (by norm_num [Net.cut,Net.unit,net49,Charge.cap])
  by_cases le51 : N ≤ 51
  · exact short_offer (K:=50) h one top low (by omega) verified51 le51 gift48
      (by decide) (by omega) (by norm_num [Net.cut,Net.unit,net51,Charge.cap])
  by_cases le52 : N ≤ 52
  · exact short_offer (K:=52) h one top low (by omega) verified52 le52 gift48
      (by decide) (by omega) (by norm_num [Net.cut,Net.unit,net52,Charge.cap])
  by_cases le57 : N ≤ 57
  · exact short_offer (K:=53) h one top low (by omega) verified57 le57 gift53
      (by decide) (by omega) (by norm_num [Net.cut,Net.unit,net57,Charge.cap])
  by_cases le61 : N ≤ 61
  · exact short_offer (K:=58) h one top low (by omega) verified61 le61 gift53
      (by decide) (by omega) (by norm_num [Net.cut,Net.unit,net61,Charge.cap])
  by_cases le64 : N ≤ 64
  · exact short_offer (K:=62) h one top low (by omega) verified64 le64 gift53
      (by decide) (by omega) (by norm_num [Net.cut,Net.unit,net64,Charge.cap])
  by_cases le66 : N ≤ 66
  · exact short_offer (K:=65) h one top low (by omega) verified66 le66 gift53
      (by decide) (by omega) (by norm_num [Net.cut,Net.unit,net66,Charge.cap])
  by_cases le68 : N ≤ 68
  · exact short_offer (K:=67) h one top low (by omega) verified68 le68 gift53
      (by decide) (by omega) (by norm_num [Net.cut,Net.unit,net68,Charge.cap])
  by_cases le69 : N ≤ 69
  · exact short_offer (K:=69) h one top low (by omega) verified69 le69 gift53
      (by decide) (by omega) (by norm_num [Net.cut,Net.unit,net69,Charge.cap])
  by_cases le94 : N ≤ 94
  · exact short_offer (K:=70) h one top low (by omega) verified94 le94 gift70
      (by decide) (by omega) (by norm_num [Net.cut,Net.unit,net94,Charge.cap])
  by_cases le130 : N ≤ 130
  · exact short_offer (K:=95) h one top low (by omega) verified130 le130 gift95
      (by decide) (by omega) (by norm_num [Net.cut,Net.unit,net130,Charge.cap])
  by_cases le272 : N ≤ 272
  · exact short_offer (K:=131) h one top low (by omega) verified272 le272 gift131
      (by decide) (by omega) (by norm_num [Net.cut,Net.unit,net272,Charge.cap])
  by_cases le520 : N ≤ 520
  · exact short_offer (K:=273) h one top low (by omega) verified520 le520 gift131
      (by decide) (by omega) (by norm_num [Net.cut,Net.unit,net520,Charge.cap])
  by_cases le840 : N ≤ 840
  · exact short_offer (K:=521) h one top low (by omega) verified840 le840 gift131
      (by decide) (by omega) (by norm_num [Net.cut,Net.unit,net840,Charge.cap])
  exact short_offer (K:=841) h one top low (by omega) verified1024 stop gift131
      (by decide) (by omega) (by norm_num [Net.cut,Net.unit,net1024,Charge.cap])


end BlockStack.Moment

namespace BlockStack
open Moment

theorem reach_clause (N : ℕ) (s : Stack N) (i : Fin N)
    (size : 12 ≤ N) (above : 2 ≤ s.layer i) (hs : IsBalanced s)
    (r1 : 2 ≤ (univ.filter fun k => s.layer k = 1).card)
    (r2 : 2 ≤ (univ.filter fun k => s.layer k = 2).card)
    (r3 : 2 ≤ (univ.filter fun k => s.layer k = 3).card) :
    s.x i + 1/2 ≤ 1 + ((s.layer i:ℝ)-2)/4 + (Real.log N - Real.log 2)/2 ∧
    (N ≤ 31 ∨ s.layer i ≤ 9 → quoted N (s.x i+1/2)) := by
  obtain ⟨a,h,x,l⟩ := of_balanced hs
  rw [← l] at above r1 r2 r3
  rw [← x,← l]
  have one : 2 ≤ a.countRow 1 := r1
  have two : 2 ≤ a.countRow 2 := r2
  have three : 2 ≤ a.countRow 3 := r3
  refine ⟨h.roof (many_of_two one) above,?_⟩
  intro sm
  by_cases b19 : N ≤ 19
  · exact through19 h one two three above size b19
  by_cases b28 : N ≤ 28
  · exact through28 h one two three above (by omega) b28
  by_cases b31 : N ≤ 31
  · exact through31 h one two three above (by omega) b31
  have low := sm.resolve_left b31
  by_cases b34 : N ≤ 34
  · exact levelA h one above low (by omega) b34
  by_cases b40 : N ≤ 40
  · exact levelB h one above low (by omega) b40
  by_cases b47 : N ≤ 47
  · exact levelC h one above low (by omega) b47
  by_cases b1024 : N ≤ 1024
  · exact levelD h one above low (by omega) b1024
  exact large_offer h one above low (by omega)

end BlockStack

theorem OMA.solution : OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H4_R1.H1 := by
  exact BlockStack.reach_clause
