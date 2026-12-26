import OMAReductions.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

/-!
# Increasing the size of a stack while retaining a single base

We give two extension procedures. Each individual block can be inserted
under the base to give a harmonic increment. A board of four through twelve
blocks has a certified larger gain when carrying enough weight.

The integer tables for a board specify forces and application points for
a threshold weight. A vertical line through consecutive blocks accepts any
additional weight above that threshold. Adding this force on the entire
line preserves both balance equations, and we check the endpoints of all
the new contacts. Repeated twelve-block extensions and a final shorter one
give the size-dependent bound. A prefix of single-block steps covers small
initial stacks if the final size is large.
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

namespace BlockStack.Layout

variable {N : ℕ} (a : Layout N) (b u : Fin N)

/-- Add one block under the old base, using the old reaction as the contact.
The new right edge is the old centre of pressure. -/
noncomputable def addBase : Layout N where
  x i := if i = u then a.pivot b - 1/2 else a.x i
  level i := if i = u then 1 else if a.level i = 0 then 0 else a.level i + 1
  f i j := if i = b ∧ j = u then a.load b else a.f i j
  p i j := if i = b ∧ j = u then a.pivot b else a.p i j

variable {a : Layout N} {b u i j : Fin N}

lemma raise_level (b : Fin N) (hu : a.level u = 0) (hi : 0 < a.level i) :
    (a.addBase b u).level i = a.level i + 1 := by
  have ne : i ≠ u := fun h => hi.ne' (h ▸ hu)
  simp [addBase, ne, hi.ne']

lemma new_root (a : Layout N) (b u : Fin N) (i : Fin N) :
    (a.addBase b u).level i = 1 ↔ i = u := by
  simp only [addBase]
  split_ifs <;> simp_all

lemma same_load (a : Layout N) (b : Fin N) (hi : i ≠ u) :
    (a.addBase b u).load i = a.load i := by
  simp [load, addBase, hi]

lemma same_torque (a : Layout N) (b : Fin N) (hi : i ≠ u) :
    (a.addBase b u).torque i = a.torque i := by
  simp [torque, addBase, hi]

lemma Good.addBase_good (h : a.Good) (hb : a.level b = 1)
    (hu : a.level u = 0) (only : ∀ i, a.level i = 1 → i = b) :
    (a.addBase b u).Good := by
  have nbu : b ≠ u := by intro e; subst b; omega
  have hp : a.pivot b ≤ 0 := div_nonpos_of_nonpos_of_nonneg (h.floor b hb) (h.pos b).le
  have old : ∀ i, 1 < (a.addBase b u).level i → i ≠ u ∧ 0 < a.level i := by
    intro i hi
    simp only [addBase] at hi
    split_ifs at hi <;> omega
  constructor
  · intro i j ne pos eq
    have hi : 1 < (a.addBase b u).level i := by
      by_contra ht
      have ei := (new_root a b u i).mp (by omega)
      have ej := (new_root a b u j).mp (by omega)
      exact ne (ei.trans ej.symm)
    obtain ⟨niu, hpi⟩ := old i hi
    obtain ⟨nju, hpj⟩ := old j (by omega)
    rw [raise_level b hu hpi, raise_level b hu hpj] at eq
    simpa only [addBase, if_neg niu, if_neg nju] using h.sep i j ne hpi (Nat.succ.inj eq)
  · intro i j
    simp only [addBase]
    split
    · exact (h.pos b).le
    · exact h.nn i j
  · intro i j nz
    by_cases c : i = b ∧ j = u
    · obtain ⟨rfl, rfl⟩ := c
      have pv := h.pivot_mem i
      simp only [addBase, if_neg nbu, hb, and_self, if_true,
        if_neg Nat.one_ne_zero, Set.mem_Icc]
      exact ⟨by decide, trivial, pv, by linarith, by linarith⟩
    · have ho : a.f i j ≠ 0 := by simpa only [addBase, if_neg c] using nz
      obtain ⟨hj, eq, pi, pj⟩ := h.edge i j ho
      have hi : 0 < a.level i := by omega
      have niu : i ≠ u := by intro e; subst i; omega
      have nju : j ≠ u := by intro e; subst j; omega
      rw [raise_level b hu hj, raise_level b hu hi]
      refine ⟨by omega, by omega, ?_⟩
      simpa only [addBase, if_neg c, if_neg niu, if_neg nju] using And.intro pi pj
  · intro i e
    have eq := (new_root a b u i).mp e
    subst i
    have he : (a.addBase b u).torque u = a.pivot b - 1/2 + a.load b * a.pivot b := by
      unfold torque
      rw [sum_eq_single b]
      · simp [addBase]
      · intro k _ hkb
        simp [addBase, hkb, h.unused hu]
      · simp
    rw [he]
    exact add_nonpos (by linarith) (mul_nonpos_of_nonneg_of_nonpos (h.pos b).le hp)
  · intro i hi
    obtain ⟨niu, hip⟩ := old i hi
    rw [same_load a b niu]
    by_cases e : i = b
    · subst i
      simp [addBase, h.bottom_zero hb.le]
    · have ht : 1 < a.level i := by
        have hne : a.level i ≠ 1 := fun h' => e (only i h')
        omega
      simpa only [addBase, e, false_and, if_false] using h.wt i ht
  · intro i hi
    obtain ⟨niu, hip⟩ := old i hi
    rw [same_torque a b niu]
    by_cases e : i = b
    · subst i
      rw [sum_eq_single u]
      · simpa only [addBase, if_pos, and_self, pivot, eq_self_iff_true] using
          mul_div_cancel₀ (a.torque b) (h.pos b).ne'
      · intro k _ hku
        simp [addBase, hku, h.bottom_zero hb.le]
      · simp
    · have ht : 1 < a.level i := by
        have hne : a.level i ≠ 1 := fun h' => e (only i h')
        omega
      simpa only [addBase, e, false_and, if_false] using h.mom i ht

end BlockStack.Layout

namespace BlockStack

variable {N : ℕ}

lemma Layout.Good.finish {a : Layout N} (h : a.Good) (hb : ∃! b, a.level b = 1)
    {i : Fin N} (hi : 0 < a.level i) :
    ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ a.x i ≤ t.x i := by
  suffices ∀ n : ℕ, ∀ c : Layout N, (univ.filter fun k => c.level k = 0).card ≤ n →
      c.Good → (∃! k, c.level k = 1) → 0 < c.level i →
      ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ c.x i ≤ t.x i from
    this _ a le_rfl h hb hi
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro c cn hc br ci
    by_cases full : ∀ j, 0 < c.level j
    · exact ⟨c.stack, hc.balanced full, br, le_rfl⟩
    obtain ⟨b,be,bu⟩ := br
    obtain ⟨u,hu⟩ := not_forall.mp full
    have ue : c.level u = 0 := by omega
    let d := c.addBase b u
    have sub : (univ.filter fun j => d.level j = 0) ⊂ (univ.filter fun j => c.level j = 0) := by
      constructor
      · intro j hj
        have dz := (mem_filter.mp hj).2
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        by_contra hn
        have hp : 0 < c.level j := Nat.pos_of_ne_zero hn
        have eq : d.level j = c.level j + 1 := Layout.raise_level b ue hp
        omega
      · intro rev
        have hz := (mem_filter.mp (rev (mem_filter.mpr ⟨mem_univ u,ue⟩))).2
        have ho : d.level u = 1 := (Layout.new_root c b u u).mpr rfl
        omega
    have huq : ∃! j, d.level j = 1 :=
      ⟨u, (Layout.new_root c b u u).mpr rfl, fun j => (Layout.new_root c b u j).mp⟩
    have dip : 0 < d.level i := by
      have ei : d.level i = c.level i + 1 := Layout.raise_level b ue ci
      omega
    obtain ⟨t,ht,bt,it⟩ := ih _ ((card_lt_card sub).trans_le cn) d le_rfl
      (hc.addBase_good be ue bu) huq dip
    have ne : i ≠ u := by intro e; subst i; omega
    exact ⟨t, ht, bt, by simpa only [d, Layout.addBase, if_neg ne] using it⟩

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

namespace BlockStack

variable {N : ℕ}

def Wins (hN : 0 < N) (x : ℝ) : Prop :=
  ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ x + 1/2 ≤ overhang hN t

lemma Wins.mono {hN : 0 < N} {x y : ℝ} (h : Wins hN y) (le : x ≤ y) : Wins hN x := by
  obtain ⟨t, ht, bt, e⟩ := h
  exact ⟨t, ht, bt, (add_le_add le le_rfl).trans e⟩

namespace Layout

variable {a : Layout N} {i j b : Fin N}

lemma Good.wins (h : a.Good) (hN : 0 < N) (hb : ∃! b, a.level b = 1)
    (hi : 0 < a.level i) : Wins hN (a.x i) := by
  obtain ⟨t, ht, bt, e⟩ := h.finish hb hi
  refine ⟨t,ht,bt,(add_le_add e le_rfl).trans ?_⟩
  exact le_sup' (fun k => t.x k + 1/2) (mem_univ i)

end Layout
end BlockStack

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

variable {N : ℕ} (a : Layout N)

def move (d : ℝ) : Layout N where
  x i := a.x i + d
  level := a.level
  f := a.f
  p i j := a.p i j + d

lemma move_torque (d : ℝ) (i : Fin N) :
    (a.move d).torque i = a.torque i + a.load i * d := by
  simp only [torque,load,move,mul_add,sum_add_distrib,← sum_mul]
  ring

/-- Adjoin a spare label. -/
noncomputable def vacant : Layout (N+1) where
  x := Fin.cases 0 a.x
  level := Fin.cases 0 a.level
  f := Fin.cases (fun _ => 0) (fun i => Fin.cases 0 (a.f i))
  p := Fin.cases (fun _ => 0) (fun i => Fin.cases 0 (a.p i))

variable {a : Layout N} {i j b : Fin N}

lemma Good.move (h : a.Good) (d : ℝ) (hf : ∀ i, a.level i = 1 → a.torque i + a.load i*d ≤ 0) :
    (a.move d).Good := by
  constructor
  · intro i j ne hp e
    simpa [Layout.move] using h.sep i j ne hp e
  · exact h.nn
  · intro i j hn
    obtain ⟨hl,he,⟨li,ri⟩,lj,rj⟩ := h.edge i j hn
    refine ⟨hl,he,?_⟩
    simp only [Layout.move, Set.mem_Icc]
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · intro i e
    rw [move_torque]
    exact hf i e
  · exact h.wt
  · intro i hi
    rw [move_torque]
    simp only [Layout.move, mul_add, sum_add_distrib, ← sum_mul, h.wt i hi,h.mom i hi]

lemma Good.vacant (h : a.Good) : a.vacant.Good := by
  constructor
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Layout.vacant,
      Fin.cases_zero, Fin.cases_succ] <;> intro ne hp e
    · omega
    · omega
    · omega
    · exact h.sep _ _ (fun he => ne (by rw [he])) hp e
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Layout.vacant,
      Fin.cases_zero,Fin.cases_succ] <;> first | exact le_rfl | exact h.nn _ _
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Layout.vacant,
      Fin.cases_zero,Fin.cases_succ] <;> intro hn <;> first | exact (hn rfl).elim | exact h.edge _ _ hn
  · intro i
    cases i using Fin.cases
    · simp [Layout.vacant]
    · rename_i j
      simp only [Layout.vacant,torque, Fin.sum_univ_succ, Fin.cases_succ, Fin.cases_zero,
        zero_mul, zero_add]
      exact h.floor j
  · intro i
    cases i using Fin.cases
    · simp [Layout.vacant]
    · rename_i j
      simp only [Layout.vacant,load, Fin.sum_univ_succ, Fin.cases_succ, Fin.cases_zero, zero_add]
      exact h.wt j
  · intro i
    cases i using Fin.cases
    · simp [Layout.vacant]
    · rename_i j
      simp only [Layout.vacant,torque, Fin.sum_univ_succ, Fin.cases_succ, Fin.cases_zero,
        zero_mul, zero_add]
      exact h.mom j

lemma Good.new_base_torque (h : a.Good) (hb : a.level b = 1) (hu : a.level i = 0) :
    (a.addBase b i).torque i ≤ -(1/2) := by
  have hp := div_nonpos_of_nonpos_of_nonneg (h.floor b hb) (h.pos b).le
  change a.pivot b ≤ 0 at hp
  unfold torque
  rw [sum_eq_single b]
  · simp only [addBase, if_true, and_self]
    linarith [mul_nonpos_of_nonneg_of_nonpos (h.pos b).le hp]
  · intro k _ hkb
    simp [addBase,hkb,h.unused hu]
  · simp

end BlockStack.Layout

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

lemma Wins.succ {hN : 0 < N} (h : Wins hN x) :
    Wins (Nat.succ_pos N) (x + (1/2)/((N:ℝ)+1)) := by
  obtain ⟨s,hs,base,le⟩ := h
  obtain ⟨a,ha,hx,hl⟩ := of_balanced hs
  obtain ⟨b,hb,hu⟩ := base
  obtain ⟨i,_,hm⟩ := exists_max_image univ a.x ⟨⟨0,hN⟩,mem_univ _⟩
  have high : x ≤ a.x i := by
    have e : overhang hN s ≤ a.x i + 1/2 := by
      unfold overhang
      apply Finset.sup'_le
      intro j hj
      rw [← hx]
      exact add_le_add (hm j hj) le_rfl
    linarith
  let c := a.vacant
  have cb : c.level b.succ = 1 := by simp [c,Layout.vacant,hl,hb]
  have cz : c.level 0 = 0 := by simp [c, Layout.vacant]
  have only : ∀ j, c.level j = 1 → j = b.succ := by
    intro j
    cases j using Fin.cases
    · simp [c, Layout.vacant]
    · rename_i k
      simp only [c,Layout.vacant,Fin.cases_succ,hl]
      exact fun he => congrArg Fin.succ (hu k he)
  let d := c.addBase b.succ 0
  have hd : d.Good := ha.vacant.addBase_good cb cz only
  have root : ∀ j, d.level j = 1 ↔ j = 0 := Layout.new_root c b.succ 0
  have hroot : ∃! j, d.level j = 1 := ⟨0,(root 0).mpr rfl,fun j => (root j).mp⟩
  let e := (1/2)/((N:ℝ)+1)
  have ep : 0 < (N:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have en : 0 ≤ e := div_nonneg (by norm_num) ep.le
  have ok : (d.move e).Good := by
    apply hd.move
    intro j hj
    have hj0 := (root j).mp hj
    subst j
    have lim := hd.load_bound hj
    rw [Nat.cast_succ] at lim
    have mass : d.load 0 * e ≤ 1/2 := by
      exact (mul_le_mul_of_nonneg_right lim en).trans (mul_div_cancel₀ _ ep.ne').le
    have tilt : d.torque 0 ≤ -(1/2) := ha.vacant.new_base_torque cb cz
    linarith
  have live : 0 < c.level i.succ := by
    simp only [c,Layout.vacant,Fin.cases_succ,hl]
    exact (hs.1.1 i).1
  have lev : 0 < (d.move e).level i.succ := by
    change 0 < (c.addBase b.succ 0).level i.succ
    rw [Layout.raise_level b.succ cz live]
    omega
  apply (ok.wins (Nat.succ_pos N) hroot lev).mono
  have hix : d.x i.succ = a.x i := by simp [d, c, Layout.addBase, Layout.vacant]
  change x + e ≤ d.x i.succ + e
  rw [hix]
  exact add_le_add high le_rfl

lemma Wins.pad {hM : 0 < M} (h : Wins hM x) (le : M ≤ N) :
    Wins (lt_of_lt_of_le hM le) (x + (credit N - credit M)) := by
  induction le with
  | refl => simpa using h
  | @step n le ih =>
    rw [credit_succ, add_sub_right_comm, ← add_assoc]
    exact ih.succ

end BlockStack

namespace BlockStack.Layout

variable {N M : ℕ} {a : Layout N} {i j : Fin N}

structure Floating (a : Layout N) : Prop where
  full : ∀ i, 0 < a.level i
  sep : ∀ i j, i ≠ j → a.level i = a.level j → 1 ≤ |a.x i - a.x j|
  nn : ∀ i j, 0 ≤ a.f i j
  edge : ∀ i j, a.f i j ≠ 0 →
    a.level i = a.level j + 1 ∧ a.p i j ∈ Set.Icc (a.x i - 1/2) (a.x i + 1/2) ∧
    a.p i j ∈ Set.Icc (a.x j - 1/2) (a.x j + 1/2)
  wt : ∀ i, 1 < a.level i → ∑ j, a.f i j = a.load i
  mom : ∀ i, 1 < a.level i → ∑ j, a.f i j * a.p i j = a.torque i

lemma Good.floating (h : a.Good) (live : ∀ i, 0 < a.level i) : a.Floating :=
  ⟨live,fun i j ne e => h.sep i j ne (live i) e,h.nn,
    fun i j hn => (h.edge i j hn).2,h.wt,h.mom⟩

lemma Floating.at_table (h : a.Floating) {t : ℝ}
    (limit : ∀ i, a.level i = 1 → a.torque i ≤ a.load i * t) :
    (a.move (-t)).Good := by
  constructor
  · intro i j ne _ he
    simpa [Layout.move] using h.sep i j ne he
  · exact h.nn
  · intro i j hn
    obtain ⟨he,⟨li,ri⟩,lj,rj⟩ := h.edge i j hn
    refine ⟨h.full j,he,?_⟩
    simp only [Layout.move, Set.mem_Icc]
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · intro i he
    rw [move_torque,mul_neg,← sub_eq_add_neg]
    exact sub_nonpos.mpr (limit i he)
  · exact h.wt
  · intro i hi
    rw [move_torque]
    simp only [Layout.move,mul_add,sum_add_distrib,← sum_mul,h.wt i hi,h.mom i hi]

lemma Floating.one (h : a.Floating) (i : Fin N) : 1 ≤ a.load i :=
  le_add_of_nonneg_right (sum_nonneg fun j _ => h.nn j i)

lemma Floating.positive (h : a.Floating) (i : Fin N) : 0 < a.load i :=
  zero_lt_one.trans_le (h.one i)

lemma Floating.pivot_mul (h : a.Floating) (i : Fin N) :
    a.load i * a.pivot i = a.torque i := mul_div_cancel₀ _ (h.positive i).ne'

lemma Floating.lower (h : a.Floating) (hi : a.level i = 1) (j : Fin N) : a.f i j = 0 := by
  by_contra hn
  have := (h.edge i j hn).1
  have := h.full j
  omega

lemma Floating.extend (h : a.Floating) {t : ℝ} (hM : 0 < M) (small : N ≤ M)
    (base : ∃! j, a.level j = 1)
    (limit : ∀ i, a.level i = 1 → a.torque i ≤ a.load i * t) (i : Fin N) :
    Wins hM (a.x i - t + (credit M - credit N)) := by
  have hp := Nat.zero_lt_of_lt i.isLt
  have e := (h.at_table limit).wins hp base (i := i) (h.full i)
  simpa only [move,sub_eq_add_neg] using e.pad small

end BlockStack.Layout

namespace BlockStack.Layout

variable {N M K : ℕ} (a : Layout M) (b : Layout N) (k : ℕ) (g p : Fin N → Fin M → ℝ)

/-- Attach an upper assembly to a lower one. Only the new contacts have to
be specified. Both the placement and the old internal forces are retained. -/
noncomputable def join : Layout (M+N) where
  x := Fin.append a.x b.x
  level := Fin.append a.level (fun i => b.level i + k)
  f := Fin.append (fun j => Fin.append (a.f j) (fun _ => 0))
    (fun i => Fin.append (g i) (b.f i))
  p := Fin.append (fun j => Fin.append (a.p j) (fun _ => 0))
    (fun i => Fin.append (p i) (b.p i))

structure Support : Prop where
  high : 0 < k
  live : ∀ i, 0 < a.level i
  short : ∀ i, a.level i ≤ k
  sep : ∀ i j, i ≠ j → a.level i = a.level j → 1 ≤ |a.x i - a.x j|
  nn : ∀ i j, 0 ≤ a.f i j
  edge : ∀ i j, a.f i j ≠ 0 →
    a.level i = a.level j + 1 ∧ a.p i j ∈ Set.Icc (a.x i - 1/2) (a.x i + 1/2) ∧
    a.p i j ∈ Set.Icc (a.x j - 1/2) (a.x j + 1/2)
  wt : ∀ i, 1 < a.level i → ∑ j, a.f i j = a.load i + ∑ j, g j i
  mom : ∀ i, 1 < a.level i → ∑ j, a.f i j * a.p i j = a.torque i + ∑ j, g j i * p j i
  pos : ∀ i j, 0 ≤ g i j
  link : ∀ i j, g i j ≠ 0 →
    b.level i = 1 ∧ a.level j = k ∧ p i j ∈ Set.Icc (b.x i - 1/2) (b.x i + 1/2) ∧
    p i j ∈ Set.Icc (a.x j - 1/2) (a.x j + 1/2)
  pass : ∀ i, b.level i = 1 → ∑ j, g i j = b.load i
  turn : ∀ i, b.level i = 1 → ∑ j, g i j * p i j = b.torque i

lemma join_low (i : Fin M) :
    (a.join b k g p).load (Fin.castAdd N i) = a.load i + ∑ j, g j i ∧
    (a.join b k g p).torque (Fin.castAdd N i) = a.torque i + ∑ j, g j i * p j i := by
  unfold load torque
  rw [Fin.sum_univ_add,Fin.sum_univ_add]
  simp only [join,Fin.append_left,Fin.append_right,add_assoc,and_self]

lemma join_high (i : Fin N) :
    (a.join b k g p).load (Fin.natAdd M i) = b.load i ∧
    (a.join b k g p).torque (Fin.natAdd M i) = b.torque i := by
  unfold load torque
  rw [Fin.sum_univ_add,Fin.sum_univ_add]
  simp only [join,Fin.append_left,Fin.append_right,sum_const_zero,zero_mul,zero_add,and_self]

variable {a : Layout M} {b : Layout N} {k : ℕ} {g p : Fin N → Fin M → ℝ}

lemma Support.off (h : a.Support b k g p) {i : Fin N} (hi : 1 < b.level i) (j : Fin M) :
    g i j = 0 := by
  by_contra hn
  exact hi.ne ((h.link i j hn).1.symm)

lemma Support.floating (h : a.Support b k g p) (u : b.Floating) :
    (a.join b k g p).Floating := by
  constructor
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [join,Fin.append_left,Fin.append_right]
    · exact h.live j
    exact Nat.add_pos_left (u.full j) _
  · intro i j
    refine Fin.addCases (fun s => ?_) (fun s => ?_) i <;>
      refine Fin.addCases (fun t => ?_) (fun t => ?_) j <;>
      simp only [join,Fin.append_left,Fin.append_right] <;> intro ne he
    · exact h.sep s t (fun e => ne (by rw [e])) he
    · have := h.short s; have := u.full t; omega
    · have := h.short t; have := u.full s; omega
    exact u.sep s t (fun e => ne (by rw [e])) (by omega)
  · intro i j
    refine Fin.addCases (fun s => ?_) (fun s => ?_) i <;>
      refine Fin.addCases (fun t => ?_) (fun t => ?_) j <;>
      simp only [join,Fin.append_left,Fin.append_right]
    · exact h.nn s t
    · exact le_rfl
    · exact h.pos s t
    exact u.nn s t
  · intro i j
    refine Fin.addCases (fun s => ?_) (fun s => ?_) i <;>
      refine Fin.addCases (fun t => ?_) (fun t => ?_) j <;>
      simp only [join,Fin.append_left,Fin.append_right] <;> intro hn
    · exact h.edge s t hn
    · exact (hn rfl).elim
    · obtain ⟨hl,hr,hit⟩ := h.link s t hn
      exact ⟨by omega,hit⟩
    obtain ⟨he,hit⟩ := u.edge s t hn
    exact ⟨by omega,hit⟩
  · intro i
    refine Fin.addCases (fun s => ?_) (fun s => ?_) i <;> intro hi
    · rw [(join_low a b k g p s).1,Fin.sum_univ_add]
      simp only [join,Fin.append_left,Fin.append_right,sum_const_zero,add_zero]
      exact h.wt s (by simpa only [join,Fin.append_left] using hi)
    rw [(join_high a b k g p s).1,Fin.sum_univ_add]
    simp only [join,Fin.append_left,Fin.append_right]
    rcases (show 1 ≤ b.level s from u.full s).eq_or_lt with he|ht
    · simp only [u.lower he.symm,sum_const_zero,add_zero,h.pass s he.symm]
    simp only [h.off ht,sum_const_zero,zero_add,u.wt s ht]
  · intro i
    refine Fin.addCases (fun s => ?_) (fun s => ?_) i <;> intro hi
    · rw [(join_low a b k g p s).2,Fin.sum_univ_add]
      simp only [join,Fin.append_left,Fin.append_right,zero_mul,sum_const_zero,add_zero]
      exact h.mom s (by simpa only [join,Fin.append_left] using hi)
    rw [(join_high a b k g p s).2,Fin.sum_univ_add]
    simp only [join,Fin.append_left,Fin.append_right]
    rcases (show 1 ≤ b.level s from u.full s).eq_or_lt with he|ht
    · simp only [u.lower he.symm,zero_mul,sum_const_zero,add_zero,h.turn s he.symm]
    simp only [h.off ht,zero_mul,sum_const_zero,zero_add,u.mom s ht]

lemma Support.extend (h : a.Support b k g p) (u : b.Floating)
    (base : ∃! j, a.level j = 1) {r : ℝ}
    (limit : ∀ j, a.level j = 1 →
      a.torque j + ∑ i, g i j * p i j ≤ (a.load j + ∑ i, g i j)*r)
    (hK : 0 < K) (small : M+N ≤ K) (i : Fin N) :
    Wins hK (b.x i - r + (credit K - credit (M+N))) := by
  have far : ∀ t, 1 < b.level t + k := fun t => by have := h.high; have := u.full t; omega
  have only : ∃! j, (a.join b k g p).level j = 1 := by
    obtain ⟨j,hj,honly⟩ := base
    refine ⟨Fin.castAdd N j,by simp [join,hj],?_⟩
    intro l
    refine Fin.addCases (fun t => ?_) (fun t => ?_) l <;>
      simp only [join,Fin.append_left,Fin.append_right] <;> intro ht
    · rw [honly t ht]
    exact ((far t).ne ht.symm).elim
  have lim : ∀ j, (a.join b k g p).level j = 1 →
      (a.join b k g p).torque j ≤ (a.join b k g p).load j * r := by
    intro j
    refine Fin.addCases (fun t => ?_) (fun t => ?_) j <;> intro ht
    · rw [(join_low a b k g p t).1,(join_low a b k g p t).2]
      exact limit t (by simpa only [join,Fin.append_left] using ht)
    simp only [join,Fin.append_right] at ht
    exact ((far t).ne ht.symm).elim
  simpa only [join,Fin.append_right] using
    (h.floating u).extend hK small only lim (Fin.natAdd M i)

end BlockStack.Layout

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {k : ℕ}

/-- The number of blocks remaining at a given cut, including the row at the cut. -/
def stock (a : Layout N) (k : ℕ) : ℕ := (univ.filter fun j => k ≤ a.level j).card

lemma stock_succ (a : Layout N) (k : ℕ) :
    a.stock (k+1) = (univ.filter fun j => k < a.level j).card := rfl

lemma Good.row_load (h : a.Good) (hk : 0 < k) :
    (∑ j, if a.level j = k then a.load j else 0) = (a.stock k : ℝ) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact h.mass_at m

end BlockStack.Layout

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j b : Fin N}

lemma Floating.interior (h : a.Floating) (i : Fin N) :
    a.x i - 1/2 < a.pivot i ∧ a.pivot i < a.x i + 1/2 := by
  constructor
  · apply (lt_div_iff₀ (h.positive i)).mpr
    unfold load torque
    rw [mul_add,mul_one,mul_sum]
    refine add_lt_add_of_lt_of_le (by linarith) (sum_le_sum fun k _ => ?_)
    by_cases hz : a.f k i = 0
    · simp [hz]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (h.edge k i hz).2.2.1 (h.nn k i)
  apply (div_lt_iff₀ (h.positive i)).mpr
  unfold load torque
  rw [mul_add,mul_one,mul_sum]
  refine add_lt_add_of_lt_of_le (by linarith) (sum_le_sum fun k _ => ?_)
  by_cases hz : a.f k i = 0
  · simp [hz]
  rw [mul_comm (a.x i + 1/2)]
  exact mul_le_mul_of_nonneg_left (h.edge k i hz).2.2.2 (h.nn k i)

end BlockStack.Layout

namespace BlockStack

/-- An exact integer description of a finite stack. The unit length is twice
half and the block weight is mass. Coordinates are measured from a common
origin strictly to the left of the construction. -/
structure Grid where
  n : ℕ
  half : ℕ
  mass : ℕ
  edge : ℕ
  x : ℕ → ℕ
  level : ℕ → ℕ
  f : ℕ → ℕ → ℕ
  p : ℕ → ℕ → ℕ

namespace Grid

def prefixSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => prefixSum f n + f n

def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => allBelow f n && f n

lemma sum_eq (f : ℕ → ℕ) (n : ℕ) :
    (prefixSum f n : ℝ) = ∑ i : Fin n, (f i.val : ℝ) := by
  rw [← Finset.sum_range (fun j => (f j:ℝ))]
  induction n with
  | zero => simp [prefixSum]
  | succ n ih => rw [prefixSum,Nat.cast_add,ih,sum_range_succ]

lemma all_get {f : ℕ → Bool} {n : ℕ} (h : allBelow f n = true) (i : Fin n) : f i.val = true := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [allBelow,Bool.and_eq_true] at h
    rcases (Nat.lt_succ_iff.mp i.isLt).eq_or_lt with he|ht
    · exact he.symm ▸ h.2
    exact ih h.1 ⟨i.val,ht⟩

variable (c : Grid)

def weight (i : ℕ) : ℕ := c.mass + prefixSum (fun j => c.f j i) c.n
def moment (i : ℕ) : ℕ := c.mass*c.x i + prefixSum (fun j => c.f j i*c.p j i) c.n

def localCheck (i : ℕ) : Bool := decide (
  0 < c.level i ∧ (c.level i = 1 ↔ i = 0) ∧
  (c.level i = 1 → c.moment i ≤ c.edge*c.weight i) ∧
  (1 < c.level i → prefixSum (c.f i) c.n = c.weight i ∧
    prefixSum (fun j => c.f i j*c.p i j) c.n = c.moment i))

def pairCheck (i j : ℕ) : Bool := decide (
  (i ≠ j → c.level i = c.level j →
    c.x i + 2*c.half ≤ c.x j ∨ c.x j + 2*c.half ≤ c.x i) ∧
  (c.f i j ≠ 0 → c.level i = c.level j + 1 ∧
    c.x i ≤ c.p i j+c.half ∧ c.p i j ≤ c.x i+c.half ∧
    c.x j ≤ c.p i j+c.half ∧ c.p i j ≤ c.x j+c.half))

def test : Bool :=
  decide (0 < c.half ∧ 0 < c.mass) &&
    allBelow (fun i => c.localCheck i && allBelow (c.pairCheck i) c.n) c.n

noncomputable def scale : ℝ := 2*(c.half:ℝ)

noncomputable def layout : Layout c.n where
  x i := (c.x i.val:ℝ) / c.scale
  level i := c.level i.val
  f i j := (c.f i.val j.val:ℝ) / (c.mass:ℝ)
  p i j := (c.p i.val j.val:ℝ) / c.scale

variable {c : Grid}

lemma scales (h : c.test = true) : 0 < c.scale ∧ (0:ℝ) < c.mass := by
  have t := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  unfold scale
  exact ⟨mul_pos (by norm_num) (Nat.cast_pos.mpr t.1),Nat.cast_pos.mpr t.2⟩

lemma local_data (h : c.test = true) (i : Fin c.n) :
    0 < c.level i.val ∧ (c.level i.val = 1 ↔ i.val = 0) ∧
    (c.level i.val = 1 → c.moment i.val ≤ c.edge*c.weight i.val) ∧
    (1 < c.level i.val → prefixSum (c.f i.val) c.n = c.weight i.val ∧
      prefixSum (fun j => c.f i.val j*c.p i.val j) c.n = c.moment i.val) := by
  exact of_decide_eq_true
    (Bool.and_eq_true_iff.mp (all_get ((Bool.and_eq_true_iff.mp h).2) i)).1

lemma pair_data (h : c.test = true) (i j : Fin c.n) :
    (i.val ≠ j.val → c.level i.val = c.level j.val →
      c.x i.val + 2*c.half ≤ c.x j.val ∨ c.x j.val + 2*c.half ≤ c.x i.val) ∧
    (c.f i.val j.val ≠ 0 → c.level i.val = c.level j.val + 1 ∧
      c.x i.val ≤ c.p i.val j.val+c.half ∧ c.p i.val j.val ≤ c.x i.val+c.half ∧
      c.x j.val ≤ c.p i.val j.val+c.half ∧ c.p i.val j.val ≤ c.x j.val+c.half) := by
  exact of_decide_eq_true (all_get
    (Bool.and_eq_true_iff.mp (all_get ((Bool.and_eq_true_iff.mp h).2) i)).2 j)

lemma grid_hit (h : c.test = true) {x p : ℕ} (lo : x ≤ p+c.half) (hi : p ≤ x+c.half) :
    (p:ℝ)/c.scale ∈ Set.Icc ((x:ℝ)/c.scale-1/2) ((x:ℝ)/c.scale+1/2) := by
  have l : (x:ℝ) ≤ p+(c.half:ℝ) := by exact_mod_cast lo
  have r : (p:ℝ) ≤ x+(c.half:ℝ) := by exact_mod_cast hi
  have hp := (scales h).1
  constructor <;> field_simp <;> unfold scale <;> linarith

lemma grid_clear (h : c.test = true) {x y : ℕ} (e : x+2*c.half ≤ y ∨ y+2*c.half ≤ x) :
    1 ≤ |(x:ℝ)/c.scale - (y:ℝ)/c.scale| := by
  have hc : (x:ℝ)+c.scale ≤ y ∨ (y:ℝ)+c.scale ≤ x := by unfold scale; exact_mod_cast e
  have hp := (scales h).1
  rw [le_abs]
  rcases hc with le|le
  · right; field_simp; linarith
  left; field_simp; linarith

end Grid
end BlockStack

namespace BlockStack.Grid

variable {c : Grid}

lemma weight_eq (h : c.test = true) (i : Fin c.n) :
    (c.weight i.val:ℝ) = (c.mass:ℝ) * c.layout.load i := by
  have hm := (scales h).2
  rw [weight,Nat.cast_add,sum_eq,Layout.load,mul_add,mul_one,mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  exact (mul_div_cancel₀ _ hm.ne').symm

lemma moment_eq (h : c.test = true) (i : Fin c.n) :
    (c.moment i.val:ℝ) = (c.mass:ℝ) * c.scale * c.layout.torque i := by
  obtain ⟨hl,hm⟩ := scales h
  rw [moment,Nat.cast_add,Nat.cast_mul,sum_eq,Layout.torque,mul_add,mul_sum]
  congr 1
  · simp only [layout]
    field_simp
  apply sum_congr rfl
  intro j _
  simp only [layout,Nat.cast_mul]
  field_simp

lemma floating (h : c.test = true) : c.layout.Floating := by
  obtain ⟨hl,hm⟩ := scales h
  constructor
  · exact fun i => (local_data h i).1
  · intro i j ne e
    exact grid_clear h ((pair_data h i j).1 (fun hij => ne (Fin.ext hij)) e)
  · exact fun i j => div_nonneg (Nat.cast_nonneg _) hm.le
  · intro i j hn
    have ne : c.f i.val j.val ≠ 0 := by
      intro ez
      apply hn
      simp only [layout,ez,Nat.cast_zero,zero_div]
    obtain ⟨he,l,r,l',r'⟩ := (pair_data h i j).2 ne
    exact ⟨he,grid_hit h l r,grid_hit h l' r'⟩
  · intro i hi
    have e := congrArg Nat.cast (α := ℕ) (β := ℝ) (((local_data h i).2.2.2 hi).1)
    rw [sum_eq,weight_eq h i] at e
    apply mul_left_cancel₀ hm.ne'
    rw [mul_sum,← e]
    apply sum_congr rfl
    intro j _
    exact mul_div_cancel₀ _ hm.ne'
  · intro i hi
    have e := congrArg Nat.cast (α := ℕ) (β := ℝ) (((local_data h i).2.2.2 hi).2)
    rw [sum_eq,moment_eq h i] at e
    apply mul_left_cancel₀ (mul_pos hm hl).ne'
    rw [mul_sum,← e]
    apply sum_congr rfl
    intro j _
    simp only [layout,Nat.cast_mul]
    field_simp

lemma table (h : c.test = true) (i : Fin c.n) (hi : c.layout.level i = 1) :
    c.layout.torque i ≤ c.layout.load i * ((c.edge:ℝ) / c.scale) := by
  have e : (c.moment i.val:ℝ) ≤ (c.edge:ℝ) * (c.weight i.val:ℝ) := by
    exact_mod_cast (local_data h i).2.2.1 hi
  rw [moment_eq h i,weight_eq h i] at e
  obtain ⟨hl,hm⟩ := scales h
  field_simp
  apply le_of_mul_le_mul_left _ hm
  linarith

lemma win (h : c.test = true) (hn : 0 < c.n) (i : Fin c.n) :
    Wins hn ((c.x i.val:ℝ) / c.scale - (c.edge:ℝ) / c.scale) := by
  have b : ∃! j, c.layout.level j = 1 := by
    exact ⟨⟨0,hn⟩,(local_data h ⟨0,hn⟩).2.1.mpr rfl,
      fun j hj => Fin.ext ((local_data h j).2.1.mp hj)⟩
  have p := (floating h).extend hn le_rfl b (table h) i
  rw [sub_self,add_zero] at p
  exact p

end BlockStack.Grid

namespace BlockStack.Grid

def validAt (c : Grid) (i : ℕ) : Bool :=
  c.localCheck i && allBelow (c.pairCheck i) c.n

lemma add_test {f : ℕ → Bool} {m n : ℕ}
    (h : allBelow f m = true) (t : allBelow (fun i => f (m+i)) n = true) :
    allBelow f (m+n) = true := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [allBelow,Bool.and_eq_true] at t
    rw [Nat.add_succ,allBelow,Bool.and_eq_true]
    exact ⟨ih t.1,t.2⟩

lemma test_of {c : Grid} (e : 0 < c.half ∧ 0 < c.mass)
    (test : allBelow c.validAt c.n = true) : c.test = true :=
  Bool.and_eq_true_iff.mpr ⟨decide_eq_true e,test⟩

end BlockStack.Grid

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j b u : Fin N} {c : ℝ} {t : ℕ}

/-- One unit goes in at v t and exits at v 1. -/
noncomputable def pulse (t : ℕ) (v : ℕ → Fin N) (i j : Fin N) : ℝ :=
  ∑ k ∈ range (t-1), if i = v (k+2) then (if j = v (k+1) then 1 else 0) else 0

lemma pulse_nn (t : ℕ) (v : ℕ → Fin N) (i j : Fin N) : 0 ≤ pulse t v i j := by
  apply sum_nonneg
  intro k _
  split_ifs <;> norm_num

lemma pulse_eq (ht : 1 < t) (v : ℕ → Fin N) (i : Fin N) :
    (∑ j, pulse t v i j) - ∑ j, pulse t v j i =
      (if i = v t then 1 else 0) - (if i = v 1 then 1 else 0) := by
  let f (k : ℕ) : ℝ := if i = v (k+1) then 1 else 0
  have up : ∑ j, pulse t v i j = ∑ k ∈ range (t-1), f (k+1) := by
    unfold pulse
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    by_cases e : i = v (k+2) <;> simp [e,f]
  have low : ∑ j, pulse t v j i = ∑ k ∈ range (t-1), f k := by
    unfold pulse
    rw [sum_comm]
    simp [f]
  rw [up,low,← sum_sub_distrib,sum_range_sub]
  dsimp only [f]
  rw [show t-1+1 = t by omega]

lemma pulse_edge {v : ℕ → Fin N}
    (line : ∀ k, 0 < k → k ≤ t →
      a.level (v k) = k ∧ c ∈ Set.Icc (a.x (v k) - 1/2) (a.x (v k) + 1/2))
    (nz : pulse t v i j ≠ 0) :
    0 < a.level j ∧ a.level i = a.level j + 1 ∧
      c ∈ Set.Icc (a.x i - 1/2) (a.x i + 1/2) ∧ c ∈ Set.Icc (a.x j - 1/2) (a.x j + 1/2) := by
  by_contra hn
  apply nz
  apply sum_eq_zero
  intro k hk
  have lt := mem_range.mp hk
  by_cases hi : i = v (k+2)
  · by_cases hj : j = v (k+1)
    · subst i; subst j
      obtain ⟨hl,hm⟩ := line (k+2) (by omega) (by omega)
      obtain ⟨hl',hm'⟩ := line (k+1) (by omega) (by omega)
      exact (hn ⟨by omega,by omega,hm,hm'⟩).elim
    simp [hj]
  simp [hi]

/-- Add a second force system, here all of its forces on the line c, taking
the barycentre where the same two blocks were already in contact. -/
noncomputable def mix (a : Layout N) (g : Fin N → Fin N → ℝ) (c : ℝ) : Layout N where
  x := a.x
  level := a.level
  f i j := a.f i j + g i j
  p i j := (a.f i j*a.p i j + g i j*c)/(a.f i j + g i j)

variable {g : Fin N → Fin N → ℝ}

lemma blend_mem {w u p q l r : ℝ} (hw : 0 ≤ w) (hu : 0 ≤ u) (nz : w+u ≠ 0)
    (hp : w ≠ 0 → p ∈ Set.Icc l r) (hq : u ≠ 0 → q ∈ Set.Icc l r) :
    (w*p + u*q)/(w+u) ∈ Set.Icc l r := by
  have pos := lt_of_le_of_ne (add_nonneg hw hu) nz.symm
  have one : l*w ≤ w*p ∧ w*p ≤ r*w := by
    by_cases e : w = 0
    · simp [e]
    rw [mul_comm l, mul_comm r]
    exact ⟨mul_le_mul_of_nonneg_left (hp e).1 hw,mul_le_mul_of_nonneg_left (hp e).2 hw⟩
  have two : l*u ≤ u*q ∧ u*q ≤ r*u := by
    by_cases e : u = 0
    · simp [e]
    rw [mul_comm l, mul_comm r]
    exact ⟨mul_le_mul_of_nonneg_left (hq e).1 hu,mul_le_mul_of_nonneg_left (hq e).2 hu⟩
  exact ⟨(le_div_iff₀ pos).mpr (by linarith),(div_le_iff₀ pos).mpr (by linarith)⟩

lemma mix_mom (nn : ∀ i j, 0 ≤ a.f i j) (ng : ∀ i j, 0 ≤ g i j) (c : ℝ)
    (i j : Fin N) : (a.mix g c).f i j * (a.mix g c).p i j = a.f i j*a.p i j + g i j*c := by
  dsimp only [mix]
  by_cases e : a.f i j + g i j = 0
  · have h1 : a.f i j = 0 := by linarith [nn i j,ng i j]
    have h2 : g i j = 0 := by linarith
    simp [h1,h2]
  exact mul_div_cancel₀ _ e

lemma mix_in (nn : ∀ i j, 0 ≤ a.f i j) (ng : ∀ i j, 0 ≤ g i j) (c : ℝ)
    (i : Fin N) : (a.mix g c).torque i = a.torque i + (∑ j, g j i)*c := by
  simp only [torque,mix_mom nn ng,sum_add_distrib,← sum_mul,add_assoc]
  rfl

end BlockStack.Layout

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j : Fin N} {c : ℝ} {g : Fin N → Fin N → ℝ}

lemma mix_edge (nn : ∀ i j, 0 ≤ a.f i j) (ng : ∀ i j, 0 ≤ g i j)
    (old : a.f i j ≠ 0 → 0 < a.level j ∧ a.level i = a.level j + 1 ∧
      a.p i j ∈ Set.Icc (a.x i - 1/2) (a.x i + 1/2) ∧
      a.p i j ∈ Set.Icc (a.x j - 1/2) (a.x j + 1/2))
    (fresh : g i j ≠ 0 → 0 < a.level j ∧ a.level i = a.level j + 1 ∧
      c ∈ Set.Icc (a.x i - 1/2) (a.x i + 1/2) ∧ c ∈ Set.Icc (a.x j - 1/2) (a.x j + 1/2))
    (nz : (a.mix g c).f i j ≠ 0) :
    0 < a.level j ∧ a.level i = a.level j + 1 ∧
    (a.mix g c).p i j ∈ Set.Icc (a.x i - 1/2) (a.x i + 1/2) ∧
    (a.mix g c).p i j ∈ Set.Icc (a.x j - 1/2) (a.x j + 1/2) := by
  have e : 0 < a.level j ∧ a.level i = a.level j + 1 := by
    by_cases h : a.f i j = 0
    · have h' : g i j ≠ 0 := by simpa [mix,h] using nz
      exact ⟨(fresh h').1,(fresh h').2.1⟩
    exact ⟨(old h).1,(old h).2.1⟩
  exact ⟨e.1,e.2,
    blend_mem (nn i j) (ng i j) nz (fun z => (old z).2.2.1) (fun z => (fresh z).2.2.1),
    blend_mem (nn i j) (ng i j) nz (fun z => (old z).2.2.2) (fun z => (fresh z).2.2.2)⟩

end BlockStack.Layout

namespace BlockStack

variable {N M K : ℕ} {a : Layout N} {i j : Fin N} {hN : 0 < N} {x r : ℝ}

lemma Layout.Floating.moved (h : a.Floating) (d : ℝ) : (a.move d).Floating := by
  constructor
  · exact h.full
  · intro i j ne e
    simpa [Layout.move] using h.sep i j ne e
  · exact h.nn
  · intro i j hn
    obtain ⟨he,⟨li,ri⟩,lj,rj⟩ := h.edge i j hn
    refine ⟨he,?_⟩
    simp only [Layout.move, Set.mem_Icc]
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · exact h.wt
  · intro i hi
    rw [move_torque]
    simp only [Layout.move, mul_add, sum_add_distrib, ← sum_mul, h.wt i hi,h.mom i hi]

lemma Layout.Good.base_mass (h : a.Good) (live : ∀ i, 0 < a.level i)
    (sole : ∀ j, a.level j = 1 ↔ j = i) : a.load i = (N:ℝ) := by
  have full : a.stock 1 = N := by
    unfold stock
    rw [filter_true_of_mem (fun j _ => show 1 ≤ a.level j from live j),card_univ,Fintype.card_fin]
  simpa [sole,full] using h.row_load (by decide : 0 < (1:ℕ))

lemma Wins.point (h : Wins hN x) (t : ℝ) :
    ∃ (b : Layout N) (i j : Fin N), b.Floating ∧
      (∀ k, b.level k = 1 ↔ k = j) ∧ x+t ≤ b.x i ∧ b.load j = (N:ℝ) ∧
      b.torque j = (N:ℝ)*t ∧ t ∈ Set.Icc (b.x j-1/2) (b.x j+1/2) := by
  obtain ⟨s,hs,base,le⟩ := h
  obtain ⟨a,ha,hx,hl⟩ := of_balanced hs
  obtain ⟨j,hj,hu⟩ := base
  obtain ⟨i,_,hm⟩ := exists_max_image univ a.x ⟨⟨0,hN⟩,mem_univ _⟩
  have high : x ≤ a.x i := by
    have e : overhang hN s ≤ a.x i + 1/2 := by
      unfold overhang
      apply Finset.sup'_le
      intro k hk
      rw [← hx]
      exact add_le_add (hm k hk) le_rfl
    linarith
  have sole : ∀ k, a.level k = 1 ↔ k = j := by
    intro k
    rw [hl]
    exact ⟨hu k, fun e => e.symm ▸ hj⟩
  have live : ∀ k, 0 < a.level k := fun k => by rw [hl]; exact (hs.1.1 k).1
  have f := ha.floating live
  have neg : a.pivot j ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (ha.floor j ((sole j).mpr rfl)) (ha.pos j).le
  have wt := ha.base_mass live sole
  refine ⟨a.move (t-a.pivot j),i,j,f.moved _,sole,?_,wt,?_,?_⟩
  · simp only [Layout.move]; linarith
  · rw [Layout.move_torque,← f.pivot_mul,wt]; ring
  simp only [Layout.move, Set.mem_Icc]
  constructor <;> linarith [(f.interior j).1,(f.interior j).2]

namespace Layout

/-- Conditions for supporting a point load at the designated top block. -/
structure Carry (a : Layout N) (u : Fin N) (t w A : ℝ) : Prop where
  tall : 1 < a.level u
  hit : t ∈ Set.Icc (a.x u-1/2) (a.x u+1/2)
  live : ∀ i, 0 < a.level i
  short : ∀ i, a.level i ≤ a.level u
  sep : ∀ i j, i ≠ j → a.level i = a.level j → 1 ≤ |a.x i - a.x j|
  nn : ∀ i j, 0 ≤ a.f i j
  edge : ∀ i j, a.f i j ≠ 0 → a.level i = a.level j + 1 ∧
    a.p i j ∈ Set.Icc (a.x i-1/2) (a.x i+1/2) ∧ a.p i j ∈ Set.Icc (a.x j-1/2) (a.x j+1/2)
  wt : ∀ i, 1 < a.level i → ∑ j, a.f i j = a.load i + (if i = u then w else 0)
  mom : ∀ i, 1 < a.level i → ∑ j, a.f i j*a.p i j = a.torque i + (if i = u then w else 0)*t
  base : ∃! i, a.level i = 1
  bottom : ∀ i, a.level i = 1 → a.load i = N+w ∧ a.torque i + A ≤ (N+w)*t

variable {u : Fin N} {t A : ℝ}

lemma Carry.win (hc : a.Carry u t (M:ℝ) A) {hM : 0 < M}
    (h : Wins hM x) (hK : 0 < K) (size : N+M = K) :
    Wins hK (x + A/(K:ℝ)) := by
  subst K
  obtain ⟨b,i,j,hb,sole,reach,wt,mom,hit⟩ := h.point t
  let g (l : Fin M) (k : Fin N) := if l = j then (if k = u then (M:ℝ) else 0) else 0
  let p (_ : Fin M) (_ : Fin N) := t
  have good : a.Support b (a.level u) g p := by
    refine ⟨by have := hc.tall; omega,hc.live,hc.short,hc.sep,hc.nn,hc.edge,?_,?_,?_,?_,?_,?_⟩
    · intro k hk
      simp [hc.wt k hk,g]
    · intro k hk
      simp [hc.mom k hk,g,p,ite_mul]
    · intro l k
      dsimp only [g]; split_ifs <;> positivity
    · intro l k hn
      have z : l = j := by by_contra e; simp [g,e] at hn
      have y : k = u := by by_contra e; simp [g,e] at hn
      subst l; subst k
      exact ⟨(sole j).mpr rfl,rfl,hit,hc.hit⟩
    · intro l hl
      rw [(sole l).mp hl]
      simp [g,wt]
    intro l hl
    rw [(sole l).mp hl]
    simp [g,p,mom,ite_mul]
  have pos : 0 < (N:ℝ)+M := by exact_mod_cast hK
  have lim : ∀ k, a.level k = 1 →
      a.torque k + ∑ l, g l k * p l k ≤ (a.load k + ∑ l, g l k)*(t-A/((N:ℝ)+M)) := by
    intro k hk
    have ne : k ≠ u := fun e => hc.tall.ne (by rw [← e,hk])
    obtain ⟨hw,hm⟩ := hc.bottom k hk
    simp only [g,p,if_neg ne,ite_self,zero_mul,sum_const_zero,add_zero,hw,mul_sub,
      mul_div_cancel₀ _ pos.ne']
    linarith
  apply (good.extend hb hc.base lim hK le_rfl i).mono
  rw [Nat.cast_add,sub_self,add_zero]
  linarith

end Layout
end BlockStack

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {u : Fin N} {t w W A : ℝ}

/-- The additional load travels straight down. Its horizontal moment
relative to the load point is zero at every level. -/
lemma Carry.increase (h : a.Carry u t w A) (le : w ≤ W)
    (line : ∀ k, 0 < k → k ≤ a.level u →
      ∃ j, a.level j = k ∧ t ∈ Set.Icc (a.x j-1/2) (a.x j+1/2)) :
    ∃ b : Layout N, b.Carry u t W A := by
  let m := a.level u
  have ht : 1 < m := h.tall
  have sel : ∀ k : ℕ, ∃ j, (k = m → j = u) ∧ (0 < k → k ≤ m →
      a.level j = k ∧ t ∈ Set.Icc (a.x j-1/2) (a.x j+1/2)) := by
    intro k
    by_cases e : k = m
    · subst k
      exact ⟨u,fun _ => rfl,fun _ _ => ⟨rfl,h.hit⟩⟩
    by_cases p : 0 < k ∧ k ≤ m
    · obtain ⟨j,hj⟩ := line k p.1 p.2
      exact ⟨j,fun eq => (e eq).elim,fun _ _ => hj⟩
    exact ⟨u,fun _ => rfl,fun e f => (p ⟨e,f⟩).elim⟩
  choose v top path using sel
  let g (i j : Fin N) := (W-w)*pulse m v i j
  have ng : ∀ i j, 0 ≤ g i j := fun i j => mul_nonneg (sub_nonneg.mpr le) (pulse_nn _ _ _ _)
  have eg : ∀ i j, g i j ≠ 0 → 0 < a.level j ∧ a.level i = a.level j + 1 ∧
      t ∈ Set.Icc (a.x i-1/2) (a.x i+1/2) ∧ t ∈ Set.Icc (a.x j-1/2) (a.x j+1/2) :=
    fun _ _ nz => pulse_edge path (right_ne_zero_of_mul nz)
  have diff : ∀ i, (∑ j, g i j) - ∑ j, g j i =
      (W-w)*((if i = u then 1 else 0) - (if i = v 1 then 1 else 0)) := by
    intro i
    simp only [g,← mul_sum,← mul_sub,pulse_eq ht,top m rfl]
  have low := (path 1 (by decide) ht.le).1
  have up : ∀ i, 1 < a.level i → (∑ j, g i j) =
      (∑ j, g j i) + (if i = u then W else 0) - (if i = u then w else 0) := by
    intro i hi
    have ne : i ≠ v 1 := fun e => hi.ne (by rw [e,low])
    have e := diff i
    rw [if_neg ne] at e
    by_cases eq : i = u <;> simp [eq] at e ⊢ <;> linarith
  have mass : ∀ i, (a.mix g t).load i = a.load i + ∑ j, g j i := by
    intro i; simp [load,mix,sum_add_distrib,add_assoc]
  refine ⟨a.mix g t,h.tall,h.hit,h.live,h.short,h.sep,
    fun i j => add_nonneg (h.nn i j) (ng i j),?_,?_,?_,h.base,?_⟩
  · intro i j nz
    exact (mix_edge h.nn ng (fun hn => ⟨h.live j,h.edge i j hn⟩) (eg i j) nz).2
  · intro i hi
    change 1 < a.level i at hi
    rw [mass]
    change ∑ j, (a.f i j + g i j) = _
    rw [sum_add_distrib,h.wt i hi,up i hi]
    ring
  · intro i hi
    change 1 < a.level i at hi
    rw [mix_in h.nn ng]
    simp only [mix_mom h.nn ng,sum_add_distrib,← sum_mul,h.mom i hi,up i hi]
    ring
  intro i hi
  change a.level i = 1 at hi
  have eq := h.base.unique hi low
  have ne : i ≠ u := fun e => h.tall.ne (by rw [← e,hi])
  have out : ∑ j, g i j = 0 := by
    apply sum_eq_zero
    intro j _
    by_contra hn
    obtain ⟨p,q,_⟩ := eg i j hn
    omega
  have e := diff i
  rw [out,if_neg ne,if_pos eq] at e
  have back : ∑ j, g j i = W-w := by linarith
  obtain ⟨hw,hm⟩ := h.bottom i hi
  rw [mass,mix_in h.nn ng,hw,back]
  constructor <;> linarith

end BlockStack.Layout

namespace BlockStack
namespace Grid

variable {c : Grid}

lemma scaled_grid_hit (h : 0 < c.scale ∧ (0:ℝ) < c.mass) {x p : ℕ} (lo : x ≤ p+c.half) (hi : p ≤ x+c.half) :
    (p:ℝ)/c.scale ∈ Set.Icc ((x:ℝ)/c.scale-1/2) ((x:ℝ)/c.scale+1/2) := by
  have l : (x:ℝ) ≤ p+(c.half:ℝ) := by exact_mod_cast lo
  have r : (p:ℝ) ≤ x+(c.half:ℝ) := by exact_mod_cast hi
  have hp := h.1
  constructor <;> field_simp <;> unfold scale <;> linarith

lemma scaled_grid_clear (h : 0 < c.scale ∧ (0:ℝ) < c.mass) {x y : ℕ} (e : x+2*c.half ≤ y ∨ y+2*c.half ≤ x) :
    1 ≤ |(x:ℝ)/c.scale - (y:ℝ)/c.scale| := by
  have hc : (x:ℝ)+c.scale ≤ y ∨ (y:ℝ)+c.scale ≤ x := by unfold scale; exact_mod_cast e
  have hp := h.1
  rw [le_abs]
  rcases hc with le|le
  · right; field_simp; linarith
  left; field_simp; linarith

lemma scaled_weight_eq (h : 0 < c.scale ∧ (0:ℝ) < c.mass) (i : Fin c.n) :
    (c.weight i.val:ℝ) = (c.mass:ℝ) * c.layout.load i := by
  have hm := h.2
  rw [weight,Nat.cast_add,sum_eq,Layout.load,mul_add,mul_one,mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  exact (mul_div_cancel₀ _ hm.ne').symm

lemma scaled_moment_eq (h : 0 < c.scale ∧ (0:ℝ) < c.mass) (i : Fin c.n) :
    (c.moment i.val:ℝ) = (c.mass:ℝ) * c.scale * c.layout.torque i := by
  obtain ⟨hl,hm⟩ := h
  rw [moment,Nat.cast_add,Nat.cast_mul,sum_eq,Layout.torque,mul_add,mul_sum]
  congr 1
  · simp only [layout]
    field_simp
  apply sum_congr rfl
  intro j _
  simp only [layout,Nat.cast_mul]
  field_simp

end Grid

/-- An integer fixture for a load that may be increased without limit.
The top block and one block along the vertical line in each row are marked. -/
structure Board where
  grid : Grid
  top : ℕ
  start : ℕ
  saving : ℕ
  along : ℕ → ℕ

namespace Board
open Grid

variable (b : Board) (c : Grid)

def extra (i : ℕ) : ℕ := if i = b.top then b.start else 0

def checkBlock (i : ℕ) : Bool := decide (
  0 < c.level i ∧ c.level i ≤ c.level b.top ∧ (c.level i = 1 ↔ i = 0) ∧
  (c.level i = 1 → c.weight i = c.mass*(c.n+b.start) ∧
    c.moment i+c.mass*b.saving ≤ c.edge*c.weight i) ∧
  (1 < c.level i → prefixSum (c.f i) c.n = c.weight i + c.mass*b.extra i ∧
    prefixSum (fun j => c.f i j*c.p i j) c.n = c.moment i + c.mass*b.extra i*c.edge))

def checkPath (k : ℕ) : Bool := decide (
  b.along k < c.n ∧ c.level (b.along k) = k+1 ∧ c.x (b.along k) ≤ c.edge+c.half ∧
    c.edge ≤ c.x (b.along k)+c.half)

def cert (b : Board) (c : Grid) : Bool :=
  (decide (b.top < c.n ∧ 1 < c.level b.top ∧ 0 < c.half ∧ 0 < c.mass ∧
      c.x b.top ≤ c.edge+c.half ∧ c.edge ≤ c.x b.top+c.half) &&
    allBelow (b.checkPath c) (c.level b.top)) &&
    allBelow (fun i => b.checkBlock c i && allBelow (c.pairCheck i) c.n) c.n

variable {b : Board} {c : Grid}

lemma data (h : b.cert c = true) :
    b.top < c.n ∧ 1 < c.level b.top ∧ 0 < c.half ∧ 0 < c.mass ∧
    c.x b.top ≤ c.edge+c.half ∧ c.edge ≤ c.x b.top+c.half :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

lemma units (h : b.cert c = true) : 0 < c.scale ∧ (0:ℝ) < c.mass :=
  ⟨mul_pos (by norm_num) (Nat.cast_pos.mpr (data h).2.2.1),
    Nat.cast_pos.mpr (data h).2.2.2.1⟩

lemma block (h : b.cert c = true) (i : Fin c.n) :
    0 < c.level i.val ∧ c.level i.val ≤ c.level b.top ∧ (c.level i.val = 1 ↔ i.val = 0) ∧
    (c.level i.val = 1 → c.weight i.val = c.mass*(c.n+b.start) ∧
      c.moment i.val+c.mass*b.saving ≤ c.edge*c.weight i.val) ∧
    (1 < c.level i.val → prefixSum (c.f i.val) c.n = c.weight i.val + c.mass*b.extra i.val ∧
      prefixSum (fun j => c.f i.val j*c.p i.val j) c.n =
        c.moment i.val + c.mass*b.extra i.val*c.edge) :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (all_get ((Bool.and_eq_true_iff.mp h).2) i)).1

lemma pair_data (h : b.cert c = true) (i j : Fin c.n) :
    (i.val ≠ j.val → c.level i.val = c.level j.val →
      c.x i.val + 2*c.half ≤ c.x j.val ∨ c.x j.val + 2*c.half ≤ c.x i.val) ∧
    (c.f i.val j.val ≠ 0 → c.level i.val = c.level j.val + 1 ∧
      c.x i.val ≤ c.p i.val j.val+c.half ∧ c.p i.val j.val ≤ c.x i.val+c.half ∧
      c.x j.val ≤ c.p i.val j.val+c.half ∧ c.p i.val j.val ≤ c.x j.val+c.half) := by
  exact of_decide_eq_true (all_get
    (Bool.and_eq_true_iff.mp (all_get ((Bool.and_eq_true_iff.mp h).2) i)).2 j)

lemma line (h : b.cert c = true) (k : ℕ) (pos : 0 < k) (le : k ≤ c.level b.top) :
    ∃ j, c.layout.level j = k ∧ (c.edge:ℝ)/c.scale ∈
      Set.Icc (c.layout.x j-1/2) (c.layout.x j+1/2) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have e := all_get (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
    (⟨n,by omega⟩ : Fin (c.level b.top))
  have p := of_decide_eq_true e
  exact ⟨⟨b.along n,p.1⟩,p.2.1,scaled_grid_hit (units h) p.2.2.1 p.2.2.2⟩

end Board
end BlockStack

namespace BlockStack.Board
open Grid

variable {b : Board} {c : Grid}

lemma carry (h : b.cert c = true) :
    c.layout.Carry ⟨b.top,(data h).1⟩ ((c.edge:ℝ)/c.scale)
      b.start ((b.saving:ℝ)/c.scale) := by
  obtain ⟨top,tall,_,_,lo,hi⟩ := data h
  obtain ⟨hl,hm⟩ := units h
  let u : Fin c.n := ⟨b.top,top⟩
  have ex : ∀ i : Fin c.n, (b.extra i.val:ℝ) = if i = u then (b.start:ℝ) else 0 := by
    intro i
    simp [extra,u,Fin.ext_iff]
  refine ⟨tall,scaled_grid_hit (units h) lo hi,fun i => (block h i).1,
    fun i => (block h i).2.1,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j ne e
    exact scaled_grid_clear (units h) ((pair_data h i j).1 (fun hij => ne (Fin.ext hij)) e)
  · exact fun i j => div_nonneg (Nat.cast_nonneg _) hm.le
  · intro i j hn
    have ne : c.f i.val j.val ≠ 0 := by
      intro ez
      apply hn
      simp only [layout,ez,Nat.cast_zero,zero_div]
    obtain ⟨he,l,r,l',r'⟩ := (pair_data h i j).2 ne
    exact ⟨he,scaled_grid_hit (units h) l r,scaled_grid_hit (units h) l' r'⟩
  · intro i hi
    have e := congrArg Nat.cast (α := ℕ) (β := ℝ) (((block h i).2.2.2.2 hi).1)
    rw [sum_eq,Nat.cast_add,Nat.cast_mul,scaled_weight_eq (units h) i,ex] at e
    apply mul_left_cancel₀ hm.ne'
    rw [mul_add,mul_sum,← e]
    apply sum_congr rfl
    intro j _
    exact mul_div_cancel₀ _ hm.ne'
  · intro i hi
    have e := congrArg Nat.cast (α := ℕ) (β := ℝ) (((block h i).2.2.2.2 hi).2)
    rw [sum_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,scaled_moment_eq (units h) i,ex] at e
    apply mul_left_cancel₀ (mul_pos hm hl).ne'
    rw [mul_add,mul_sum]
    have eq : (c.mass:ℝ)*c.scale*((if i = u then (b.start:ℝ) else 0)*(c.edge/c.scale)) =
        c.mass*(if i = u then (b.start:ℝ) else 0)*c.edge := by field_simp
    rw [eq,← e]
    apply sum_congr rfl
    intro j _
    simp only [layout,Nat.cast_mul]
    field_simp
  · have hn := Nat.zero_lt_of_lt top
    exact ⟨⟨0,hn⟩,(block h ⟨0,hn⟩).2.2.1.mpr rfl,
      fun i hi => Fin.ext ((block h i).2.2.1.mp hi)⟩
  intro i hi
  obtain ⟨hw,hmom⟩ := (block h i).2.2.2.1 hi
  have wt : (c.weight i.val:ℝ) = c.mass*((c.n:ℝ)+b.start) := by exact_mod_cast hw
  have eq := mul_left_cancel₀ hm.ne' ((scaled_weight_eq (units h) i).symm.trans wt)
  have pay : (c.moment i.val:ℝ) + c.mass*b.saving ≤ (c.edge:ℝ)*c.weight i.val := by
    exact_mod_cast hmom
  rw [scaled_moment_eq (units h) i,wt] at pay
  refine ⟨eq,?_⟩
  field_simp
  apply le_of_mul_le_mul_left _ hm
  linarith

lemma win {M K : ℕ} {hM : 0 < M} {x : ℝ} (h : Wins hM x)
    (ok : b.cert b.grid = true) (le : b.start ≤ M) (hK : 0 < K) (size : b.grid.n + M = K) :
    Wins hK (x + (b.saving / b.grid.scale) / (K:ℝ)) := by
  obtain ⟨a,ha⟩ := (carry ok).increase (Nat.cast_le.mpr le) (line ok)
  exact ha.win h hK size

end BlockStack.Board

namespace BlockStack

lemma credit_three (m : ℕ) :
    (3/2)/((m:ℝ)+2) ≤ credit (m+3)-credit m := by
  rw [credit_succ,credit_succ,credit_succ]
  push_cast
  let t := (m:ℝ)+1
  have ht : 0 < t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have h1 : 0 < t+1 := by linarith
  have h2 : 0 < t+1+1 := by linarith
  have e : (3/2)/(t+1) ≤ (1/2)/t+(1/2)/(t+1)+(1/2)/(t+1+1) := by
    field_simp
    linarith
  rw [show (m:ℝ)+2 = t+1 from by dsimp [t]; ring]
  change (3/2)/(t+1) ≤ credit m + (1/2)/t+(1/2)/(t+1)+(1/2)/(t+1+1)-credit m
  linarith

end BlockStack

namespace BlockStack.Board

def stand4 : Board where
  top := 3
  start := 174
  saving := 167584339
  along i := match i with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | _ => 0
  grid :=
    { n := 4
      half := 30749420
      mass := 40
      edge := 245995360
      x i := match i with
        | 0 => 216783411
        | 1 => 221395824
        | 2 => 159896984
        | 3 => 218320882
        | _ => 0
      level i := match i with
        | 0 => 1
        | 1 => 2
        | 2 => 2
        | 3 => 3
        | _ => 0
      f i j := match i,j with
        | 1,0 => 6813
        | 2,0 => 267
        | 3,1 => 6773
        | 3,2 => 227
        | _,_ => 0
      p i j := match i,j with
        | 1,0 => 247532831
        | 2,0 => 186033991
        | 3,1 => 247687191
        | 3,2 => 190639631
        | _,_ => 0 }

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 3000 in
lemma stand4_valid : stand4.cert stand4.grid = true := by decide +kernel

lemma stand4_win {M : ℕ} {hM : 0 < M} {x : ℝ} (h : Wins hM x) (le : 174 ≤ M) :
    Wins (by omega : 0 < M+4) (x + (109/40) / ((M:ℝ)+4)) := by
  have sm : stand4.start ≤ M := le
  have t := win h stand4_valid sm (by omega : 0 < M+4) (Nat.add_comm 4 M)
  apply t.mono
  change _ ≤ x + ((167584339:ℝ)/(2*(30749420:ℕ))) / ((M+4:ℕ):ℝ)
  norm_num

def stand5 : Board where
  top := 3
  start := 204
  saving := 31266
  along i := match i with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | _ => 0
  grid :=
    { n := 5
      half := 3860
      mass := 1
      edge := 30880
      x i := match i with
        | 0 => 27406
        | 1 => 27985
        | 2 => 20265
        | 3 => 27599
        | 4 => 19879
        | _ => 0
      level i := match i with
        | 0 => 1
        | 1 => 2
        | 2 => 2
        | 3 => 3
        | 4 => 3
        | _ => 0
      f i j := match i,j with
        | 1,0 => 194
        | 2,0 => 14
        | 3,1 => 193
        | 3,2 => 12
        | 4,2 => 1
        | _,_ => 0
      p i j := match i,j with
        | 1,0 => 31266
        | 2,0 => 23546
        | 3,1 => 31283
        | 3,2 => 24125
        | 4,2 => 19879
        | _,_ => 0 }

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 3000 in
lemma stand5_valid : stand5.cert stand5.grid = true := by decide +kernel

lemma stand5_win {M : ℕ} {hM : 0 < M} {x : ℝ} (h : Wins hM x) (le : 204 ≤ M) :
    Wins (by omega : 0 < M+5) (x + (81/20) / ((M:ℝ)+5)) := by
  have sm : stand5.start ≤ M := le
  have t := win h stand5_valid sm (by omega : 0 < M+5) (Nat.add_comm 5 M)
  apply t.mono
  change _ ≤ x + ((31266:ℝ)/(2*(3860:ℕ))) / ((M+5:ℕ):ℝ)
  norm_num

def stand6 : Board where
  top := 5
  start := 183
  saving := 2500146
  along i := match i with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 5
    | _ => 0
  grid :=
    { n := 6
      half := 273240
      mass := 5
      edge := 2185920
      x i := match i with
        | 0 => 1926342
        | 1 => 1994652
        | 2 => 1448172
        | 3 => 1940004
        | 4 => 1393524
        | 5 => 1912680
        | _ => 0
      level i := match i with
        | 0 => 1
        | 1 => 2
        | 2 => 2
        | 3 => 3
        | 4 => 3
        | 5 => 4
        | _ => 0
      f i j := match i,j with
        | 1,0 => 896
        | 2,0 => 44
        | 3,1 => 891
        | 3,2 => 34
        | 4,2 => 5
        | 5,3 => 920
        | _,_ => 0
      p i j := match i,j with
        | 1,0 => 2199582
        | 2,0 => 1653102
        | 3,1 => 2200732
        | 3,2 => 1721412
        | 4,2 => 1393524
        | 5,3 => 2184435
        | _,_ => 0 }

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 3000 in
lemma stand6_valid : stand6.cert stand6.grid = true := by decide +kernel

lemma stand6_win {M : ℕ} {hM : 0 < M} {x : ℝ} (h : Wins hM x) (le : 183 ≤ M) :
    Wins (by omega : 0 < M+6) (x + (183/40) / ((M:ℝ)+6)) := by
  have sm : stand6.start ≤ M := le
  have t := win h stand6_valid sm (by omega : 0 < M+6) (Nat.add_comm 6 M)
  apply t.mono
  change _ ≤ x + ((2500146:ℝ)/(2*(273240:ℕ))) / ((M+6:ℕ):ℝ)
  norm_num

def stand7 : Board where
  top := 5
  start := 168
  saving := 31936268
  along i := match i with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 5
    | _ => 0
  grid :=
    { n := 7
      half := 2683720
      mass := 5
      edge := 21469760
      x i := match i with
        | 0 => 19054412
        | 1 => 19725342
        | 2 => 14357902
        | 3 => 19188598
        | 4 => 13821158
        | 5 => 18786040
        | 6 => 13418600
        | _ => 0
      level i := match i with
        | 0 => 1
        | 1 => 2
        | 2 => 2
        | 3 => 3
        | 4 => 3
        | 5 => 4
        | 6 => 4
        | _ => 0
      f i j := match i,j with
        | 1,0 => 799
        | 2,0 => 71
        | 3,1 => 794
        | 3,2 => 56
        | 4,2 => 10
        | 5,3 => 845
        | 6,4 => 5
        | _,_ => 0
      p i j := match i,j with
        | 1,0 => 21738132
        | 2,0 => 16370692
        | 3,1 => 21750807
        | 3,2 => 17041622
        | 4,2 => 13619879
        | 5,3 => 21453880
        | 6,4 => 13418600
        | _,_ => 0 }

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 3000 in
lemma stand7_valid : stand7.cert stand7.grid = true := by decide +kernel

lemma stand7_win {M : ℕ} {hM : 0 < M} {x : ℝ} (h : Wins hM x) (le : 168 ≤ M) :
    Wins (by omega : 0 < M+7) (x + (119/20) / ((M:ℝ)+7)) := by
  have sm : stand7.start ≤ M := le
  have t := win h stand7_valid sm (by omega : 0 < M+7) (Nat.add_comm 7 M)
  apply t.mono
  change _ ≤ x + ((31936268:ℝ)/(2*(2683720:ℕ))) / ((M+7:ℕ):ℝ)
  norm_num

def stand8 : Board where
  top := 7
  start := 247
  saving := 6544113571731924
  along i := match i with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 5
    | 4 => 7
    | _ => 0
  grid :=
    { n := 8
      half := 498029952186600
      mass := 400
      edge := 3984239617492800
      x i := match i with
        | 0 => 3516091462437396
        | 1 => 3645579250005912
        | 2 => 2649519345632712
        | 3 => 3526052061481128
        | 4 => 2529992157107928
        | 5 => 3486209665306200
        | 6 => 2490149760933000
        | 7 => 3486209665306200
        | _ => 0
      level i := match i with
        | 0 => 1
        | 1 => 2
        | 2 => 2
        | 3 => 3
        | 4 => 3
        | 5 => 4
        | 6 => 4
        | 7 => 5
        | _ => 0
      f i j := match i,j with
        | 1,0 => 96112
        | 2,0 => 5488
        | 3,1 => 95712
        | 3,2 => 4279
        | 4,2 => 809
        | 5,3 => 99591
        | 5,4 => 9
        | 6,4 => 400
        | 7,5 => 99200
        | _,_ => 0
      p i j := match i,j with
        | 1,0 => 4014121414623996
        | 2,0 => 3018061510250796
        | 3,1 => 4015661627615546
        | 3,2 => 3147549297819312
        | 4,2 => 2515389845036400
        | 5,3 => 3980329028959600
        | 5,4 => 2988179713119600
        | 6,4 => 2490149760933000
        | 7,5 => 3982231432201725
        | _,_ => 0 }

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 3000 in
lemma stand8_valid : stand8.cert stand8.grid = true := by decide +kernel

lemma stand8_win {M : ℕ} {hM : 0 < M} {x : ℝ} (h : Wins hM x) (le : 247 ≤ M) :
    Wins (by omega : 0 < M+8) (x + (657/100) / ((M:ℝ)+8)) := by
  have sm : stand8.start ≤ M := le
  have t := win h stand8_valid sm (by omega : 0 < M+8) (Nat.add_comm 8 M)
  apply t.mono
  change _ ≤ x + ((6544113571731924:ℝ)/(2*(498029952186600:ℕ))) / ((M+8:ℕ):ℝ)
  norm_num

def stand9 : Board where
  top := 7
  start := 167
  saving := 69965762194473564
  along i := match i with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 5
    | 4 => 7
    | _ => 0
  grid :=
    { n := 9
      half := 4428212797118580
      mass := 40
      edge := 35425702376948640
      x i := match i with
        | 0 => 31440310859541918
        | 1 => 32768774698677492
        | 2 => 23912349104440332
        | 3 => 31661721499397847
        | 4 => 22805295905160687
        | 5 => 30997489579830060
        | 6 => 22141063985592900
        | 7 => 30997489579830060
        | 8 => 22141063985592900
        | _ => 0
      level i := match i with
        | 0 => 1
        | 1 => 2
        | 2 => 2
        | 3 => 3
        | 4 => 3
        | 5 => 4
        | 6 => 4
        | 7 => 5
        | 8 => 5
        | _ => 0
      f i j := match i,j with
        | 1,0 => 6352
        | 2,0 => 648
        | 3,1 => 6312
        | 3,2 => 507
        | 4,2 => 101
        | 5,3 => 6779
        | 6,4 => 61
        | 7,5 => 6719
        | 7,6 => 1
        | 8,5 => 20
        | 8,6 => 20
        | _,_ => 0
      p i j := match i,j with
        | 1,0 => 35868523656660498
        | 2,0 => 27012098062423338
        | 3,1 => 35888167186178768
        | 3,2 => 28340561901558912
        | 4,2 => 21571096001805360
        | 5,3 => 35348621817860280
        | 6,4 => 20761784589769080
        | 7,5 => 35400658161099480
        | 7,6 => 26569276782711480
        | 8,5 => 26569276782711480
        | 8,6 => 17712851188474320
        | _,_ => 0 }

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 3000 in
lemma stand9_valid : stand9.cert stand9.grid = true := by decide +kernel

lemma stand9_win {M : ℕ} {hM : 0 < M} {x : ℝ} (h : Wins hM x) (le : 167 ≤ M) :
    Wins (by omega : 0 < M+9) (x + (79/10) / ((M:ℝ)+9)) := by
  have sm : stand9.start ≤ M := le
  have t := win h stand9_valid sm (by omega : 0 < M+9) (Nat.add_comm 9 M)
  apply t.mono
  change _ ≤ x + ((69965762194473564:ℝ)/(2*(4428212797118580:ℕ))) / ((M+9:ℕ):ℝ)
  norm_num

def stand10 : Board where
  top := 9
  start := 247
  saving := 1495341561247137017964
  along i := match i with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 5
    | 4 => 7
    | 5 => 9
    | _ => 0
  grid :=
    { n := 10
      half := 87569779880952039000
      mass := 13700
      edge := 700558239047616312000
      x i := match i with
        | 0 => 619293483318092819808
        | 1 => 643637882124997486650
        | 2 => 468498322363093408650
        | 3 => 619643762437616627964
        | 4 => 444504202675712549964
        | 5 => 612988459166664273000
        | 6 => 437848899404760195000
        | 7 => 612988459166664273000
        | 8 => 437848899404760195000
        | 9 => 612988459166664273000
        | _ => 0
      level i := match i with
        | 0 => 1
        | 1 => 2
        | 2 => 2
        | 3 => 3
        | 4 => 3
        | 5 => 4
        | 6 => 4
        | 7 => 5
        | 8 => 5
        | 9 => 6
        | _ => 0
      f i j := match i,j with
        | 1,0 => 3270327
        | 2,0 => 236873
        | 3,1 => 3256627
        | 3,2 => 188542
        | 4,2 => 34631
        | 5,3 => 3431469
        | 5,4 => 381
        | 6,4 => 20550
        | 7,5 => 3411300
        | 8,5 => 6850
        | 8,6 => 6850
        | 9,7 => 3397600
        | _,_ => 0
      p i j := match i,j with
        | 1,0 => 706863263199044858808
        | 2,0 => 531723703437140780808
        | 3,1 => 707129240150262928608
        | 3,2 => 556068102244045447650
        | 4,2 => 424197096664683424764
        | 5,3 => 699178470955363950364
        | 5,4 => 532073982556664588964
        | 6,4 => 408658972777776182000
        | 7,5 => 699854867321664890000
        | 8,5 => 525418679285712234000
        | 8,6 => 350279119523808156000
        | 9,7 => 700205135096483440875
        | _,_ => 0 }

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 3000 in
lemma stand10_valid : stand10.cert stand10.grid = true := by decide +kernel

lemma stand10_win {M : ℕ} {hM : 0 < M} {x : ℝ} (h : Wins hM x) (le : 247 ≤ M) :
    Wins (by omega : 0 < M+10) (x + (4269/500) / ((M:ℝ)+10)) := by
  have sm : stand10.start ≤ M := le
  have t := win h stand10_valid sm (by omega : 0 < M+10) (Nat.add_comm 10 M)
  apply t.mono
  change _ ≤ x + ((1495341561247137017964:ℝ)/(2*(87569779880952039000:ℕ))) / ((M+10:ℕ):ℝ)
  norm_num

def stand11 : Board where
  top := 9
  start := 202
  saving := 4732084401
  along i := match i with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 5
    | 4 => 7
    | 5 => 9
    | _ => 0
  grid :=
    { n := 11
      half := 240207330
      mass := 2
      edge := 1921658640
      x i := match i with
        | 0 => 1705472043
        | 1 => 1777534242
        | 2 => 1297119582
        | 3 => 1729492776
        | 4 => 1249078116
        | 5 => 1681451310
        | 6 => 1201036650
        | 7 => 1681451310
        | 8 => 1201036650
        | 9 => 1681451310
        | 10 => 1201036650
        | _ => 0
      level i := match i with
        | 0 => 1
        | 1 => 2
        | 2 => 2
        | 3 => 3
        | 4 => 3
        | 5 => 4
        | 6 => 4
        | 7 => 5
        | 8 => 5
        | 9 => 6
        | 10 => 6
        | _ => 0
      f i j := match i,j with
        | 1,0 => 384
        | 2,0 => 40
        | 3,1 => 382
        | 3,2 => 32
        | 4,2 => 6
        | 5,3 => 412
        | 6,4 => 4
        | 7,5 => 407
        | 8,5 => 3
        | 8,6 => 2
        | 9,7 => 405
        | 9,8 => 1
        | 10,8 => 2
        | _,_ => 0
      p i j := match i,j with
        | 1,0 => 1945679373
        | 2,0 => 1465264713
        | 3,1 => 1946559714
        | 3,2 => 1537326912
        | 4,2 => 1136981362
        | 5,3 => 1915828365
        | 6,4 => 1080932985
        | 7,5 => 1920478260
        | 8,5 => 1441243980
        | 8,6 => 960829320
        | 9,7 => 1921658640
        | 9,8 => 1441243980
        | 10,8 => 1201036650
        | _,_ => 0 }

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 3000 in
lemma stand11_valid : stand11.cert stand11.grid = true := by decide +kernel

lemma stand11_win {M : ℕ} {hM : 0 < M} {x : ℝ} (h : Wins hM x) (le : 202 ≤ M) :
    Wins (by omega : 0 < M+11) (x + (197/20) / ((M:ℝ)+11)) := by
  have sm : stand11.start ≤ M := le
  have t := win h stand11_valid sm (by omega : 0 < M+11) (Nat.add_comm 11 M)
  apply t.mono
  change _ ≤ x + ((4732084401:ℝ)/(2*(240207330:ℕ))) / ((M+11:ℕ):ℝ)
  norm_num

def stand12 : Board where
  top := 9
  start := 215
  saving := 100159290
  along i := match i with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 6
    | 4 => 9
    | _ => 0
  grid :=
    { n := 12
      half := 4130280
      mass := 2
      edge := 33042240
      x i := match i with
        | 0 => 29944530
        | 1 => 32009670
        | 2 => 23749110
        | 3 => 34074810
        | 4 => 25814250
        | 5 => 17553690
        | 6 => 30977100
        | 7 => 22716540
        | 8 => 14455980
        | 9 => 29944530
        | 10 => 21683970
        | 11 => 13423410
        | _ => 0
      level i := match i with
        | 0 => 1
        | 1 => 2
        | 2 => 2
        | 3 => 3
        | 4 => 3
        | 5 => 3
        | 6 => 4
        | 7 => 4
        | 8 => 4
        | 9 => 5
        | 10 => 5
        | 11 => 5
        | _ => 0
      f i j := match i,j with
        | 1,0 => 372
        | 2,0 => 80
        | 3,1 => 298
        | 4,1 => 72
        | 4,2 => 59
        | 5,2 => 19
        | 6,3 => 296
        | 6,4 => 91
        | 7,4 => 38
        | 7,5 => 13
        | 8,5 => 4
        | 9,6 => 385
        | 9,7 => 47
        | 10,7 => 2
        | 11,8 => 2
        | _,_ => 0
      p i j := match i,j with
        | 1,0 => 34074810
        | 2,0 => 25814250
        | 3,1 => 35100450
        | 4,1 => 29887165
        | 4,2 => 27879390
        | 5,2 => 19618830
        | 6,3 => 35107380
        | 6,4 => 29944530
        | 7,4 => 26846820
        | 7,5 => 21683970
        | 8,5 => 13939695
        | 9,6 => 33908526
        | 9,7 => 25814250
        | 10,7 => 21683970
        | 11,8 => 13423410
        | _,_ => 0 }

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 3000 in
lemma stand12_valid : stand12.cert stand12.grid = true := by decide +kernel

lemma stand12_win {M : ℕ} {hM : 0 < M} {x : ℝ} (h : Wins hM x) (le : 215 ≤ M) :
    Wins (by omega : 0 < M+12) (x + (97/8) / ((M:ℝ)+12)) := by
  have sm : stand12.start ≤ M := le
  have t := win h stand12_valid sm (by omega : 0 < M+12) (Nat.add_comm 12 M)
  apply t.mono
  change _ ≤ x + ((100159290:ℝ)/(2*(4130280:ℕ))) / ((M+12:ℕ):ℝ)
  norm_num

end BlockStack.Board

namespace BlockStack

variable {M N d : ℕ} {hM : 0 < M} {x : ℝ}

lemma Wins.reindex (h : Wins hM x) (eq : M = N) : Wins (eq ▸ hM : 0 < N) x := by
  subst N; exact h

lemma Wins.grow (h : Wins hM x) (hm : 247 ≤ M) (d : ℕ) :
    Wins (by omega : 0 < M+d) (x + ((d:ℝ)-3/2)/((M:ℝ)+d-1)) := by
  induction d using Nat.strong_induction_on generalizing M x with
  | h d ih =>
    have size : (247:ℝ) ≤ M := by exact_mod_cast hm
    have pos : 0 < (M:ℝ)+d-1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    by_cases large : 12 < d
    · have h' := Board.stand12_win h (by omega)
      have rest := (ih (d-12) (by omega) h' (by omega)).reindex (by omega : M+12+(d-12)=M+d)
      rw [Nat.cast_add, Nat.cast_sub (by omega : 12 ≤ d)] at rest
      push_cast at rest
      rw [show (M:ℝ)+12+(d-12)-1 = M+d-1 by ring] at rest
      apply rest.mono
      have step : 12/((M:ℝ)+d-1) ≤ (97/8)/((M:ℝ)+12) :=
        div_le_div₀ (by norm_num) (by norm_num) (by linarith)
          (by linarith [show (13:ℝ) ≤ d by exact_mod_cast large])
      rw [show ((d:ℝ)-3/2) = 12+(d-12-3/2) by ring,add_div]
      linarith
    have sm : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨
        d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 := by omega
    rcases sm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply h.mono
      exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (by norm_num) pos.le)
    · apply h.succ.mono
      exact add_le_add le_rfl ((div_nonpos_of_nonpos_of_nonneg (by norm_num) pos.le).trans (by positivity))
    · apply h.succ.succ.mono
      rw [show (((2:ℕ):ℝ)-3/2) = 1/2 by norm_num,
        show (M:ℝ)+((2:ℕ):ℝ)-1 = M+1 by push_cast; ring]
      exact le_add_of_nonneg_right (by positivity)
    · apply (h.pad (by omega : M ≤ M+3)).mono
      rw [show (((3:ℕ):ℝ)-3/2) = 3/2 by norm_num,
        show (M:ℝ)+((3:ℕ):ℝ)-1 = M+2 by push_cast; ring]
      exact add_le_add le_rfl (credit_three M)
    · apply (Board.stand4_win h (by omega)).mono
      push_cast at pos ⊢
      apply add_le_add le_rfl
      field_simp
      linarith
    · apply (Board.stand5_win h (by omega)).mono
      push_cast at pos ⊢
      apply add_le_add le_rfl
      field_simp
      linarith
    · apply (Board.stand6_win h (by omega)).mono
      push_cast at pos ⊢
      apply add_le_add le_rfl
      field_simp
      linarith
    · apply (Board.stand7_win h (by omega)).mono
      push_cast at pos ⊢
      apply add_le_add le_rfl
      field_simp
      linarith
    · apply (Board.stand8_win h (by omega)).mono
      push_cast at pos ⊢
      apply add_le_add le_rfl
      field_simp
      linarith
    · apply (Board.stand9_win h (by omega)).mono
      push_cast at pos ⊢
      apply add_le_add le_rfl
      field_simp
      linarith
    · apply (Board.stand10_win h (by omega)).mono
      push_cast at pos ⊢
      apply add_le_add le_rfl
      field_simp
      linarith
    · apply (Board.stand11_win h (by omega)).mono
      push_cast at pos ⊢
      apply add_le_add le_rfl
      field_simp
      linarith
    · apply (Board.stand12_win h (by omega)).mono
      push_cast at pos ⊢
      apply add_le_add le_rfl
      field_simp
      linarith

end BlockStack

namespace BlockStack

variable {N M K : ℕ} {a : Layout N} {i j : Fin N} {S : Finset (Fin N)} {k : ℕ}
    {hN : 0 < N} {hM : 0 < M} {x : ℝ}

/-- Reach obtained by putting the saved blocks under the upper part. -/
lemma Wins.added (h : Wins hM x) (le : M ≤ N) (big : 247 ≤ M ∨ 495 ≤ N) :
    Wins (hM.trans_le le) (x + (N - (M:ℝ) - 3/2)/((N:ℝ)-1)) := by
  generalize eq : 247-M = d
  induction d using Nat.strong_induction_on generalizing M x with
  | h d ih =>
    by_cases large : 247 ≤ M
    · have e := (h.grow large (N-M)).reindex (by omega : M+(N-M)=N)
      rw [Nat.cast_sub le,add_sub_cancel] at e
      exact e
    have sz : 495 ≤ N := big.resolve_left large
    have more := ih (247-(M+1)) (by omega) h.succ (by omega) (Or.inr sz) rfl
    rw [Nat.cast_succ] at more
    apply more.mono
    have m : (M:ℝ)+1 ≤ 247 := by exact_mod_cast (show M+1 ≤ 247 by omega)
    have n : (495:ℝ) ≤ N := by exact_mod_cast sz
    have pos : 0 < (N:ℝ)-1 := by linarith
    have first : 1/((N:ℝ)-1) ≤ (1/2)/((M:ℝ)+1) := by
      field_simp
      linarith
    rw [show (N-(M:ℝ)-3/2) = 1+(N-(M+1:ℝ)-3/2) by ring,add_div]
    linarith

end BlockStack

open BlockStack

theorem OMA.solution : OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1.H3 := by
  intro M N hM hN size s hs base C d amount
  have win : Wins hM (overhang hM s - 1/2) :=
    ⟨s,hs,base,by rw [sub_add_cancel]⟩
  have e : Wins hN (overhang hM s - 1/2 + d) := by
    rcases amount with rfl|⟨big,rfl⟩
    · exact win.pad size
    exact win.added size big
  obtain ⟨t,ht,bt,le⟩ := e
  rw [add_right_comm,sub_add_cancel] at le
  exact ⟨t,ht,bt,le⟩
