import OMAReductions.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H4_R1
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Realising the comparison values

A grid is a list of integer coordinates and contact data with exact
scales. Each certificate gives a particular balanced stack and target
block. A harmonic extension and a repeatable support construction
turn the finite family into the stated lower bounds for every size.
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

namespace BlockStack.Board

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

open Real

namespace BlockStack.Drift

variable {N M K p : ℕ} {hM : 0 < M} {x t : ℝ}

lemma logtwo : log 2 ≤ 1733/2500 := by
  have a := Charge.log_cap (by norm_num : (0:ℝ) < 5) (by norm_num : (0:ℝ) < 4)
  have b := Charge.log_cap (by norm_num : (0:ℝ) < 6) (by norm_num : (0:ℝ) < 5)
  have c := Charge.log_cap (by norm_num : (0:ℝ) < 7) (by norm_num : (0:ℝ) < 6)
  have d := Charge.log_cap (by norm_num : (0:ℝ) < 8) (by norm_num : (0:ℝ) < 7)
  norm_num [Charge.cap] at a b c d
  have e : log 8-log 4 = log 2 := by
    rw [← log_div (by norm_num) (by norm_num),show (8:ℝ)/4 = 2 by norm_num]
  linarith

lemma log_power (p : ℕ) {w : ℝ} (hw : 0 < w) :
    log w ≤ p*(1733/2500) + Charge.cap w (2^p) := by
  have a := Charge.log_cap hw (by positivity : 0 < (2:ℝ)^p)
  rw [Real.log_pow] at a
  linarith only [a,mul_le_mul_of_nonneg_left logtwo (Nat.cast_nonneg (α := ℝ) p)]

end BlockStack.Drift

namespace BlockStack.Grid

def row12 : Grid where
  n := 12
  half := 22580250
  mass := 8
  edge := 180642000
  x i := match i with
    | 0 => 169351875
    | 1 => 182634375
    | 2 => 133223475
    | 3 => 198030000
    | 4 => 142103775
    | 5 => 217900620
    | 6 => 152869500
    | 7 => 244996920
    | 8 => 174414428
    | 9 => 211462552
    | 10 => 151834178
    | 11 => 188882302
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
    | 11 => 7
    | _ => 0
  f i j := match i,j with
    | 1,0 => 68
    | 3,1 => 44
    | 5,3 => 25
    | 7,5 => 10
    | 2,0 => 20
    | 4,1 => 16
    | 4,2 => 12
    | 6,3 => 11
    | 6,4 => 20
    | 8,5 => 7
    | 8,6 => 23
    | 9,7 => 2
    | 9,8 => 14
    | 10,8 => 8
    | 11,9 => 8
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 191932125
    | 3,1 => 205214625
    | 5,3 => 220610250
    | 7,5 => 240480870
    | 2,0 => 146771625
    | 4,1 => 160054125
    | 4,2 => 155803725
    | 6,3 => 175449750
    | 6,4 => 164684025
    | 8,5 => 195320370
    | 8,6 => 173942250
    | 9,7 => 222416670
    | 9,8 => 196994678
    | 10,8 => 151834178
    | 11,9 => 188882302
    | _,_ => 0

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5000 in
lemma row12_valid : row12.test = true := by decide +kernel

lemma row12_win : Wins (by decide : 0 < 12) (77/40 - 1/2) := by
  apply (win row12_valid (by decide) ⟨7,by decide⟩).mono
  change 77/40 - 1/2 ≤ (244996920:ℝ) / (2 * (22580250:ℕ)) - (180642000:ℝ) / (2 * (22580250:ℕ))
  norm_num

def row14 : Grid where
  n := 14
  half := 23860200
  mass := 8
  edge := 190881600
  x i := match i with
    | 0 => 180655800
    | 1 => 195725400
    | 2 => 139752600
    | 3 => 213620550
    | 4 => 148650840
    | 5 => 235645350
    | 6 => 166349430
    | 7 => 264277590
    | 8 => 190209630
    | 9 => 142489230
    | 10 => 216636645
    | 11 => 208683245
    | 12 => 196753145
    | 13 => 172892945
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
    | 9 => 5
    | 10 => 6
    | 11 => 7
    | 12 => 8
    | 13 => 9
    | _ => 0
  f i j := match i,j with
    | 1,0 => 76
    | 3,1 => 48
    | 5,3 => 26
    | 7,5 => 10
    | 2,0 => 28
    | 4,1 => 20
    | 4,2 => 20
    | 6,3 => 14
    | 6,4 => 32
    | 8,5 => 8
    | 8,6 => 30
    | 10,7 => 2
    | 10,8 => 30
    | 9,6 => 8
    | 11,10 => 24
    | 12,11 => 16
    | 13,12 => 8
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 204516000
    | 3,1 => 219585600
    | 5,3 => 237480750
    | 7,5 => 259505550
    | 2,0 => 156795600
    | 4,1 => 171865200
    | 4,2 => 163612800
    | 6,3 => 189760350
    | 6,4 => 172511040
    | 8,5 => 211785150
    | 8,6 => 190209630
    | 10,7 => 240417390
    | 10,8 => 195963102
    | 9,6 => 142489230
    | 11,10 => 192776445
    | 12,11 => 184823045
    | 13,12 => 172892945
    | _,_ => 0

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5000 in
lemma row14_valid : row14.test = true := by decide +kernel

lemma row14_win : Wins (by decide : 0 < 14) (1019/500 - 1/2) := by
  apply (win row14_valid (by decide) ⟨7,by decide⟩).mono
  change 1019/500 - 1/2 ≤ (264277590:ℝ) / (2 * (23860200:ℕ)) - (190881600:ℝ) / (2 * (23860200:ℕ))
  norm_num

def row16 : Grid where
  n := 16
  half := 3635280
  mass := 4
  edge := 29082240
  x i := match i with
    | 0 => 27037395
    | 1 => 28855035
    | 2 => 20978595
    | 3 => 30993435
    | 4 => 22123035
    | 5 => 33637275
    | 6 => 23722875
    | 7 => 36666675
    | 8 => 27085875
    | 9 => 41029011
    | 10 => 32280651
    | 11 => 25010091
    | 12 => 33758451
    | 13 => 21891099
    | 14 => 31940811
    | 15 => 28305531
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
    | 11 => 6
    | 12 => 7
    | 13 => 7
    | 14 => 8
    | 15 => 9
    | _ => 0
  f i j := match i,j with
    | 1,0 => 48
    | 3,1 => 34
    | 5,3 => 22
    | 7,5 => 12
    | 9,7 => 5
    | 2,0 => 12
    | 4,1 => 10
    | 4,2 => 8
    | 6,3 => 8
    | 6,4 => 14
    | 8,5 => 6
    | 8,6 => 18
    | 10,7 => 3
    | 10,8 => 12
    | 12,9 => 1
    | 12,10 => 11
    | 11,8 => 8
    | 13,11 => 4
    | 14,12 => 8
    | 15,14 => 4
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 30672675
    | 3,1 => 32490315
    | 5,3 => 34628715
    | 7,5 => 37272555
    | 9,7 => 40301955
    | 2,0 => 23402115
    | 4,1 => 25219755
    | 4,2 => 24613875
    | 6,3 => 27358155
    | 6,4 => 25758315
    | 8,5 => 30001995
    | 8,6 => 26921675
    | 10,7 => 33031395
    | 10,8 => 30721155
    | 12,9 => 37393731
    | 12,10 => 30784131
    | 11,8 => 23450595
    | 13,11 => 21891099
    | 14,12 => 30123171
    | 15,14 => 28305531
    | _,_ => 0

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5000 in
lemma row16_valid : row16.test = true := by decide +kernel

lemma row16_win : Wins (by decide : 0 < 16) (2143/1000 - 1/2) := by
  apply (win row16_valid (by decide) ⟨9,by decide⟩).mono
  change 2143/1000 - 1/2 ≤ (41029011:ℝ) / (2 * (3635280:ℕ)) - (29082240:ℝ) / (2 * (3635280:ℕ))
  norm_num

def row18 : Grid where
  n := 18
  half := 1768525200
  mass := 4
  edge := 14148201600
  x i := match i with
    | 0 => 13214813300
    | 1 => 14215865300
    | 2 => 10149369620
    | 3 => 15296630700
    | 4 => 10730906680
    | 5 => 16526909100
    | 6 => 11759580300
    | 7 => 18159393900
    | 8 => 13159612700
    | 9 => 20281624140
    | 10 => 14622343500
    | 11 => 11085293100
    | 12 => 16920723165
    | 13 => 12428247300
    | 14 => 16331214765
    | 15 => 10659722100
    | 16 => 15446952165
    | 17 => 13678426965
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
    | 11 => 6
    | 12 => 7
    | 13 => 7
    | 14 => 8
    | 15 => 8
    | 16 => 9
    | 17 => 10
    | _ => 0
  f i j := match i,j with
    | 1,0 => 53
    | 3,1 => 36
    | 5,3 => 23
    | 7,5 => 13
    | 9,7 => 5
    | 2,0 => 15
    | 4,1 => 13
    | 4,2 => 11
    | 6,3 => 9
    | 6,4 => 20
    | 8,5 => 6
    | 8,6 => 25
    | 10,7 => 4
    | 10,8 => 15
    | 12,9 => 1
    | 12,10 => 15
    | 11,8 => 12
    | 13,11 => 8
    | 15,13 => 4
    | 14,12 => 12
    | 16,14 => 8
    | 17,16 => 4
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 14983338500
    | 3,1 => 15984390500
    | 5,3 => 17065155900
    | 7,5 => 18295434300
    | 9,7 => 19927919100
    | 2,0 => 11446288100
    | 4,1 => 12447340100
    | 4,2 => 11917894820
    | 6,3 => 13528105500
    | 6,4 => 12499431880
    | 8,5 => 14758383900
    | 8,6 => 12988130636
    | 10,7 => 16390868700
    | 10,8 => 14928137900
    | 12,9 => 18513098940
    | 12,10 => 15399744620
    | 11,8 => 11391087500
    | 13,11 => 11543984700
    | 15,13 => 10659722100
    | 14,12 => 15152197965
    | 16,14 => 14562689565
    | 17,16 => 13678426965
    | _,_ => 0

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5000 in
lemma row18_valid : row18.test = true := by decide +kernel

lemma row18_win : Wins (by decide : 0 < 18) (1117/500 - 1/2) := by
  apply (win row18_valid (by decide) ⟨9,by decide⟩).mono
  change 1117/500 - 1/2 ≤ (20281624140:ℝ) / (2 * (1768525200:ℕ)) - (14148201600:ℝ) / (2 * (1768525200:ℕ))
  norm_num

def row20 : Grid where
  n := 20
  half := 287927640
  mass := 4
  edge := 2303421120
  x i := match i with
    | 0 => 2123466345
    | 1 => 2251434185
    | 2 => 1636204185
    | 3 => 2386208825
    | 4 => 1713547385
    | 5 => 2555578025
    | 6 => 1810353545
    | 7 => 2764979945
    | 8 => 2107784657
    | 9 => 3004919645
    | 10 => 2203760537
    | 11 => 1627905257
    | 12 => 3350432813
    | 13 => 2429064365
    | 14 => 1771869077
    | 15 => 2783724953
    | 16 => 2059796717
    | 17 => 2687749073
    | 18 => 2543785253
    | 19 => 2255857613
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
    | 11 => 6
    | 12 => 7
    | 13 => 7
    | 14 => 7
    | 15 => 8
    | 16 => 8
    | 17 => 9
    | 18 => 10
    | 19 => 11
    | _ => 0
  f i j := match i,j with
    | 1,0 => 63
    | 3,1 => 47
    | 5,3 => 34
    | 7,5 => 22
    | 9,7 => 12
    | 12,9 => 5
    | 2,0 => 13
    | 4,1 => 12
    | 4,2 => 9
    | 6,3 => 9
    | 6,4 => 17
    | 8,5 => 8
    | 8,6 => 22
    | 10,7 => 6
    | 10,8 => 14
    | 13,9 => 3
    | 13,10 => 16
    | 15,12 => 1
    | 15,13 => 15
    | 11,8 => 12
    | 14,11 => 8
    | 16,14 => 4
    | 17,15 => 12
    | 18,17 => 8
    | 19,18 => 4
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 2411393985
    | 3,1 => 2539361825
    | 5,3 => 2674136465
    | 7,5 => 2843505665
    | 9,7 => 3052907585
    | 12,9 => 3292847285
    | 2,0 => 1835538705
    | 4,1 => 1963506545
    | 4,2 => 1924131825
    | 6,3 => 2098281185
    | 6,4 => 2001475025
    | 8,5 => 2267650385
    | 8,6 => 2075826905
    | 10,7 => 2477052305
    | 10,8 => 2395712297
    | 13,9 => 2716992005
    | 13,10 => 2474202740
    | 15,12 => 3062505173
    | 15,13 => 2534797493
    | 11,8 => 1819857017
    | 14,11 => 1915832897
    | 16,14 => 2059796717
    | 17,15 => 2495797313
    | 18,17 => 2399821433
    | 19,18 => 2255857613
    | _,_ => 0

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5000 in
lemma row20_valid : row20.test = true := by decide +kernel

lemma row20_win : Wins (by decide : 0 < 20) (1159/500 - 1/2) := by
  apply (win row20_valid (by decide) ⟨12,by decide⟩).mono
  change 1159/500 - 1/2 ≤ (3350432813:ℝ) / (2 * (287927640:ℕ)) - (2303421120:ℝ) / (2 * (287927640:ℕ))
  norm_num

def row23 : Grid where
  n := 23
  half := 23975733600
  mass := 4
  edge := 191805868800
  x i := match i with
    | 0 => 178254367200
    | 1 => 189214702560
    | 2 => 135630840800
    | 3 => 202124712960
    | 4 => 141872142880
    | 5 => 216776550160
    | 6 => 154173245760
    | 7 => 233455321360
    | 8 => 168825082960
    | 9 => 255586767760
    | 10 => 186837440720
    | 11 => 284357648080
    | 12 => 207635300560
    | 13 => 159683833360
    | 14 => 237886954180
    | 15 => 182677868752
    | 16 => 224635402552
    | 17 => 176683935352
    | 18 => 196561262794
    | 19 => 148609795594
    | 20 => 220536996394
    | 21 => 142769538031
    | 22 => 166745271631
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
    | 11 => 7
    | 12 => 7
    | 13 => 7
    | 14 => 8
    | 15 => 8
    | 16 => 9
    | 17 => 9
    | 18 => 10
    | 19 => 10
    | 20 => 11
    | 21 => 11
    | 22 => 12
    | _ => 0
  f i j := match i,j with
    | 1,0 => 70
    | 3,1 => 52
    | 5,3 => 36
    | 7,5 => 23
    | 9,7 => 13
    | 11,9 => 5
    | 2,0 => 18
    | 4,1 => 14
    | 4,2 => 14
    | 6,3 => 12
    | 6,4 => 24
    | 8,5 => 9
    | 8,6 => 32
    | 10,7 => 6
    | 10,8 => 37
    | 12,9 => 4
    | 12,10 => 15
    | 14,11 => 1
    | 14,12 => 15
    | 13,10 => 24
    | 15,13 => 20
    | 17,15 => 16
    | 19,17 => 12
    | 21,19 => 8
    | 22,21 => 4
    | 16,14 => 12
    | 18,16 => 8
    | 20,18 => 4
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 202230100800
    | 3,1 => 213190436160
    | 5,3 => 226100446560
    | 7,5 => 240752283760
    | 9,7 => 257431054960
    | 11,9 => 279562501360
    | 2,0 => 154278633600
    | 4,1 => 165238968960
    | 4,2 => 159606574400
    | 6,3 => 178148979360
    | 6,4 => 165847876480
    | 8,5 => 192800816560
    | 8,6 => 171920118900
    | 10,7 => 209479587760
    | 10,8 => 177333806000
    | 12,9 => 231611034160
    | 12,10 => 210813174320
    | 14,11 => 260381914480
    | 14,12 => 217206703280
    | 13,10 => 162861707120
    | 15,13 => 163497281872
    | 17,15 => 158702135152
    | 19,17 => 152708201752
    | 21,19 => 154757404831
    | 22,21 => 166745271631
    | 16,14 => 213911220580
    | 18,16 => 208549129594
    | 20,18 => 220536996394
    | _,_ => 0

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5000 in
lemma row23_valid : row23.test = true := by decide +kernel

lemma row23_win : Wins (by decide : 0 < 23) (243/100 - 1/2) := by
  apply (win row23_valid (by decide) ⟨11,by decide⟩).mono
  change 243/100 - 1/2 ≤ (284357648080:ℝ) / (2 * (23975733600:ℕ)) - (191805868800:ℝ) / (2 * (23975733600:ℕ))
  norm_num

def row26 : Grid where
  n := 26
  half := 91895521671954000
  mass := 8
  edge := 735164173375632000
  x i := match i with
    | 0 => 675962250760046250
    | 1 => 712280241360938250
    | 2 => 514448909639642250
    | 3 => 753279781799194650
    | 4 => 535603215867788250
    | 5 => 798753854379130650
    | 6 => 569488738455286650
    | 7 => 852026620565770650
    | 8 => 614962811035222650
    | 9 => 917374547088049050
    | 10 => 713056817571608250
    | 11 => 998242606159368570
    | 12 => 738223084429198650
    | 13 => 554432041085290650
    | 14 => 1108517232165713370
    | 15 => 814451562815460570
    | 16 => 630660519471552570
    | 17 => 931288431848073885
    | 18 => 706123719485710506
    | 19 => 900656591290755885
    | 20 => 683149839067722006
    | 21 => 854708830454778885
    | 22 => 652517998510404006
    | 23 => 762813308782824885
    | 24 => 579022265438916885
    | 25 => 542222688237983127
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
    | 11 => 7
    | 12 => 7
    | 13 => 7
    | 14 => 8
    | 15 => 8
    | 16 => 8
    | 17 => 9
    | 18 => 9
    | 19 => 10
    | 20 => 10
    | 21 => 11
    | 22 => 11
    | 23 => 12
    | 24 => 12
    | 25 => 13
    | _ => 0
  f i j := match i,j with
    | 1,0 => 167
    | 3,1 => 130
    | 5,3 => 97
    | 7,5 => 69
    | 9,7 => 45
    | 11,9 => 25
    | 14,11 => 10
    | 2,0 => 33
    | 4,1 => 29
    | 4,2 => 25
    | 6,3 => 25
    | 6,4 => 46
    | 8,5 => 20
    | 8,6 => 63
    | 10,7 => 16
    | 10,8 => 75
    | 12,9 => 12
    | 12,10 => 27
    | 15,11 => 7
    | 15,12 => 31
    | 17,14 => 2
    | 17,15 => 30
    | 13,10 => 56
    | 16,13 => 48
    | 18,16 => 40
    | 20,18 => 32
    | 22,20 => 24
    | 24,22 => 16
    | 25,24 => 8
    | 19,17 => 24
    | 21,19 => 16
    | 23,21 => 8
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 767857772432000250
    | 3,1 => 804175763032892250
    | 5,3 => 845175303471148650
    | 7,5 => 890649376051084650
    | 9,7 => 943922142237724650
    | 11,9 => 1009270068760003050
    | 14,11 => 1090138127831322570
    | 2,0 => 584066729088092250
    | 4,1 => 620384719688984250
    | 4,2 => 606344431311596250
    | 6,3 => 661384260127240650
    | 6,4 => 627498737539742250
    | 8,5 => 706858332707176650
    | 8,6 => 648311722577251850
    | 10,7 => 760131098893816650
    | 10,8 => 667481369176381578
    | 12,9 => 825479025416095050
    | 12,10 => 804952339243562250
    | 15,11 => 906347084487414570
    | 15,12 => 830118606101152650
    | 17,14 => 1016621710493759370
    | 17,15 => 852083129267464986
    | 13,10 => 621161295899654250
    | 16,13 => 632282838368714850
    | 18,16 => 632607302148147306
    | 20,18 => 614228197813756506
    | 22,20 => 591254317395768006
    | 24,22 => 560622476838450006
    | 25,24 => 542222688237983127
    | 19,17 => 839392910176119885
    | 21,19 => 808761069618801885
    | 23,21 => 762813308782824885
    | _,_ => 0

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5000 in
lemma row26_valid : row26.test = true := by decide +kernel

lemma row26_win : Wins (by decide : 0 < 26) (2531/1000 - 1/2) := by
  apply (win row26_valid (by decide) ⟨14,by decide⟩).mono
  change 2531/1000 - 1/2 ≤ (1108517232165713370:ℝ) / (2 * (91895521671954000:ℕ)) - (735164173375632000:ℝ) / (2 * (91895521671954000:ℕ))
  norm_num

end BlockStack.Grid

namespace BlockStack.Grid

def arch22 : Grid where
  n := 22
  half := 4030033035600
  mass := 8
  edge := 48360396427200
  x i := match i with
    | 0 => 45979013269800
    | 1 => 47875499404200
    | 2 => 38926455457500
    | 3 => 49971116582712
    | 4 => 40025140934400
    | 5 => 52389136404072
    | 6 => 41911050511512
    | 7 => 55254937673832
    | 8 => 44329070332872
    | 9 => 58801366745160
    | 10 => 47244106787400
    | 11 => 63637406387880
    | 12 => 50741300673960
    | 13 => 42681234602760
    | 14 => 55715712645225
    | 15 => 46369808315760
    | 16 => 54372368300025
    | 17 => 45026463970560
    | 18 => 52357351782225
    | 19 => 43011447452760
    | 20 => 48327318746625
    | 21 => 38981414417160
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
    | 11 => 7
    | 12 => 7
    | 13 => 7
    | 14 => 8
    | 15 => 8
    | 16 => 9
    | 17 => 9
    | 18 => 10
    | 19 => 10
    | 20 => 11
    | 21 => 11
    | _ => 0
  f i j := match i,j with
    | 1,0 => 136
    | 3,1 => 100
    | 5,3 => 70
    | 7,5 => 45
    | 9,7 => 25
    | 11,9 => 10
    | 2,0 => 32
    | 4,1 => 28
    | 4,2 => 24
    | 6,3 => 22
    | 6,4 => 44
    | 8,5 => 17
    | 8,6 => 58
    | 10,7 => 12
    | 10,8 => 67
    | 12,9 => 7
    | 12,10 => 31
    | 14,11 => 2
    | 14,12 => 30
    | 13,10 => 40
    | 15,13 => 32
    | 17,15 => 24
    | 19,17 => 16
    | 21,19 => 8
    | 16,14 => 24
    | 18,16 => 16
    | 20,18 => 8
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 50009046305400
    | 3,1 => 51905532439800
    | 5,3 => 54001149618312
    | 7,5 => 56419169439672
    | 9,7 => 59284970709432
    | 11,9 => 62831399780760
    | 2,0 => 41948980234200
    | 4,1 => 43845466368600
    | 4,2 => 42956488493100
    | 6,3 => 45941083547112
    | 6,4 => 44055173970000
    | 8,5 => 48359103368472
    | 8,6 => 45066260148696
    | 10,7 => 51224904638232
    | 10,8 => 45989780346648
    | 12,9 => 54771333709560
    | 12,10 => 51274139823000
    | 14,11 => 59607373352280
    | 14,12 => 52232242169608
    | 13,10 => 43214073751800
    | 15,13 => 43347283539060
    | 17,15 => 42339775280160
    | 19,17 => 40996430934960
    | 21,19 => 38981414417160
    | 16,14 => 51685679609625
    | 18,16 => 50342335264425
    | 20,18 => 48327318746625
    | _,_ => 0

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma arch22_valid : arch22.test = true := by decide +kernel

lemma arch22_win : Wins (by decide : 0 < 22) (479/200 - 1/2) := by
  apply (win arch22_valid (by decide) ⟨11,by decide⟩).mono
  change 479/200 - 1/2 ≤ (63637406387880:ℝ) / (2 * (4030033035600:ℕ)) - (48360396427200:ℝ) / (2 * (4030033035600:ℕ))
  norm_num

def arch24 : Grid where
  n := 24
  half := 6096277420490400
  mass := 8
  edge := 73155329045884800
  x i := match i with
    | 0 => 69027641209094425
    | 1 => 71279769173352025
    | 2 => 59087214332371225
    | 3 => 73836272607751225
    | 4 => 59922054870846025
    | 5 => 76819557302884825
    | 6 => 61643717766770425
    | 7 => 80277147481670425
    | 8 => 68084592640689625
    | 9 => 84433700268368425
    | 10 => 70509527251016425
    | 11 => 89798424398399977
    | 12 => 72248450822914025
    | 13 => 60055895981933225
    | 14 => 97113957302988457
    | 15 => 78182842932928113
    | 16 => 65990288091947313
    | 17 => 84921402462007657
    | 18 => 69404206639910129
    | 19 => 82889309988510857
    | 20 => 66356067929664929
    | 21 => 79841171278265657
    | 22 => 60259790509174529
    | 23 => 73744893857775257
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
    | 11 => 7
    | 12 => 7
    | 13 => 7
    | 14 => 8
    | 15 => 8
    | 16 => 8
    | 17 => 9
    | 18 => 9
    | 19 => 10
    | 20 => 10
    | 21 => 11
    | 22 => 11
    | 23 => 12
    | _ => 0
  f i j := match i,j with
    | 1,0 => 157
    | 3,1 => 124
    | 5,3 => 94
    | 7,5 => 67
    | 9,7 => 44
    | 11,9 => 25
    | 14,11 => 10
    | 2,0 => 27
    | 4,1 => 25
    | 4,2 => 19
    | 6,3 => 22
    | 6,4 => 36
    | 8,5 => 19
    | 8,6 => 50
    | 10,7 => 15
    | 10,8 => 61
    | 12,9 => 11
    | 12,10 => 28
    | 15,11 => 7
    | 15,12 => 31
    | 17,14 => 2
    | 17,15 => 30
    | 13,10 => 40
    | 16,13 => 32
    | 18,16 => 24
    | 20,18 => 16
    | 22,20 => 8
    | 19,17 => 24
    | 21,19 => 16
    | 23,21 => 8
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 75123918629584825
    | 3,1 => 77376046593842425
    | 5,3 => 79932550028241625
    | 7,5 => 82915834723375225
    | 9,7 => 86373424902160825
    | 11,9 => 90529977688858825
    | 14,11 => 95894701818890377
    | 2,0 => 62931363788604025
    | 4,1 => 65183491752861625
    | 4,2 => 64549953033333625
    | 6,3 => 67739995187260825
    | 6,4 => 66018332291336425
    | 8,5 => 70723279882394425
    | 8,6 => 67475802289473721
    | 10,7 => 74180870061180025
    | 10,8 => 68407470346125625
    | 12,9 => 78337422847878025
    | 12,10 => 76605804671506825
    | 15,11 => 83702146977909577
    | 15,12 => 78344728243404425
    | 17,14 => 91017679882498057
    | 17,15 => 79637962030915977
    | 13,10 => 64413249830526025
    | 16,13 => 65502588292674225
    | 18,16 => 65340021692916529
    | 20,18 => 63307929219419729
    | 22,20 => 60259790509174529
    | 19,17 => 78825125041517257
    | 21,19 => 76793032568020457
    | 23,21 => 73744893857775257
    | _,_ => 0

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma arch24_valid : arch24.test = true := by decide +kernel

lemma arch24_win : Wins (by decide : 0 < 24) (308/125 - 1/2) := by
  apply (win arch24_valid (by decide) ⟨14,by decide⟩).mono
  change 308/125 - 1/2 ≤ (97113957302988457:ℝ) / (2 * (6096277420490400:ℕ)) - (73155329045884800:ℝ) / (2 * (6096277420490400:ℕ))
  norm_num

def arch53 : Grid where
  n := 53
  half := 511612865098356621600
  mass := 2
  edge := 6139354381180279459200
  x i := match i with
    | 0 => 5888374485094293192000
    | 1 => 6203213171308666497600
    | 2 => 4904503590674376612000
    | 3 => 6531417650805725462400
    | 4 => 5474730040972217625600
    | 5 => 6940707942884410759680
    | 6 => 5901640219246809021600
    | 7 => 4878414489050095778400
    | 8 => 7428217545613046286720
    | 9 => 6404991815416333043520
    | 10 => 5381766085219619800320
    | 11 => 4120309248197119523700
    | 12 => 7100533003530653591520
    | 13 => 5929922726396430466320
    | 14 => 4906696996199717223120
    | 15 => 7583477067357725392320
    | 16 => 6560251337161012149120
    | 17 => 5520632434317745169040
    | 18 => 4053535982857245614268
    | 19 => 7320979487490552649920
    | 20 => 6094062148146197381772
    | 21 => 4991792581933444044912
    | 22 => 7773754457426657714784
    | 23 => 6750528727229944471584
    | 24 => 5700464888627914904520
    | 25 => 4677239158431201661320
    | 26 => 7490973830663886451392
    | 27 => 6219826805557237805688
    | 28 => 5159290050367806496332
    | 29 => 7884522188431853083392
    | 30 => 6861296458235139840192
    | 31 => 5764983175881518508192
    | 32 => 4741757445684805264992
    | 33 => 8323047501373301616192
    | 34 => 7299821771176588372992
    | 35 => 6276596040979875129792
    | 36 => 5253370310783161886592
    | 37 => 4230144580586448643392
    | 38 => 9005197988171110444992
    | 39 => 7884006286101643128312
    | 40 => 6860780555904929885112
    | 41 => 5837554825708216641912
    | 42 => 4814329095511503398712
    | 43 => 3791103365314790155512
    | 44 => 8357250532321516172592
    | 45 => 7334024802124802929392
    | 46 => 6310799071928089686192
    | 47 => 5287573341731376442992
    | 48 => 4132178608713694569912
    | 49 => 7845637667223159550992
    | 50 => 6822411937026446307792
    | 51 => 5799186206829733064592
    | 52 => 4775960476633019821392
    | _ => 0
  level i := match i with
    | 0 => 1
    | 1 => 2
    | 2 => 2
    | 3 => 3
    | 4 => 3
    | 5 => 4
    | 6 => 4
    | 7 => 4
    | 8 => 5
    | 9 => 5
    | 10 => 5
    | 11 => 5
    | 12 => 6
    | 13 => 6
    | 14 => 6
    | 15 => 7
    | 16 => 7
    | 17 => 7
    | 18 => 7
    | 19 => 8
    | 20 => 8
    | 21 => 8
    | 22 => 9
    | 23 => 9
    | 24 => 9
    | 25 => 9
    | 26 => 10
    | 27 => 10
    | 28 => 10
    | 29 => 11
    | 30 => 11
    | 31 => 11
    | 32 => 11
    | 33 => 12
    | 34 => 12
    | 35 => 12
    | 36 => 12
    | 37 => 12
    | 38 => 13
    | 39 => 13
    | 40 => 13
    | 41 => 13
    | 42 => 13
    | 43 => 13
    | 44 => 14
    | 45 => 14
    | 46 => 14
    | 47 => 14
    | 48 => 14
    | 49 => 15
    | 50 => 15
    | 51 => 15
    | 52 => 15
    | _ => 0
  f i j := match i,j with
    | 1,0 => 78
    | 2,0 => 26
    | 3,1 => 53
    | 4,1 => 23
    | 4,2 => 24
    | 5,3 => 35
    | 6,3 => 16
    | 6,4 => 26
    | 7,4 => 19
    | 8,5 => 20
    | 9,5 => 13
    | 9,6 => 24
    | 10,6 => 16
    | 10,7 => 9
    | 11,7 => 8
    | 12,8 => 18
    | 12,9 => 18
    | 13,9 => 17
    | 13,10 => 11
    | 14,10 => 12
    | 14,11 => 6
    | 15,12 => 20
    | 16,12 => 14
    | 16,13 => 12
    | 17,13 => 14
    | 17,14 => 6
    | 18,14 => 10
    | 19,15 => 18
    | 19,16 => 11
    | 20,16 => 13
    | 20,17 => 7
    | 21,17 => 11
    | 21,18 => 8
    | 22,19 => 16
    | 23,19 => 11
    | 23,20 => 8
    | 24,20 => 10
    | 24,21 => 3
    | 25,21 => 14
    | 26,22 => 14
    | 26,23 => 8
    | 27,23 => 9
    | 27,24 => 3
    | 28,24 => 8
    | 28,25 => 12
    | 29,26 => 13
    | 30,26 => 7
    | 30,27 => 5
    | 31,27 => 5
    | 31,28 => 4
    | 32,28 => 14
    | 33,29 => 7
    | 34,29 => 4
    | 34,30 => 5
    | 35,30 => 5
    | 35,31 => 3
    | 36,31 => 4
    | 36,32 => 4
    | 37,32 => 8
    | 38,33 => 3
    | 39,33 => 2
    | 39,34 => 4
    | 40,34 => 3
    | 40,35 => 3
    | 41,35 => 3
    | 41,36 => 3
    | 42,36 => 3
    | 42,37 => 3
    | 43,37 => 3
    | 44,38 => 1
    | 44,39 => 2
    | 45,39 => 2
    | 45,40 => 2
    | 46,40 => 2
    | 46,41 => 2
    | 47,41 => 2
    | 47,42 => 2
    | 48,42 => 2
    | 48,43 => 1
    | 49,44 => 1
    | 49,45 => 1
    | 50,45 => 1
    | 50,46 => 1
    | 51,46 => 1
    | 51,47 => 1
    | 52,47 => 1
    | 52,48 => 1
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 6399987350192649813600
    | 2,0 => 5376761619995936570400
    | 3,1 => 6714826036407023119200
    | 4,1 => 5691600306210309876000
    | 4,2 => 5416116455772733233600
    | 5,3 => 7043030515904082084000
    | 6,3 => 6019804785707368840800
    | 6,4 => 5986342906070574247200
    | 7,4 => 4963117175873861004000
    | 8,5 => 7452320807982767381280
    | 9,5 => 6429095077786054138080
    | 9,6 => 6413253084345165643200
    | 10,6 => 5390027354148452400000
    | 10,7 => 5390027354148452400000
    | 11,7 => 4504018897020886989900
    | 12,8 => 7454998948246069725120
    | 12,9 => 6916604680514689665120
    | 13,9 => 5893378950317976421920
    | 13,10 => 5893378950317976421920
    | 14,10 => 4929998602481194146520
    | 14,11 => 4631922113295476145300
    | 15,12 => 7612145868629010213120
    | 16,12 => 6588920138432296969920
    | 16,13 => 6441535591494787087920
    | 17,13 => 5418309861298073844720
    | 17,14 => 5418309861298073844720
    | 18,14 => 4462826274935930911548
    | 19,15 => 7615331290992486304320
    | 19,16 => 7071864202259368770720
    | 20,16 => 6048638472062655527520
    | 20,17 => 6032245299416101790640
    | 21,17 => 5009019569219388547440
    | 21,18 => 4565148847955602235868
    | 22,19 => 7832592352588909271520
    | 23,19 => 6809366622392196028320
    | 23,20 => 6605675013244554003372
    | 24,20 => 5582449283047840760172
    | 24,21 => 5503405447031800666512
    | 25,21 => 4651900324292557272816
    | 26,22 => 7840997766183516636768
    | 26,23 => 7262141592328301093184
    | 27,23 => 6238915862131587849984
    | 27,24 => 6212077753726271526120
    | 28,24 => 5287193266642395651732
    | 28,25 => 4647677185269449874732
    | 29,26 => 8002586695762243072992
    | 30,26 => 6979360965565529829792
    | 30,27 => 6731439670655594427288
    | 31,27 => 5737924811194131496080
    | 31,28 => 5670902915466163117932
    | 32,28 => 4647677185269449874732
    | 33,29 => 8396135053530209704992
    | 34,29 => 7372909323333496461792
    | 34,30 => 7372909323333496461792
    | 35,30 => 6385117115819783791128
    | 35,31 => 6276596040979875129792
    | 36,31 => 5253370310783161886592
    | 36,32 => 5253370310783161886592
    | 37,32 => 4321310557408755021237
    | 38,33 => 8834660366471658237792
    | 39,33 => 7811434636274944994592
    | 39,34 => 7739120937613351838412
    | 40,34 => 6933352205731628018832
    | 40,35 => 6788208906078231751392
    | 41,35 => 5945851633948032943752
    | 41,36 => 5764983175881518508192
    | 42,36 => 4741757445684805264992
    | 42,37 => 4741757445684805264992
    | 43,37 => 3961640987014242362712
    | 44,38 => 8493585123072753823392
    | 44,39 => 8033276804396719036392
    | 45,39 => 7372393421003286506712
    | 45,40 => 7372393421003286506712
    | 46,40 => 6349167690806573263512
    | 46,41 => 6195693215292638954232
    | 47,41 => 5533004173743471581772
    | 47,42 => 5108227011129765619152
    | 48,42 => 4302716230413146777112
    | 48,43 => 4302716230413146777112
    | 49,44 => 7845637667223159550992
    | 49,45 => 7845637667223159550992
    | 50,45 => 6975886412540380617072
    | 50,46 => 6668937461512511998512
    | 51,46 => 5799186206829733064592
    | 51,47 => 5799186206829733064592
    | 52,47 => 4908129479453988451272
    | 52,48 => 4643791473812051191512
    | _,_ => 0

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma arch53_valid : arch53.test = true := by decide +kernel

lemma arch53_win : Wins (by decide : 0 < 53) (33/10 - 1/2) := by
  apply (win arch53_valid (by decide) ⟨38,by decide⟩).mono
  change 33/10 - 1/2 ≤ (9005197988171110444992:ℝ) / (2 * (511612865098356621600:ℕ)) - (6139354381180279459200:ℝ) / (2 * (511612865098356621600:ℕ))
  norm_num

def arch70 : Grid where
  n := 70
  half := 393101044778273301171844217774899200000000
  mass := 3
  edge := 4717212537339279614062130613298790400000000
  x i := match i with
    | 0 => 4505686737053827790098233486591344640000000
    | 1 => 4724349193211742313875071832728632320000000
    | 2 => 3744576203546958206978279788346327040000000
    | 3 => 4982968301618501064646021976001592320000000
    | 4 => 4142982165671079171050659302952258560000000
    | 5 => 5281725095649988773536623581510515712000000
    | 6 => 4491079914976595778671169535310791680000000
    | 7 => 3639321452048916503924233898928168960000000
    | 8 => 5651520182831438531451641079758195712000000
    | 9 => 4865318093274891929107952644208397312000000
    | 10 => 4053073791894871724181228475514626560000000
    | 11 => 2971049675925851891932098728710840320000000
    | 12 => 5387841275911629658362284066987277312000000
    | 13 => 4479897103578893347835682101569585920000000
    | 14 => 3618535582751089842138597136990433280000000
    | 15 => 5742503093389928960816782660917757440000000
    | 16 => 4956301003833382358473094225367959040000000
    | 17 => 4091392207159903686662051015066120640000000
    | 18 => 2910953702150197900029277544995614720000000
    | 19 => 5535951530428115908552207066523198976000000
    | 20 => 4589372456518154969557982691012550140000000
    | 21 => 3686328647885250859061420502622850880000000
    | 22 => 5896280163570794116575766706783507920800000
    | 23 => 5110078074014247514232078271233709520800000
    | 24 => 4218412745993431430173096349917525590000000
    | 25 => 2956283850439886156885138383898038080000000
    | 26 => 5716683783318152648939087839927746105600000
    | 27 => 4762066840579931339151062295120156163200000
    | 28 => 3742485939996432759228826819447836480000000
    | 29 => 6092156573460749436051246184866882641280000
    | 30 => 5305954483904202833707557749317084241280000
    | 31 => 4395127739284131155191775604473449891200000
    | 32 => 3608925649727584552848087168923651491200000
    | 33 => 5899893127394318505074364748384098239520000
    | 34 => 4966619894940667473481498261238111287680000
    | 35 => 3705469893354261975258131122702563568400000
    | 36 => 6271496644311896075810252405006361496857600
    | 37 => 5485294554755349473466563969456563096857600
    | 38 => 4491671982910808577601819558252361968400000
    | 39 => 3705469893354261975258131122702563568400000
    | 40 => 6030319027317322761319320700492080727062600
    | 41 => 4985507633537187226106383142440615161360000
    | 42 => 3800827026506546297359768123125545073200000
    | 43 => 6325144810901027737198203863823255127062600
    | 44 => 5442155977113317425858970958316922395692400
    | 45 => 4445825245623703709089830756167999962960000
    | 46 => 3541692842633675116394589055285731802960000
    | 47 => 6718245855679301038370048081598154327062600
    | 48 => 5878738057315622744149808372152455662190300
    | 49 => 5092535967759076141806119936602657262190300
    | 50 => 4239447197115110225974612541836177882960000
    | 51 => 3364797372483452130867259157287027162960000
    | 52 => 7209622161652142664834853353816778327062600
    | 53 => 5959264268020055918601430994601361882960000
    | 54 => 5173062178463509316257742559051563482960000
    | 55 => 4386860088906962713914054123501765082960000
    | 56 => 3600657999350416111570365687951966682960000
    | 57 => 2814455909793869509226677252402168282960000
    | 58 => 6435259192743937159637545315684863750908140
    | 59 => 5649057103187390557293856880135065350908140
    | 60 => 4862855013630843954950168444585266950908140
    | 61 => 4076652924074297352606480009035468550908140
    | 62 => 3190179915422913754062892069830948015011860
    | 63 => 5976641307169284974937060394947481350908140
    | 64 => 5190439217612738372593371959397682950908140
    | 65 => 4404237128056191770249683523847884550908140
    | 66 => 3618035038499645167905995088298086150908140
    | 67 => 5386989740001875023179294068285132550908140
    | 68 => 4404237128056191770249683523847884550908140
    | 69 => 3618035038499645167905995088298086150908140
    | _ => 0
  level i := match i with
    | 0 => 1
    | 1 => 2
    | 2 => 2
    | 3 => 3
    | 4 => 3
    | 5 => 4
    | 6 => 4
    | 7 => 4
    | 8 => 5
    | 9 => 5
    | 10 => 5
    | 11 => 5
    | 12 => 6
    | 13 => 6
    | 14 => 6
    | 15 => 7
    | 16 => 7
    | 17 => 7
    | 18 => 7
    | 19 => 8
    | 20 => 8
    | 21 => 8
    | 22 => 9
    | 23 => 9
    | 24 => 9
    | 25 => 9
    | 26 => 10
    | 27 => 10
    | 28 => 10
    | 29 => 11
    | 30 => 11
    | 31 => 11
    | 32 => 11
    | 33 => 12
    | 34 => 12
    | 35 => 12
    | 36 => 13
    | 37 => 13
    | 38 => 13
    | 39 => 13
    | 40 => 14
    | 41 => 14
    | 42 => 14
    | 43 => 15
    | 44 => 15
    | 45 => 15
    | 46 => 15
    | 47 => 16
    | 48 => 16
    | 49 => 16
    | 50 => 16
    | 51 => 16
    | 52 => 17
    | 53 => 17
    | 54 => 17
    | 55 => 17
    | 56 => 17
    | 57 => 17
    | 58 => 18
    | 59 => 18
    | 60 => 18
    | 61 => 18
    | 62 => 18
    | 63 => 19
    | 64 => 19
    | 65 => 19
    | 66 => 19
    | 67 => 20
    | 68 => 20
    | 69 => 20
    | _ => 0
  f i j := match i,j with
    | 1,0 => 160
    | 2,0 => 47
    | 3,1 => 114
    | 4,1 => 43
    | 4,2 => 44
    | 5,3 => 75
    | 6,3 => 36
    | 6,4 => 52
    | 7,4 => 32
    | 8,5 => 45
    | 9,5 => 27
    | 9,6 => 50
    | 10,6 => 35
    | 10,7 => 19
    | 11,7 => 10
    | 12,8 => 42
    | 12,9 => 39
    | 13,9 => 35
    | 13,10 => 27
    | 14,10 => 24
    | 14,11 => 7
    | 15,12 => 48
    | 16,12 => 30
    | 16,13 => 28
    | 17,13 => 31
    | 17,14 => 13
    | 18,14 => 15
    | 19,15 => 45
    | 19,16 => 26
    | 20,16 => 29
    | 20,17 => 19
    | 21,17 => 22
    | 21,18 => 12
    | 22,19 => 42
    | 23,19 => 26
    | 23,20 => 19
    | 24,20 => 26
    | 24,21 => 10
    | 25,21 => 21
    | 26,22 => 39
    | 26,23 => 19
    | 27,23 => 23
    | 27,24 => 14
    | 28,24 => 19
    | 28,25 => 18
    | 29,26 => 33
    | 30,26 => 22
    | 30,27 => 13
    | 31,27 => 21
    | 31,28 => 10
    | 32,28 => 24
    | 33,29 => 30
    | 33,30 => 14
    | 34,30 => 18
    | 34,31 => 10
    | 35,31 => 18
    | 35,32 => 21
    | 36,33 => 25
    | 37,33 => 16
    | 37,34 => 9
    | 38,34 => 16
    | 38,35 => 10
    | 39,35 => 26
    | 40,36 => 22
    | 40,37 => 10
    | 41,37 => 12
    | 41,38 => 13
    | 42,38 => 10
    | 42,39 => 23
    | 43,40 => 20
    | 44,40 => 9
    | 44,41 => 10
    | 45,41 => 12
    | 45,42 => 8
    | 46,42 => 22
    | 47,43 => 11
    | 48,43 => 6
    | 48,44 => 10
    | 49,44 => 6
    | 49,45 => 7
    | 50,45 => 10
    | 50,46 => 7
    | 51,46 => 12
    | 52,47 => 4
    | 53,47 => 4
    | 53,48 => 7
    | 54,48 => 6
    | 54,49 => 6
    | 55,49 => 4
    | 55,50 => 6
    | 56,50 => 8
    | 56,51 => 4
    | 57,51 => 5
    | 58,52 => 1
    | 58,53 => 4
    | 59,53 => 4
    | 59,54 => 5
    | 60,54 => 4
    | 60,55 => 3
    | 61,55 => 4
    | 61,56 => 5
    | 62,56 => 4
    | 62,57 => 2
    | 63,58 => 2
    | 63,59 => 3
    | 64,59 => 3
    | 64,60 => 2
    | 65,60 => 2
    | 65,61 => 4
    | 66,61 => 2
    | 66,62 => 3
    | 67,63 => 2
    | 67,64 => 1
    | 68,64 => 1
    | 68,65 => 2
    | 69,65 => 1
    | 69,66 => 2
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 4898787781832101091270077704366243840000000
    | 2,0 => 4112585692275554488926389268816445440000000
    | 3,1 => 5117450237990015615046916050503531520000000
    | 4,1 => 4331248148433469012703227614953733120000000
    | 4,2 => 4137677248325231508150124006121226240000000
    | 5,3 => 5376069346396774365817866193776491520000000
    | 6,3 => 4589867256840227763474177758226693120000000
    | 6,4 => 4536083210449352472222503520727157760000000
    | 7,4 => 3749881120892805869878815085177359360000000
    | 8,5 => 5674826140428262074708467799285414912000000
    | 9,5 => 4888624050871715472364779363735616512000000
    | 9,6 => 4884180959754869079843013753085690880000000
    | 10,6 => 4097978870198322477499325317535892480000000
    | 10,7 => 4032422496827189805096078116703068160000000
    | 11,7 => 3246220407270643202752389681153269760000000
    | 12,8 => 5676490851685178042083955422108787712000000
    | 12,9 => 5258419138053165230279796861983296512000000
    | 13,9 => 4472217048496618627936108426433498112000000
    | 13,10 => 4446174836673145025353072693289525760000000
    | 14,10 => 3659972747116598423009384257739727360000000
    | 14,11 => 3364150720704125193103942946485739520000000
    | 15,12 => 5780942320689902959534128284762176512000000
    | 16,12 => 4994740231133356357190439849212378112000000
    | 16,13 => 4872998148357166649007526319344485120000000
    | 17,13 => 4086796058800620046663837883794686720000000
    | 17,14 => 4011636627529363143310441354765332480000000
    | 18,14 => 3225434537972816540966752919215534080000000
    | 19,15 => 5783504935843234559448617993018471116800000
    | 19,16 => 5349402048611655659644938443142858240000000
    | 20,16 => 4563199959055109057301250007593059840000000
    | 20,17 => 4484493251938176987833895232841019840000000
    | 21,17 => 3698291162381630385490206797291221440000000
    | 21,18 => 3304054746928471201201121762770513920000000
    | 22,19 => 5929052575206389209724051284298098176000000
    | 23,19 => 5142850485649842607380362848748299776000000
    | 23,20 => 4982473501296428270729826908787449340000000
    | 24,20 => 4196271411739881668386138473237650940000000
    | 24,21 => 4079429692663524160233264720397750080000000
    | 25,21 => 3293227603106977557889576284847951680000000
    | 26,22 => 5931573529947588832273919328722297426400000
    | 26,23 => 5503179118792520815403922489008608720800000
    | 27,23 => 4716977029235974213060234053458810320800000
    | 27,24 => 4611513790771704731344940567692424790000000
    | 28,24 => 3825311701215158129001252132142626390000000
    | 28,25 => 3349384895218159458056982601672937280000000
    | 29,26 => 6109784828096425950110932057702645305600000
    | 30,26 => 5323582738539879347767243622152846905600000
    | 30,27 => 5155167885358204640322906512895055363200000
    | 31,27 => 4368965795801658037979218077345256963200000
    | 31,28 => 4135586984774706060400671037222735680000000
    | 32,28 => 3349438448719938158931511937927162758750000
    | 33,29 => 6111547653559993601516900644986221572032000
    | 33,30 => 5699055528682476134879401967091983441280000
    | 34,30 => 4912853439125929532535713531542185041280000
    | 34,31 => 4788228784062404456363619822248349091200000
    | 35,31 => 4002026694505857854019931386698550691200000
    | 35,32 => 3312368848575988674086286904927664368400000
    | 36,33 => 6292994172172591806246208966158997439520000
    | 37,33 => 5506792082616045203902520530609199039520000
    | 37,34 => 5359720939718940774653342479013010487680000
    | 38,34 => 4573518850162394172309654043463212087680000
    | 38,35 => 4098570938132535276429975340477462768400000
    | 39,35 => 3442081048454348647619101661198944068800000
    | 40,36 => 6295925653244504860396566679043447795337600
    | 40,37 => 5878395599533622774638408187231462296857600
    | 41,37 => 5092193509977076172294719751681663896857600
    | 41,38 => 4592406588758913924934538924665715961360000
    | 42,38 => 4098570938132535276429975340477462768400000
    | 42,39 => 3407725981728272996187923905350645873200000
    | 43,40 => 6423420072095596062491164918266979927062600
    | 44,40 => 5637217982539049460147476482717181527062600
    | 44,41 => 5074220580787226631415202651752383723957120
    | 45,41 => 4592406588758913924934538924665715961360000
    | 45,42 => 4078540339129035897383326921755838765360000
    | 46,42 => 3424209234932895709339821976564369882960000
    | 47,43 => 6718245855679301038370048081598154327062600
    | 48,43 => 5932043766122754436026359646048355927062600
    | 48,44 => 5485637012537349442977964154377556462190300
    | 49,44 => 5049054932335044124687126740542023195692400
    | 49,45 => 4838926290401977010261674973942899162960000
    | 50,45 => 4052724200845430407917986538393100762960000
    | 50,46 => 3846346152336836924802768324061278682960000
    | 51,46 => 3148591797855401815222744837510832602960000
    | 52,47 => 7111346900457574339541892299373053527062600
    | 53,47 => 6325144810901027737198203863823255127062600
    | 53,48 => 5630777030101779586987264806092793871421100
    | 54,48 => 5566163223241782617429586776826462682960000
    | 54,49 => 4992322960632242659889470583259878330180970
    | 55,49 => 4733816989938354858799825487871297886804420
    | 55,50 => 3993759044128689412742209905726865882960000
    | 56,50 => 3846346152336836924802768324061278682960000
    | 56,51 => 3207556954572142810398521470177067482960000
    | 57,51 => 2971696327705178829695414939512127962960000
    | 58,52 => 6816521116873869363663009136041879127062600
    | 58,53 => 6143393189322317458045257251708160306869525
    | 59,53 => 5566163223241782617429586776826462682960000
    | 59,54 => 5492614948436188705187894572709504605266652
    | 60,54 => 5092163956418170047300410904953958150908140
    | 60,55 => 4469753968852570653778324226810367750908140
    | 61,55 => 4081995012811738952143856583727497085843315
    | 61,56 => 3993759044128689412742209905726865882960000
    | 62,56 => 3207556954572142810398521470177067482960000
    | 62,57 => 3207556954572142810398521470177067482960000
    | 63,58 => 6042158147965663858465701097909964550908140
    | 63,59 => 5670896050119516851803403781122559750908140
    | 64,59 => 5255956058409117256122012662360166150908140
    | 64,60 => 4797338172834465071421527741622783750908140
    | 65,60 => 4797338172834465071421527741622783750908140
    | 65,61 => 4011136083277918469077839306072985350908140
    | 66,61 => 4011136083277918469077839306072985350908140
    | 66,62 => 3224933993721371866734150870523186950908140
    | 67,63 => 5583540262391011673765216177172582150908140
    | 67,64 => 4993888695223601722007449850510233350908140
    | 68,64 => 4797338172834465071421527741622783750908140
    | 68,65 => 4207686605667055119663761414960434950908140
    | 69,65 => 4011136083277918469077839306072985350908140
    | 69,66 => 3421484516110508517320072979410636550908140
    | _,_ => 0

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma arch70_valid : arch70.test = true := by decide +kernel

lemma arch70_win : Wins (by decide : 0 < 70) (3669/1000 - 1/2) := by
  apply (win arch70_valid (by decide) ⟨52,by decide⟩).mono
  change 3669/1000 - 1/2 ≤ (7209622161652142664834853353816778327062600:ℝ) / (2 * (393101044778273301171844217774899200000000:ℕ)) - (4717212537339279614062130613298790400000000:ℝ) / (2 * (393101044778273301171844217774899200000000:ℕ))
  norm_num

end BlockStack.Grid

namespace BlockStack.Grid

def arch48 : Grid where
  n := 48
  half := 30683513013822868512222000
  mass := 2
  edge := 368202156165874422146664000
  x i := match i with
    | 0 => 350942680095599058608539125
    | 1 => 367528362805773582128659125
    | 2 => 292644005369335608435317325
    | 3 => 387212125871244856268575125
    | 4 => 321146725237617961895501925
    | 5 => 410005592681513272877654325
    | 6 => 348250479343721303176762725
    | 7 => 264958315375897278166902285
    | 8 => 436828165316556476891913525
    | 9 => 375461139288910739867469525
    | 10 => 286883453316075566152318725
    | 11 => 416628838197128247287243925
    | 12 => 336014026143476896718535765
    | 13 => 442945945940577744933988725
    | 14 => 381578919912932007909544725
    | 15 => 320211893885286270885100725
    | 16 => 422981243514512608788182325
    | 17 => 331499131212565289337554325
    | 18 => 444459702624188616746737725
    | 19 => 372778061338522758348074325
    | 20 => 307485947114790870501902325
    | 21 => 464915377966737195754885725
    | 22 => 403413761515354537656189525
    | 23 => 342046735487708800631745525
    | 24 => 279210115413454737120812325
    | 25 => 491215531978585368765361725
    | 26 => 429848505950939631740917725
    | 27 => 368481479923293894716473725
    | 28 => 307114453895648157692029725
    | 29 => 245747427868002420667585725
    | 30 => 532126882663682526781657725
    | 31 => 468869542559650844076153525
    | 32 => 407502516532005107051709525
    | 33 => 346135490504359370027265525
    | 34 => 284768464476713633002821525
    | 35 => 223401438449067895978377525
    | 36 => 494439136737836567836338525
    | 37 => 433072110710190830811894525
    | 38 => 371705084682545093787450525
    | 39 => 310338058654899356763006525
    | 40 => 248971032627253619738562525
    | 41 => 463755623724013699324116525
    | 42 => 402388597696367962299672525
    | 43 => 341021571668722225275228525
    | 44 => 279654545641076488250784525
    | 45 => 433072110710190830811894525
    | 46 => 371705084682545093787450525
    | 47 => 310338058654899356763006525
    | _ => 0
  level i := match i with
    | 0 => 1
    | 1 => 2
    | 2 => 2
    | 3 => 3
    | 4 => 3
    | 5 => 4
    | 6 => 4
    | 7 => 4
    | 8 => 5
    | 9 => 5
    | 10 => 5
    | 11 => 6
    | 12 => 6
    | 13 => 7
    | 14 => 7
    | 15 => 7
    | 16 => 8
    | 17 => 8
    | 18 => 9
    | 19 => 9
    | 20 => 9
    | 21 => 10
    | 22 => 10
    | 23 => 10
    | 24 => 10
    | 25 => 11
    | 26 => 11
    | 27 => 11
    | 28 => 11
    | 29 => 11
    | 30 => 12
    | 31 => 12
    | 32 => 12
    | 33 => 12
    | 34 => 12
    | 35 => 12
    | 36 => 13
    | 37 => 13
    | 38 => 13
    | 39 => 13
    | 40 => 13
    | 41 => 14
    | 42 => 14
    | 43 => 14
    | 44 => 14
    | 45 => 15
    | 46 => 15
    | 47 => 15
    | _ => 0
  f i := match i with
    | 1 => fun j => if j = 0 then 74 else 0
    | 2 => fun j => if j = 0 then 20 else 0
    | 3 => fun j => if j = 1 then 53 else 0
    | 4 => fun j => if j = 1 then 19 else if j = 2 then 18 else 0
    | 5 => fun j => if j = 3 then 35 else 0
    | 6 => fun j => if j = 3 then 16 else if j = 4 then 23 else 0
    | 7 => fun j => if j = 4 then 12 else 0
    | 8 => fun j => if j = 5 then 21 else 0
    | 9 => fun j => if j = 5 then 12 else if j = 6 then 22 else 0
    | 10 => fun j => if j = 6 then 15 else if j = 7 then 10 else 0
    | 11 => fun j => if j = 8 then 19 else if j = 9 then 18 else 0
    | 12 => fun j => if j = 9 then 14 else if j = 10 then 23 else 0
    | 13 => fun j => if j = 11 then 22 else 0
    | 14 => fun j => if j = 11 then 13 else if j = 12 then 10 else 0
    | 15 => fun j => if j = 12 then 25 else 0
    | 16 => fun j => if j = 13 then 20 else if j = 14 then 9 else 0
    | 17 => fun j => if j = 14 then 12 else if j = 15 then 23 else 0
    | 18 => fun j => if j = 16 then 20 else 0
    | 19 => fun j => if j = 16 then 7 else if j = 17 then 10 else 0
    | 20 => fun j => if j = 17 then 23 else 0
    | 21 => fun j => if j = 18 then 12 else 0
    | 22 => fun j => if j = 18 then 6 else if j = 19 then 8 else 0
    | 23 => fun j => if j = 19 then 7 else if j = 20 then 8 else 0
    | 24 => fun j => if j = 20 then 13 else 0
    | 25 => fun j => if j = 21 then 7 else 0
    | 26 => fun j => if j = 21 then 3 else if j = 22 then 7 else 0
    | 27 => fun j => if j = 22 then 5 else if j = 23 then 6 else 0
    | 28 => fun j => if j = 23 then 7 else if j = 24 then 5 else 0
    | 29 => fun j => if j = 24 then 6 else 0
    | 30 => fun j => if j = 25 then 3 else 0
    | 31 => fun j => if j = 25 then 2 else if j = 26 then 4 else 0
    | 32 => fun j => if j = 26 then 4 else if j = 27 then 5 else 0
    | 33 => fun j => if j = 27 then 4 else if j = 28 then 5 else 0
    | 34 => fun j => if j = 28 then 5 else if j = 29 then 2 else 0
    | 35 => fun j => if j = 29 then 2 else 0
    | 36 => fun j => if j = 30 then 1 else if j = 31 then 1 else 0
    | 37 => fun j => if j = 31 then 3 else if j = 32 then 3 else 0
    | 38 => fun j => if j = 32 then 4 else if j = 33 then 3 else 0
    | 39 => fun j => if j = 33 then 4 else if j = 34 then 2 else 0
    | 40 => fun j => if j = 34 then 3 else 0
    | 41 => fun j => if j = 37 then 3 else 0
    | 42 => fun j => if j = 37 then 1 else if j = 38 then 3 else 0
    | 43 => fun j => if j = 38 then 2 else if j = 39 then 2 else 0
    | 44 => fun j => if j = 39 then 2 else if j = 40 then 1 else 0
    | 45 => fun j => if j = 41 then 1 else if j = 42 then 1 else 0
    | 46 => fun j => if j = 42 then 1 else if j = 43 then 1 else 0
    | 47 => fun j => if j = 43 then 1 else if j = 44 then 1 else 0
    | _ => fun _ => 0
  p i := match i with
    | 1 => fun j => if j = 0 then 381626193109421927120761125 else 0
    | 2 => fun j => if j = 0 then 320259167081776190096317125 else 0
    | 3 => fun j => if j = 1 then 398211875819596450640881125 else 0
    | 4 => fun j => if j = 1 then 336844849791950713616437125 else if j = 2 then 323327518383158476947539325 else 0
    | 5 => fun j => if j = 3 then 417895638885067724780797125 else 0
    | 6 => fun j => if j = 3 then 356528612857421987756353125 else if j = 4 then 351830238251440830407723925 else 0
    | 7 => fun j => if j = 4 then 290463212223795093383279925 else 0
    | 8 => fun j => if j = 5 then 440689105695336141389876325 else 0
    | 9 => fun j => if j = 5 then 379322079667690404365432325 else if j = 6 then 378933992357544171688984725 else 0
    | 10 => fun j => if j = 6 then 317566966329898434664540725 else if j = 7 then 295564191593374656426555453 else 0
    | 11 => fun j => if j = 8 then 441095520472049790284398725 else if j = 9 then 406144652302733608379691525 else 0
    | 12 => fun j => if j = 9 then 344777626275087871355247525 else if j = 10 then 310668674097829215301262085 else 0
    | 13 => fun j => if j = 11 then 447312351210951115799465925 else 0
    | 14 => fun j => if j = 11 then 385945325183305378775021925 else if j = 12 then 366697539157299765230757765 else 0
    | 15 => fun j => if j = 12 then 305330513129654028206313765 else 0
    | 16 => fun j => if j = 13 then 447748991737988452886013645 else if j = 14 then 412262432926754876421766725 else 0
    | 17 => fun j => if j = 14 then 350895406899109139397322725 else if j = 15 then 304036480020468615799462725 else 0
    | 18 => fun j => if j = 16 then 453664756528335477300404325 else 0
    | 19 => fun j => if j = 16 then 392297730500689740275960325 else if j = 17 then 362182644226388157849776325 else 0
    | 20 => fun j => if j = 17 then 300815618198742420825332325 else 0
    | 21 => fun j => if j = 18 then 475143215638011485258959725 else 0
    | 22 => fun j => if j = 18 then 413776189610365748234515725 else if j = 19 then 403461574352345626860296325 else 0
    | 23 => fun j => if j = 19 then 342094548324699889835852325 else if j = 20 then 338169460128613739014124325 else 0
    | 24 => fun j => if j = 20 then 276802434100968001989680325 else 0
    | 25 => fun j => if j = 21 then 495598890980560064267107725 else 0
    | 26 => fun j => if j = 21 then 434231864952914327242663725 else if j = 22 then 434097274529177406168411525 else 0
    | 27 => fun j => if j = 22 then 372968257549201717159641045 else if j = 23 then 372730248501531669143967525 else 0
    | 28 => fun j => if j = 23 then 311363222473885932119523525 else if j = 24 then 309770359617576667994535525 else 0
    | 29 => fun j => if j = 24 then 248526602399631868608590325 else 0
    | 30 => fun j => if j = 25 then 521899044992408237277583725 else 0
    | 31 => fun j => if j = 25 then 460532018964762500253139725 else if j = 26 then 460532018964762500253139725 else 0
    | 32 => fun j => if j = 26 then 409887857200513890103119375 else if j = 27 then 399164992937116763228695725 else 0
    | 33 => fun j => if j = 27 then 342108713555756748771396075 else if j = 28 then 337797966909471026204251725 else 0
    | 34 => fun j => if j = 28 then 285035122613286683680804845 else if j = 29 then 276430940881825289179807725 else 0
    | 35 => fun j => if j = 29 then 223401438449067895978377525 else 0
    | 36 => fun j => if j = 30 then 501443369649859658269435725 else if j = 31 then 487434903825813477403241325 else 0
    | 37 => fun j => if j = 31 then 446006041614486611987763325 else if j = 32 then 430366017477169339140099725 else 0
    | 38 => fun j => if j = 32 then 382318326998030286258059475 else if j = 33 then 367781932599839126664045925 else 0
    | 39 => fun j => if j = 33 then 315451977490536501515043525 else if j = 34 then 315451977490536501515043525 else 0
    | 40 => fun j => if j = 34 then 259198870298527909242636525 else 0
    | 41 => fun j => if j = 37 then 453527786052739409820042525 else 0
    | 42 => fun j => if j = 37 then 402388597696367962299672525 else if j = 38 then 402388597696367962299672525 else 0
    | 43 => fun j => if j = 38 then 341021571668722225275228525 else if j = 39 then 341021571668722225275228525 else 0
    | 44 => fun j => if j = 39 then 294996302147987922506895525 else if j = 40 then 279654545641076488250784525 else 0
    | 45 => fun j => if j = 41 then 433072110710190830811894525 else if j = 42 then 433072110710190830811894525 else 0
    | 46 => fun j => if j = 42 then 371705084682545093787450525 else if j = 43 then 371705084682545093787450525 else 0
    | 47 => fun j => if j = 43 then 310338058654899356763006525 else if j = 44 then 310338058654899356763006525 else 0
    | _ => fun _ => 0

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma arch48_batch0 : allBelow (fun i => arch48.validAt (0+i)) 14 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma arch48_batch14 : allBelow (fun i => arch48.validAt (14+i)) 14 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma arch48_batch28 : allBelow (fun i => arch48.validAt (28+i)) 14 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma arch48_batch42 : allBelow (fun i => arch48.validAt (42+i)) 6 = true := by
  decide +kernel

lemma arch48_valid : arch48.test = true := by
  apply test_of (by decide)
  have h0 : allBelow arch48.validAt 0 = true := rfl
  have h14 := add_test h0 arch48_batch0
  have h28 := add_test h14 arch48_batch14
  have h42 := add_test h28 arch48_batch28
  have h48 := add_test h42 arch48_batch42
  exact h48

lemma arch48_win : Wins (by decide : 0 < 48) (317/100 - 1/2) := by
  apply (win arch48_valid (by decide) ⟨30,by decide⟩).mono
  change 317/100 - 1/2 ≤ (532126882663682526781657725:ℝ) / (2 * (30683513013822868512222000:ℕ)) - (368202156165874422146664000:ℝ) / (2 * (30683513013822868512222000:ℕ))
  norm_num


def arch95 : Grid where
  n := 95
  half := 13882668966156930040725
  mass := 55296
  edge := 166592027593883160488700
  x i := match i with
    | 0 => 166592027593883160488700
    | 1 => 180474696560040090529425
    | 2 => 152709358627726230447975
    | 3 => 194357365526197020570150
    | 4 => 166592027593883160488700
    | 5 => 138826689661569300407250
    | 6 => 208240034492353950610875
    | 7 => 180474696560040090529425
    | 8 => 152709358627726230447975
    | 9 => 124944020695412370366525
    | 10 => 194357365526197020570150
    | 11 => 166592027593883160488700
    | 12 => 138826689661569300407250
    | 13 => 208240034492353950610875
    | 14 => 180474696560040090529425
    | 15 => 152709358627726230447975
    | 16 => 124944020695412370366525
    | 17 => 194357365526197020570150
    | 18 => 166592027593883160488700
    | 19 => 138826689661569300407250
    | 20 => 208240034492353950610875
    | 21 => 180474696560040090529425
    | 22 => 152709358627726230447975
    | 23 => 124944020695412370366525
    | 24 => 222122703458510880651600
    | 25 => 194357365526197020570150
    | 26 => 166592027593883160488700
    | 27 => 138826689661569300407250
    | 28 => 111061351729255440325800
    | 29 => 208240034492353950610875
    | 30 => 180474696560040090529425
    | 31 => 152709358627726230447975
    | 32 => 124944020695412370366525
    | 33 => 222122703458510880651600
    | 34 => 194357365526197020570150
    | 35 => 166592027593883160488700
    | 36 => 138826689661569300407250
    | 37 => 111061351729255440325800
    | 38 => 236005372424667810692325
    | 39 => 208240034492353950610875
    | 40 => 180474696560040090529425
    | 41 => 152709358627726230447975
    | 42 => 124944020695412370366525
    | 43 => 97178682763098510285075
    | 44 => 222122703458510880651600
    | 45 => 194357365526197020570150
    | 46 => 166592027593883160488700
    | 47 => 138826689661569300407250
    | 48 => 111061351729255440325800
    | 49 => 236005372424667810692325
    | 50 => 208240034492353950610875
    | 51 => 180474696560040090529425
    | 52 => 152709358627726230447975
    | 53 => 124944020695412370366525
    | 54 => 97178682763098510285075
    | 55 => 249888041390824740733050
    | 56 => 222122703458510880651600
    | 57 => 194357365526197020570150
    | 58 => 166592027593883160488700
    | 59 => 138826689661569300407250
    | 60 => 111061351729255440325800
    | 61 => 83296013796941580244350
    | 62 => 263770710356981670773775
    | 63 => 236005372424667810692325
    | 64 => 208240034492353950610875
    | 65 => 180474696560040090529425
    | 66 => 152709358627726230447975
    | 67 => 124944020695412370366525
    | 68 => 97178682763098510285075
    | 69 => 69413344830784650203625
    | 70 => 249888041390824740733050
    | 71 => 222122703458510880651600
    | 72 => 194357365526197020570150
    | 73 => 166592027593883160488700
    | 74 => 138826689661569300407250
    | 75 => 111061351729255440325800
    | 76 => 83296013796941580244350
    | 77 => 236005372424667810692325
    | 78 => 208240034492353950610875
    | 79 => 180474696560040090529425
    | 80 => 152709358627726230447975
    | 81 => 124944020695412370366525
    | 82 => 97178682763098510285075
    | 83 => 222122703458510880651600
    | 84 => 194357365526197020570150
    | 85 => 166592027593883160488700
    | 86 => 138826689661569300407250
    | 87 => 111061351729255440325800
    | 88 => 208240034492353950610875
    | 89 => 180474696560040090529425
    | 90 => 152709358627726230447975
    | 91 => 124944020695412370366525
    | 92 => 194357365526197020570150
    | 93 => 166592027593883160488700
    | 94 => 138826689661569300407250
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
    | 9 => 4
    | 10 => 5
    | 11 => 5
    | 12 => 5
    | 13 => 6
    | 14 => 6
    | 15 => 6
    | 16 => 6
    | 17 => 7
    | 18 => 7
    | 19 => 7
    | 20 => 8
    | 21 => 8
    | 22 => 8
    | 23 => 8
    | 24 => 9
    | 25 => 9
    | 26 => 9
    | 27 => 9
    | 28 => 9
    | 29 => 10
    | 30 => 10
    | 31 => 10
    | 32 => 10
    | 33 => 11
    | 34 => 11
    | 35 => 11
    | 36 => 11
    | 37 => 11
    | 38 => 12
    | 39 => 12
    | 40 => 12
    | 41 => 12
    | 42 => 12
    | 43 => 12
    | 44 => 13
    | 45 => 13
    | 46 => 13
    | 47 => 13
    | 48 => 13
    | 49 => 14
    | 50 => 14
    | 51 => 14
    | 52 => 14
    | 53 => 14
    | 54 => 14
    | 55 => 15
    | 56 => 15
    | 57 => 15
    | 58 => 15
    | 59 => 15
    | 60 => 15
    | 61 => 15
    | 62 => 16
    | 63 => 16
    | 64 => 16
    | 65 => 16
    | 66 => 16
    | 67 => 16
    | 68 => 16
    | 69 => 16
    | 70 => 17
    | 71 => 17
    | 72 => 17
    | 73 => 17
    | 74 => 17
    | 75 => 17
    | 76 => 17
    | 77 => 18
    | 78 => 18
    | 79 => 18
    | 80 => 18
    | 81 => 18
    | 82 => 18
    | 83 => 19
    | 84 => 19
    | 85 => 19
    | 86 => 19
    | 87 => 19
    | 88 => 20
    | 89 => 20
    | 90 => 20
    | 91 => 20
    | 92 => 21
    | 93 => 21
    | 94 => 21
    | _ => 0
  f i := match i with
    | 1 => fun j => if j = 0 then 2598912 else 0
    | 2 => fun j => if j = 0 then 2598912 else 0
    | 3 => fun j => if j = 1 then 1271808 else 0
    | 4 => fun j => if j = 1 then 1271808 else if j = 2 then 1271808 else 0
    | 5 => fun j => if j = 2 then 1271808 else 0
    | 6 => fun j => if j = 3 then 608256 else 0
    | 7 => fun j => if j = 3 then 608256 else if j = 4 then 1251328 else 0
    | 8 => fun j => if j = 4 then 1236992 else if j = 5 then 608256 else 0
    | 9 => fun j => if j = 5 then 608256 else 0
    | 10 => fun j => if j = 6 then 552960 else if j = 7 then 894976 else 0
    | 11 => fun j => if j = 7 then 909312 else if j = 8 then 894976 else 0
    | 12 => fun j => if j = 8 then 894976 else if j = 9 then 552960 else 0
    | 13 => fun j => if j = 10 then 972800 else 0
    | 14 => fun j => if j = 10 then 419840 else if j = 11 then 874496 else 0
    | 15 => fun j => if j = 11 then 874496 else if j = 12 then 419840 else 0
    | 16 => fun j => if j = 12 then 972800 else 0
    | 17 => fun j => if j = 13 then 917504 else if j = 14 then 619520 else 0
    | 18 => fun j => if j = 14 then 619520 else if j = 15 then 619520 else 0
    | 19 => fun j => if j = 15 then 619520 else if j = 16 then 917504 else 0
    | 20 => fun j => if j = 17 then 1199616 else 0
    | 21 => fun j => if j = 17 then 282112 else if j = 18 then 591872 else 0
    | 22 => fun j => if j = 18 then 591872 else if j = 19 then 282112 else 0
    | 23 => fun j => if j = 19 then 1199616 else 0
    | 24 => fun j => if j = 20 then 572160 else 0
    | 25 => fun j => if j = 20 then 572160 else if j = 21 then 409344 else 0
    | 26 => fun j => if j = 21 then 409344 else if j = 22 then 409344 else 0
    | 27 => fun j => if j = 22 then 409344 else if j = 23 then 572160 else 0
    | 28 => fun j => if j = 23 then 572160 else 0
    | 29 => fun j => if j = 24 then 516864 else if j = 25 then 463104 else 0
    | 30 => fun j => if j = 25 then 463104 else if j = 26 then 381696 else 0
    | 31 => fun j => if j = 26 then 381696 else if j = 27 then 463104 else 0
    | 32 => fun j => if j = 27 then 463104 else if j = 28 then 516864 else 0
    | 33 => fun j => if j = 29 then 720768 else 0
    | 34 => fun j => if j = 29 then 203904 else if j = 30 then 394752 else 0
    | 35 => fun j => if j = 30 then 394752 else if j = 31 then 394752 else 0
    | 36 => fun j => if j = 31 then 394752 else if j = 32 then 203904 else 0
    | 37 => fun j => if j = 32 then 720768 else 0
    | 38 => fun j => if j = 33 then 332736 else 0
    | 39 => fun j => if j = 33 then 332736 else if j = 34 then 271680 else 0
    | 40 => fun j => if j = 34 then 271680 else if j = 35 then 367104 else 0
    | 41 => fun j => if j = 35 then 367104 else if j = 36 then 271680 else 0
    | 42 => fun j => if j = 36 then 271680 else if j = 37 then 332736 else 0
    | 43 => fun j => if j = 37 then 332736 else 0
    | 44 => fun j => if j = 38 then 277440 else if j = 39 then 274560 else 0
    | 45 => fun j => if j = 39 then 274560 else if j = 40 then 291744 else 0
    | 46 => fun j => if j = 40 then 291744 else if j = 41 then 291744 else 0
    | 47 => fun j => if j = 41 then 291744 else if j = 42 then 274560 else 0
    | 48 => fun j => if j = 42 then 274560 else if j = 43 then 277440 else 0
    | 49 => fun j => if j = 44 then 387072 else 0
    | 50 => fun j => if j = 44 then 109632 else if j = 45 then 255504 else 0
    | 51 => fun j => if j = 45 then 255504 else if j = 46 then 264096 else 0
    | 52 => fun j => if j = 46 then 264096 else if j = 47 then 255504 else 0
    | 53 => fun j => if j = 47 then 255504 else if j = 48 then 109632 else 0
    | 54 => fun j => if j = 48 then 387072 else 0
    | 55 => fun j => if j = 49 then 165888 else 0
    | 56 => fun j => if j = 49 then 165888 else if j = 50 then 154920 else 0
    | 57 => fun j => if j = 50 then 154920 else if j = 51 then 232152 else 0
    | 58 => fun j => if j = 51 then 232152 else if j = 52 then 232152 else 0
    | 59 => fun j => if j = 52 then 232152 else if j = 53 then 154920 else 0
    | 60 => fun j => if j = 53 then 154920 else if j = 54 then 165888 else 0
    | 61 => fun j => if j = 54 then 165888 else 0
    | 62 => fun j => if j = 55 then 55296 else 0
    | 63 => fun j => if j = 55 then 55296 else if j = 56 then 132756 else 0
    | 64 => fun j => if j = 56 then 132756 else if j = 57 then 165888 else 0
    | 65 => fun j => if j = 57 then 165888 else if j = 58 then 204504 else 0
    | 66 => fun j => if j = 58 then 204504 else if j = 59 then 165888 else 0
    | 67 => fun j => if j = 59 then 165888 else if j = 60 then 132756 else 0
    | 68 => fun j => if j = 60 then 132756 else if j = 61 then 55296 else 0
    | 69 => fun j => if j = 61 then 55296 else 0
    | 70 => fun j => if j = 63 then 66378 else 0
    | 71 => fun j => if j = 63 then 66378 else if j = 64 then 121674 else 0
    | 72 => fun j => if j = 64 then 121674 else if j = 65 then 157548 else 0
    | 73 => fun j => if j = 65 then 157548 else if j = 66 then 157548 else 0
    | 74 => fun j => if j = 66 then 157548 else if j = 67 then 121674 else 0
    | 75 => fun j => if j = 67 then 121674 else if j = 68 then 66378 else 0
    | 76 => fun j => if j = 68 then 66378 else 0
    | 77 => fun j => if j = 70 then 11082 else if j = 71 then 71919 else 0
    | 78 => fun j => if j = 71 then 60837 else if j = 72 then 111963 else 0
    | 79 => fun j => if j = 72 then 111963 else if j = 73 then 129900 else 0
    | 80 => fun j => if j = 73 then 129900 else if j = 74 then 111963 else 0
    | 81 => fun j => if j = 74 then 111963 else if j = 75 then 60837 else 0
    | 82 => fun j => if j = 75 then 71919 else if j = 76 then 11082 else 0
    | 83 => fun j => if j = 77 then 27705 else if j = 78 then 69063 else 0
    | 84 => fun j => if j = 78 then 48441 else if j = 79 then 96825 else 0
    | 85 => fun j => if j = 79 then 89742 else if j = 80 then 89742 else 0
    | 86 => fun j => if j = 80 then 96825 else if j = 81 then 48441 else 0
    | 87 => fun j => if j = 81 then 69063 else if j = 82 then 27705 else 0
    | 88 => fun j => if j = 83 then 41472 else if j = 84 then 41472 else 0
    | 89 => fun j => if j = 84 then 48498 else if j = 85 then 62094 else 0
    | 90 => fun j => if j = 85 then 62094 else if j = 86 then 48498 else 0
    | 91 => fun j => if j = 86 then 41472 else if j = 87 then 41472 else 0
    | 92 => fun j => if j = 88 then 27648 else if j = 89 then 27648 else 0
    | 93 => fun j => if j = 89 then 27648 else if j = 90 then 27648 else 0
    | 94 => fun j => if j = 90 then 27648 else if j = 91 then 27648 else 0
    | _ => fun _ => 0
  p i := match i with
    | 1 => fun j => if j = 0 then 180474696560040090529425 else 0
    | 2 => fun j => if j = 0 then 152709358627726230447975 else 0
    | 3 => fun j => if j = 1 then 194357365526197020570150 else 0
    | 4 => fun j => if j = 1 then 166592027593883160488700 else if j = 2 then 166592027593883160488700 else 0
    | 5 => fun j => if j = 2 then 138826689661569300407250 else 0
    | 6 => fun j => if j = 3 then 208240034492353950610875 else 0
    | 7 => fun j => if j = 3 then 180474696560040090529425 else if j = 4 then 180315647979413088057600 else 0
    | 8 => fun j => if j = 4 then 152709358627726230447975 else if j = 5 then 152709358627726230447975 else 0
    | 9 => fun j => if j = 5 then 124944020695412370366525 else 0
    | 10 => fun j => if j = 6 then 208240034492353950610875 else if j = 7 then 194357365526197020570150 else 0
    | 11 => fun j => if j = 7 then 166592027593883160488700 else if j = 8 then 166592027593883160488700 else 0
    | 12 => fun j => if j = 8 then 138826689661569300407250 else if j = 9 then 124944020695412370366525 else 0
    | 13 => fun j => if j = 10 then 208240034492353950610875 else 0
    | 14 => fun j => if j = 10 then 180474696560040090529425 else if j = 11 then 180474696560040090529425 else 0
    | 15 => fun j => if j = 11 then 152709358627726230447975 else if j = 12 then 152709358627726230447975 else 0
    | 16 => fun j => if j = 12 then 124944020695412370366525 else 0
    | 17 => fun j => if j = 13 then 208240034492353950610875 else if j = 14 then 194357365526197020570150 else 0
    | 18 => fun j => if j = 14 then 166592027593883160488700 else if j = 15 then 166592027593883160488700 else 0
    | 19 => fun j => if j = 15 then 138826689661569300407250 else if j = 16 then 124944020695412370366525 else 0
    | 20 => fun j => if j = 17 then 208240034492353950610875 else 0
    | 21 => fun j => if j = 17 then 180474696560040090529425 else if j = 18 then 180474696560040090529425 else 0
    | 22 => fun j => if j = 18 then 152709358627726230447975 else if j = 19 then 152709358627726230447975 else 0
    | 23 => fun j => if j = 19 then 124944020695412370366525 else 0
    | 24 => fun j => if j = 20 then 222122703458510880651600 else 0
    | 25 => fun j => if j = 20 then 194357365526197020570150 else if j = 21 then 194357365526197020570150 else 0
    | 26 => fun j => if j = 21 then 166592027593883160488700 else if j = 22 then 166592027593883160488700 else 0
    | 27 => fun j => if j = 22 then 138826689661569300407250 else if j = 23 then 138826689661569300407250 else 0
    | 28 => fun j => if j = 23 then 111061351729255440325800 else 0
    | 29 => fun j => if j = 24 then 222122703458510880651600 else if j = 25 then 208240034492353950610875 else 0
    | 30 => fun j => if j = 25 then 180474696560040090529425 else if j = 26 then 180474696560040090529425 else 0
    | 31 => fun j => if j = 26 then 152709358627726230447975 else if j = 27 then 152709358627726230447975 else 0
    | 32 => fun j => if j = 27 then 124944020695412370366525 else if j = 28 then 111061351729255440325800 else 0
    | 33 => fun j => if j = 29 then 222122703458510880651600 else 0
    | 34 => fun j => if j = 29 then 194357365526197020570150 else if j = 30 then 194357365526197020570150 else 0
    | 35 => fun j => if j = 30 then 166592027593883160488700 else if j = 31 then 166592027593883160488700 else 0
    | 36 => fun j => if j = 31 then 138826689661569300407250 else if j = 32 then 138826689661569300407250 else 0
    | 37 => fun j => if j = 32 then 111061351729255440325800 else 0
    | 38 => fun j => if j = 33 then 236005372424667810692325 else 0
    | 39 => fun j => if j = 33 then 208240034492353950610875 else if j = 34 then 208240034492353950610875 else 0
    | 40 => fun j => if j = 34 then 180474696560040090529425 else if j = 35 then 180474696560040090529425 else 0
    | 41 => fun j => if j = 35 then 152709358627726230447975 else if j = 36 then 152709358627726230447975 else 0
    | 42 => fun j => if j = 36 then 124944020695412370366525 else if j = 37 then 124944020695412370366525 else 0
    | 43 => fun j => if j = 37 then 97178682763098510285075 else 0
    | 44 => fun j => if j = 38 then 236005372424667810692325 else if j = 39 then 222122703458510880651600 else 0
    | 45 => fun j => if j = 39 then 194357365526197020570150 else if j = 40 then 194357365526197020570150 else 0
    | 46 => fun j => if j = 40 then 166592027593883160488700 else if j = 41 then 166592027593883160488700 else 0
    | 47 => fun j => if j = 41 then 138826689661569300407250 else if j = 42 then 138826689661569300407250 else 0
    | 48 => fun j => if j = 42 then 111061351729255440325800 else if j = 43 then 97178682763098510285075 else 0
    | 49 => fun j => if j = 44 then 236005372424667810692325 else 0
    | 50 => fun j => if j = 44 then 208240034492353950610875 else if j = 45 then 208240034492353950610875 else 0
    | 51 => fun j => if j = 45 then 180474696560040090529425 else if j = 46 then 180474696560040090529425 else 0
    | 52 => fun j => if j = 46 then 152709358627726230447975 else if j = 47 then 152709358627726230447975 else 0
    | 53 => fun j => if j = 47 then 124944020695412370366525 else if j = 48 then 124944020695412370366525 else 0
    | 54 => fun j => if j = 48 then 97178682763098510285075 else 0
    | 55 => fun j => if j = 49 then 249888041390824740733050 else 0
    | 56 => fun j => if j = 49 then 222122703458510880651600 else if j = 50 then 222122703458510880651600 else 0
    | 57 => fun j => if j = 50 then 194357365526197020570150 else if j = 51 then 194357365526197020570150 else 0
    | 58 => fun j => if j = 51 then 166592027593883160488700 else if j = 52 then 166592027593883160488700 else 0
    | 59 => fun j => if j = 52 then 138826689661569300407250 else if j = 53 then 138826689661569300407250 else 0
    | 60 => fun j => if j = 53 then 111061351729255440325800 else if j = 54 then 111061351729255440325800 else 0
    | 61 => fun j => if j = 54 then 83296013796941580244350 else 0
    | 62 => fun j => if j = 55 then 263770710356981670773775 else 0
    | 63 => fun j => if j = 55 then 236005372424667810692325 else if j = 56 then 236005372424667810692325 else 0
    | 64 => fun j => if j = 56 then 208240034492353950610875 else if j = 57 then 208240034492353950610875 else 0
    | 65 => fun j => if j = 57 then 180474696560040090529425 else if j = 58 then 180474696560040090529425 else 0
    | 66 => fun j => if j = 58 then 152709358627726230447975 else if j = 59 then 152709358627726230447975 else 0
    | 67 => fun j => if j = 59 then 124944020695412370366525 else if j = 60 then 124944020695412370366525 else 0
    | 68 => fun j => if j = 60 then 97178682763098510285075 else if j = 61 then 97178682763098510285075 else 0
    | 69 => fun j => if j = 61 then 69413344830784650203625 else 0
    | 70 => fun j => if j = 63 then 249888041390824740733050 else 0
    | 71 => fun j => if j = 63 then 222122703458510880651600 else if j = 64 then 222122703458510880651600 else 0
    | 72 => fun j => if j = 64 then 194357365526197020570150 else if j = 65 then 194357365526197020570150 else 0
    | 73 => fun j => if j = 65 then 166592027593883160488700 else if j = 66 then 166592027593883160488700 else 0
    | 74 => fun j => if j = 66 then 138826689661569300407250 else if j = 67 then 138826689661569300407250 else 0
    | 75 => fun j => if j = 67 then 111061351729255440325800 else if j = 68 then 111061351729255440325800 else 0
    | 76 => fun j => if j = 68 then 83296013796941580244350 else 0
    | 77 => fun j => if j = 70 then 249888041390824740733050 else if j = 71 then 233866191714661399330775 else 0
    | 78 => fun j => if j = 71 then 208240034492353950610875 else if j = 72 then 208240034492353950610875 else 0
    | 79 => fun j => if j = 72 then 180474696560040090529425 else if j = 73 then 180474696560040090529425 else 0
    | 80 => fun j => if j = 73 then 152709358627726230447975 else if j = 74 then 152709358627726230447975 else 0
    | 81 => fun j => if j = 74 then 124944020695412370366525 else if j = 75 then 124944020695412370366525 else 0
    | 82 => fun j => if j = 75 then 99317863473104921646625 else if j = 76 then 83296013796941580244350 else 0
    | 83 => fun j => if j = 77 then 236005372424667810692325 else if j = 78 then 216553594909687664938725 else 0
    | 84 => fun j => if j = 78 then 196387277053359745028325 else if j = 79 then 193341812267355920281191 else 0
    | 85 => fun j => if j = 79 then 166592027593883160488700 else if j = 80 then 166592027593883160488700 else 0
    | 86 => fun j => if j = 80 then 139842242920410400696209 else if j = 81 then 136796778134406575949075 else 0
    | 87 => fun j => if j = 81 then 116630460278078656038675 else if j = 82 then 97178682763098510285075 else 0
    | 88 => fun j => if j = 83 then 222122703458510880651600 else if j = 84 then 194357365526197020570150 else 0
    | 89 => fun j => if j = 84 then 194357365526197020570150 else if j = 85 then 169631753932400080333350 else 0
    | 90 => fun j => if j = 85 then 163552301255366240644050 else if j = 86 then 138826689661569300407250 else 0
    | 91 => fun j => if j = 86 then 138826689661569300407250 else if j = 87 then 111061351729255440325800 else 0
    | 92 => fun j => if j = 88 then 208240034492353950610875 else if j = 89 then 180474696560040090529425 else 0
    | 93 => fun j => if j = 89 then 180474696560040090529425 else if j = 90 then 152709358627726230447975 else 0
    | 94 => fun j => if j = 90 then 152709358627726230447975 else if j = 91 then 124944020695412370366525 else 0
    | _ => fun _ => 0

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma arch95_batch0 : allBelow (fun i => arch95.validAt (0+i)) 14 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma arch95_batch14 : allBelow (fun i => arch95.validAt (14+i)) 14 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma arch95_batch28 : allBelow (fun i => arch95.validAt (28+i)) 14 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma arch95_batch42 : allBelow (fun i => arch95.validAt (42+i)) 14 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma arch95_batch56 : allBelow (fun i => arch95.validAt (56+i)) 14 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma arch95_batch70 : allBelow (fun i => arch95.validAt (70+i)) 14 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma arch95_batch84 : allBelow (fun i => arch95.validAt (84+i)) 11 = true := by
  decide +kernel

lemma arch95_valid : arch95.test = true := by
  apply test_of (by decide)
  have h0 : allBelow arch95.validAt 0 = true := rfl
  have h14 := add_test h0 arch95_batch0
  have h28 := add_test h14 arch95_batch14
  have h42 := add_test h28 arch95_batch28
  have h56 := add_test h42 arch95_batch42
  have h70 := add_test h56 arch95_batch56
  have h84 := add_test h70 arch95_batch70
  have h95 := add_test h84 arch95_batch84
  exact h95

lemma arch95_win : Wins (by decide : 0 < 95) (4 - 1/2) := by
  apply (win arch95_valid (by decide) ⟨62,by decide⟩).mono
  change 4 - 1/2 ≤ (263770710356981670773775:ℝ) / (2 * (13882668966156930040725:ℕ)) - (166592027593883160488700:ℝ) / (2 * (13882668966156930040725:ℕ))
  norm_num


end BlockStack.Grid

namespace BlockStack.Grid

def span131 : ℕ := 25189221583331997769702465277138847987161772807154063091616121381017316375511268766032833280

def arch131 : Grid where
  n := 131
  half := 25189221583331997769702465277138847987161772807154063091616121381017316375511268766032833280
  mass := 62259200
  edge := 302270658999983973236429583325666175845941273685848757099393456572207796506135225192393999360
  x i := match i with
    | 0 => 12 * span131
    | 1 => 13 * span131
    | 2 => 11 * span131
    | 3 => 14 * span131
    | 4 => 12 * span131
    | 5 => 10 * span131
    | 6 => 15 * span131
    | 7 => 13 * span131
    | 8 => 11 * span131
    | 9 => 9 * span131
    | 10 => 14 * span131
    | 11 => 12 * span131
    | 12 => 10 * span131
    | 13 => 15 * span131
    | 14 => 13 * span131
    | 15 => 11 * span131
    | 16 => 9 * span131
    | 17 => 14 * span131
    | 18 => 12 * span131
    | 19 => 10 * span131
    | 20 => 15 * span131
    | 21 => 13 * span131
    | 22 => 11 * span131
    | 23 => 9 * span131
    | 24 => 16 * span131
    | 25 => 14 * span131
    | 26 => 12 * span131
    | 27 => 10 * span131
    | 28 => 8 * span131
    | 29 => 15 * span131
    | 30 => 13 * span131
    | 31 => 11 * span131
    | 32 => 9 * span131
    | 33 => 16 * span131
    | 34 => 14 * span131
    | 35 => 12 * span131
    | 36 => 10 * span131
    | 37 => 8 * span131
    | 38 => 15 * span131
    | 39 => 13 * span131
    | 40 => 11 * span131
    | 41 => 9 * span131
    | 42 => 16 * span131
    | 43 => 14 * span131
    | 44 => 12 * span131
    | 45 => 10 * span131
    | 46 => 8 * span131
    | 47 => 17 * span131
    | 48 => 15 * span131
    | 49 => 13 * span131
    | 50 => 11 * span131
    | 51 => 9 * span131
    | 52 => 7 * span131
    | 53 => 16 * span131
    | 54 => 14 * span131
    | 55 => 12 * span131
    | 56 => 10 * span131
    | 57 => 8 * span131
    | 58 => 17 * span131
    | 59 => 15 * span131
    | 60 => 13 * span131
    | 61 => 11 * span131
    | 62 => 9 * span131
    | 63 => 7 * span131
    | 64 => 18 * span131
    | 65 => 16 * span131
    | 66 => 14 * span131
    | 67 => 12 * span131
    | 68 => 10 * span131
    | 69 => 8 * span131
    | 70 => 6 * span131
    | 71 => 17 * span131
    | 72 => 15 * span131
    | 73 => 13 * span131
    | 74 => 11 * span131
    | 75 => 9 * span131
    | 76 => 7 * span131
    | 77 => 18 * span131
    | 78 => 16 * span131
    | 79 => 14 * span131
    | 80 => 12 * span131
    | 81 => 10 * span131
    | 82 => 8 * span131
    | 83 => 6 * span131
    | 84 => 19 * span131
    | 85 => 17 * span131
    | 86 => 15 * span131
    | 87 => 13 * span131
    | 88 => 11 * span131
    | 89 => 9 * span131
    | 90 => 7 * span131
    | 91 => 5 * span131
    | 92 => 20 * span131
    | 93 => 18 * span131
    | 94 => 16 * span131
    | 95 => 14 * span131
    | 96 => 12 * span131
    | 97 => 10 * span131
    | 98 => 8 * span131
    | 99 => 6 * span131
    | 100 => 4 * span131
    | 101 => 19 * span131
    | 102 => 17 * span131
    | 103 => 15 * span131
    | 104 => 13 * span131
    | 105 => 11 * span131
    | 106 => 9 * span131
    | 107 => 7 * span131
    | 108 => 5 * span131
    | 109 => 18 * span131
    | 110 => 16 * span131
    | 111 => 14 * span131
    | 112 => 12 * span131
    | 113 => 10 * span131
    | 114 => 8 * span131
    | 115 => 6 * span131
    | 116 => 17 * span131
    | 117 => 15 * span131
    | 118 => 13 * span131
    | 119 => 11 * span131
    | 120 => 9 * span131
    | 121 => 7 * span131
    | 122 => 16 * span131
    | 123 => 14 * span131
    | 124 => 12 * span131
    | 125 => 10 * span131
    | 126 => 8 * span131
    | 127 => 15 * span131
    | 128 => 13 * span131
    | 129 => 11 * span131
    | 130 => 9 * span131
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
    | 9 => 4
    | 10 => 5
    | 11 => 5
    | 12 => 5
    | 13 => 6
    | 14 => 6
    | 15 => 6
    | 16 => 6
    | 17 => 7
    | 18 => 7
    | 19 => 7
    | 20 => 8
    | 21 => 8
    | 22 => 8
    | 23 => 8
    | 24 => 9
    | 25 => 9
    | 26 => 9
    | 27 => 9
    | 28 => 9
    | 29 => 10
    | 30 => 10
    | 31 => 10
    | 32 => 10
    | 33 => 11
    | 34 => 11
    | 35 => 11
    | 36 => 11
    | 37 => 11
    | 38 => 12
    | 39 => 12
    | 40 => 12
    | 41 => 12
    | 42 => 13
    | 43 => 13
    | 44 => 13
    | 45 => 13
    | 46 => 13
    | 47 => 14
    | 48 => 14
    | 49 => 14
    | 50 => 14
    | 51 => 14
    | 52 => 14
    | 53 => 15
    | 54 => 15
    | 55 => 15
    | 56 => 15
    | 57 => 15
    | 58 => 16
    | 59 => 16
    | 60 => 16
    | 61 => 16
    | 62 => 16
    | 63 => 16
    | 64 => 17
    | 65 => 17
    | 66 => 17
    | 67 => 17
    | 68 => 17
    | 69 => 17
    | 70 => 17
    | 71 => 18
    | 72 => 18
    | 73 => 18
    | 74 => 18
    | 75 => 18
    | 76 => 18
    | 77 => 19
    | 78 => 19
    | 79 => 19
    | 80 => 19
    | 81 => 19
    | 82 => 19
    | 83 => 19
    | 84 => 20
    | 85 => 20
    | 86 => 20
    | 87 => 20
    | 88 => 20
    | 89 => 20
    | 90 => 20
    | 91 => 20
    | 92 => 21
    | 93 => 21
    | 94 => 21
    | 95 => 21
    | 96 => 21
    | 97 => 21
    | 98 => 21
    | 99 => 21
    | 100 => 21
    | 101 => 22
    | 102 => 22
    | 103 => 22
    | 104 => 22
    | 105 => 22
    | 106 => 22
    | 107 => 22
    | 108 => 22
    | 109 => 23
    | 110 => 23
    | 111 => 23
    | 112 => 23
    | 113 => 23
    | 114 => 23
    | 115 => 23
    | 116 => 24
    | 117 => 24
    | 118 => 24
    | 119 => 24
    | 120 => 24
    | 121 => 24
    | 122 => 25
    | 123 => 25
    | 124 => 25
    | 125 => 25
    | 126 => 25
    | 127 => 26
    | 128 => 26
    | 129 => 26
    | 130 => 26
    | _ => 0
  f i := match i with
    | 1 => fun j => if j = 0 then 4046848000 else 0
    | 2 => fun j => if j = 0 then 4046848000 else 0
    | 3 => fun j => if j = 1 then 1992294400 else 0
    | 4 => fun j => if j = 1 then 1992294400 else if j = 2 then 1992294400 else 0
    | 5 => fun j => if j = 2 then 1992294400 else 0
    | 6 => fun j => if j = 3 then 965017600 else 0
    | 7 => fun j => if j = 3 then 965017600 else if j = 4 then 1961164800 else 0
    | 8 => fun j => if j = 4 then 1961164800 else if j = 5 then 965017600 else 0
    | 9 => fun j => if j = 5 then 965017600 else 0
    | 10 => fun j => if j = 6 then 902758400 else if j = 7 then 1016987648 else 0
    | 11 => fun j => if j = 7 then 1846935552 else if j = 8 then 1431961600 else 0
    | 12 => fun j => if j = 8 then 1431961600 else if j = 9 then 902758400 else 0
    | 13 => fun j => if j = 10 then 1380122624 else 0
    | 14 => fun j => if j = 10 then 477364224 else if j = 11 then 2023292928 else 0
    | 15 => fun j => if j = 11 then 1193345024 else if j = 12 then 684851200 else 0
    | 16 => fun j => if j = 12 then 1587609600 else 0
    | 17 => fun j => if j = 13 then 1317863424 else if j = 14 then 1219198976 else 0
    | 18 => fun j => if j = 14 then 1219198976 else if j = 15 then 907968512 else 0
    | 19 => fun j => if j = 15 then 907968512 else if j = 16 then 1525350400 else 0
    | 20 => fun j => if j = 17 then 1896333312 else 0
    | 21 => fun j => if j = 17 then 578469888 else if j = 18 then 1032454144 else 0
    | 22 => fun j => if j = 18 then 1032454144 else if j = 19 then 422854656 else 0
    | 23 => fun j => if j = 19 then 1948205056 else 0
    | 24 => fun j => if j = 20 then 917037056 else 0
    | 25 => fun j => if j = 20 then 917037056 else if j = 21 then 774332416 else 0
    | 26 => fun j => if j = 21 then 774332416 else if j = 22 then 696524800 else 0
    | 27 => fun j => if j = 22 then 696524800 else if j = 23 then 942972928 else 0
    | 28 => fun j => if j = 23 then 942972928 else 0
    | 29 => fun j => if j = 24 then 854777856 else if j = 25 then 814555136 else 0
    | 30 => fun j => if j = 25 then 814555136 else if j = 26 then 704299008 else 0
    | 31 => fun j => if j = 26 then 704299008 else if j = 27 then 788619264 else 0
    | 32 => fun j => if j = 27 then 788619264 else if j = 28 then 880713728 else 0
    | 33 => fun j => if j = 29 then 1230925824 else 0
    | 34 => fun j => if j = 29 then 376147968 else if j = 30 then 728297472 else 0
    | 35 => fun j => if j = 30 then 728297472 else if j = 31 then 715329536 else 0
    | 36 => fun j => if j = 31 then 715329536 else if j = 32 then 363180032 else 0
    | 37 => fun j => if j = 32 then 1243893760 else 0
    | 38 => fun j => if j = 33 then 1168666624 else if j = 34 then 521093120 else 0
    | 39 => fun j => if j = 34 then 521093120 else if j = 35 then 690683904 else 0
    | 40 => fun j => if j = 35 then 690683904 else if j = 36 then 508125184 else 0
    | 41 => fun j => if j = 36 then 508125184 else if j = 37 then 1181634560 else 0
    | 42 => fun j => if j = 38 then 1398083584 else 0
    | 43 => fun j => if j = 38 then 229416960 else if j = 39 then 574758912 else 0
    | 44 => fun j => if j = 39 then 574758912 else if j = 40 then 568274944 else 0
    | 45 => fun j => if j = 40 then 568274944 else if j = 41 then 222932992 else 0
    | 46 => fun j => if j = 41 then 1404567552 else 0
    | 47 => fun j => if j = 42 then 667912192 else 0
    | 48 => fun j => if j = 42 then 667912192 else if j = 43 then 370958336 else 0
    | 49 => fun j => if j = 43 then 370958336 else if j = 44 then 540387328 else 0
    | 50 => fun j => if j = 44 then 540387328 else if j = 45 then 364474368 else 0
    | 51 => fun j => if j = 45 then 364474368 else if j = 46 then 671154176 else 0
    | 52 => fun j => if j = 46 then 671154176 else 0
    | 53 => fun j => if j = 47 then 605652992 else if j = 48 then 488305664 else 0
    | 54 => fun j => if j = 48 then 488305664 else if j = 49 then 424543232 else 0
    | 55 => fun j => if j = 49 then 424543232 else if j = 50 then 421301248 else 0
    | 56 => fun j => if j = 50 then 421301248 else if j = 51 then 486684672 else 0
    | 57 => fun j => if j = 51 then 486684672 else if j = 52 then 608894976 else 0
    | 58 => fun j => if j = 53 then 818676224 else 0
    | 59 => fun j => if j = 53 then 213023232 else if j = 54 then 425294848 else 0
    | 60 => fun j => if j = 54 then 425294848 else if j = 55 then 391792640 else 0
    | 61 => fun j => if j = 55 then 391792640 else if j = 56 then 422863360 else 0
    | 62 => fun j => if j = 56 then 422863360 else if j = 57 then 212212736 else 0
    | 63 => fun j => if j = 57 then 821107712 else 0
    | 64 => fun j => if j = 58 then 378208512 else 0
    | 65 => fun j => if j = 58 then 378208512 else if j = 59 then 288029440 else 0
    | 66 => fun j => if j = 59 then 288029440 else if j = 60 then 377414144 else 0
    | 67 => fun j => if j = 60 then 377414144 else if j = 61 then 376198400 else 0
    | 68 => fun j => if j = 61 then 376198400 else if j = 62 then 286408448 else 0
    | 69 => fun j => if j = 62 then 286408448 else if j = 63 then 379424256 else 0
    | 70 => fun j => if j = 63 then 379424256 else 0
    | 71 => fun j => if j = 64 then 315949312 else if j = 65 then 301989376 else 0
    | 72 => fun j => if j = 65 then 301989376 else if j = 66 then 301592192 else 0
    | 73 => fun j => if j = 66 then 301592192 else if j = 67 then 345676672 else 0
    | 74 => fun j => if j = 67 then 345676672 else if j = 68 then 300173824 else 0
    | 75 => fun j => if j = 68 then 300173824 else if j = 69 then 301786752 else 0
    | 76 => fun j => if j = 69 then 301786752 else if j = 70 then 317165056 else 0
    | 77 => fun j => if j = 71 then 435814400 else 0
    | 78 => fun j => if j = 71 then 119865088 else if j = 72 then 270661184 else 0
    | 79 => fun j => if j = 72 then 270661184 else if j = 73 then 292504832 else 0
    | 80 => fun j => if j = 73 then 292504832 else if j = 74 then 291795648 else 0
    | 81 => fun j => if j = 74 then 291795648 else if j = 75 then 269850688 else 0
    | 82 => fun j => if j = 75 then 269850688 else if j = 76 then 119763776 else 0
    | 83 => fun j => if j = 76 then 436928832 else 0
    | 84 => fun j => if j = 77 then 186777600 else 0
    | 85 => fun j => if j = 77 then 186777600 else if j = 78 then 164133536 else 0
    | 86 => fun j => if j = 78 then 164133536 else if j = 79 then 250453408 else 0
    | 87 => fun j => if j = 79 then 250453408 else if j = 80 then 261020640 else 0
    | 88 => fun j => if j = 80 then 261020640 else if j = 81 then 249693568 else 0
    | 89 => fun j => if j = 81 then 249693568 else if j = 82 then 163677632 else 0
    | 90 => fun j => if j = 82 then 163677632 else if j = 83 then 187334816 else 0
    | 91 => fun j => if j = 83 then 187334816 else 0
    | 92 => fun j => if j = 84 then 62259200 else 0
    | 93 => fun j => if j = 84 then 62259200 else if j = 85 then 144325968 else 0
    | 94 => fun j => if j = 85 then 144325968 else if j = 86 then 176163872 else 0
    | 95 => fun j => if j = 86 then 176163872 else if j = 87 then 224607424 else 0
    | 96 => fun j => if j = 87 then 224607424 else if j = 88 then 224227504 else 0
    | 97 => fun j => if j = 88 then 224227504 else if j = 89 then 175556000 else 0
    | 98 => fun j => if j = 89 then 175556000 else if j = 90 then 144376624 else 0
    | 99 => fun j => if j = 90 then 144376624 else if j = 91 then 62537808 else 0
    | 100 => fun j => if j = 91 then 62537808 else 0
    | 101 => fun j => if j = 93 then 72162984 else 0
    | 102 => fun j => if j = 93 then 72162984 else if j = 94 then 129115320 else 0
    | 103 => fun j => if j = 94 then 129115320 else if j = 95 then 169256048 else 0
    | 104 => fun j => if j = 95 then 169256048 else if j = 96 then 193287864 else 0
    | 105 => fun j => if j = 96 then 193287864 else if j = 97 then 168762152 else 0
    | 106 => fun j => if j = 97 then 168762152 else if j = 98 then 128836712 else 0
    | 107 => fun j => if j = 98 then 128836712 else if j = 99 then 72188312 else 0
    | 108 => fun j => if j = 99 then 72466920 else if j = 100 then 278608 else 0
    | 109 => fun j => if j = 101 then 9903784 else if j = 102 then 74461444 else 0
    | 110 => fun j => if j = 102 then 64557660 else if j = 103 then 118056084 else 0
    | 111 => fun j => if j = 103 then 118056084 else if j = 104 then 150142356 else 0
    | 112 => fun j => if j = 104 then 150142356 else if j = 105 then 149895408 else 0
    | 113 => fun j => if j = 105 then 149895408 else if j = 106 then 117669832 else 0
    | 114 => fun j => if j = 106 then 117669832 else if j = 107 then 64139748 else 0
    | 115 => fun j => if j = 107 then 74626076 else if j = 108 then 10486328 else 0
    | 116 => fun j => if j = 109 then 22106028 else if j = 110 then 71230286 else 0
    | 117 => fun j => if j = 110 then 49124258 else if j = 111 then 102969620 else 0
    | 118 => fun j => if j = 111 then 102969620 else if j = 112 then 118889282 else 0
    | 119 => fun j => if j = 112 then 118889282 else if j = 113 then 102653020 else 0
    | 120 => fun j => if j = 113 then 102653020 else if j = 114 then 48348588 else 0
    | 121 => fun j => if j = 114 then 71201792 else if j = 115 then 22853204 else 0
    | 122 => fun j => if j = 116 then 31077114 else if j = 117 then 60455896 else 0
    | 123 => fun j => if j = 117 then 29378782 else if j = 118 then 79799851 else 0
    | 124 => fun j => if j = 118 then 79799851 else if j = 119 then 79641551 else 0
    | 125 => fun j => if j = 119 then 79641551 else if j = 120 then 28473306 else 0
    | 126 => fun j => if j = 120 then 60269102 else if j = 121 then 31795796 else 0
    | 127 => fun j => if j = 122 then 29273810 else if j = 123 then 32985390 else 0
    | 128 => fun j => if j = 123 then 13934043 else if j = 124 then 48325157 else 0
    | 129 => fun j => if j = 124 then 48857045 else if j = 125 then 13402155 else 0
    | 130 => fun j => if j = 125 then 32453502 else if j = 126 then 29805698 else 0
    | _ => fun _ => 0
  p i := match i with
    | 1 => fun j => if j = 0 then 13 * span131 else 0
    | 2 => fun j => if j = 0 then 11 * span131 else 0
    | 3 => fun j => if j = 1 then 14 * span131 else 0
    | 4 => fun j => if j = 1 then 12 * span131 else if j = 2 then 12 * span131 else 0
    | 5 => fun j => if j = 2 then 10 * span131 else 0
    | 6 => fun j => if j = 3 then 15 * span131 else 0
    | 7 => fun j => if j = 3 then 13 * span131 else if j = 4 then 13 * span131 else 0
    | 8 => fun j => if j = 4 then 11 * span131 else if j = 5 then 11 * span131 else 0
    | 9 => fun j => if j = 5 then 9 * span131 else 0
    | 10 => fun j => if j = 6 then 15 * span131 else if j = 7 then 14 * span131 else 0
    | 11 => fun j => if j = 7 then 175424 * (span131 / 14091) else if j = 8 then 12 * span131 else 0
    | 12 => fun j => if j = 8 then 10 * span131 else if j = 9 then 9 * span131 else 0
    | 13 => fun j => if j = 10 then 15 * span131 else 0
    | 14 => fun j => if j = 10 then 13 * span131 else if j = 11 then 13 * span131 else 0
    | 15 => fun j => if j = 11 then 11 * span131 else if j = 12 then 11 * span131 else 0
    | 16 => fun j => if j = 12 then 9 * span131 else 0
    | 17 => fun j => if j = 13 then 15 * span131 else if j = 14 then 14 * span131 else 0
    | 18 => fun j => if j = 14 then 12 * span131 else if j = 15 then 12 * span131 else 0
    | 19 => fun j => if j = 15 then 10 * span131 else if j = 16 then 9 * span131 else 0
    | 20 => fun j => if j = 17 then 15 * span131 else 0
    | 21 => fun j => if j = 17 then 13 * span131 else if j = 18 then 13 * span131 else 0
    | 22 => fun j => if j = 18 then 11 * span131 else if j = 19 then 11 * span131 else 0
    | 23 => fun j => if j = 19 then 9 * span131 else 0
    | 24 => fun j => if j = 20 then 16 * span131 else 0
    | 25 => fun j => if j = 20 then 14 * span131 else if j = 21 then 14 * span131 else 0
    | 26 => fun j => if j = 21 then 12 * span131 else if j = 22 then 12 * span131 else 0
    | 27 => fun j => if j = 22 then 10 * span131 else if j = 23 then 10 * span131 else 0
    | 28 => fun j => if j = 23 then 8 * span131 else 0
    | 29 => fun j => if j = 24 then 16 * span131 else if j = 25 then 15 * span131 else 0
    | 30 => fun j => if j = 25 then 13 * span131 else if j = 26 then 13 * span131 else 0
    | 31 => fun j => if j = 26 then 11 * span131 else if j = 27 then 11 * span131 else 0
    | 32 => fun j => if j = 27 then 9 * span131 else if j = 28 then 8 * span131 else 0
    | 33 => fun j => if j = 29 then 16 * span131 else 0
    | 34 => fun j => if j = 29 then 14 * span131 else if j = 30 then 14 * span131 else 0
    | 35 => fun j => if j = 30 then 12 * span131 else if j = 31 then 12 * span131 else 0
    | 36 => fun j => if j = 31 then 10 * span131 else if j = 32 then 10 * span131 else 0
    | 37 => fun j => if j = 32 then 8 * span131 else 0
    | 38 => fun j => if j = 33 then 16 * span131 else if j = 34 then 15 * span131 else 0
    | 39 => fun j => if j = 34 then 13 * span131 else if j = 35 then 13 * span131 else 0
    | 40 => fun j => if j = 35 then 11 * span131 else if j = 36 then 11 * span131 else 0
    | 41 => fun j => if j = 36 then 9 * span131 else if j = 37 then 8 * span131 else 0
    | 42 => fun j => if j = 38 then 16 * span131 else 0
    | 43 => fun j => if j = 38 then 14 * span131 else if j = 39 then 14 * span131 else 0
    | 44 => fun j => if j = 39 then 12 * span131 else if j = 40 then 12 * span131 else 0
    | 45 => fun j => if j = 40 then 10 * span131 else if j = 41 then 10 * span131 else 0
    | 46 => fun j => if j = 41 then 8 * span131 else 0
    | 47 => fun j => if j = 42 then 17 * span131 else 0
    | 48 => fun j => if j = 42 then 15 * span131 else if j = 43 then 15 * span131 else 0
    | 49 => fun j => if j = 43 then 13 * span131 else if j = 44 then 13 * span131 else 0
    | 50 => fun j => if j = 44 then 11 * span131 else if j = 45 then 11 * span131 else 0
    | 51 => fun j => if j = 45 then 9 * span131 else if j = 46 then 9 * span131 else 0
    | 52 => fun j => if j = 46 then 7 * span131 else 0
    | 53 => fun j => if j = 47 then 17 * span131 else if j = 48 then 16 * span131 else 0
    | 54 => fun j => if j = 48 then 14 * span131 else if j = 49 then 14 * span131 else 0
    | 55 => fun j => if j = 49 then 12 * span131 else if j = 50 then 12 * span131 else 0
    | 56 => fun j => if j = 50 then 10 * span131 else if j = 51 then 10 * span131 else 0
    | 57 => fun j => if j = 51 then 8 * span131 else if j = 52 then 7 * span131 else 0
    | 58 => fun j => if j = 53 then 17 * span131 else 0
    | 59 => fun j => if j = 53 then 15 * span131 else if j = 54 then 15 * span131 else 0
    | 60 => fun j => if j = 54 then 13 * span131 else if j = 55 then 13 * span131 else 0
    | 61 => fun j => if j = 55 then 11 * span131 else if j = 56 then 11 * span131 else 0
    | 62 => fun j => if j = 56 then 9 * span131 else if j = 57 then 9 * span131 else 0
    | 63 => fun j => if j = 57 then 7 * span131 else 0
    | 64 => fun j => if j = 58 then 18 * span131 else 0
    | 65 => fun j => if j = 58 then 16 * span131 else if j = 59 then 16 * span131 else 0
    | 66 => fun j => if j = 59 then 14 * span131 else if j = 60 then 14 * span131 else 0
    | 67 => fun j => if j = 60 then 12 * span131 else if j = 61 then 12 * span131 else 0
    | 68 => fun j => if j = 61 then 10 * span131 else if j = 62 then 10 * span131 else 0
    | 69 => fun j => if j = 62 then 8 * span131 else if j = 63 then 8 * span131 else 0
    | 70 => fun j => if j = 63 then 6 * span131 else 0
    | 71 => fun j => if j = 64 then 18 * span131 else if j = 65 then 17 * span131 else 0
    | 72 => fun j => if j = 65 then 15 * span131 else if j = 66 then 15 * span131 else 0
    | 73 => fun j => if j = 66 then 13 * span131 else if j = 67 then 13 * span131 else 0
    | 74 => fun j => if j = 67 then 11 * span131 else if j = 68 then 11 * span131 else 0
    | 75 => fun j => if j = 68 then 9 * span131 else if j = 69 then 9 * span131 else 0
    | 76 => fun j => if j = 69 then 7 * span131 else if j = 70 then 6 * span131 else 0
    | 77 => fun j => if j = 71 then 18 * span131 else 0
    | 78 => fun j => if j = 71 then 16 * span131 else if j = 72 then 16 * span131 else 0
    | 79 => fun j => if j = 72 then 14 * span131 else if j = 73 then 14 * span131 else 0
    | 80 => fun j => if j = 73 then 12 * span131 else if j = 74 then 12 * span131 else 0
    | 81 => fun j => if j = 74 then 10 * span131 else if j = 75 then 10 * span131 else 0
    | 82 => fun j => if j = 75 then 8 * span131 else if j = 76 then 8 * span131 else 0
    | 83 => fun j => if j = 76 then 6 * span131 else 0
    | 84 => fun j => if j = 77 then 19 * span131 else 0
    | 85 => fun j => if j = 77 then 17 * span131 else if j = 78 then 17 * span131 else 0
    | 86 => fun j => if j = 78 then 15 * span131 else if j = 79 then 15 * span131 else 0
    | 87 => fun j => if j = 79 then 13 * span131 else if j = 80 then 13 * span131 else 0
    | 88 => fun j => if j = 80 then 11 * span131 else if j = 81 then 11 * span131 else 0
    | 89 => fun j => if j = 81 then 9 * span131 else if j = 82 then 9 * span131 else 0
    | 90 => fun j => if j = 82 then 7 * span131 else if j = 83 then 7 * span131 else 0
    | 91 => fun j => if j = 83 then 5 * span131 else 0
    | 92 => fun j => if j = 84 then 20 * span131 else 0
    | 93 => fun j => if j = 84 then 18 * span131 else if j = 85 then 18 * span131 else 0
    | 94 => fun j => if j = 85 then 16 * span131 else if j = 86 then 16 * span131 else 0
    | 95 => fun j => if j = 86 then 14 * span131 else if j = 87 then 14 * span131 else 0
    | 96 => fun j => if j = 87 then 12 * span131 else if j = 88 then 12 * span131 else 0
    | 97 => fun j => if j = 88 then 10 * span131 else if j = 89 then 10 * span131 else 0
    | 98 => fun j => if j = 89 then 8 * span131 else if j = 90 then 8 * span131 else 0
    | 99 => fun j => if j = 90 then 6 * span131 else if j = 91 then 6 * span131 else 0
    | 100 => fun j => if j = 91 then 4 * span131 else 0
    | 101 => fun j => if j = 93 then 19 * span131 else 0
    | 102 => fun j => if j = 93 then 17 * span131 else if j = 94 then 17 * span131 else 0
    | 103 => fun j => if j = 94 then 15 * span131 else if j = 95 then 15 * span131 else 0
    | 104 => fun j => if j = 95 then 13 * span131 else if j = 96 then 13 * span131 else 0
    | 105 => fun j => if j = 96 then 11 * span131 else if j = 97 then 11 * span131 else 0
    | 106 => fun j => if j = 97 then 9 * span131 else if j = 98 then 9 * span131 else 0
    | 107 => fun j => if j = 98 then 7 * span131 else if j = 99 then 7 * span131 else 0
    | 108 => fun j => if j = 99 then 45326651 * (span131 / 9058365) else if j = 100 then 4 * span131 else 0
    | 109 => fun j => if j = 101 then 19 * span131 else if j = 102 then 332600552 * (span131 / 18615361) else 0
    | 110 => fun j => if j = 102 then 16 * span131 else if j = 103 then 16 * span131 else 0
    | 111 => fun j => if j = 103 then 14 * span131 else if j = 104 then 14 * span131 else 0
    | 112 => fun j => if j = 104 then 12 * span131 else if j = 105 then 12 * span131 else 0
    | 113 => fun j => if j = 105 then 10 * span131 else if j = 106 then 10 * span131 else 0
    | 114 => fun j => if j = 106 then 8 * span131 else if j = 107 then 8 * span131 else 0
    | 115 => fun j => if j = 107 then 114560696 * (span131 / 18656519) else if j = 108 then 5 * span131 else 0
    | 116 => fun j => if j = 109 then 18 * span131 else if j = 110 then 594404417 * (span131 / 35615143) else 0
    | 117 => fun j => if j = 110 then 15 * span131 else if j = 111 then 15 * span131 else 0
    | 118 => fun j => if j = 111 then 13 * span131 else if j = 112 then 13 * span131 else 0
    | 119 => fun j => if j = 112 then 11 * span131 else if j = 113 then 11 * span131 else 0
    | 120 => fun j => if j = 113 then 9 * span131 else if j = 114 then 9 * span131 else 0
    | 121 => fun j => if j = 114 then 130316437 * (span131 / 17800448) else if j = 115 then 6 * span131 else 0
    | 122 => fun j => if j = 116 then 17 * span131 else if j = 117 then 468108611 * (span131 / 30227948) else 0
    | 123 => fun j => if j = 117 then 14 * span131 else if j = 118 then 14 * span131 else 0
    | 124 => fun j => if j = 118 then 12 * span131 else if j = 119 then 12 * span131 else 0
    | 125 => fun j => if j = 119 then 10 * span131 else if j = 120 then 10 * span131 else 0
    | 126 => fun j => if j = 120 then 256974306 * (span131 / 30134551) else if j = 121 then 7 * span131 else 0
    | 127 => fun j => if j = 122 then 16 * span131 else if j = 123 then 46550704 * (span131 / 3298539) else 0
    | 128 => fun j => if j = 123 then 191365022 * (span131 / 13934043) else if j = 124 then 618004578 * (span131 / 48325157) else 0
    | 129 => fun j => if j = 124 then 548181846 * (span131 / 48857045) else if j = 125 then 136669354 * (span131 / 13402155) else 0
    | 130 => fun j => if j = 125 then 160943608 * (span131 / 16226751) else if j = 126 then 8 * span131 else 0
    | _ => fun _ => 0

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma arch131_batch0 : allBelow (fun i => arch131.validAt (0+i)) 14 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma arch131_batch14 : allBelow (fun i => arch131.validAt (14+i)) 14 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma arch131_batch28 : allBelow (fun i => arch131.validAt (28+i)) 14 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma arch131_batch42 : allBelow (fun i => arch131.validAt (42+i)) 14 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma arch131_batch56 : allBelow (fun i => arch131.validAt (56+i)) 14 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma arch131_batch70 : allBelow (fun i => arch131.validAt (70+i)) 14 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma arch131_batch84 : allBelow (fun i => arch131.validAt (84+i)) 14 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma arch131_batch98 : allBelow (fun i => arch131.validAt (98+i)) 14 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma arch131_batch112 : allBelow (fun i => arch131.validAt (112+i)) 14 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma arch131_batch126 : allBelow (fun i => arch131.validAt (126+i)) 5 = true := by
  decide +kernel

lemma arch131_valid : arch131.test = true := by
  apply test_of (by decide)
  have h0 : allBelow arch131.validAt 0 = true := rfl
  have h14 := add_test h0 arch131_batch0
  have h28 := add_test h14 arch131_batch14
  have h42 := add_test h28 arch131_batch28
  have h56 := add_test h42 arch131_batch42
  have h70 := add_test h56 arch131_batch56
  have h84 := add_test h70 arch131_batch70
  have h98 := add_test h84 arch131_batch84
  have h112 := add_test h98 arch131_batch98
  have h126 := add_test h112 arch131_batch112
  have h131 := add_test h126 arch131_batch126
  exact h131

lemma arch131_win : Wins (by decide : 0 < 131) (9/2 - 1/2) := by
  apply (win arch131_valid (by decide) ⟨92,by decide⟩).mono
  change 9/2 - 1/2 ≤ (503784431666639955394049305542776959743235456143081261832322427620346327510225375320656665600:ℝ) / (2 * (25189221583331997769702465277138847987161772807154063091616121381017316375511268766032833280:ℕ)) - (302270658999983973236429583325666175845941273685848757099393456572207796506135225192393999360:ℝ) / (2 * (25189221583331997769702465277138847987161772807154063091616121381017316375511268766032833280:ℕ))
  norm_num


end BlockStack.Grid

namespace BlockStack.Grid

def near25 : Grid where
  n := 25
  half := 15048633600
  mass := 3
  edge := 180583603200
  x i := match i with
    | 0 => 174162852864
    | 1 => 184291740864
    | 2 => 153847197504
    | 3 => 195692220864
    | 4 => 165332116224
    | 5 => 135234849024
    | 6 => 209470385344
    | 7 => 179373118144
    | 8 => 149266063304
    | 9 => 198367638464
    | 10 => 168270371264
    | 11 => 130455271304
    | 12 => 209236096064
    | 13 => 179138828864
    | 14 => 149041561664
    | 15 => 222779866304
    | 16 => 192682599104
    | 17 => 162585331904
    | 18 => 241590658304
    | 19 => 208201502504
    | 20 => 178104235304
    | 21 => 148006968104
    | 22 => 223250136104
    | 23 => 193152868904
    | 24 => 163055601704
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
    | 12 => 6
    | 13 => 6
    | 14 => 6
    | 15 => 7
    | 16 => 7
    | 17 => 7
    | 18 => 8
    | 19 => 8
    | 20 => 8
    | 21 => 8
    | 22 => 9
    | 23 => 9
    | 24 => 9
    | _ => 0
  f i j := match i,j with
    | 1,0 => 52
    | 2,0 => 20
    | 3,1 => 33
    | 4,1 => 16
    | 4,2 => 12
    | 5,2 => 5
    | 6,3 => 19
    | 7,3 => 11
    | 7,4 => 16
    | 8,4 => 9
    | 8,5 => 2
    | 9,6 => 16
    | 9,7 => 13
    | 10,7 => 11
    | 10,8 => 4
    | 11,8 => 4
    | 12,9 => 18
    | 13,9 => 8
    | 13,10 => 4
    | 14,10 => 8
    | 14,11 => 1
    | 15,12 => 10
    | 16,12 => 5
    | 16,13 => 6
    | 17,13 => 3
    | 17,14 => 6
    | 18,15 => 4
    | 19,15 => 3
    | 19,16 => 4
    | 20,16 => 4
    | 20,17 => 2
    | 21,17 => 4
    | 22,18 => 1
    | 22,19 => 2
    | 23,19 => 2
    | 23,20 => 1
    | 24,20 => 2
    | 24,21 => 1
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 189211486464
    | 2,0 => 159114219264
    | 3,1 => 199340374464
    | 4,1 => 169243107264
    | 4,2 => 168895831104
    | 5,2 => 138798563904
    | 6,3 => 210740854464
    | 7,3 => 180643587264
    | 7,4 => 180380749824
    | 8,4 => 150283482624
    | 8,5 => 144144136224
    | 9,6 => 210979067424
    | 9,7 => 194421751744
    | 10,7 => 164324484544
    | 10,8 => 164042926834
    | 11,8 => 134217429704
    | 12,9 => 213416272064
    | 13,9 => 183319004864
    | 13,10 => 177926577824
    | 14,10 => 155902951529
    | 14,11 => 145503904904
    | 15,12 => 224284729664
    | 16,12 => 194187462464
    | 16,13 => 191428546304
    | 17,13 => 164090195264
    | 17,14 => 157600472024
    | 18,15 => 237828499904
    | 19,15 => 207731232704
    | 19,16 => 207731232704
    | 20,16 => 177633965504
    | 20,17 => 177633965504
    | 21,17 => 148712372804
    | 22,18 => 226542024704
    | 22,19 => 221604191804
    | 23,19 => 193152868904
    | 23,20 => 193152868904
    | 24,20 => 169169109104
    | 24,21 => 150828586904
    | _,_ => 0

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma near25_valid : near25.test = true := by decide +kernel

lemma near25_win : Wins (by decide : 0 < 25) (25269/10000 - 1/2) := by
  apply (win near25_valid (by decide) ⟨18,by decide⟩).mono
  change 25269/10000 - 1/2 ≤ (241590658304:ℝ) / (2 * (15048633600:ℕ)) - (180583603200:ℝ) / (2 * (15048633600:ℕ))
  norm_num


def near26 : Grid where
  n := 26
  half := 50857240942708200
  mass := 12
  edge := 610286891312498400
  x i := match i with
    | 0 => 586814318569710000
    | 1 => 617511932472065400
    | 2 => 515092568522301000
    | 3 => 652706279308452600
    | 4 => 550991797423036200
    | 5 => 449277315537619800
    | 6 => 695407302615702600
    | 7 => 593692820730286200
    | 8 => 491978338844869800
    | 9 => 653263288697804400
    | 10 => 551548806812388000
    | 11 => 681286666360113000
    | 12 => 573800048594110800
    | 13 => 715713106382869320
    | 14 => 579572184474696600
    | 15 => 759697747198184520
    | 16 => 613998624497452920
    | 17 => 493506084417805800
    | 18 => 820726436329434360
    | 19 => 667621329570109640
    | 20 => 565906847684693240
    | 21 => 719011954444017960
    | 22 => 568155438846845960
    | 23 => 617297472558601560
    | 24 => 591868852087247460
    | 25 => 541011611144539260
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
    | 11 => 6
    | 12 => 6
    | 13 => 7
    | 14 => 7
    | 15 => 8
    | 16 => 8
    | 17 => 8
    | 18 => 9
    | 19 => 9
    | 20 => 9
    | 21 => 10
    | 22 => 10
    | 23 => 11
    | 24 => 12
    | 25 => 13
    | _ => 0
  f i j := match i,j with
    | 1,0 => 222
    | 2,0 => 78
    | 3,1 => 149
    | 4,1 => 61
    | 4,2 => 49
    | 5,2 => 17
    | 6,3 => 92
    | 7,3 => 45
    | 7,4 => 66
    | 8,4 => 32
    | 8,5 => 5
    | 9,6 => 80
    | 9,7 => 58
    | 10,7 => 41
    | 10,8 => 25
    | 11,9 => 98
    | 12,9 => 28
    | 12,10 => 54
    | 13,11 => 65
    | 14,11 => 21
    | 14,12 => 70
    | 15,13 => 37
    | 16,13 => 16
    | 16,14 => 40
    | 17,14 => 39
    | 18,15 => 15
    | 19,15 => 10
    | 19,16 => 31
    | 20,16 => 13
    | 20,17 => 27
    | 21,18 => 3
    | 21,19 => 14
    | 22,19 => 15
    | 22,20 => 28
    | 23,21 => 5
    | 23,22 => 31
    | 24,23 => 24
    | 25,24 => 12
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 637671559512418200
    | 2,0 => 535957077627001800
    | 3,1 => 668369173414773600
    | 4,1 => 566654691529357200
    | 4,2 => 565949809465009200
    | 5,2 => 464235327579592800
    | 6,3 => 702949182180884100
    | 7,3 => 601849038365744400
    | 7,4 => 601231355615595600
    | 8,4 => 500134556480328000
    | 8,5 => 500134556480328000
    | 9,6 => 704080464115661325
    | 9,7 => 644550061672994400
    | 10,7 => 542835579787578000
    | 10,8 => 504049540945347936
    | 11,9 => 704120529640512600
    | 12,9 => 602406047755096200
    | 12,10 => 522942807651402600
    | 13,11 => 732143907302821200
    | 14,11 => 630429425417404800
    | 14,12 => 546009719531272920
    | 15,13 => 766570347325577520
    | 16,13 => 664855865440161120
    | 16,14 => 597123732237767460
    | 17,14 => 528714943531988400
    | 18,15 => 810554988140892720
    | 19,15 => 708840506255476320
    | 19,16 => 639800698592650320
    | 20,16 => 563141383554744720
    | 20,17 => 544363325360514000
    | 21,18 => 769869195386726160
    | 21,19 => 689950673905327560
    | 22,19 => 616764088627401440
    | 22,20 => 543848771383187160
    | 23,21 => 668154713501309760
    | 23,22 => 569721343934777760
    | 24,23 => 566440231615893360
    | 25,24 => 541011611144539260
    | _,_ => 0

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma near26_valid : near26.test = true := by decide +kernel

lemma near26_win : Wins (by decide : 0 < 26) (25689/10000 - 1/2) := by
  apply (win near26_valid (by decide) ⟨18,by decide⟩).mono
  change 25689/10000 - 1/2 ≤ (820726436329434360:ℝ) / (2 * (50857240942708200:ℕ)) - (610286891312498400:ℝ) / (2 * (50857240942708200:ℕ))
  norm_num


def near27 : Grid where
  n := 27
  half := 3386672289000
  mass := 4
  edge := 40640067468000
  x i := match i with
    | 0 => 39072163630500
    | 1 => 41095370452500
    | 2 => 34305735964500
    | 3 => 43439989729500
    | 4 => 36631935112500
    | 5 => 29790172912500
    | 6 => 46372003240500
    | 7 => 39598658662500
    | 8 => 30890117758500
    | 9 => 43570659494250
    | 10 => 32825314084500
    | 11 => 45562819664250
    | 12 => 36797314916250
    | 13 => 48025854056250
    | 14 => 38789475086250
    | 15 => 50848080963750
    | 16 => 41759189976210
    | 17 => 54912087710550
    | 18 => 44074736385750
    | 19 => 37301391807750
    | 20 => 48138743132550
    | 21 => 40719559703165
    | 22 => 33946215125165
    | 23 => 44783566449965
    | 24 => 38010221871965
    | 25 => 41396894160965
    | 26 => 34623549582965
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
    | 11 => 6
    | 12 => 6
    | 13 => 7
    | 14 => 7
    | 15 => 8
    | 16 => 8
    | 17 => 9
    | 18 => 9
    | 19 => 9
    | 20 => 10
    | 21 => 10
    | 22 => 10
    | 23 => 11
    | 24 => 11
    | 25 => 12
    | 26 => 12
    | _ => 0
  f i j := match i,j with
    | 1,0 => 77
    | 2,0 => 27
    | 3,1 => 52
    | 4,1 => 21
    | 4,2 => 17
    | 5,2 => 6
    | 6,3 => 32
    | 7,3 => 16
    | 7,4 => 23
    | 8,4 => 11
    | 8,5 => 2
    | 9,6 => 28
    | 9,7 => 20
    | 10,7 => 15
    | 10,8 => 9
    | 11,9 => 34
    | 12,9 => 10
    | 12,10 => 20
    | 13,11 => 22
    | 14,11 => 8
    | 14,12 => 26
    | 15,13 => 12
    | 16,13 => 6
    | 16,14 => 30
    | 17,15 => 5
    | 18,15 => 3
    | 18,16 => 6
    | 19,16 => 26
    | 20,17 => 1
    | 20,18 => 4
    | 21,18 => 1
    | 21,19 => 13
    | 22,19 => 9
    | 23,20 => 1
    | 23,21 => 5
    | 24,21 => 5
    | 24,22 => 5
    | 25,23 => 2
    | 25,24 => 2
    | 26,24 => 4
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 42458835919500
    | 2,0 => 35685491341500
    | 3,1 => 44482042741500
    | 4,1 => 37708698163500
    | 4,2 => 37692408253500
    | 5,2 => 30919063675500
    | 6,3 => 46826662018500
    | 7,3 => 40053317440500
    | 7,4 => 40018607401500
    | 8,4 => 33245262823500
    | 8,5 => 33176845201500
    | 9,6 => 46891613272500
    | 9,7 => 42985330951500
    | 10,7 => 36211986373500
    | 10,8 => 34276790047500
    | 11,9 => 46957331783250
    | 12,9 => 40183987205250
    | 12,10 => 36018482484600
    | 13,11 => 48949491953250
    | 14,11 => 42176147375250
    | 14,12 => 37500779310750
    | 15,13 => 51412526345250
    | 16,13 => 44639181767250
    | 16,14 => 38575718024550
    | 17,15 => 54234753252750
    | 18,15 => 47461408674750
    | 18,16 => 43397401927950
    | 19,16 => 38372517687210
    | 20,17 => 51525415421550
    | 20,18 => 46445406988050
    | 21,18 => 40688064096750
    | 21,19 => 40463891928075
    | 22,19 => 35827699730165
    | 23,20 => 44752070843550
    | 23,21 => 43435196655648
    | 24,21 => 37332887414165
    | 24,22 => 37332887414165
    | 25,23 => 41396894160965
    | 25,24 => 41396894160965
    | 26,24 => 34623549582965
    | _,_ => 0

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma near27_valid : near27.test = true := by decide +kernel

lemma near27_win : Wins (by decide : 0 < 27) (26067/10000 - 1/2) := by
  apply (win near27_valid (by decide) ⟨17,by decide⟩).mono
  change 26067/10000 - 1/2 ≤ (54912087710550:ℝ) / (2 * (3386672289000:ℕ)) - (40640067468000:ℝ) / (2 * (3386672289000:ℕ))
  norm_num


def near28 : Grid where
  n := 28
  half := 668022915783524190120
  mass := 20
  edge := 8016274989402290281440
  x i := match i with
    | 0 => 7715664677299704395886
    | 1 => 8127274756721875866566
    | 2 => 6778576975992260740301
    | 3 => 8602988045234385517106
    | 4 => 7266007340576507081741
    | 5 => 5847393517627348232861
    | 6 => 9185320860129325219196
    | 7 => 7849275028562276838956
    | 8 => 6091633540952919855581
    | 9 => 8625064685333802978860
    | 10 => 6513229196995228458716
    | 11 => 9018927907356458859740
    | 12 => 7289018853766754598620
    | 13 => 9484158152277127492145
    | 14 => 8039321483730035494100
    | 15 => 10077956299640260105585
    | 16 => 8148112320710079111905
    | 17 => 10879583798580489133729
    | 18 => 8741910468073211725345
    | 19 => 6904431204801725963074
    | 20 => 9543537967013440753489
    | 21 => 7821474388128176167924
    | 22 => 8207492135446392373249
    | 23 => 8073887552289687535225
    | 24 => 7906881823343806487695
    | 25 => 7684207518082631757655
    | 26 => 7350196060190869662595
    | 27 => 6682173144407345472475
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
    | 11 => 6
    | 12 => 6
    | 13 => 7
    | 14 => 7
    | 15 => 8
    | 16 => 8
    | 17 => 9
    | 18 => 9
    | 19 => 9
    | 20 => 10
    | 21 => 10
    | 22 => 11
    | 23 => 12
    | 24 => 13
    | 25 => 14
    | 26 => 15
    | 27 => 16
    | _ => 0
  f i j := match i,j with
    | 1,0 => 396
    | 2,0 => 144
    | 3,1 => 264
    | 4,1 => 112
    | 4,2 => 91
    | 5,2 => 33
    | 6,3 => 160
    | 7,3 => 84
    | 7,4 => 120
    | 8,4 => 63
    | 8,5 => 13
    | 9,6 => 140
    | 9,7 => 105
    | 10,7 => 79
    | 10,8 => 56
    | 11,9 => 173
    | 12,9 => 52
    | 12,10 => 115
    | 13,11 => 112
    | 14,11 => 41
    | 14,12 => 147
    | 15,13 => 63
    | 16,13 => 29
    | 16,14 => 168
    | 17,15 => 25
    | 18,15 => 18
    | 18,16 => 31
    | 19,16 => 146
    | 20,17 => 5
    | 20,18 => 19
    | 21,18 => 10
    | 21,19 => 126
    | 22,20 => 4
    | 22,21 => 116
    | 23,22 => 100
    | 24,23 => 80
    | 25,24 => 60
    | 26,25 => 40
    | 27,26 => 20
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 8383687593083228586006
    | 2,0 => 7047641761516180205766
    | 3,1 => 8795297672505400056686
    | 4,1 => 7459251840938351676446
    | 4,2 => 7446599891775784930421
    | 5,2 => 6110554060208736550181
    | 6,3 => 9271010961017909707226
    | 7,3 => 7934965129450861326986
    | 7,4 => 7934030256360031271861
    | 8,4 => 6597984424792982891621
    | 8,5 => 6515416433410872422981
    | 9,6 => 9283252404001993205516
    | 9,7 => 8517297944345801029076
    | 10,7 => 7181252112778752648836
    | 10,8 => 6759656456736444045701
    | 11,9 => 9293087601117327168980
    | 12,9 => 7957041769550278788740
    | 12,10 => 7092131256929197883852
    | 13,11 => 9686950823139983049860
    | 14,11 => 8350904991572934669620
    | 14,12 => 7371298567946511303980
    | 15,13 => 10152181068060651682265
    | 16,13 => 8816135236493603302025
    | 16,14 => 7530842645643016507485
    | 17,15 => 10745979215423784295705
    | 18,15 => 9409933383856735915465
    | 18,16 => 8569980536205278974651
    | 19,16 => 7480944132121753688794
    | 20,17 => 10211560882796964943609
    | 20,18 => 9227106059537034558169
    | 21,18 => 8489497303911700358044
    | 21,19 => 7572454120585250153194
    | 22,20 => 8875515051229916563369
    | 22,21 => 7608575038537025857969
    | 23,22 => 7539469219662868183129
    | 24,23 => 7405864636506163345105
    | 25,24 => 7238858907560282297575
    | 26,25 => 7016184602299107567535
    | 27,26 => 6682173144407345472475
    | _,_ => 0

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma near28_valid : near28.test = true := by decide +kernel

lemma near28_win : Wins (by decide : 0 < 28) (26431/10000 - 1/2) := by
  apply (win near28_valid (by decide) ⟨17,by decide⟩).mono
  change 26431/10000 - 1/2 ≤ (10879583798580489133729:ℝ) / (2 * (668022915783524190120:ℕ)) - (8016274989402290281440:ℝ) / (2 * (668022915783524190120:ℕ))
  norm_num


end BlockStack.Grid

namespace BlockStack.Grid

def near29 : Grid where
  n := 29
  half := 437041726184863800
  mass := 4
  edge := 5244500714218365600
  x i := match i with
    | 0 => 5048585457652737000
    | 1 => 5325733869379723800
    | 2 => 4436727040993927680
    | 3 => 5649468481368511800
    | 4 => 4770296721512562240
    | 5 => 3896213269142834640
    | 6 => 6032733083877099600
    | 7 => 5158649631507372000
    | 8 => 4284566179137644400
    | 9 => 5665072054939841544
    | 10 => 4710565732935045984
    | 11 => 5914810184188335144
    | 12 => 4856246308330000584
    | 13 => 3982162855960272984
    | 14 => 6218839211099544744
    | 15 => 5344755758729817144
    | 16 => 4470672306360089544
    | 17 => 6622262342962495944
    | 18 => 5748178890592768344
    | 19 => 4793943541820051544
    | 20 => 7146712414384332504
    | 21 => 5925969741034604184
    | 22 => 5051886288664876584
    | 23 => 4169598218698817544
    | 24 => 6272628962014604904
    | 25 => 5379667583303524434
    | 26 => 4465061678286892464
    | 27 => 5826148272659064669
    | 28 => 4922364630795208449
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
    | 11 => 6
    | 12 => 6
    | 13 => 6
    | 14 => 7
    | 15 => 7
    | 16 => 7
    | 17 => 8
    | 18 => 8
    | 19 => 8
    | 20 => 9
    | 21 => 9
    | 22 => 9
    | 23 => 9
    | 24 => 10
    | 25 => 10
    | 26 => 10
    | 27 => 11
    | 28 => 11
    | _ => 0
  f i j := match i,j with
    | 1,0 => 82
    | 2,0 => 30
    | 3,1 => 54
    | 4,1 => 24
    | 4,2 => 19
    | 5,2 => 7
    | 6,3 => 32
    | 7,3 => 18
    | 7,4 => 25
    | 8,4 => 14
    | 8,5 => 3
    | 9,6 => 28
    | 9,7 => 22
    | 10,7 => 17
    | 10,8 => 13
    | 11,9 => 35
    | 12,9 => 11
    | 12,10 => 14
    | 13,10 => 12
    | 14,11 => 23
    | 15,11 => 8
    | 15,12 => 13
    | 16,12 => 8
    | 16,13 => 8
    | 17,14 => 13
    | 18,14 => 6
    | 18,15 => 12
    | 19,15 => 5
    | 19,16 => 12
    | 20,17 => 5
    | 21,17 => 4
    | 21,18 => 9
    | 22,18 => 5
    | 22,19 => 6
    | 23,19 => 7
    | 24,20 => 1
    | 24,21 => 5
    | 25,21 => 4
    | 25,22 => 4
    | 26,22 => 3
    | 26,23 => 3
    | 27,24 => 2
    | 27,25 => 2
    | 28,25 => 2
    | 28,26 => 2
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 5485627183837600800
    | 2,0 => 4611543731467873200
    | 3,1 => 5762775595564587600
    | 4,1 => 4888692143194860000
    | 4,2 => 4873768767178791480
    | 5,2 => 3999685314809063880
    | 6,3 => 6086510207553375600
    | 7,3 => 5212426755183648000
    | 7,4 => 5207338447697426040
    | 8,4 => 4333254995327698440
    | 8,5 => 4137648042364036200
    | 9,6 => 6094192653792843600
    | 9,7 => 5595691357692235800
    | 10,7 => 4721607905322508200
    | 10,8 => 4303096103471485320
    | 11,9 => 6102113781124705344
    | 12,9 => 5228030328754977744
    | 12,10 => 4720216623062112744
    | 13,10 => 4273524006750182184
    | 14,11 => 6351851910373198944
    | 15,11 => 5477768458003471344
    | 15,12 => 5293288034514864384
    | 16,12 => 4419204582145136784
    | 16,13 => 4419204582145136784
    | 17,14 => 6655880937284408544
    | 18,14 => 5781797484914680944
    | 18,15 => 5559774909589747704
    | 19,15 => 4907714032544953344
    | 19,16 => 4402048674073485864
    | 20,17 => 7059304069147359744
    | 21,17 => 6185220616777632144
    | 21,18 => 5663414243105031424
    | 22,18 => 5488928014849740384
    | 22,19 => 4614844562480012784
    | 23,19 => 4356901815635187744
    | 24,20 => 6709670688199468704
    | 24,21 => 6010403926303686624
    | 25,21 => 5488928014849740384
    | 25,22 => 5270407151757308484
    | 26,22 => 4614844562480012784
    | 26,23 => 4606639944883681344
    | 27,24 => 5835587235829741104
    | 27,25 => 5816709309488388234
    | 28,25 => 4942625857118660634
    | 28,26 => 4902103404471756264
    | _,_ => 0

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma near29_valid : near29.test = true := by decide +kernel

lemma near29_win : Wins (by decide : 0 < 29) (13381/5000 - 1/2) := by
  apply (win near29_valid (by decide) ⟨20,by decide⟩).mono
  change 13381/5000 - 1/2 ≤ (7146712414384332504:ℝ) / (2 * (437041726184863800:ℕ)) - (5244500714218365600:ℝ) / (2 * (437041726184863800:ℕ))
  norm_num


def near30 : Grid where
  n := 30
  half := 1358497235898944064000
  mass := 9
  edge := 16301966830787328768000
  x i := match i with
    | 0 => 15733410580207400326400
    | 1 => 16612438203436128838400
    | 2 => 13881267375994302838400
    | 3 => 17603473072247653606400
    | 4 => 14886478600449765478400
    | 5 => 11807771594885388214400
    | 6 => 18812535612197713823360
    | 7 => 16095541140399825695360
    | 8 => 12369701565522240262400
    | 9 => 17667027116848838989568
    | 10 => 13998149417430694208000
    | 11 => 18499106673836942228768
    | 12 => 15340548417512164571648
    | 13 => 12623553945714276443648
    | 14 => 19484683099881274196768
    | 15 => 16767688628083386068768
    | 16 => 12623553945714276443648
    | 17 => 20697627060505331396768
    | 18 => 17707272706392523240448
    | 19 => 14990278234594635112448
    | 20 => 22303123793840447108768
    | 21 => 18178637814835027791968
    | 22 => 15365796410709088829408
    | 23 => 20268199479387886973408
    | 24 => 17551205007589998845408
    | 25 => 14834210535792110717408
    | 26 => 17551205007589998845408
    | 27 => 14834210535792110717408
    | 28 => 16343651909013159677408
    | 29 => 13626657437215271549408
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
    | 11 => 6
    | 12 => 6
    | 13 => 6
    | 14 => 7
    | 15 => 7
    | 16 => 7
    | 17 => 8
    | 18 => 8
    | 19 => 8
    | 20 => 9
    | 21 => 9
    | 22 => 9
    | 23 => 10
    | 24 => 10
    | 25 => 10
    | 26 => 11
    | 27 => 11
    | 28 => 12
    | 29 => 12
    | _ => 0
  f i j := match i,j with
    | 1,0 => 187
    | 2,0 => 74
    | 3,1 => 122
    | 4,1 => 56
    | 4,2 => 46
    | 5,2 => 19
    | 6,3 => 73
    | 7,3 => 40
    | 7,4 => 60
    | 8,4 => 33
    | 8,5 => 10
    | 9,6 => 64
    | 9,7 => 51
    | 10,7 => 40
    | 10,8 => 34
    | 11,9 => 80
    | 12,9 => 26
    | 12,10 => 40
    | 13,10 => 25
    | 14,11 => 51
    | 15,11 => 20
    | 15,12 => 38
    | 16,12 => 19
    | 16,13 => 16
    | 17,14 => 28
    | 18,14 => 14
    | 18,15 => 32
    | 19,15 => 17
    | 19,16 => 26
    | 20,17 => 11
    | 21,17 => 8
    | 21,18 => 25
    | 22,18 => 12
    | 22,19 => 34
    | 23,20 => 2
    | 23,21 => 13
    | 24,21 => 11
    | 24,22 => 14
    | 25,22 => 23
    | 26,23 => 6
    | 26,24 => 8
    | 27,24 => 8
    | 27,25 => 14
    | 28,26 => 5
    | 28,27 => 4
    | 29,27 => 9
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 17091907816106344390400
    | 2,0 => 14374913344308456262400
    | 3,1 => 17970935439335072902400
    | 4,1 => 15253940967537184774400
    | 4,2 => 15236511922457939590400
    | 5,2 => 12522770140095358774400
    | 6,3 => 18961970308146597670400
    | 7,3 => 16244975836348709542400
    | 7,4 => 16244975836348709542400
    | 8,4 => 13527981364550821414400
    | 8,5 => 13166268830784332278400
    | 9,6 => 18982984562264409461390
    | 9,7 => 17454038376298769759360
    | 10,7 => 14737043904500881631360
    | 10,8 => 13728198801421184326400
    | 11,9 => 19025524352747783053568
    | 12,9 => 16308529880949894925568
    | 12,10 => 15356646653329638272000
    | 13,10 => 12639652181531750144000
    | 14,11 => 19857603909735886292768
    | 15,11 => 17140609437937998164768
    | 15,12 => 16699045653411108635648
    | 16,12 => 13982051181613220507648
    | 16,13 => 12648707439179079100448
    | 17,14 => 20843180335780218260768
    | 18,14 => 18126185863982330132768
    | 18,15 => 17318418118299349644593
    | 19,15 => 16016314479414848717888
    | 19,16 => 13631780998695691048448
    | 20,17 => 22056124296404275460768
    | 21,17 => 19339129824606387332768
    | 21,18 => 17915960150580108264032
    | 22,18 => 16724293646608032893408
    | 22,19 => 14464445529552608219168
    | 23,20 => 20944626557941503044768
    | 23,21 => 19537135050733971855968
    | 24,21 => 16820140578936083727968
    | 24,22 => 16573044503362138935968
    | 25,22 => 14007299174810144765408
    | 26,23 => 18909702243488942909408
    | 26,24 => 16192707771691054781408
    | 27,24 => 16192707771691054781408
    | 27,25 => 13475713299893166653408
    | 28,26 => 17007806113230421219808
    | 28,27 => 15513459153741582749408
    | 29,27 => 13626657437215271549408
    | _,_ => 0

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma near30_valid : near30.test = true := by decide +kernel

lemma near30_win : Wins (by decide : 0 < 30) (6771/2500 - 1/2) := by
  apply (win near30_valid (by decide) ⟨20,by decide⟩).mono
  change 6771/2500 - 1/2 ≤ (22303123793840447108768:ℝ) / (2 * (1358497235898944064000:ℕ)) - (16301966830787328768000:ℝ) / (2 * (1358497235898944064000:ℕ))
  norm_num


def near31 : Grid where
  n := 31
  half := 8926116193874880
  mass := 7
  edge := 107113394326498560
  x i := match i with
    | 0 => 103493586837738240
    | 1 => 109424362026957120
    | 2 => 91348215623121600
    | 3 => 116025968795343750
    | 4 => 98165422348765200
    | 5 => 77401159070192100
    | 6 => 124065463773988880
    | 7 => 106213231386239120
    | 8 => 81293582808034740
    | 9 => 116479417237466690
    | 10 => 88360998998489360
    | 11 => 122005108214627330
    | 12 => 98627184849716930
    | 13 => 128476542455186618
    | 14 => 104152875826877570
    | 15 => 136185460986260378
    | 16 => 110624310067436858
    | 17 => 87720707379062450
    | 18 => 147095158556551898
    | 19 => 118333228598510618
    | 20 => 92772077679687098
    | 21 => 129242926168802138
    | 22 => 104365497541103810
    | 23 => 111390693781052378
    | 24 => 110115534324784538
    | 25 => 108627848292472058
    | 26 => 106842625053697082
    | 27 => 104611096005228362
    | 28 => 101635723940603402
    | 29 => 97172665843665962
    | 30 => 88246549649791082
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
    | 11 => 6
    | 12 => 6
    | 13 => 7
    | 14 => 7
    | 15 => 8
    | 16 => 8
    | 17 => 8
    | 18 => 9
    | 19 => 9
    | 20 => 9
    | 21 => 10
    | 22 => 10
    | 23 => 11
    | 24 => 12
    | 25 => 13
    | 26 => 14
    | 27 => 15
    | 28 => 16
    | 29 => 17
    | 30 => 18
    | _ => 0
  f i j := match i,j with
    | 1,0 => 149
    | 2,0 => 61
    | 3,1 => 96
    | 4,1 => 46
    | 4,2 => 38
    | 5,2 => 16
    | 6,3 => 57
    | 7,3 => 32
    | 7,4 => 49
    | 8,4 => 28
    | 8,5 => 9
    | 9,6 => 50
    | 9,7 => 41
    | 10,7 => 33
    | 10,8 => 30
    | 11,9 => 63
    | 12,9 => 21
    | 12,10 => 56
    | 13,11 => 40
    | 14,11 => 16
    | 14,12 => 70
    | 15,13 => 22
    | 16,13 => 11
    | 16,14 => 35
    | 17,14 => 44
    | 18,15 => 9
    | 19,15 => 6
    | 19,16 => 30
    | 20,16 => 9
    | 20,17 => 37
    | 21,18 => 2
    | 21,19 => 7
    | 22,19 => 22
    | 22,20 => 39
    | 23,21 => 2
    | 23,22 => 54
    | 24,23 => 49
    | 25,24 => 42
    | 26,25 => 35
    | 27,26 => 28
    | 28,27 => 21
    | 29,28 => 14
    | 30,29 => 7
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 112419703031613120
    | 2,0 => 94567470643863360
    | 3,1 => 118350478220832000
    | 4,1 => 100498245833082240
    | 4,2 => 100274331816996480
    | 5,2 => 82422099429246720
    | 6,3 => 124952084989218630
    | 7,3 => 107099852601468870
    | 7,4 => 107091538542640080
    | 8,4 => 89239306154890320
    | 8,5 => 86327275264066980
    | 9,6 => 125076211959350795
    | 9,7 => 115139347580114000
    | 10,7 => 97287115192364240
    | 10,8 => 90219699001909620
    | 11,9 => 125405533431341570
    | 12,9 => 107553301043591810
    | 12,10 => 94616763900283625
    | 13,11 => 130931224408502210
    | 14,11 => 113078992020752450
    | 14,12 => 98096682948332750
    | 15,13 => 137402658649061498
    | 16,13 => 119550426261311738
    | 16,14 => 107342403545002010
    | 17,14 => 95226759633002690
    | 18,15 => 145111577180135258
    | 19,15 => 127259344792385498
    | 19,16 => 112746163253846122
    | 20,16 => 101698193873561978
    | 20,17 => 96646823572937330
    | 21,18 => 138169042362677018
    | 21,19 => 124142288343730778
    | 22,19 => 111300561262454858
    | 22,20 => 98507991623152034
    | 23,21 => 120316809974927258
    | 23,22 => 102960472931281658
    | 24,23 => 102464577587177498
    | 25,24 => 101189418130909658
    | 26,25 => 99701732098597178
    | 27,26 => 97916508859822202
    | 28,27 => 95684979811353482
    | 29,28 => 92709607746728522
    | 30,29 => 88246549649791082
    | _,_ => 0

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma near31_valid : near31.test = true := by decide +kernel

lemma near31_win : Wins (by decide : 0 < 31) (5479/2000 - 1/2) := by
  apply (win near31_valid (by decide) ⟨18,by decide⟩).mono
  change 5479/2000 - 1/2 ≤ (147095158556551898:ℝ) / (2 * (8926116193874880:ℕ)) - (107113394326498560:ℝ) / (2 * (8926116193874880:ℕ))
  norm_num


def near32 : Grid where
  n := 32
  half := 5785696406605500000
  mass := 8
  edge := 69428356879266000000
  x i := match i with
    | 0 => 65993099637843984375
    | 1 => 68828090877080679375
    | 2 => 55385989559067234375
    | 3 => 72055486151513679375
    | 4 => 60188117576549799375
    | 5 => 76026062116831179375
    | 6 => 64424069501078783375
    | 7 => 50545290232207299375
    | 8 => 81043581466849668975
    | 9 => 69472188653638668975
    | 10 => 53065571868828607375
    | 11 => 76214256028100993775
    | 12 => 57900795840427668975
    | 13 => 79568282930480993775
    | 14 => 64642863214889993775
    | 15 => 83682555930733793775
    | 16 => 68006301243551787375
    | 17 => 88773968768546633775
    | 18 => 72111163117522793775
    | 19 => 57308221095488787375
    | 20 => 95716804456473233775
    | 21 => 77202575955335633775
    | 22 => 60471535757357597775
    | 23 => 84145411643262233775
    | 24 => 65631183142124633775
    | 25 => 72574018830051233775
    | 26 => 71609736095616983775
    | 27 => 70452596814295883775
    | 28 => 69006172712644508775
    | 29 => 67077607243776008775
    | 30 => 64184759040473258775
    | 31 => 58399062633867758775
    | _ => 0
  level i := match i with
    | 0 => 1
    | 1 => 2
    | 2 => 2
    | 3 => 3
    | 4 => 3
    | 5 => 4
    | 6 => 4
    | 7 => 4
    | 8 => 5
    | 9 => 5
    | 10 => 5
    | 11 => 6
    | 12 => 6
    | 13 => 7
    | 14 => 7
    | 15 => 8
    | 16 => 8
    | 17 => 9
    | 18 => 9
    | 19 => 9
    | 20 => 10
    | 21 => 10
    | 22 => 10
    | 23 => 11
    | 24 => 11
    | 25 => 12
    | 26 => 13
    | 27 => 14
    | 28 => 15
    | 29 => 16
    | 30 => 17
    | 31 => 18
    | _ => 0
  f i j := match i,j with
    | 1,0 => 200
    | 2,0 => 48
    | 3,1 => 147
    | 4,1 => 45
    | 4,2 => 40
    | 5,3 => 102
    | 6,3 => 37
    | 6,4 => 53
    | 7,4 => 24
    | 8,5 => 63
    | 9,5 => 31
    | 9,6 => 54
    | 10,6 => 28
    | 10,7 => 16
    | 11,8 => 55
    | 11,9 => 44
    | 12,9 => 33
    | 12,10 => 36
    | 13,11 => 69
    | 14,11 => 22
    | 14,12 => 61
    | 15,13 => 45
    | 16,13 => 16
    | 16,14 => 75
    | 17,15 => 25
    | 18,15 => 12
    | 18,16 => 30
    | 19,16 => 53
    | 20,17 => 10
    | 21,17 => 7
    | 21,18 => 34
    | 22,19 => 45
    | 23,20 => 2
    | 23,21 => 10
    | 24,21 => 23
    | 24,22 => 37
    | 25,23 => 4
    | 25,24 => 52
    | 26,25 => 48
    | 27,26 => 40
    | 28,27 => 32
    | 29,28 => 24
    | 30,29 => 16
    | 31,30 => 8
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 71778796044449484375
    | 2,0 => 60207403231238484375
    | 3,1 => 74613787283686179375
    | 4,1 => 63042394470475179375
    | 4,2 => 61171685965672734375
    | 5,3 => 77841182558119179375
    | 6,3 => 66269789744908179375
    | 6,4 => 65973813983155299375
    | 7,4 => 54402421169944299375
    | 8,5 => 81811758523436679375
    | 9,5 => 70240365710225679375
    | 9,6 => 70209765907684283375
    | 10,6 => 58638373094473283375
    | 10,7 => 56330986638812799375
    | 11,8 => 81923493368031153615
    | 11,9 => 75257885060244168975
    | 12,9 => 63686492247033168975
    | 12,10 => 58851268275434107375
    | 13,11 => 81999952434706493775
    | 14,11 => 70428559621495493775
    | 14,12 => 61591697300726247375
    | 15,13 => 85353979337086493775
    | 16,13 => 73782586523875493775
    | 16,14 => 63858385883974426703
    | 17,15 => 89468252337339293775
    | 18,15 => 77896859524128293775
    | 18,16 => 70938595312450745775
    | 19,16 => 62220604836946287375
    | 20,17 => 94559665175152133775
    | 21,17 => 82988272361941133775
    | 21,18 => 73118554962437633775
    | 22,19 => 63093917502094287375
    | 23,20 => 89931108049867733775
    | 23,21 => 80673993799298933775
    | 24,21 => 71416879548730133775
    | 24,22 => 63660918960415733775
    | 25,23 => 78359715236656733775
    | 25,24 => 66788322423445733775
    | 26,25 => 66788322423445733775
    | 27,26 => 65824039689011483775
    | 28,27 => 64666900407690383775
    | 29,28 => 63220476306039008775
    | 30,29 => 61291910837170508775
    | 31,30 => 58399062633867758775
    | _,_ => 0

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma near32_valid : near32.test = true := by decide +kernel

lemma near32_win : Wins (by decide : 0 < 32) (13857/5000 - 1/2) := by
  apply (win near32_valid (by decide) ⟨20,by decide⟩).mono
  change 13857/5000 - 1/2 ≤ (95716804456473233775:ℝ) / (2 * (5785696406605500000:ℕ)) - (69428356879266000000:ℝ) / (2 * (5785696406605500000:ℕ))
  norm_num


def near33 : Grid where
  n := 33
  half := 855223667369038837970100000
  mass := 10
  edge := 10262684008428466055641200000
  x i := match i with
    | 0 => 9770282502973564906506900000
    | 1 => 10199571245809788323213460000
    | 2 => 8191408040138416282562100000
    | 3 => 10696152730088585067841260000
    | 4 => 8930642096628323272734260000
    | 5 => 11288748657084454498875660000
    | 6 => 9571376021259620431596460000
    | 7 => 7471731134645845255020560000
    | 8 => 12030655708814163813967120000
    | 9 => 10320208374076086138026920000
    | 10 => 7860928686521542755656260000
    | 11 => 11307717713654637394607138560
    | 12 => 9556212471811036746297310000
    | 13 => 11818885882656821527646738560
    | 14 => 9842089967384057163528748000
    | 15 => 12399216228371526453412163560
    | 16 => 10108438547918743851706538560
    | 17 => 13147536937319435436636001060
    | 18 => 10688768893633448777471963560
    | 19 => 8978321558895371101531763560
    | 20 => 14200119912542867852599201060
    | 21 => 11632824332085183555677431810
    | 22 => 9922376997347105879737231810
    | 23 => 8211929662609028203797031810
    | 24 => 12883141517859294422636378560
    | 25 => 10279369773233953549312777510
    | 26 => 8568922438495875873372577510
    | 27 => 11565961286609447148502814085
    | 28 => 9855513951871369472562614085
    | 29 => 9855513951871369472562614085
    | 30 => 9741484129555497627499934085
    | 31 => 9313872295870978208514884085
    | 32 => 8458648628501939370544784085
    | _ => 0
  level i := match i with
    | 0 => 1
    | 1 => 2
    | 2 => 2
    | 3 => 3
    | 4 => 3
    | 5 => 4
    | 6 => 4
    | 7 => 4
    | 8 => 5
    | 9 => 5
    | 10 => 5
    | 11 => 6
    | 12 => 6
    | 13 => 7
    | 14 => 7
    | 15 => 8
    | 16 => 8
    | 17 => 9
    | 18 => 9
    | 19 => 9
    | 20 => 10
    | 21 => 10
    | 22 => 10
    | 23 => 10
    | 24 => 11
    | 25 => 11
    | 26 => 11
    | 27 => 12
    | 28 => 12
    | 29 => 13
    | 30 => 14
    | 31 => 15
    | 32 => 16
    | _ => 0
  f i j := match i,j with
    | 1,0 => 255
    | 2,0 => 65
    | 3,1 => 186
    | 4,1 => 59
    | 4,2 => 55
    | 5,3 => 127
    | 6,3 => 49
    | 6,4 => 70
    | 7,4 => 34
    | 8,5 => 78
    | 9,5 => 39
    | 9,6 => 71
    | 10,6 => 38
    | 10,7 => 24
    | 11,8 => 68
    | 11,9 => 57
    | 12,9 => 43
    | 12,10 => 52
    | 13,11 => 87
    | 14,11 => 28
    | 14,12 => 85
    | 15,13 => 56
    | 16,13 => 21
    | 16,14 => 103
    | 17,15 => 32
    | 18,15 => 14
    | 18,16 => 21
    | 19,16 => 93
    | 20,17 => 13
    | 21,17 => 9
    | 21,18 => 17
    | 22,18 => 8
    | 22,19 => 60
    | 23,19 => 23
    | 24,20 => 3
    | 24,21 => 10
    | 25,21 => 6
    | 25,22 => 36
    | 26,22 => 22
    | 26,23 => 13
    | 27,24 => 3
    | 27,25 => 15
    | 28,25 => 17
    | 28,26 => 25
    | 29,27 => 8
    | 29,28 => 32
    | 30,29 => 30
    | 31,30 => 20
    | 32,31 => 10
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 10625506170342603744477000000
    | 2,0 => 8915058835604526068536800000
    | 3,1 => 11054794913178827161183560000
    | 4,1 => 9344347578440749485243360000
    | 4,2 => 9046631707507455120532200000
    | 5,3 => 11551376397457623905811360000
    | 6,3 => 9840929062719546229871160000
    | 6,4 => 9785865763997362110704360000
    | 7,4 => 8075418429259284434764160000
    | 8,5 => 12143972324453493336845760000
    | 9,5 => 10433524989715415660905560000
    | 9,6 => 10426599688628659269566560000
    | 10,6 => 8716152353890581593626360000
    | 10,7 => 8326954802014884092990660000
    | 11,8 => 12160636532635747678445560000
    | 11,9 => 11175432041445124975997020000
    | 12,9 => 9464984706707047300056820000
    | 12,10 => 8700988804441997908327210000
    | 13,11 => 12162941381023676232577238560
    | 14,11 => 10452494046285598556637038560
    | 14,12 => 8986866300015018325558648000
    | 15,13 => 12674109550025860365616838560
    | 16,13 => 10963662215287782689676638560
    | 16,14 => 9302257952654686850709074560
    | 17,15 => 13254439895740565291382263560
    | 18,15 => 11543992561002487615442063560
    | 18,16 => 10796957441626960824366186560
    | 19,16 => 9253214880549705013736438560
    | 20,17 => 14002760604688474274606101060
    | 21,17 => 12292313269950396598665901060
    | 21,18 => 11484912227890432847735324560
    | 22,18 => 10777600664716144717707331810
    | 22,19 => 9732241946617720220004214810
    | 23,19 => 8123097891526332263561663560
    | 24,20 => 13344896245173829014629101060
    | 24,21 => 12488047999454222393647531810
    | 25,21 => 10777600664716144717707331810
    | 25,22 => 10100009383674810791527786660
    | 26,22 => 9424146105864914711342677510
    | 26,23 => 8054765759924258463380611060
    | 27,24 => 12027917850490255584666278560
    | 27,25 => 11017450684569798081019401190
    | 28,25 => 9424146105864914711342677510
    | 28,26 => 9054157792923388997590442956
    | 29,27 => 10710737619240408310532714085
    | 29,28 => 9000290284502330634592514085
    | 30,29 => 9171335017976138402186534085
    | 31,30 => 8886260462186458789529834085
    | 32,31 => 8458648628501939370544784085
    | _,_ => 0

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma near33_valid : near33.test = true := by decide +kernel

lemma near33_win : Wins (by decide : 0 < 33) (28019/10000 - 1/2) := by
  apply (win near33_valid (by decide) ⟨20,by decide⟩).mono
  change 28019/10000 - 1/2 ≤ (14200119912542867852599201060:ℝ) / (2 * (855223667369038837970100000:ℕ)) - (10262684008428466055641200000:ℝ) / (2 * (855223667369038837970100000:ℕ))
  norm_num


def near34 : Grid where
  n := 34
  half := 151326952523362140391152000
  mass := 10
  edge := 1815923430280345684693824000
  x i := match i with
    | 0 => 1730468210031858828943526400
    | 1 => 1808160974928910655811014400
    | 2 => 1449745747379824713435302400
    | 3 => 1897836206053865998265030400
    | 4 => 1583371086281550687085286400
    | 5 => 2004237969546855003227559150
    | 6 => 1699566698946786362815329792
    | 7 => 1321616357592491849651942400
    | 8 => 2135671392366054401705635672
    | 9 => 1833017487319330120923331672
    | 10 => 1530363582272605840141027672
    | 11 => 2007286470469739136375430564
    | 12 => 1607942221122262933173461234
    | 13 => 2096706942415362219333838564
    | 14 => 1737781952613236573093926564
    | 15 => 2202901295063335651187278564
    | 16 => 1794053037368637938551534564
    | 17 => 2335312378521277524029536564
    | 18 => 1951843798527847380338893564
    | 19 => 1543923972960099730917100564
    | 20 => 2521560935473107850664800564
    | 21 => 2114421782652256239581866564
    | 22 => 1811767877605531958799562564
    | 23 => 1509113972558807678017258564
    | 24 => 2218907030426383569882496564
    | 25 => 1811767877605531958799562564
    | 26 => 1509113972558807678017258564
    | 27 => 1916253125379659289100192564
    | 28 => 1613599220332935008317888564
    | 29 => 1809678172650049412193549964
    | 30 => 1771846434519208877095761964
    | 31 => 1721404117011421496965377964
    | 32 => 1645740640749740426769801964
    | 33 => 1494413688226378286378649964
    | _ => 0
  level i := match i with
    | 0 => 1
    | 1 => 2
    | 2 => 2
    | 3 => 3
    | 4 => 3
    | 5 => 4
    | 6 => 4
    | 7 => 4
    | 8 => 5
    | 9 => 5
    | 10 => 5
    | 11 => 6
    | 12 => 6
    | 13 => 7
    | 14 => 7
    | 15 => 8
    | 16 => 8
    | 17 => 9
    | 18 => 9
    | 19 => 9
    | 20 => 10
    | 21 => 10
    | 22 => 10
    | 23 => 10
    | 24 => 11
    | 25 => 11
    | 26 => 11
    | 27 => 12
    | 28 => 12
    | 29 => 13
    | 30 => 14
    | 31 => 15
    | 32 => 16
    | 33 => 17
    | _ => 0
  f i j := match i,j with
    | 1,0 => 261
    | 2,0 => 69
    | 3,1 => 189
    | 4,1 => 62
    | 4,2 => 59
    | 5,3 => 128
    | 6,3 => 51
    | 6,4 => 74
    | 7,4 => 37
    | 8,5 => 78
    | 9,5 => 40
    | 9,6 => 74
    | 10,6 => 41
    | 10,7 => 27
    | 11,8 => 68
    | 11,9 => 59
    | 12,9 => 45
    | 12,10 => 58
    | 13,11 => 88
    | 14,11 => 29
    | 14,12 => 93
    | 15,13 => 57
    | 16,13 => 21
    | 16,14 => 112
    | 17,15 => 32
    | 18,15 => 15
    | 18,16 => 20
    | 19,16 => 103
    | 20,17 => 13
    | 21,17 => 9
    | 21,18 => 17
    | 22,18 => 8
    | 22,19 => 68
    | 23,19 => 25
    | 24,20 => 3
    | 24,21 => 10
    | 25,21 => 6
    | 25,22 => 41
    | 26,22 => 25
    | 26,23 => 15
    | 27,24 => 3
    | 27,25 => 16
    | 28,25 => 21
    | 28,26 => 30
    | 29,27 => 9
    | 29,28 => 41
    | 30,29 => 40
    | 31,30 => 30
    | 32,31 => 20
    | 33,32 => 10
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 1881795162555220969334678400
    | 2,0 => 1579141257508496688552374400
    | 3,1 => 1959487927452272796202166400
    | 4,1 => 1656834022405548515419862400
    | 4,2 => 1601072699903186853826454400
    | 5,3 => 2049163158577228138656182400
    | 6,3 => 1746509253530503857873878400
    | 6,4 => 1734698038804912827476438400
    | 7,4 => 1432044133758188546694134400
    | 8,5 => 2155564922070217143618711150
    | 9,5 => 1852911017023492862836407150
    | 9,6 => 1850893651470148503206481792
    | 10,6 => 1548239746423424222424177792
    | 10,7 => 1472943310115853990043094400
    | 11,8 => 2158490441144358723311810485
    | 11,9 => 1984344439842692261314483672
    | 12,9 => 1681690534795967980532179672
    | 12,10 => 1516270054375213662916285544
    | 13,11 => 2158613422993101276766582564
    | 14,11 => 1855959517946376995984278564
    | 14,12 => 1586455000089874432702774564
    | 15,13 => 2248033894938724359724990564
    | 16,13 => 1945379989892000078942686564
    | 16,14 => 1642726084845275798160382564
    | 17,15 => 2354228247586697791578430564
    | 18,15 => 2051574342539973510796126564
    | 18,16 => 1884849208882655222786225764
    | 19,16 => 1642726084845275798160382564
    | 20,17 => 2486639331044639664420688564
    | 21,17 => 2183985425997915383638384564
    | 21,18 => 2032236856614020670276208564
    | 22,18 => 1800516846004485239947741564
    | 22,19 => 1695250925483461871308252564
    | 23,19 => 1539379363063480106095488964
    | 24,20 => 2370233982949745710273648564
    | 24,21 => 2128110858912366285647805364
    | 25,21 => 1963094830128894099190714564
    | 25,22 => 1708597458482968880983834564
    | 26,22 => 1660440925082169818408410564
    | 26,23 => 1559556290066595058147642564
    | 27,24 => 2067580077903021429491344564
    | 27,25 => 1802757910987137683806828564
    | 28,25 => 1660440925082169818408410564
    | 28,26 => 1660440925082169818408410564
    | 29,27 => 1764926172856297148709040564
    | 29,28 => 1671865731118568552576830564
    | 30,29 => 1658351220126687271802397964
    | 31,30 => 1620519481995846736704609964
    | 32,31 => 1570077164488059356574225964
    | 33,32 => 1494413688226378286378649964
    | _,_ => 0

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma near34_valid : near34.test = true := by decide +kernel

lemma near34_win : Wins (by decide : 0 < 34) (28313/10000 - 1/2) := by
  apply (win near34_valid (by decide) ⟨20,by decide⟩).mono
  change 28313/10000 - 1/2 ≤ (2521560935473107850664800564:ℝ) / (2 * (151326952523362140391152000:ℕ)) - (1815923430280345684693824000:ℝ) / (2 * (151326952523362140391152000:ℕ))
  norm_num


end BlockStack.Grid

namespace BlockStack.Grid

def near35 : Grid where
  n := 35
  half := 41796423726912414955395000
  mass := 12
  edge := 501557084722948979464740000
  x i := match i with
    | 0 => 478469536378559264536998000
    | 1 => 500412658835188282388580375
    | 2 => 400576201251131582120125500
    | 3 => 525490513071335731361817375
    | 4 => 438621220330559043740337375
    | 5 => 555152491200112283910807375
    | 6 => 471559643746287454000017375
    | 7 => 365380053419786691848800875
    | 8 => 592172180786806137157014375
    | 9 => 508579333332981307246224375
    | 10 => 387966796292462624089227375
    | 11 => 556005479439437027073162375
    | 12 => 456499664834345858797597500
    | 13 => 581786451084074591438172375
    | 14 => 472412631985612197162372375
    | 15 => 611289809008953943171392375
    | 16 => 498193603630249761527382375
    | 17 => 648686609185665051289377375
    | 18 => 536711876476620026290197375
    | 19 => 437957581200287751738724875
    | 20 => 698842317657959949235851375
    | 21 => 568396510401706496524603875
    | 22 => 473045044179031795589207375
    | 23 => 389452196725206965678417375
    | 24 => 627922810834487119031169375
    | 25 => 544329963380662289120379375
    | 26 => 389452196725206965678417375
    | 27 => 554052465617162949217510015
    | 28 => 470261680321498971303487375
    | 29 => 501431894626315009575307375
    | 30 => 496114448850233763848959947
    | 31 => 485665342918505660110111197
    | 32 => 471733201676201521791646197
    | 33 => 450834989812745314313948697
    | 34 => 409038566085832899358553697
    | _ => 0
  level i := match i with
    | 0 => 1
    | 1 => 2
    | 2 => 2
    | 3 => 3
    | 4 => 3
    | 5 => 4
    | 6 => 4
    | 7 => 4
    | 8 => 5
    | 9 => 5
    | 10 => 5
    | 11 => 6
    | 12 => 6
    | 13 => 7
    | 14 => 7
    | 15 => 8
    | 16 => 8
    | 17 => 9
    | 18 => 9
    | 19 => 9
    | 20 => 10
    | 21 => 10
    | 22 => 10
    | 23 => 10
    | 24 => 11
    | 25 => 11
    | 26 => 11
    | 27 => 12
    | 28 => 12
    | 29 => 13
    | 30 => 14
    | 31 => 15
    | 32 => 16
    | 33 => 17
    | 34 => 18
    | _ => 0
  f i j := match i,j with
    | 1,0 => 320
    | 2,0 => 88
    | 3,1 => 230
    | 4,1 => 78
    | 4,2 => 76
    | 5,3 => 155
    | 6,3 => 63
    | 6,4 => 93
    | 7,4 => 49
    | 8,5 => 94
    | 9,5 => 49
    | 9,6 => 91
    | 10,6 => 53
    | 10,7 => 37
    | 11,8 => 82
    | 11,9 => 72
    | 12,9 => 56
    | 12,10 => 78
    | 13,11 => 107
    | 14,11 => 35
    | 14,12 => 122
    | 15,13 => 68
    | 16,13 => 27
    | 16,14 => 145
    | 17,15 => 38
    | 18,15 => 18
    | 18,16 => 24
    | 19,16 => 136
    | 20,17 => 15
    | 21,17 => 11
    | 21,18 => 20
    | 22,18 => 10
    | 22,19 => 92
    | 23,19 => 32
    | 24,20 => 3
    | 24,21 => 12
    | 25,21 => 7
    | 25,22 => 55
    | 26,22 => 35
    | 26,23 => 20
    | 27,24 => 3
    | 27,25 => 22
    | 28,25 => 28
    | 28,26 => 43
    | 29,27 => 13
    | 29,28 => 59
    | 30,29 => 60
    | 31,30 => 48
    | 32,31 => 36
    | 33,32 => 24
    | 34,33 => 12
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 520265960105471679492393000
    | 2,0 => 436673112651646849581603000
    | 3,1 => 542209082562100697343975375
    | 4,1 => 458616235108275867433185375
    | 4,2 => 442372624978043997075520500
    | 5,3 => 567286936798248146317212375
    | 6,3 => 483694089344423316406422375
    | 6,4 => 480417644057471458695732375
    | 7,4 => 396940618274802188855935875
    | 8,5 => 596948914927024698866202375
    | 9,5 => 513356067473199868955412375
    | 9,6 => 513356067473199868955412375
    | 10,6 => 429763220019375039044622375
    | 10,7 => 407176477146699106804195875
    | 11,8 => 597647949191446927409010375
    | 11,9 => 550375757059893722201619375
    | 12,9 => 466782909606068892290829375
    | 12,10 => 425479214871092211949352625
    | 13,11 => 597801903166349442028557375
    | 14,11 => 514209055712524612117767375
    | 14,12 => 441387096064531968809547375
    | 15,13 => 623582874810987006393567375
    | 16,13 => 539990027357162176482777375
    | 16,14 => 456397179903337346571987375
    | 17,15 => 653086232735866358126787375
    | 18,15 => 569493385282041528215997375
    | 18,16 => 529540921425434072743928625
    | 19,16 => 456397179903337346571987375
    | 20,17 => 690483032912577466244772375
    | 21,17 => 606890185458752636333982375
    | 21,18 => 578508300203532441245592375
    | 22,18 => 494915452749707611334802375
    | 22,19 => 479754004927200166694119875
    | 23,19 => 396161157473375336783329875
    | 24,20 => 657045893931047534280456375
    | 24,21 => 610192934128618911479998875
    | 25,21 => 586126387107574704075774375
    | 25,22 => 514841467905944210544602375
    | 26,22 => 431248620452119380633812375
    | 26,23 => 400186533922276359446277375
    | 27,24 => 586126387107574704075774375
    | 27,25 => 524980862302567646535922375
    | 28,25 => 512058104048411386258882375
    | 28,26 => 428465256594586556348092375
    | 29,27 => 512256041890250534262115015
    | 29,28 => 459635470899402594619912375
    | 30,29 => 462677309868703831884643947
    | 31,30 => 454318025123321348893564947
    | 32,31 => 443868919191593245154716197
    | 33,32 => 429936777949289106836251197
    | 34,33 => 409038566085832899358553697
    | _,_ => 0

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma near35_valid : near35.test = true := by decide +kernel

lemma near35_win : Wins (by decide : 0 < 35) (5719/2000 - 1/2) := by
  apply (win near35_valid (by decide) ⟨20,by decide⟩).mono
  change 5719/2000 - 1/2 ≤ (698842317657959949235851375:ℝ) / (2 * (41796423726912414955395000:ℕ)) - (501557084722948979464740000:ℝ) / (2 * (41796423726912414955395000:ℕ))
  norm_num


def near36 : Grid where
  n := 36
  half := 321256701123941727144000
  mass := 7
  edge := 3855080413487300725728000
  x i := match i with
    | 0 => 3680428952955633993114000
    | 1 => 3853672095446555448066000
    | 2 => 3079559937890483725678000
    | 3 => 4049733170397196355073000
    | 4 => 3379385755073062841906800
    | 5 => 4279202242628583303033000
    | 6 => 3636688840380699848745000
    | 7 => 2809414188562843648586800
    | 8 => 4566038582917816987983000
    | 9 => 3923525180669933533695000
    | 10 => 2996164485851596172313200
    | 11 => 4286767157097749905713000
    | 12 => 3281011778422050079407000
    | 13 => 4485640353031618593945000
    | 14 => 3704774547676081224512200
    | 15 => 4718551461346476346124400
    | 16 => 3843126950783735139657000
    | 17 => 4996000430498971474112400
    | 18 => 4264369489344072673897200
    | 19 => 3621856087096189219609200
    | 20 => 5388647509650455807288400
    | 21 => 4489249180130831882898000
    | 22 => 3846735777882948428610000
    | 23 => 3204222375635064974322000
    | 24 => 4746134107402572353000400
    | 25 => 3846735777882948428610000
    | 26 => 3204222375635064974322000
    | 27 => 4103620705154688898712400
    | 28 => 3461107302906805444424400
    | 29 => 3851978327419106397387600
    | 30 => 3798435543898449442863600
    | 31 => 3734184203673661097434800
    | 32 => 3653870028392675665648800
    | 33 => 3546784461351361756600800
    | 34 => 3386156110789390893028800
    | 35 => 3064899409665449165884800
    | _ => 0
  level i := match i with
    | 0 => 1
    | 1 => 2
    | 2 => 2
    | 3 => 3
    | 4 => 3
    | 5 => 4
    | 6 => 4
    | 7 => 4
    | 8 => 5
    | 9 => 5
    | 10 => 5
    | 11 => 6
    | 12 => 6
    | 13 => 7
    | 14 => 7
    | 15 => 8
    | 16 => 8
    | 17 => 9
    | 18 => 9
    | 19 => 9
    | 20 => 10
    | 21 => 10
    | 22 => 10
    | 23 => 10
    | 24 => 11
    | 25 => 11
    | 26 => 11
    | 27 => 12
    | 28 => 12
    | 29 => 13
    | 30 => 14
    | 31 => 15
    | 32 => 16
    | 33 => 17
    | 34 => 18
    | 35 => 19
    | _ => 0
  f i j := match i,j with
    | 1,0 => 191
    | 2,0 => 54
    | 3,1 => 136
    | 4,1 => 48
    | 4,2 => 47
    | 5,3 => 91
    | 6,3 => 38
    | 6,4 => 57
    | 7,4 => 31
    | 8,5 => 55
    | 9,5 => 29
    | 9,6 => 55
    | 10,6 => 33
    | 10,7 => 24
    | 11,8 => 48
    | 11,9 => 43
    | 12,9 => 34
    | 12,10 => 50
    | 13,11 => 63
    | 14,11 => 21
    | 14,12 => 77
    | 15,13 => 40
    | 16,13 => 16
    | 16,14 => 91
    | 17,15 => 22
    | 18,15 => 11
    | 18,16 => 14
    | 19,16 => 86
    | 20,17 => 9
    | 21,17 => 6
    | 21,18 => 12
    | 22,18 => 6
    | 22,19 => 59
    | 23,19 => 20
    | 24,20 => 2
    | 24,21 => 7
    | 25,21 => 4
    | 25,22 => 35
    | 26,22 => 23
    | 26,23 => 13
    | 27,24 => 2
    | 27,25 => 13
    | 28,25 => 19
    | 28,26 => 29
    | 29,27 => 8
    | 29,28 => 41
    | 30,29 => 42
    | 31,30 => 35
    | 32,31 => 28
    | 33,32 => 21
    | 34,33 => 14
    | 35,34 => 7
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 4001685654079575720258000
    | 2,0 => 3359172251831692265970000
    | 3,1 => 4174928796570497175210000
    | 4,1 => 3532415394322613720922000
    | 4,2 => 3400816639014425452822000
    | 5,3 => 4370989871521138082217000
    | 6,3 => 3728476469273254627929000
    | 6,4 => 3700642456197004569050800
    | 7,4 => 3058129053949121114762800
    | 8,5 => 4600458943752525030177000
    | 9,5 => 3957945541504641575889000
    | 9,6 => 3957945541504641575889000
    | 10,6 => 3317421186975537899457200
    | 10,7 => 3130670889686785375730800
    | 11,8 => 4605478579707586619663625
    | 11,9 => 4244781881793875260839000
    | 12,9 => 3602268479545991806551000
    | 12,10 => 3272756982434288529868688
    | 13,11 => 4608023858221691632857000
    | 14,11 => 3965510455973808178569000
    | 14,12 => 3417505129575633731952200
    | 15,13 => 4806897054155560321089000
    | 16,13 => 4164383651907676866801000
    | 16,14 => 3521870249659793412513000
    | 17,15 => 5039808162470418073268400
    | 18,15 => 4397294760222534618980400
    | 18,16 => 4080370324306918462352400
    | 19,16 => 3524340208764895650662400
    | 20,17 => 5317257131622913201256400
    | 21,17 => 4674743729375029746968400
    | 21,18 => 4332180312334620406993200
    | 22,18 => 3943112788220130946753200
    | 22,19 => 3588614874994283924922000
    | 23,19 => 3300599385972247492465200
    | 24,20 => 5067390808526514080144400
    | 24,21 => 4562558849617462794632400
    | 25,21 => 4167992479006890155754000
    | 25,22 => 3639251004095592689055120
    | 26,22 => 3525479076759006701466000
    | 26,23 => 3352494699230730386850000
    | 27,24 => 4424877406278630625856400
    | 27,25 => 3856500165828579877832400
    | 28,25 => 3525479076759006701466000
    | 28,26 => 3525479076759006701466000
    | 29,27 => 3782364004030747171568400
    | 29,28 => 3536469379611821550229200
    | 30,29 => 3530721626295164670243600
    | 31,30 => 3477178842774507715719600
    | 32,31 => 3412927502549719370290800
    | 33,32 => 3332613327268733938504800
    | 34,33 => 3225527760227420029456800
    | 35,34 => 3064899409665449165884800
    | _,_ => 0

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma near36_valid : near36.test = true := by decide +kernel

lemma near36_win : Wins (by decide : 0 < 36) (7217/2500 - 1/2) := by
  apply (win near36_valid (by decide) ⟨20,by decide⟩).mono
  change 7217/2500 - 1/2 ≤ (5388647509650455807288400:ℝ) / (2 * (321256701123941727144000:ℕ)) - (3855080413487300725728000:ℝ) / (2 * (321256701123941727144000:ℕ))
  norm_num


def near37 : Grid where
  n := 37
  half := 210293854667227697289307918033500
  mass := 12
  edge := 2523526256006732367471695016402000
  x i := match i with
    | 0 => 2397539397129519377654226759201750
    | 1 => 2496359431987471648013672313807750
    | 2 => 2007355618590325818828281947428750
    | 3 => 2612383627665942101690531854791750
    | 4 => 2174339690278417119377473734930750
    | 5 => 2745762400015963442479673805246750
    | 6 => 2325174690681508047901057969179750
    | 7 => 1816840137344130033985650274273800
    | 8 => 2933920059455061908475370363487250
    | 9 => 2513332350120606513896754527420250
    | 10 => 1905452106333090303011293080760950
    | 11 => 2749155489004937795067033107909550
    | 12 => 2092744640786151119318138691353250
    | 13 => 2845734888926183107896196744339750
    | 14 => 2328567779670482400488417271842550
    | 15 => 2961611094559145308443366413460250
    | 16 => 2425147179591727713317580908272750
    | 17 => 3103963857718499441993051773359850
    | 18 => 2551314159497465949447989022701950
    | 19 => 3285839623917182855864885648415850
    | 20 => 2718436952040614519195715075836500
    | 21 => 2297849242706159124617099239769500
    | 22 => 3538192249517856092612055150056050
    | 23 => 2925352394180073778933019519289250
    | 24 => 2504764684845618384354403683222250
    | 25 => 2084176975511162989775787847155250
    | 26 => 3197859224643710288423973835902850
    | 27 => 2504764684845618384354403683222250
    | 28 => 2084176975511162989775787847155250
    | 29 => 2842914369385096306079278419990300
    | 30 => 2422326660050640911500662583923300
    | 31 => 2479193518871168339467290319475340
    | 32 => 2467820147107062853873964772364932
    | 33 => 2415246683440255929551637792856557
    | 34 => 2345148731884513363788535153512057
    | 35 => 2240001804550899515143881194495307
    | 36 => 2029707949883671817854573276461807
    | _ => 0
  level i := match i with
    | 0 => 1
    | 1 => 2
    | 2 => 2
    | 3 => 3
    | 4 => 3
    | 5 => 4
    | 6 => 4
    | 7 => 4
    | 8 => 5
    | 9 => 5
    | 10 => 5
    | 11 => 6
    | 12 => 6
    | 13 => 7
    | 14 => 7
    | 15 => 8
    | 16 => 8
    | 17 => 9
    | 18 => 9
    | 19 => 10
    | 20 => 10
    | 21 => 10
    | 22 => 11
    | 23 => 11
    | 24 => 11
    | 25 => 11
    | 26 => 12
    | 27 => 12
    | 28 => 12
    | 29 => 13
    | 30 => 13
    | 31 => 14
    | 32 => 15
    | 33 => 16
    | 34 => 17
    | 35 => 18
    | 36 => 19
    | _ => 0
  f i j := match i,j with
    | 1,0 => 349
    | 2,0 => 83
    | 3,1 => 261
    | 4,1 => 76
    | 4,2 => 71
    | 5,3 => 183
    | 6,3 => 66
    | 6,4 => 95
    | 7,4 => 40
    | 8,5 => 119
    | 9,5 => 52
    | 9,6 => 100
    | 10,6 => 49
    | 10,7 => 28
    | 11,8 => 107
    | 11,9 => 78
    | 12,9 => 62
    | 12,10 => 65
    | 13,11 => 135
    | 14,11 => 38
    | 14,12 => 115
    | 15,13 => 98
    | 16,13 => 25
    | 16,14 => 141
    | 17,15 => 65
    | 18,15 => 21
    | 18,16 => 154
    | 19,17 => 37
    | 20,17 => 16
    | 20,18 => 18
    | 21,18 => 145
    | 22,19 => 15
    | 23,19 => 10
    | 23,20 => 16
    | 24,20 => 6
    | 24,21 => 101
    | 25,21 => 32
    | 26,22 => 3
    | 26,23 => 11
    | 27,23 => 3
    | 27,24 => 58
    | 28,24 => 37
    | 28,25 => 20
    | 29,26 => 2
    | 29,27 => 22
    | 30,27 => 27
    | 30,28 => 45
    | 31,29 => 12
    | 31,30 => 60
    | 32,31 => 60
    | 33,32 => 48
    | 34,33 => 36
    | 35,34 => 24
    | 36,35 => 12
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 2607833251796747074943534677235250
    | 2,0 => 2187245542462291680364918841168250
    | 3,1 => 2706653286654699345302980231841250
    | 4,1 => 2286065577320243950724364395774250
    | 4,2 => 2217649473257553516117589865462250
    | 5,3 => 2822677482333169798979839772825250
    | 6,3 => 2402089772998714404401223936758250
    | 6,4 => 2384633544945644816666781652964250
    | 7,4 => 1964045835611189422088165816897250
    | 8,5 => 2955936689988607169358450139739250
    | 9,5 => 2535468545348735745190365887213250
    | 9,6 => 2535468545348735745190365887213250
    | 10,6 => 2114880836014280350611750051146250
    | 10,7 => 2027133992011357731274958192307300
    | 11,8 => 2958405844814799161233188058571250
    | 11,9 => 2723626204787834211186062445453750
    | 12,9 => 2303038495453378816607446609386750
    | 12,10 => 2115745961000318000300600998794450
    | 13,11 => 2959449343672165492356341025943050
    | 14,11 => 2538861634337710097777725189876050
    | 14,12 => 2219121204293011680151157307890250
    | 15,13 => 3056028743593410805185504662373250
    | 16,13 => 2635441034258955410606888826306250
    | 16,14 => 2295977781861585376787770499011050
    | 17,15 => 3171904949226373005732674331493750
    | 18,15 => 2751317239891917611154058495426750
    | 18,16 => 2341020304830238252158681104668450
    | 19,17 => 3314257712385727139282359691393350
    | 20,17 => 2893670003051271744703743855326350
    | 20,18 => 2679504159290712372793749448530800
    | 21,18 => 2341020304830238252158681104668450
    | 22,19 => 3496133478584410553154193566449350
    | 23,19 => 3075545769249955158575577730382350
    | 23,20 => 2928730806707842216485022993870000
    | 24,20 => 2508143097373386821906407157803000
    | 24,21 => 2410868705289263364519444503430250
    | 25,21 => 2136750439177969914098114826663625
    | 26,22 => 3327898394850628395322747232022550
    | 26,23 => 3124158750102327587035343288227750
    | 27,23 => 2715058539512846081643711601255750
    | 27,24 => 2475758635926000770935188797976250
    | 28,24 => 2294470830178390687065095765188750
    | 28,25 => 2168294517378054068691511014368650
    | 29,26 => 2987565369976482591134665917869350
    | 29,27 => 2715058539512846081643711601255750
    | 30,27 => 2294470830178390687065095765188750
    | 30,28 => 2294470830178390687065095765188750
    | 31,29 => 2632620514717868608789970501956800
    | 31,30 => 2268899664203940642177982401441840
    | 32,31 => 2299585063373280696042518437938132
    | 33,32 => 2257526292439835156584656854331432
    | 34,33 => 2204952828773028232262329874823057
    | 35,34 => 2134854877217285666499227235478557
    | 36,35 => 2029707949883671817854573276461807
    | _,_ => 0

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma near37_valid : near37.test = true := by decide +kernel

lemma near37_win : Wins (by decide : 0 < 37) (364/125 - 1/2) := by
  apply (win near37_valid (by decide) ⟨22,by decide⟩).mono
  change 364/125 - 1/2 ≤ (3538192249517856092612055150056050:ℝ) / (2 * (210293854667227697289307918033500:ℕ)) - (2523526256006732367471695016402000:ℝ) / (2 * (210293854667227697289307918033500:ℕ))
  norm_num


def near38 : Grid where
  n := 38
  half := 123126799682715122874588153525072000
  mass := 24
  edge := 1477521596192581474495057842300864000
  x i := match i with
    | 0 => 1404617570064658046477209593503124000
    | 1 => 1463249379437379533560346809467444000
    | 2 => 1175346977552016093538321307628852000
    | 3 => 1531756019862348850046959767067860000
    | 4 => 1275065690331112225936144200055764000
    | 5 => 1611094178405942399721510300437172000
    | 6 => 1364840579040512153972333993387028000
    | 7 => 1063173058318997828431039005617268000
    | 8 => 1721239558313802573539033249277492000
    | 9 => 1474985958948372327789856942227348000
    | 10 => 1118586979675081908223157686336884000
    | 11 => 1612023644096645727972881792502644000
    | 12 => 1228732359582942082040680635177204000
    | 13 => 1670910374379683395434641344188548000
    | 14 => 1365770044731215482223705485452500000
    | 15 => 1739314151981191797031634762813588000
    | 16 => 1424656775014253149685465037138404000
    | 17 => 1822025284592481345222197797242644000
    | 18 => 1493233332158958357504971244567248800
    | 19 => 1930376868313270653351835372344707360
    | 20 => 1575771685227051099473021490192500000
    | 21 => 1329518085861620853723845183142356000
    | 22 => 2078129027932528800801341156574793760
    | 23 => 1695362245314545142210918511295516690
    | 24 => 1449108645949114896461742204245372690
    | 25 => 1202855046583684650712565897195228690
    | 26 => 1831875428567098555052164849524649760
    | 27 => 1472194920889623982000727483031323690
    | 28 => 1225941321524193736251551175981179690
    | 29 => 1585621829201668309302988542474505760
    | 30 => 1339368229836238063553812235424361760
    | 31 => 1339368229836238063553812235424361760
    | 32 => 1524223528701199926730453580686386265
    | 33 => 1499598168764656902155535949981371865
    | 34 => 1468816468843978121436888911600103865
    | 35 => 1427774202283073080478692860425079865
    | 36 => 1366210802441715519041398783662543865
    | 37 => 1243084002759000396166810630137471865
    | _ => 0
  level i := match i with
    | 0 => 1
    | 1 => 2
    | 2 => 2
    | 3 => 3
    | 4 => 3
    | 5 => 4
    | 6 => 4
    | 7 => 4
    | 8 => 5
    | 9 => 5
    | 10 => 5
    | 11 => 6
    | 12 => 6
    | 13 => 7
    | 14 => 7
    | 15 => 8
    | 16 => 8
    | 17 => 9
    | 18 => 9
    | 19 => 10
    | 20 => 10
    | 21 => 10
    | 22 => 11
    | 23 => 11
    | 24 => 11
    | 25 => 11
    | 26 => 12
    | 27 => 12
    | 28 => 12
    | 29 => 13
    | 30 => 13
    | 31 => 14
    | 32 => 15
    | 33 => 16
    | 34 => 17
    | 35 => 18
    | 36 => 19
    | 37 => 20
    | _ => 0
  f i j := match i,j with
    | 1,0 => 714
    | 2,0 => 174
    | 3,1 => 532
    | 4,1 => 158
    | 4,2 => 150
    | 5,3 => 372
    | 6,3 => 136
    | 6,4 => 198
    | 7,4 => 86
    | 8,5 => 241
    | 9,5 => 107
    | 9,6 => 206
    | 10,6 => 104
    | 10,7 => 62
    | 11,8 => 217
    | 11,9 => 161
    | 12,9 => 128
    | 12,10 => 142
    | 13,11 => 276
    | 14,11 => 78
    | 14,12 => 246
    | 15,13 => 198
    | 16,13 => 54
    | 16,14 => 300
    | 17,15 => 131
    | 18,15 => 43
    | 18,16 => 330
    | 19,17 => 75
    | 20,17 => 32
    | 20,18 => 35
    | 21,18 => 314
    | 22,19 => 30
    | 23,19 => 21
    | 23,20 => 33
    | 24,20 => 10
    | 24,21 => 220
    | 25,21 => 70
    | 26,22 => 6
    | 26,23 => 22
    | 27,23 => 8
    | 27,24 => 124
    | 28,24 => 82
    | 28,25 => 46
    | 29,26 => 4
    | 29,27 => 46
    | 30,27 => 62
    | 30,28 => 104
    | 31,29 => 26
    | 31,30 => 142
    | 32,31 => 144
    | 33,32 => 120
    | 34,33 => 96
    | 35,34 => 72
    | 36,35 => 48
    | 37,36 => 24
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 1527744369747373169351797747028196000
    | 2,0 => 1281490770381942923602621439978052000
    | 3,1 => 1586376179120094656434934962992516000
    | 4,1 => 1340122579754664410685758655942372000
    | 4,2 => 1298473777234731216412909461153924000
    | 5,3 => 1654882819545063972921547920592932000
    | 6,3 => 1408629220179633727172371613542788000
    | 6,4 => 1398192490013827348810732353580836000
    | 7,4 => 1151938890648397103061556046530692000
    | 8,5 => 1733351199442472455231862695147236000
    | 9,5 => 1487967378723227276846922146912100000
    | 9,6 => 1487967378723227276846922146912100000
    | 10,6 => 1241713779357797031097745839861956000
    | 10,7 => 1186299858001712951305627159142340000
    | 11,8 => 1734690735788500460580378394229604000
    | 11,9 => 1598112758631087450664445095752420000
    | 12,9 => 1351859159265657204915268788702276000
    | 12,10 => 1238329131951514988857455399580164000
    | 13,11 => 1735150443779360850847469946027716000
    | 14,11 => 1488896844413930605098293638977572000
    | 14,12 => 1298337936963937563731450148170820000
    | 15,13 => 1794037174062398518309229497713620000
    | 16,13 => 1547783574696968272560053190663476000
    | 16,14 => 1342488684279553521007449028798041120
    | 17,15 => 1862440951663906919906222916338660000
    | 18,15 => 1616187352298476674157046609288516000
    | 18,16 => 1370106532476243234630383091042176800
    | 19,17 => 1945152084275196468096785950767716000
    | 20,17 => 1698898484909766222347609643717572000
    | 20,18 => 1496129577908318327095588034990490464
    | 21,18 => 1380347377921619816523294691557463040
    | 22,19 => 2053503667995985776226423525869779360
    | 23,19 => 1807250068630555530477247218819635360
    | 23,20 => 1648009619485184073034310324010157280
    | 24,20 => 1452644885544335976598433336667428000
    | 24,21 => 1416622529820213184985598094944579683
    | 25,21 => 1283766943518040302887295255225990290
    | 26,22 => 1955002228249813677926753003049721760
    | 26,23 => 1775908701438591681018261143376889760
    | 27,23 => 1572235445631830019336330357770444690
    | 27,24 => 1473179729994086463819253783818775880
    | 28,24 => 1325981846266399773587154050720300690
    | 28,25 => 1325981846266399773587154050720300690
    | 29,26 => 1708748628884383432177576695999577760
    | 29,27 => 1505321742452071490036952790175545760
    | 30,27 => 1462495029518953186428400388949433760
    | 30,28 => 1349068121206908859126139329506251690
    | 31,29 => 1462495029518953186428400388949433760
    | 31,30 => 1400231964222703559030900146009368920
    | 32,31 => 1421617862298937324334963452748826265
    | 33,32 => 1401096729018484803855865427161314265
    | 34,33 => 1376471369081941779280947796456299865
    | 35,34 => 1345689669161262998562300758075031865
    | 36,35 => 1304647402600357957604104706900007865
    | 37,36 => 1243084002759000396166810630137471865
    | _,_ => 0

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma near38_valid : near38.test = true := by decide +kernel

lemma near38_win : Wins (by decide : 0 < 38) (29389/10000 - 1/2) := by
  apply (win near38_valid (by decide) ⟨22,by decide⟩).mono
  change 29389/10000 - 1/2 ≤ (2078129027932528800801341156574793760:ℝ) / (2 * (123126799682715122874588153525072000:ℕ)) - (1477521596192581474495057842300864000:ℝ) / (2 * (123126799682715122874588153525072000:ℕ))
  norm_num


def near39 : Grid where
  n := 39
  half := 46200174019929474302980054725492600
  mass := 20
  edge := 554402088239153691635760656705911200
  x i := match i with
    | 0 => 537580486416512703556214072677654920
    | 1 => 572274869971708783875693347490668520
    | 2 => 475850842137783405958114671825946320
    | 3 => 613237633126521437805522155249044320
    | 4 => 520837285086662489199562045798059120
    | 5 => 396841848886309812222583563744669120
    | 6 => 584270604703431411338866224115240320
    | 7 => 469514651109902916965942096223020520
    | 8 => 619753417336221701761567051262193336
    | 9 => 527353069296362753155606941811208136
    | 10 => 387049824364652457457397052304399320
    | 11 => 585257714378936698779893258213831784
    | 12 => 434952721256503804549646832360222936
    | 13 => 604803941848906860985000204443847884
    | 14 => 496866687147018274434048112145678868
    | 15 => 627904028858871598136490231806594184
    | 16 => 512403593809047912379040094992862684
    | 17 => 651695735240392165741617685138284984
    | 18 => 535503680819012649530530122355608984
    | 19 => 684927439359990559538498075379428784
    | 20 => 559295387200533217135657575687299784
    | 21 => 725994260711038981141147012913199984
    | 22 => 592527091320131610932537965928443584
    | 23 => 492024840928836744091987872572356584
    | 24 => 781434469534954350304723078583791104
    | 25 => 656071133418476841101558517885481944
    | 26 => 563670785378617892495598408434496744
    | 27 => 416424556168952149778020510294277784
    | 28 => 689034121495095401698762969132805904
    | 29 => 563670785378617892495598408434496744
    | 30 => 471270437338758943889638298983511544
    | 31 => 634827917187052180340874905500312944
    | 32 => 471270437338758943889638298983511544
    | 33 => 542427569147193231734914796049327744
    | 34 => 561531653940988618520818674342145644
    | 35 => 549981610436006249945073660660772494
    | 36 => 534581552429363091844080309085608294
    | 37 => 511481465419398354692590281722861994
    | 38 => 465281291399468880389610226997369394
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
    | 8 => 5
    | 9 => 5
    | 10 => 5
    | 11 => 6
    | 12 => 6
    | 13 => 7
    | 14 => 7
    | 15 => 8
    | 16 => 8
    | 17 => 9
    | 18 => 9
    | 19 => 10
    | 20 => 10
    | 21 => 11
    | 22 => 11
    | 23 => 11
    | 24 => 12
    | 25 => 12
    | 26 => 12
    | 27 => 12
    | 28 => 13
    | 29 => 13
    | 30 => 13
    | 31 => 14
    | 32 => 14
    | 33 => 15
    | 34 => 16
    | 35 => 17
    | 36 => 18
    | 37 => 19
    | 38 => 20
    | _ => 0
  f i j := match i,j with
    | 1,0 => 522
    | 2,0 => 238
    | 3,1 => 316
    | 4,1 => 186
    | 4,2 => 149
    | 5,2 => 69
    | 6,3 => 296
    | 6,4 => 170
    | 7,4 => 145
    | 7,5 => 49
    | 8,6 => 302
    | 9,6 => 144
    | 9,7 => 81
    | 10,7 => 93
    | 11,8 => 282
    | 11,9 => 109
    | 12,9 => 96
    | 12,10 => 73
    | 13,11 => 312
    | 14,11 => 59
    | 14,12 => 149
    | 15,13 => 236
    | 16,13 => 56
    | 16,14 => 188
    | 17,15 => 167
    | 18,15 => 49
    | 18,16 => 224
    | 19,17 => 114
    | 20,17 => 33
    | 20,18 => 253
    | 21,19 => 63
    | 22,19 => 31
    | 22,20 => 27
    | 23,20 => 239
    | 24,21 => 25
    | 25,21 => 18
    | 25,22 => 28
    | 26,22 => 10
    | 26,23 => 164
    | 27,23 => 55
    | 28,24 => 5
    | 28,25 => 19
    | 29,25 => 7
    | 29,26 => 92
    | 30,26 => 62
    | 30,27 => 35
    | 31,28 => 4
    | 31,29 => 34
    | 32,29 => 45
    | 32,30 => 77
    | 33,31 => 18
    | 33,32 => 102
    | 34,33 => 100
    | 35,34 => 80
    | 36,35 => 60
    | 37,36 => 40
    | 38,37 => 20
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 583780660436442177859194127403147520
    | 2,0 => 491380312396583229253234017952162320
    | 3,1 => 618475043991638258178673402216161120
    | 4,1 => 526074695951779309572713292765175920
    | 4,2 => 522051016157712880261094726551438920
    | 5,2 => 429650668117853931655134617100453720
    | 6,3 => 618828923104146151447129567551777120
    | 6,4 => 567037459106591963502542100523551720
    | 7,4 => 474637111066733014896581991072566520
    | 7,5 => 443042022906239286525563618470161720
    | 8,6 => 630470778723360885641846278840732920
    | 9,6 => 538070430683501937035886169389747720
    | 9,7 => 515714825129832391268922150948513120
    | 10,7 => 423314477089973442662962041497527920
    | 11,8 => 631230875275640260385128493562615160
    | 11,9 => 573553243316292227458586996536700736
    | 12,9 => 481152895276433278852626887085715536
    | 12,10 => 433249998384581931760377107029891920
    | 13,11 => 631457888398866173082873312939324384
    | 14,11 => 539057540359007224476913203488339184
    | 14,12 => 463885056399208051660179686753062704
    | 15,13 => 651004115868836335287980259169340484
    | 16,13 => 558603767828977386682020149718355284
    | 16,14 => 483967736924058832195870691963323284
    | 17,15 => 674104202878801072439470286532086784
    | 18,15 => 581703854838942123833510177081101584
    | 18,16 => 500087828856985874372482216845872409
    | 19,17 => 697895909260321640044597739863777584
    | 20,17 => 605495561220462691438637630412792384
    | 20,18 => 513095213180603742832677520961807184
    | 21,19 => 731127613379920033841478130104921384
    | 22,19 => 638727265340061085235518020653936184
    | 22,20 => 591806620770113217571087984568201984
    | 23,20 => 513095213180603742832677520961807184
    | 24,21 => 772194434730968455444127067638692584
    | 25,21 => 679794086691109506838166958187707384
    | 25,22 => 636788305926673022502996081194453934
    | 26,22 => 609870959398547366798578463159989344
    | 26,23 => 538225014948766218394967927297849184
    | 27,23 => 445824666908907269789007817846863984
    | 28,24 => 735234295515024876001743023858298504
    | 28,25 => 667149828538286703344719785315467304
    | 29,25 => 609870959398547366798578463159989344
    | 29,26 => 554467591671435801162024115323901824
    | 30,26 => 517470611358688418192618353709004144
    | 30,27 => 462624730188881624081000565019770384
    | 31,28 => 642833947475165927395782914407313304
    | 31,29 => 609427115613193782526955110774228584
    | 32,29 => 517470611358688418192618353709004144
    | 32,30 => 504540710572394284324475217220519344
    | 33,31 => 588627743167122706037894850774820344
    | 33,32 => 516768661553334900331957369247205344
    | 34,33 => 524571514725045039078434630561751564
    | 35,34 => 515331479921059144217838619616653044
    | 36,35 => 503781436416076775642093605935279894
    | 37,36 => 488381378409433617541100254360115694
    | 38,37 => 465281291399468880389610226997369394
    | _,_ => 0

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma near39_valid : near39.test = true := by decide +kernel

lemma near39_win : Wins (by decide : 0 < 39) (14783/5000 - 1/2) := by
  apply (win near39_valid (by decide) ⟨24,by decide⟩).mono
  change 14783/5000 - 1/2 ≤ (781434469534954350304723078583791104:ℝ) / (2 * (46200174019929474302980054725492600:ℕ)) - (554402088239153691635760656705911200:ℝ) / (2 * (46200174019929474302980054725492600:ℕ))
  norm_num


def near40 : Grid where
  n := 40
  half := 3181487966566203045147398405682879600
  mass := 24
  edge := 38177855598794436541768780868194555200
  x i := match i with
    | 0 => 36998053811192802912526620626087154015
    | 1 => 39371857526184923450856413244568807215
    | 2 => 32697559732248142244603240712198571935
    | 3 => 42175841014902319436110565928118532175
    | 4 => 35812865081769913345815769116752772975
    | 5 => 27265751008842429728497926361032679935
    | 6 => 40206681486983958367463500668182027055
    | 7 => 32244526294630350540876323106386181615
    | 8 => 42643545166433312939149185793157853615
    | 9 => 36280569233300906848854388981792094415
    | 10 => 26563297782904987960255968810523896615
    | 11 => 40309812029979222225509658462020817615
    | 12 => 29917593300168500758559592170426335215
    | 13 => 41694501093147932359148940669675542415
    | 14 => 33946836096846816135214861650655058415
    | 15 => 43318157020912753223568992269817149935
    | 16 => 35331525160015526268854143858309783215
    | 17 => 44940092062691601834820607143302539535
    | 18 => 36955181087780347133274195458451390735
    | 19 => 47212583467381746867068748861647453535
    | 20 => 38598753716933698416074926264784754255
    | 21 => 50149341590365934293358655082277803935
    | 22 => 42644839792766345439921253039146139395
    | 23 => 36281863859633939349626456227780380195
    | 24 => 53967127150245377947535533169097259455
    | 25 => 43786365657233528203063858270912044735
    | 26 => 37357296411712655871929802167729522595
    | 27 => 30994320478580249781635005356363763395
    | 28 => 47604151217112971857240736357731500255
    | 29 => 38497851310639072849116812258067356355
    | 30 => 32134875377506666758822015446701597155
    | 31 => 43972970136822771112858846723661149155
    | 32 => 37609994203690365022564049912295389955
    | 33 => 37609994203690365022564049912295389955
    | 34 => 37654181536559340064857763779040985505
    | 35 => 37017883943246099455828284097904409585
    | 36 => 36222511951604548694541434496483689685
    | 37 => 35162015962749147679492301694589396485
    | 38 => 33571271979466046156918602491747956685
    | 39 => 30389784012899843111771204086065077085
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
    | 8 => 5
    | 9 => 5
    | 10 => 5
    | 11 => 6
    | 12 => 6
    | 13 => 7
    | 14 => 7
    | 15 => 8
    | 16 => 8
    | 17 => 9
    | 18 => 9
    | 19 => 10
    | 20 => 10
    | 21 => 11
    | 22 => 11
    | 23 => 11
    | 24 => 12
    | 25 => 12
    | 26 => 12
    | 27 => 12
    | 28 => 13
    | 29 => 13
    | 30 => 13
    | 31 => 14
    | 32 => 14
    | 33 => 15
    | 34 => 16
    | 35 => 17
    | 36 => 18
    | 37 => 19
    | 38 => 20
    | 39 => 21
    | _ => 0
  f i j := match i,j with
    | 1,0 => 646
    | 2,0 => 290
    | 3,1 => 393
    | 4,1 => 229
    | 4,2 => 184
    | 5,2 => 82
    | 6,3 => 369
    | 6,4 => 210
    | 7,4 => 179
    | 7,5 => 58
    | 8,6 => 375
    | 9,6 => 180
    | 9,7 => 101
    | 10,7 => 112
    | 11,8 => 351
    | 11,9 => 136
    | 12,9 => 121
    | 12,10 => 88
    | 13,11 => 386
    | 14,11 => 77
    | 14,12 => 185
    | 15,13 => 290
    | 16,13 => 72
    | 16,14 => 238
    | 17,15 => 204
    | 18,15 => 62
    | 18,16 => 286
    | 19,17 => 140
    | 20,17 => 40
    | 20,18 => 324
    | 21,19 => 78
    | 22,19 => 38
    | 22,20 => 33
    | 23,20 => 307
    | 24,21 => 30
    | 25,21 => 24
    | 25,22 => 35
    | 26,22 => 12
    | 26,23 => 212
    | 27,23 => 71
    | 28,24 => 6
    | 28,25 => 24
    | 29,25 => 11
    | 29,26 => 117
    | 30,26 => 83
    | 30,27 => 47
    | 31,28 => 6
    | 31,29 => 43
    | 32,29 => 61
    | 32,30 => 106
    | 33,31 => 25
    | 33,32 => 143
    | 34,33 => 144
    | 35,34 => 120
    | 36,35 => 96
    | 37,36 => 72
    | 38,37 => 48
    | 39,38 => 24
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 40179541777759005957674019031770033615
    | 2,0 => 33816565844626599867379222220404274415
    | 3,1 => 42553345492751126496003811650251686815
    | 4,1 => 36190369559618720405709014838885927615
    | 4,2 => 35879047698814345289750639117881451535
    | 5,2 => 29516071765681939199455842306515692335
    | 6,3 => 42577898629521780613720445518357908255
    | 6,4 => 38994353048336116390963167522435652575
    | 7,4 => 32631377115203710300668370711069893375
    | 7,5 => 30447238975408632773645324766715559535
    | 8,6 => 43388169453550161412610899073864906655
    | 9,6 => 37025193520417755322316102262499147455
    | 9,7 => 35426014261196553586023721512069061215
    | 10,7 => 29063038328064147495728924700703302015
    | 11,8 => 43439083934720544214215118785366243615
    | 11,9 => 39462057199867109894001787387474974015
    | 12,9 => 33099081266734703803706990576109214815
    | 12,10 => 29744785749471191005403367216206776215
    | 13,11 => 43491299996545425270657056867703697215
    | 14,11 => 37128324063413019180362260056337938015
    | 14,12 => 31916258054185513246046551149433401375
    | 15,13 => 44875989059714135404296339075358422015
    | 16,13 => 38513013126581729314001542263992662815
    | 16,14 => 33397750531860499328409030703224702015
    | 17,15 => 46499644987478956268716390675500029535
    | 18,15 => 40136669054346550178421593864134270335
    | 18,16 => 34523234153343743777332031111103202815
    | 19,17 => 48121580029257804879968005548985419135
    | 20,17 => 41758604096125398789673208737619659935
    | 20,18 => 35417265750367495370927527859101874655
    | 21,19 => 50394071433947949912216147267330333135
    | 22,19 => 44031095500815543821921350455964573935
    | 22,20 => 39844401031470459327982267962929644215
    | 23,20 => 35518902096805050592697831604958571415
    | 24,21 => 53330829556932137338506053487960683535
    | 25,21 => 46967853623799731248211256676594924335
    | 25,22 => 42600299603677766393172280901779017303
    | 26,22 => 39463351826200142394773854633463259795
    | 26,23 => 36242507182453427877118803056069008290
    | 27,23 => 33100375893067736304479057822097500595
    | 28,24 => 50785639183679174902388134763414379855
    | 28,25 => 46696355947040421671145263949213912480
    | 29,25 => 40604877690667325157916459865229165135
    | 29,26 => 37810295126207428146471946488998367215
    | 30,26 => 34175808445146452826782403762046642995
    | 30,27 => 34175808445146452826782403762046642995
    | 31,28 => 47154458103388974158006245129344028755
    | 31,29 => 41679339277205275894264210663750235955
    | 32,29 => 35316363344072869803969413852384476755
    | 32,30 => 34637906498196970427075321871181370355
    | 33,31 => 40791482170256568067711448317978269555
    | 33,32 => 34428506237124161977416651506612510355
    | 34,33 => 35002941564420837527234931774305252505
    | 35,34 => 34472693569993137019710365373358105905
    | 36,35 => 33836395976679896410680885692221529985
    | 37,36 => 33041023985038345649394036090800810085
    | 38,37 => 31980527996182944634344903288906516885
    | 39,38 => 30389784012899843111771204086065077085
    | _,_ => 0

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma near40_valid : near40.test = true := by decide +kernel

lemma near40_win : Wins (by decide : 0 < 40) (7453/2500 - 1/2) := by
  apply (win near40_valid (by decide) ⟨24,by decide⟩).mono
  change 7453/2500 - 1/2 ≤ (53967127150245377947535533169097259455:ℝ) / (2 * (3181487966566203045147398405682879600:ℕ)) - (38177855598794436541768780868194555200:ℝ) / (2 * (3181487966566203045147398405682879600:ℕ))
  norm_num


end BlockStack.Grid

namespace BlockStack.Grid

def near41 : Grid where
  n := 41
  half := 34580543495345665289664192000
  mass := 8
  edge := 414966521944147983475970304000
  x i := match i with
    | 0 => 398097964141540341871256064000
    | 1 => 419134461434542288255801780800
    | 2 => 347091662485905485569001380800
    | 3 => 443743927971107301590777524800
    | 4 => 373793977322029255339044496800
    | 5 => 294203772434200350420103204800
    | 6 => 474380968832201049638612392800
    | 7 => 405219881841509719059284008800
    | 8 => 329036862166315866998730575280
    | 9 => 451151025645409233838329410775
    | 10 => 367871773827930550741437834960
    | 11 => 278318731706475557907223093680
    | 12 => 478534859611132266495593250210
    | 13 => 409373772620440935916264866210
    | 14 => 301824655722062933802414312240
    | 15 => 454771025637444138239912643348
    | 16 => 340212685629749605336936482210
    | 17 => 473444519124930797496331307028
    | 18 => 385609938646752807660584259348
    | 19 => 491486541818154622864851755028
    | 20 => 407751490073546710734175055523
    | 21 => 516502254133936593499927979028
    | 22 => 422325454827463292285523371028
    | 23 => 548422755821947976844233387028
    | 24 => 454698729589063489577974955028
    | 25 => 372499725490083516491813675028
    | 26 => 589919408016362775191830417428
    | 27 => 482352788335736944823394625428
    | 28 => 402953565317605454717323787028
    | 29 => 315913381588608791472363179028
    | 30 => 531530547068138643128813137428
    | 31 => 462369460077447312549484753428
    | 32 => 334467785855798500163597003028
    | 33 => 468513688989518490882581809428
    | 34 => 399352601998827160303253425428
    | 35 => 426201860880466706931068747028
    | 36 => 419774213401412503006717856148
    | 37 => 411129077527576086684301808148
    | 38 => 399602229695794198254413744148
    | 39 => 382311957948121365609581648148
    | 40 => 347731414452775700319917456148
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
    | 12 => 6
    | 13 => 6
    | 14 => 6
    | 15 => 7
    | 16 => 7
    | 17 => 8
    | 18 => 8
    | 19 => 9
    | 20 => 9
    | 21 => 10
    | 22 => 10
    | 23 => 11
    | 24 => 11
    | 25 => 11
    | 26 => 12
    | 27 => 12
    | 28 => 12
    | 29 => 12
    | 30 => 13
    | 31 => 13
    | 32 => 13
    | 33 => 14
    | 34 => 14
    | 35 => 15
    | 36 => 16
    | 37 => 17
    | 38 => 18
    | 39 => 19
    | 40 => 20
    | _ => 0
  f i j := match i,j with
    | 1,0 => 240
    | 2,0 => 80
    | 3,1 => 163
    | 4,1 => 69
    | 4,2 => 55
    | 5,2 => 17
    | 6,3 => 101
    | 7,3 => 54
    | 7,4 => 75
    | 8,4 => 41
    | 8,5 => 9
    | 9,6 => 93
    | 9,7 => 67
    | 10,7 => 54
    | 10,8 => 27
    | 11,8 => 15
    | 12,9 => 102
    | 13,9 => 50
    | 13,10 => 37
    | 14,10 => 36
    | 14,11 => 7
    | 15,12 => 94
    | 15,13 => 41
    | 16,13 => 38
    | 16,14 => 35
    | 17,15 => 100
    | 18,15 => 27
    | 18,16 => 65
    | 19,17 => 69
    | 20,17 => 23
    | 20,18 => 84
    | 21,19 => 47
    | 22,19 => 14
    | 22,20 => 99
    | 23,21 => 26
    | 24,21 => 13
    | 24,22 => 12
    | 25,22 => 93
    | 26,23 => 10
    | 27,23 => 8
    | 27,24 => 12
    | 28,24 => 5
    | 28,25 => 63
    | 29,25 => 22
    | 30,26 => 2
    | 30,27 => 8
    | 31,27 => 4
    | 31,28 => 35
    | 32,28 => 25
    | 32,29 => 14
    | 33,30 => 2
    | 33,31 => 13
    | 34,31 => 18
    | 34,32 => 31
    | 35,33 => 7
    | 35,34 => 41
    | 36,35 => 40
    | 37,36 => 32
    | 38,37 => 24
    | 39,38 => 16
    | 40,39 => 8
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 432678507636886007160920256000
    | 2,0 => 363517420646194676581591872000
    | 3,1 => 453715004929887953545465972800
    | 4,1 => 384553917939196622966137588800
    | 4,2 => 381672205981251150858665572800
    | 5,2 => 312511118990559820279337188800
    | 6,3 => 478324471466452966880441716800
    | 7,3 => 409163384475761636301113332800
    | 7,4 => 408374520817374920628708688800
    | 8,4 => 339213433826683590049380304800
    | 8,5 => 328784315929546015709767396800
    | 9,6 => 478663697499506895245330260800
    | 9,7 => 439800425336855384348948200800
    | 10,7 => 370639338346164053769619816800
    | 10,8 => 363617405661661532288394767280
    | 11,8 => 294456318670970201709066383280
    | 12,9 => 485731569140754899127993602775
    | 13,9 => 416570482150063568548665218775
    | 13,10 => 402452317323276216031102026960
    | 14,10 => 333291230332584885451773642960
    | 14,11 => 312899275201821223196887285680
    | 15,12 => 486344055058169591266921292355
    | 15,13 => 443954316115786601205929058210
    | 16,13 => 374793229125095270626600674210
    | 16,14 => 336405199217408599092078504240
    | 17,15 => 489351569132789803529576835348
    | 18,15 => 420190482142098472950248451348
    | 18,16 => 358378818374229606297508944780
    | 19,17 => 508025062620276462785995499028
    | 20,17 => 438863975629585132206667115028
    | 20,18 => 375653413130804294258453756218
    | 21,19 => 526067085313500288154515947028
    | 22,19 => 456905998322808957575187563028
    | 22,20 => 387744911332117626995859179028
    | 23,21 => 551082797629282258789592171028
    | 24,21 => 481921710638590928210263787028
    | 24,22 => 445379150491027069145299499028
    | 25,22 => 387744911332117626995859179028
    | 26,23 => 583003299317293642133897579028
    | 27,23 => 513842212326602311554569195028
    | 27,24 => 489279273084409154867639147028
    | 28,24 => 420118186093717824288310763028
    | 28,25 => 407080268985429181781477867028
    | 29,25 => 337919181994737851202149483028
    | 30,26 => 555338864521017109902166225428
    | 30,27 => 516933331831082610113058817428
    | 31,27 => 496950003572792977839148945428
    | 31,28 => 437534108812951120006987979028
    | 32,28 => 368373021822259789427659595028
    | 32,29 => 350493925083954456762027371028
    | 33,30 => 496950003572792977839148945428
    | 33,31 => 445518578709982442348675377428
    | 34,31 => 433933145494172825592917617428
    | 34,32 => 369048329351144165453261195028
    | 35,33 => 433933145494172825592917617428
    | 35,34 => 391621317385121041641404555028
    | 36,35 => 392109778605135970774986502548
    | 37,36 => 385193669906066837717053664148
    | 38,37 => 376548534032230421394637616148
    | 39,38 => 365021686200448532964749552148
    | 40,39 => 347731414452775700319917456148
    | _,_ => 0

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma near41_valid : near41.test = true := by decide +kernel

lemma near41_win : Wins (by decide : 0 < 41) (15147/5000 - 1/2) := by
  apply (win near41_valid (by decide) ⟨26,by decide⟩).mono
  change 15147/5000 - 1/2 ≤ (589919408016362775191830417428:ℝ) / (2 * (34580543495345665289664192000:ℕ)) - (414966521944147983475970304000:ℝ) / (2 * (34580543495345665289664192000:ℕ))
  norm_num


def near42 : Grid where
  n := 42
  half := 35840860605391430194093183128867655821600
  mass := 16
  edge := 430090327264697162329118197546411869859200
  x i := match i with
    | 0 => 412596573873970392829620334352559799755800
    | 1 => 433867978948714900180586207266440603617400
    | 2 => 359709450297722062909068198272157527141000
    | 3 => 459317110739525383158640538482204619585400
    | 4 => 386773810200986741175349232777495254610600
    | 5 => 304412122506546713466753001444761715301960
    | 6 => 491008820878908499393142885083274324965800
    | 7 => 419327099668125639004956518825539013322600
    | 8 => 340052346839909450249175683166977522341640
    | 9 => 467508318864923619346587238558128532447200
    | 10 => 380538657977375076759020671941832952831000
    | 11 => 287485751285335352631172347911304960469960
    | 12 => 496177493438140557409200927402567336679600
    | 13 => 424495772227357697021014561144832025036400
    | 14 => 311973495550099793538450482061856561222980
    | 15 => 471772383783322749318093670462899819414800
    | 16 => 352814051016574836632828194887096713393200
    | 17 => 491353732016512213619256775391842148449040
    | 18 => 400090662572539888929907304205164507771600
    | 19 => 509655448070329114143900102947008610996240
    | 20 => 419672010805729353231070409134106836805840
    | 21 => 536997960284751442333208304509237544303440
    | 22 => 438263135801177897372400110500431683028240
    | 23 => 570081831612805070204678935089730765061840
    | 24 => 465316239073968581945021938251502232660240
    | 25 => 386293887923360323590964994963573582086920
    | 26 => 613090864339274786437590754844371952047760
    | 27 => 517633816250177671865018921400120468088336
    | 28 => 445952095039394811476832555142385156445136
    | 29 => 326813310748455396885874180409282578808520
    | 30 => 541409143128491926049404388586636640404560
    | 31 => 451655382468580177100217090886005847704700
    | 32 => 379973661257797316712030724628270536061500
    | 33 => 480113606351617155535030608641161382158856
    | 34 => 379973661257797316712030724628270536061500
    | 35 => 446381031664189927117060553931638882562056
    | 36 => 440407554896624688751378356743494273258456
    | 37 => 433239382775546402712559720117720742094136
    | 38 => 424279167624198545164036424335503828138736
    | 39 => 412332214089068068432672029959214609531536
    | 40 => 394411783786372353335625438394780781620736
    | 41 => 358570923180980923141532255265913125799136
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
    | 12 => 6
    | 13 => 6
    | 14 => 6
    | 15 => 7
    | 16 => 7
    | 17 => 8
    | 18 => 8
    | 19 => 9
    | 20 => 9
    | 21 => 10
    | 22 => 10
    | 23 => 11
    | 24 => 11
    | 25 => 11
    | 26 => 12
    | 27 => 12
    | 28 => 12
    | 29 => 12
    | 30 => 13
    | 31 => 13
    | 32 => 13
    | 33 => 14
    | 34 => 14
    | 35 => 15
    | 36 => 16
    | 37 => 17
    | 38 => 18
    | 39 => 19
    | 40 => 20
    | 41 => 21
    | _ => 0
  f i j := match i,j with
    | 1,0 => 492
    | 2,0 => 164
    | 3,1 => 338
    | 4,1 => 138
    | 4,2 => 113
    | 5,2 => 35
    | 6,3 => 210
    | 7,3 => 112
    | 7,4 => 153
    | 8,4 => 82
    | 8,5 => 19
    | 9,6 => 194
    | 9,7 => 138
    | 10,7 => 111
    | 10,8 => 55
    | 11,8 => 30
    | 12,9 => 210
    | 13,9 => 106
    | 13,10 => 76
    | 14,10 => 74
    | 14,11 => 14
    | 15,12 => 194
    | 15,13 => 85
    | 16,13 => 81
    | 16,14 => 72
    | 17,15 => 205
    | 18,15 => 58
    | 18,16 => 137
    | 19,17 => 141
    | 20,17 => 48
    | 20,18 => 179
    | 21,19 => 97
    | 22,19 => 28
    | 22,20 => 211
    | 23,21 => 52
    | 24,21 => 29
    | 24,22 => 23
    | 25,22 => 200
    | 26,23 => 20
    | 27,23 => 16
    | 27,24 => 26
    | 28,24 => 10
    | 28,25 => 137
    | 29,25 => 47
    | 30,26 => 4
    | 30,27 => 17
    | 31,27 => 9
    | 31,28 => 76
    | 32,28 => 55
    | 32,29 => 31
    | 33,30 => 5
    | 33,31 => 28
    | 34,31 => 41
    | 34,32 => 70
    | 35,33 => 17
    | 35,34 => 95
    | 36,35 => 96
    | 37,36 => 80
    | 38,37 => 64
    | 39,38 => 48
    | 40,39 => 32
    | 41,40 => 16
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 448437434479361823023713517481427455577400
    | 2,0 => 376755713268578962635527151223692143934200
    | 3,1 => 469708839554106330374679390395308259439000
    | 4,1 => 398027118343323469986493024137572947795800
    | 4,2 => 395550310903113493103161381401025182962600
    | 5,2 => 323868589692330632714975015143289871319400
    | 6,3 => 495157971344916813352733721611072275407000
    | 7,3 => 423476250134133952964547355353336963763800
    | 7,4 => 422614670806378171369442415906362910432200
    | 8,4 => 350932949595595310981256049648627598789000
    | 8,5 => 340252983111938143660846184573629371123560
    | 9,6 => 495500169321494818627751522561818498123800
    | 9,7 => 455167960273517069199049701954406669144200
    | 10,7 => 383486239062734208810863335696671357501000
    | 10,8 => 375893207445300880443268866295845178163240
    | 11,8 => 304211486234518020055082500038109866520040
    | 12,9 => 503349179470315049540680421686996188268800
    | 13,9 => 431667458259532189152494055429260876625600
    | 13,10 => 416379518582766506953113855070700608652600
    | 14,10 => 344697797371983646564927488812965297009400
    | 14,11 => 323326611890726782825265531040172616291560
    | 15,12 => 503940658730700574664926153174371763657600
    | 15,13 => 460336632832749127215107744273699680858000
    | 16,13 => 388654911621966266826921378015964369214800
    | 16,14 => 347814356155491223732543665190724217044580
    | 17,15 => 507613244388714179512186853591767475236400
    | 18,15 => 435931523177931319124000487334032163593200
    | 18,16 => 371377055973061593690500178064465037367280
    | 19,17 => 527194592621903643813349958520709804270640
    | 20,17 => 455512871411120783425163592262974492627440
    | 20,18 => 389727566544518528614033719513535997113840
    | 21,19 => 545496308675720544337993286075876266817840
    | 22,19 => 473814587464937683949806919818140955174640
    | 22,20 => 402422275195786467178306927371564027206640
    | 23,21 => 572838820890142872527301487638105200125040
    | 24,21 => 501157099679360012139115121380369888481840
    | 24,22 => 464401882754480866591198616869054091987440
    | 25,22 => 402422275195786467178306927371564027206640
    | 26,23 => 605922692218196500398772118218598420883440
    | 27,23 => 534240971007413640010585751960863109240240
    | 27,24 => 498146531247043867530857627433938732171280
    | 28,24 => 481792955644786241670925738271252812266736
    | 28,25 => 422134748528751753785058178092441237908520
    | 29,25 => 350453027317968893396871811834705926265320
    | 30,26 => 577250003733883356243497571715504296226160
    | 30,27 => 522434569866814110064296232812530234381360
    | 31,27 => 481792955644786241670925738271252812266736
    | 31,28 => 429544182655015192392053841742844929729499
    | 32,28 => 415814521863188746906123907757138191883100
    | 32,29 => 362654171353846827079967363538150234630120
    | 33,30 => 505568282523100495855311205457768984582960
    | 33,31 => 453807605953436047859995355167097519262866
    | 34,31 => 415814521863188746906123907757138191883100
    | 34,32 => 400464277633141080741761594318184703573146
    | 35,33 => 444272745746225725340937425512293726337256
    | 35,34 => 410540171058798496922967370802771226740456
    | 36,35 => 410540171058798496922967370802771226740456
    | 37,36 => 404566694291233258557285173614626617436856
    | 38,37 => 397398522170154972518466536988853086272536
    | 39,38 => 388438307018807114969943241206636172317136
    | 40,39 => 376491353483676638238578846830346953709936
    | 41,40 => 358570923180980923141532255265913125799136
    | _,_ => 0

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma near42_valid : near42.test = true := by decide +kernel

lemma near42_win : Wins (by decide : 0 < 42) (30529/10000 - 1/2) := by
  apply (win near42_valid (by decide) ⟨26,by decide⟩).mono
  change 30529/10000 - 1/2 ≤ (613090864339274786437590754844371952047760:ℝ) / (2 * (35840860605391430194093183128867655821600:ℕ)) - (430090327264697162329118197546411869859200:ℝ) / (2 * (35840860605391430194093183128867655821600:ℕ))
  norm_num


def near43 : Grid where
  n := 43
  half := 99990896052971763607319500872924000
  mass := 12
  edge := 1199890752635661163287834010475088000
  x i := match i with
    | 0 => 1150282866221783699172574723220304000
    | 1 => 1209751135979603748054822636897358800
    | 2 => 1001909278530277211239132883215320000
    | 3 => 1280242802162541696345040216056814800
    | 4 => 1077763012452826876550648539057993200
    | 5 => 848077130756474497997102881872360000
    | 6 => 1368985749008138715851589100766457600
    | 7 => 1169003956902195188636950099020609600
    | 8 => 945101128459879386261531600594310800
    | 9 => 1304141779945890883248754481206628400
    | 10 => 1060264258845215831265903172890846000
    | 11 => 799659825110102275559975962960966800
    | 12 => 1384485987246784453274812256098059600
    | 13 => 1184504195140840926060173254352211600
    | 14 => 869012824626683493439131111271980000
    | 15 => 1316821098730153404376948961901862200
    | 16 => 984522403034897398845534252606363600
    | 17 => 1373777938253998079849472728221882200
    | 18 => 1116839306624209877162309960156014200
    | 19 => 1424240633458301586716718083802610200
    | 20 => 1175610016430760940176858816959364000
    | 21 => 1499909419660550488906040949328066200
    | 22 => 1224258841352358059502079082056762200
    | 23 => 1594900770910873664332994475157344000
    | 24 => 1299927627554606961691401947582218200
    | 25 => 1099945835448663434476762945836370200
    | 26 => 1714889846174439780661777876204852800
    | 27 => 1394918978804930137118355473411496000
    | 28 => 1189622355287161984630894984682312400
    | 29 => 989640563181218457416255982936464400
    | 30 => 1514908054068496253447138874459004800
    | 31 => 1314926261962552726232499872713156800
    | 32 => 1114944469856609199017860870967308800
    | 33 => 1314926261962552726232499872713156800
    | 34 => 1114944469856609199017860870967308800
    | 35 => 1233447193962631140482211144299139000
    | 36 => 1219162780240778031395451215603007000
    | 37 => 1202497630898616070794231298790853000
    | 38 => 1182499451688021718072767398616268200
    | 39 => 1157501727674778777170937523398037200
    | 40 => 1124171428990454855968497689773729200
    | 41 => 1074175980963968974164837939337267200
    | 42 => 974185084910997210557518438464343200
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
    | 12 => 6
    | 13 => 6
    | 14 => 6
    | 15 => 7
    | 16 => 7
    | 17 => 8
    | 18 => 8
    | 19 => 9
    | 20 => 9
    | 21 => 10
    | 22 => 10
    | 23 => 11
    | 24 => 11
    | 25 => 11
    | 26 => 12
    | 27 => 12
    | 28 => 12
    | 29 => 12
    | 30 => 13
    | 31 => 13
    | 32 => 13
    | 33 => 14
    | 34 => 14
    | 35 => 15
    | 36 => 16
    | 37 => 17
    | 38 => 18
    | 39 => 19
    | 40 => 20
    | 41 => 21
    | 42 => 22
    | _ => 0
  f i j := match i,j with
    | 1,0 => 380
    | 2,0 => 124
    | 3,1 => 261
    | 4,1 => 107
    | 4,2 => 86
    | 5,2 => 26
    | 6,3 => 163
    | 7,3 => 86
    | 7,4 => 118
    | 8,4 => 63
    | 8,5 => 14
    | 9,6 => 151
    | 9,7 => 106
    | 10,7 => 86
    | 10,8 => 43
    | 11,8 => 22
    | 12,9 => 162
    | 13,9 => 83
    | 13,10 => 59
    | 14,10 => 58
    | 14,11 => 10
    | 15,12 => 150
    | 15,13 => 66
    | 16,13 => 64
    | 16,14 => 56
    | 17,15 => 158
    | 18,15 => 46
    | 18,16 => 108
    | 19,17 => 107
    | 20,17 => 39
    | 20,18 => 142
    | 21,19 => 74
    | 22,19 => 21
    | 22,20 => 169
    | 23,21 => 40
    | 24,21 => 22
    | 24,22 => 18
    | 25,22 => 160
    | 26,23 => 15
    | 27,23 => 13
    | 27,24 => 20
    | 28,24 => 8
    | 28,25 => 110
    | 29,25 => 38
    | 30,26 => 3
    | 30,27 => 13
    | 31,27 => 8
    | 31,28 => 60
    | 32,28 => 46
    | 32,29 => 26
    | 33,30 => 4
    | 33,31 => 22
    | 34,31 => 34
    | 34,32 => 60
    | 35,33 => 14
    | 35,34 => 82
    | 36,35 => 84
    | 37,36 => 72
    | 38,37 => 60
    | 39,38 => 48
    | 40,39 => 36
    | 41,40 => 24
    | 42,41 => 12
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 1250273762274755462779894224093228000
    | 2,0 => 1050291970168811935565255222347380000
    | 3,1 => 1309742032032575511662142137770282800
    | 4,1 => 1109760239926631984447503136024434800
    | 4,2 => 1101900174583248974846452384088244000
    | 5,2 => 901918382477305447631813382342396000
    | 6,3 => 1380233698215513459952359716929738800
    | 7,3 => 1180251906109569932737720715183890800
    | 7,4 => 1177753908505798640157968039930917200
    | 8,4 => 977772116399855112943329038185069200
    | 8,5 => 948068026809446261604422382745284000
    | 9,6 => 1381127574973715426370964004306953200
    | 9,7 => 1268994852955166952244269599893533600
    | 10,7 => 1069013060849223425029630598147685600
    | 10,8 => 1045092024512851149868851101467234800
    | 11,8 => 845110232406907622654212099721386800
    | 12,9 => 1404132675998862646856073982079552400
    | 13,9 => 1204150883892919119641434980333704400
    | 13,10 => 1160255154898187594873222673763770000
    | 14,10 => 960273362792244067658583672017922000
    | 14,11 => 899650721163074039167295463833890800
    | 15,12 => 1405704411099028902342574920158071824
    | 15,13 => 1284495091193812689667492755225135600
    | 16,13 => 1084513299087869162452853753479287600
    | 16,14 => 969003720679655257046450612144904000
    | 17,15 => 1416811994783125167984268462774786200
    | 18,15 => 1216830202677181640769629461028938200
    | 18,16 => 1035729543178384740791087624736228400
    | 19,17 => 1473768834306969843456792229094806200
    | 20,17 => 1273787042201026316242153227348958200
    | 20,18 => 1087541607795249217992202106739237000
    | 21,19 => 1524231529511273350324037584675534200
    | 22,19 => 1324249737405329823109398582929686200
    | 22,20 => 1124267945299386295894759581183838200
    | 23,21 => 1599900315713522252513360450200990200
    | 24,21 => 1399918523607578725298721448455142200
    | 24,22 => 1209795693725076357959278613712280200
    | 25,22 => 1133394366611428369588873596438061725
    | 26,23 => 1694891666963845427940313976030268000
    | 27,23 => 1494909874857901900725674974284420000
    | 27,24 => 1332924623252087643681817382870283120
    | 28,24 => 1289613251340133748238214485555236400
    | 28,25 => 1163069490310736460771732597325197840
    | 29,25 => 1058055386796409664094948273007412400
    | 30,26 => 1614898950121468017054458375331928800
    | 30,27 => 1461066802347665303812428373988968800
    | 31,27 => 1294928082751958373511035972538572000
    | 31,28 => 1230933909278056444802351491979900640
    | 32,28 => 1089631459234190221023575483809388400
    | 32,29 => 1089631459234190221023575483809388400
    | 33,30 => 1414917158015524489839819373586080800
    | 33,31 => 1233115528828303101462874826544400800
    | 34,31 => 1214935365909580962625180371840232800
    | 34,32 => 1084568857109706425424718406377804320
    | 35,33 => 1214935365909580962625180371840232800
    | 35,34 => 1134178051575961315445425689922298400
    | 36,35 => 1133456297909659376874891643426215000
    | 37,36 => 1119171884187806267788131714730083000
    | 38,37 => 1102506734845644307186911797917929000
    | 39,38 => 1082508555635049954465447897743344200
    | 40,39 => 1057510831621807013563618022525113200
    | 41,40 => 1024180532937483092361178188900805200
    | 42,41 => 974185084910997210557518438464343200
    | _,_ => 0

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma near43_valid : near43.test = true := by decide +kernel

lemma near43_win : Wins (by decide : 0 < 43) (123/40 - 1/2) := by
  apply (win near43_valid (by decide) ⟨26,by decide⟩).mono
  change 123/40 - 1/2 ≤ (1714889846174439780661777876204852800:ℝ) / (2 * (99990896052971763607319500872924000:ℕ)) - (1199890752635661163287834010475088000:ℝ) / (2 * (99990896052971763607319500872924000:ℕ))
  norm_num


def near44 : Grid where
  n := 44
  half := 12382686485082528797849062156411056457251518617728764134800
  mass := 100
  edge := 148592237820990345574188745876932677487018223412745169617600
  x i := match i with
    | 0 => 144286440020495738969482140172544287400746672620671303907090
    | 1 => 152875734042052127727372638862171442171437091366828271687730
    | 2 => 128104012195225430576625243058389765965638189806166565218290
    | 3 => 162389181971287539389153746377299567369955186127763227729170
    | 4 => 137623809001122481793455622064477454455452148892305699459570
    | 5 => 112841631178728360197881050167929626611351434300593902447490
    | 6 => 173139930584347630865667787625235640664054481482577449538690
    | 7 => 148374557614182573269969663312413527749551444247119921269090
    | 8 => 123609184644017515674271538999591414835048407011662392999490
    | 9 => 98843811673852458078573414686769301920545369776204864729890
    | 10 => 162758804689172625051334356593164578126426516345918823590690
    | 11 => 132589873598691163468693241218135886636551474314454580083050
    | 12 => 102496521551457923800652784054442179931534018336006860049890
    | 13 => 171629270240893122171592510470192953781014463456344152854930
    | 14 => 146863897270728064575894386157370840866511426220886624585330
    | 15 => 107824500628526105872995116905313773722048437078997051813450
    | 16 => 163904918843754512078645300999340153254260894011057604003650
    | 17 => 122098524300563006980196261844548727952008388985429096315730
    | 18 => 171121822009906906163281257470868069594376809769856576965650
    | 19 => 139278007599759242560965861027356885314235052229303556364882
    | 20 => 176363920407481889750471363875756045440124020168666236839650
    | 21 => 146356449039741848567583133158045956679873772534399048696050
    | 22 => 186053033463102021830165465719583163168802829728704393439650
    | 23 => 151598547437316832154773239562933932525620982933208708570050
    | 24 => 197668650873887402826377860308782915243746732148874738557250
    | 25 => 168806967680563283720084318675728724556523960062653045190450
    | 26 => 144041594710398226124386194362906611642020922827195516920850
    | 27 => 212908880393988976731422859885904215498825524293771679030850
    | 28 => 176474265813741320127421199267933713074945953014807078710450
    | 29 => 151708892843576262531723074955111600160442915779349550440850
    | 30 => 126943519873411204936024950642289487245939878543892022171250
    | 31 => 188143507423823919135724735573082102584322487058314150761250
    | 32 => 151708892843576262531723074955111600160442915779349550440850
    | 33 => 126943519873411204936024950642289487245939878543892022171250
    | 34 => 163378134453658861540026611260259989669819449822856622491650
    | 35 => 138612761483493803944328486947437876755316412587399094222050
    | 36 => 151796412155651882024285351477400213081763239784675853481231
    | 37 => 150027456943497235053164056883627205016441594267857458604831
    | 38 => 147963675862650146920189213190892028940233007831569331249031
    | 39 => 145487138565633641160619400759609817648782704108023578422071
    | 40 => 142391466944363008961157135220507053534469824453591387388371
    | 41 => 138263904782668832695207447835036701382052651581015132676771
    | 42 => 132072561540127568296282916756831173153426892272150750609371
    | 43 => 119689875055045039498433854600420116696175373654421986474571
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
    | 9 => 4
    | 10 => 5
    | 11 => 5
    | 12 => 5
    | 13 => 6
    | 14 => 6
    | 15 => 6
    | 16 => 7
    | 17 => 7
    | 18 => 8
    | 19 => 8
    | 20 => 9
    | 21 => 9
    | 22 => 10
    | 23 => 10
    | 24 => 11
    | 25 => 11
    | 26 => 11
    | 27 => 12
    | 28 => 12
    | 29 => 12
    | 30 => 12
    | 31 => 13
    | 32 => 13
    | 33 => 13
    | 34 => 14
    | 35 => 14
    | 36 => 15
    | 37 => 16
    | 38 => 17
    | 39 => 18
    | 40 => 19
    | 41 => 20
    | 42 => 21
    | 43 => 22
    | _ => 0
  f i j := match i,j with
    | 1,0 => 2915
    | 2,0 => 1385
    | 3,1 => 1854
    | 4,1 => 961
    | 4,2 => 855
    | 5,2 => 430
    | 6,3 => 1092
    | 7,3 => 662
    | 7,4 => 1068
    | 8,4 => 648
    | 8,5 => 215
    | 9,5 => 115
    | 10,6 => 992
    | 10,7 => 929
    | 11,7 => 701
    | 11,8 => 439
    | 12,8 => 324
    | 12,9 => 15
    | 13,10 => 1323
    | 14,10 => 498
    | 14,11 => 676
    | 15,11 => 364
    | 15,12 => 239
    | 16,13 => 1223
    | 16,14 => 556
    | 17,14 => 518
    | 17,15 => 503
    | 18,16 => 1304
    | 19,16 => 375
    | 19,17 => 921
    | 20,18 => 874
    | 21,18 => 330
    | 21,19 => 1196
    | 22,20 => 639
    | 23,20 => 135
    | 23,21 => 1426
    | 24,22 => 339
    | 25,22 => 200
    | 25,23 => 110
    | 26,23 => 1351
    | 27,24 => 130
    | 28,24 => 109
    | 28,25 => 167
    | 29,25 => 43
    | 29,26 => 928
    | 30,26 => 323
    | 31,27 => 30
    | 31,28 => 106
    | 32,28 => 70
    | 32,29 => 469
    | 33,29 => 402
    | 33,30 => 223
    | 34,31 => 36
    | 34,32 => 170
    | 35,32 => 269
    | 35,33 => 525
    | 36,34 => 106
    | 36,35 => 694
    | 37,36 => 700
    | 38,37 => 600
    | 39,38 => 500
    | 40,39 => 400
    | 41,40 => 300
    | 42,41 => 200
    | 43,42 => 100
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 156669126505578267767331202328955343857998191238400068041890
    | 2,0 => 131903753535413210171633078016133230943495154002942539772290
    | 3,1 => 165258420527134656525221701018582498628688609984557035822530
    | 4,1 => 140493047556969598929523576705760385714185572749099507552930
    | 4,2 => 140486698680307959374474305214800822422889708423895329353090
    | 5,2 => 115721325710142901778776180901978709508386671188437801083490
    | 6,3 => 174767301692592657735716078842943041663354703669367771742290
    | 7,3 => 150006495486205010591304684220888510912703667510034463594370
    | 7,4 => 150006495486205010591304684220888510912703667510034463594370
    | 8,4 => 125247882707610941891340622250823701763256642475876167114990
    | 8,5 => 125224317663810888995730112324340683068602952918322666582290
    | 9,5 => 100458944693645831400031988011518570154099915682865138312690
    | 10,6 => 174931351199472196734712882393115158699574484131745828416040
    | 10,7 => 160757244099265102067818725468824584206802962864848685403890
    | 11,7 => 135991871129100044472120601156002471292299925629391157134290
    | 11,8 => 135957978187595772583787382622135371308494092621882447730290
    | 12,8 => 111226498158934986876422476843180358377796888393933628864690
    | 12,9 => 111226498158934986876422476843180358377796888393933628864690
    | 13,10 => 175141491174255153849183418749575634583678034963647587725490
    | 14,10 => 150376118204090096253485294436753521669174997728190059455890
    | 14,11 => 144972560083773692266542303374546943093802992932183344217850
    | 15,11 => 120207187113608634670844179061724830179299955696725815948250
    | 15,12 => 114879208036540452598501846210853236388785536953735624184690
    | 16,13 => 175428671953761452432796739132190735221671785700140100797490
    | 16,14 => 159246583755810593373743448313781897323762944838615388720130
    | 17,14 => 134481210785645535778045324000959784409259907603157860450530
    | 17,15 => 120137369318556860047573977599066370397574718683203391657970
    | 18,16 => 176287605328837040876494363155751209711512412628786368138450
    | 19,16 => 151522232358671983280796238842929096797009375393328839868850
    | 19,17 => 127991869190165241518933292486832442821689334134141333426450
    | 20,18 => 183504508494989434961130319627279126051628328387585341100450
    | 21,18 => 158739135524824377365432195314457013137125291152127812830850
    | 21,19 => 134426043393535331867173550036568062379791711778521845652250
    | 22,20 => 188746606892564418548320426032167101897375538786395000974450
    | 23,20 => 163981233922399360952622301719344988982872501550937472704850
    | 23,21 => 139215860952234303356924177406522876068369464315479944435250
    | 24,22 => 198435719948184550628014527875994219626054348346433157574450
    | 25,22 => 173670346978019493032316403563172106711551311110975629304850
    | 25,23 => 156965334349956022337709704046808392351525502699427512835610
    | 26,23 => 139328825148174081897078087573923670151704470934857929171650
    | 27,24 => 210051337358969931624226922465193971700998250766603502692050
    | 28,24 => 185285964388804874028528798152371858786495213531145974422450
    | 28,25 => 168045637694074279427732421523443100663262340322110660042450
    | 29,25 => 164091579328658791329572137111522656617694434397078314575650
    | 29,26 => 141490577529489646329787050833385940609989364645060074858750
    | 30,26 => 131658908225315697326537132206495555184769404209466752786050
    | 31,27 => 200526193908906447933573797729493159041574005676042914896050
    | 31,28 => 180433532819904608752158338381354463658109277352935863658450
    | 32,28 => 164091579328658791329572137111522656617694434397078314575650
    | 32,29 => 143239167629054611102397280231532726089347031626404276879650
    | 33,29 => 139326206358493733733874012798700543703191397161620786306050
    | 33,30 => 133773432149936545932147975957260608072136904507930757546050
    | 34,31 => 175760820938741390337875673416671046127070968440585386626450
    | 34,32 => 153034949272001690426529159341375460158468181330400831273170
    | 35,32 => 139326206358493733733874012798700543703191397161620786306050
    | 35,33 => 139326206358493733733874012798700543703191397161620786306050
    | 36,34 => 150995447968576332742177549103848933212567931205127858356850
    | 36,35 => 139429008213681043501820053987643291102020645659347254906050
    | 37,36 => 139413725670569353226436289320989156624511721166947089346431
    | 38,37 => 137644770458414706255314994727216148559190075650128694470031
    | 39,38 => 135580989377567618122340151034480972482981489213840567114231
    | 40,39 => 133104452080551112362770338603198761191531185490294814287271
    | 41,40 => 130008780459280480163308073064095997077218305835862623253571
    | 42,41 => 125881218297586303897358385678625644924801132963286368541971
    | 43,42 => 119689875055045039498433854600420116696175373654421986474571
    | _,_ => 0

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma near44_valid : near44.test = true := by decide +kernel

lemma near44_win : Wins (by decide : 0 < 44) (6193/2000 - 1/2) := by
  apply (win near44_valid (by decide) ⟨27,by decide⟩).mono
  change 6193/2000 - 1/2 ≤ (212908880393988976731422859885904215498825524293771679030850:ℝ) / (2 * (12382686485082528797849062156411056457251518617728764134800:ℕ)) - (148592237820990345574188745876932677487018223412745169617600:ℝ) / (2 * (12382686485082528797849062156411056457251518617728764134800:ℕ))
  norm_num


def near45 : Grid where
  n := 45
  half := 954438933686864466761825326750305333764677599089760
  mass := 24
  edge := 11453267204242373601141903921003664005176131189077120
  x i := match i with
    | 0 => 11115678618438315984194665703579018970455661890139816
    | 1 => 11774095462817571582962211408819841565097219733183656
    | 2 => 9863862568914297900192509043568232746348874059879656
    | 3 => 12504503484305259154818185575391254596161026539196776
    | 4 => 10595625616931530221294534921890643928631671341017256
    | 5 => 8686747749557801287770884268390033261102316142837736
    | 6 => 13331585345363892838697440669552004301665153434447656
    | 7 => 11422707477990163905173790016051393634135798236268136
    | 8 => 9513829610616434971650139362550782966606443038088616
    | 9 => 7604951743242706038126488709050172299077087839909096
    | 10 => 12537287335572922799258650908576229694243515917380136
    | 11 => 10202389127061958622671170491134931814536674734574800
    | 12 => 7881183424172597683166156751662286282205484676171816
    | 13 => 13228465890588419209882700473208053533363576307473150
    | 14 => 11319588023214690276359049819707442865834221109293630
    | 15 => 8293511259688229689147519837634321147007319536395280
    | 16 => 12640807183580627340144400431691616797355914524435598
    | 17 => 9410710155840961342835399166206832198304865911114110
    | 18 => 13211686545785854684749604365448808772691796452863118
    | 19 => 10747419767467831251288840418216780622010374362913052
    | 20 => 13606008734351319816557306847862080459880959029012878
    | 21 => 11302808678412125751225953711948198105162441254683598
    | 22 => 14371991572851605949117752651496083466596560159492558
    | 23 => 11697130866977590883033656194361469792351603830833358
    | 24 => 15279872509773257515061927962307349515787351046431598
    | 25 => 13002449055055636939771227122212331617564799283909598
    | 26 => 10155718601897008206896259306810835408090240140699358
    | 27 => 16449829912357155893673197717678691537821471974348078
    | 28 => 13690464398351470040933627160502126700710005730409038
    | 29 => 11093571187681908006247576468711720950035444085730078
    | 30 => 9184693320308179072723925815211110282506088887550558
    | 31 => 14802765892176159508480229899532553538013598284697118
    | 32 => 12893888024802430574956579246031942870484243086517598
    | 33 => 10985010157428701641432928592531332202954887888338078
    | 34 => 12893888024802430574956579246031942870484243086517598
    | 35 => 10985010157428701641432928592531332202954887888338078
    | 36 => 11573919286724852057094480389887903579107561300542398
    | 37 => 11527804994272782807592246808054666308992157994558008
    | 38 => 11391456575174659312340557475661765547025775480402328
    | 39 => 11232383419560181901213586587870047991398329213887368
    | 40 => 11041495632822809007861221522519986924645393694069416
    | 41 => 10802885899401092891170765190832410591204224294296976
    | 42 => 10484739588172138068916823415248975479949331761267056
    | 43 => 10007520121328705835535910751873822813066992961722176
    | 44 => 9053081187641841368774085425123517479302315362632416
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
    | 9 => 4
    | 10 => 5
    | 11 => 5
    | 12 => 5
    | 13 => 6
    | 14 => 6
    | 15 => 6
    | 16 => 7
    | 17 => 7
    | 18 => 8
    | 19 => 8
    | 20 => 9
    | 21 => 9
    | 22 => 10
    | 23 => 10
    | 24 => 11
    | 25 => 11
    | 26 => 11
    | 27 => 12
    | 28 => 12
    | 29 => 12
    | 30 => 12
    | 31 => 13
    | 32 => 13
    | 33 => 13
    | 34 => 14
    | 35 => 14
    | 36 => 15
    | 37 => 16
    | 38 => 17
    | 39 => 18
    | 40 => 19
    | 41 => 20
    | 42 => 21
    | 43 => 22
    | 44 => 23
    | _ => 0
  f i j := match i,j with
    | 1,0 => 719
    | 2,0 => 337
    | 3,1 => 459
    | 4,1 => 236
    | 4,2 => 209
    | 5,2 => 104
    | 6,3 => 272
    | 7,3 => 163
    | 7,4 => 263
    | 8,4 => 158
    | 8,5 => 52
    | 9,5 => 28
    | 10,6 => 248
    | 10,7 => 229
    | 11,7 => 173
    | 11,8 => 107
    | 12,8 => 79
    | 12,9 => 4
    | 13,10 => 328
    | 14,10 => 125
    | 14,11 => 167
    | 15,11 => 89
    | 15,12 => 59
    | 16,13 => 304
    | 16,14 => 137
    | 17,14 => 131
    | 17,15 => 124
    | 18,16 => 321
    | 19,16 => 96
    | 19,17 => 231
    | 20,18 => 213
    | 21,18 => 84
    | 21,19 => 303
    | 22,20 => 157
    | 23,20 => 32
    | 23,21 => 363
    | 24,22 => 82
    | 25,22 => 51
    | 25,23 => 27
    | 26,23 => 344
    | 27,24 => 31
    | 28,24 => 27
    | 28,25 => 43
    | 29,25 => 11
    | 29,26 => 237
    | 30,26 => 83
    | 31,27 => 7
    | 31,28 => 26
    | 32,28 => 20
    | 32,29 => 117
    | 33,29 => 107
    | 33,30 => 59
    | 34,31 => 9
    | 34,32 => 43
    | 35,32 => 70
    | 35,33 => 142
    | 36,34 => 28
    | 36,35 => 188
    | 37,36 => 192
    | 38,37 => 168
    | 39,38 => 144
    | 40,39 => 120
    | 41,40 => 96
    | 42,41 => 72
    | 43,42 => 48
    | 44,43 => 24
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 12070117552125180450956491030329324304220339489229576
    | 2,0 => 10161239684751451517432840376828713636690984291050056
    | 3,1 => 12728534396504436049724036735570146898861897332273416
    | 4,1 => 10819656529130707116200386082069536231332542134093896
    | 4,2 => 10818301502601162366954334370318538080113551658969416
    | 5,2 => 8909423635227433433430683716817927412584196460789896
    | 6,3 => 13454517215519895562332756203267766862129196181379896
    | 7,3 => 11550064550618394688056360248640949262396348940107016
    | 7,4 => 11547001688819299998439201690522570559171357859170376
    | 8,4 => 9641186683244665754532709595140338594866993741927496
    | 8,5 => 9641186683244665754532709595140338594866993741927496
    | 9,5 => 7741300162340829533378178041443073061043470354064776
    | 10,6 => 13466413848115637761394238351691872916367651931083016
    | 10,7 => 12377146411677028371935615342801698967900475835357896
    | 11,7 => 10468268544303299438411964689301088300371120637178376
    | 11,8 => 10468268544303299438411964689301088300371120637178376
    | 12,8 => 8559652640330788977496018335734631209921571452057736
    | 12,9 => 8559390676929570504888314035800477632841765438998856
    | 13,10 => 13491726269259787266020476235326535028008193516469896
    | 14,10 => 11582848401886058332496825581825924360478838318290376
    | 14,11 => 11156828060748823089432995817885237148301352333664560
    | 15,11 => 9247950193375094155909345164384626480771997135485040
    | 15,12 => 8835622357859462149927982078412591615970162275261576
    | 16,13 => 13512509983365421586241879584967467777585400138232797
    | 16,14 => 12274026956901554743120875146457748199598898708383390
    | 17,14 => 10365149089527825809597224492957137532069543510203870
    | 17,15 => 9236492065254630114372114404462507698409448793750926
    | 18,16 => 13595246117267491806906225758441922131120592123525358
    | 19,16 => 11686368249893762873382575104941311463591236925345838
    | 19,17 => 9858452394283706679702723007540138521837944019026334
    | 20,18 => 14166125479472719151511429692199114106456474051952878
    | 21,18 => 12257247612098990217987779038698503438927118853773358
    | 21,19 => 10367180794224783923515260906861172158815428476958318
    | 22,20 => 14560447668038184283319132174612385793645636628102638
    | 23,20 => 12651569800664455349795481521111775126116281429923118
    | 23,21 => 10742691933290726416271830867611164458586926231743598
    | 24,22 => 15326430506538470415879577978246388800361237758582318
    | 25,22 => 13417552639164741482355927324745778132831882560402798
    | 25,23 => 12156675538752747848511572092426431619719781934098798
    | 26,23 => 10742691933290726416271830867611164458586926231743598
    | 27,24 => 16234311443460121981823753289057654849552028645521358
    | 28,24 => 14325433576086393048300102635557044182022673447341838
    | 28,25 => 13207872918310098226798880683124885827058223289636318
    | 29,25 => 12048010121368772473009401795462026283800121684819838
    | 29,26 => 11110157535583872673658084633561140741854917739789118
    | 30,26 => 9863149911724142970783536589648074314941221156783038
    | 31,27 => 15495390978670291426911372390928386204056794375258318
    | 31,28 => 14285907199536132445792752000281646743160349399091878
    | 32,28 => 12736025464664605574171801833751821366945328131319278
    | 32,29 => 12048010121368772473009401795462026283800121684819838
    | 33,29 => 10184790229569365881944183482111535205008896707304638
    | 33,30 => 10139132253995043539485751141961415616270766486640318
    | 34,31 => 13848326958489295041718404572782248204248920685607358
    | 34,32 => 12072626616746291382626636523014238280965799571021758
    | 35,32 => 11939449091115566108194753919281637536719565487427838
    | 35,33 => 10030571223741837174671103265781026869190210289248318
    | 36,34 => 11939449091115566108194753919281637536719565487427838
    | 36,35 => 10619480353037987590332655063137598245342883701452638
    | 37,36 => 10692670927296776399175649647148149141948065095354468
    | 38,37 => 10573366060585918340830421481304360975227480395468248
    | 39,38 => 10437017641487794845578732148911460213261097881312568
    | 40,39 => 10277944485873317434451761261119742657633651614797608
    | 41,40 => 10087056699135944541099396195769681590880716094979656
    | 42,41 => 9848446965714228424408939864082105257439546695207216
    | 43,42 => 9530300654485273602154998088498670146184654162177296
    | 44,43 => 9053081187641841368774085425123517479302315362632416
    | _,_ => 0

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma near45_valid : near45.test = true := by decide +kernel

lemma near45_win : Wins (by decide : 0 < 45) (1247/400 - 1/2) := by
  apply (win near45_valid (by decide) ⟨27,by decide⟩).mono
  change 1247/400 - 1/2 ≤ (16449829912357155893673197717678691537821471974348078:ℝ) / (2 * (954438933686864466761825326750305333764677599089760:ℕ)) - (11453267204242373601141903921003664005176131189077120:ℝ) / (2 * (954438933686864466761825326750305333764677599089760:ℕ))
  norm_num


def near46 : Grid where
  n := 46
  half := 18187500806334693267118849040633253957728195928000
  mass := 50
  edge := 218250009676016319205426188487599047492738351136000
  x i := match i with
    | 0 => 211718324603828294579930462701702061506180312076640
    | 1 => 224135018912444307538626686038935427342080575876640
    | 2 => 187757824946044667775776698094800387050633896654640
    | 3 => 237967277571228287763507487852559418832238581264140
    | 4 => 201592275958558901229269789771292910916782189408140
    | 5 => 165217274345889514695032091690026403001325797552140
    | 6 => 253716454093636791383825787900931950830798821254540
    | 7 => 217341452480967404849588089819665442915342429398540
    | 8 => 180951582163823839743931702160740414243549288934640
    | 9 => 144576580551154453209694004079473906328092897078640
    | 10 => 238823925412386188074521887297123542421567388271740
    | 11 => 193725692737740075318338630950665578070785266136310
    | 12 => 149773009352964365571727960948226264601729524486640
    | 13 => 251899809568740356304919650357555641199440211414435
    | 14 => 215524807956070969770681952276289133283983819558435
    | 15 => 157893924441928909792804515068304122157215344655250
    | 16 => 240973126220290667365725096581849923820180915279715
    | 17 => 179149806343401583236444254195022625368527427702435
    | 18 => 252055306011905684545981188271331994015997804343715
    | 19 => 204598124607621280831487398500583415904724523423715
    | 20 => 259539543069379695492184962434070456927806309747715
    | 21 => 215680304399236298011743490190065486100541412487715
    | 22 => 274133106590630287694543799388830073875923544803715
    | 23 => 223164541456710308957947264352803949012349917891715
    | 24 => 291593107364711593230977894467837997675342612894595
    | 25 => 251095346266438587903879782522347874733146790209715
    | 26 => 210059972127402044680224888074856708906660666084675
    | 27 => 314189699275612272744671009942564161683429159350595
    | 28 => 261891937511646759156826825739100102852683461797795
    | 29 => 225516935898977372622589127657833594937227069941795
    | 30 => 189141934286307986088351429576567087021770678085795
    | 31 => 277814697662942886210433311861297653767972767494595
    | 32 => 225516935898977372622589127657833594937227069941795
    | 33 => 189141934286307986088351429576567087021770678085795
    | 34 => 241439696050273499676195613780031145852516375638595
    | 35 => 205064694437604113141957915698764637937059983782595
    | 36 => 223389524925683707411694904554930811983649041021595
    | 37 => 221914993528662101585508594524582136365503907294235
    | 38 => 219641555927870264927118738394502979620787882803235
    | 39 => 217043341526965308746101759960126800483969569099235
    | 40 => 214012091392576193201581951786687924824348203111235
    | 41 => 210374591231309254548158181978561274032802563925635
    | 42 => 205827716029725581231378469718402960543370514943635
    | 43 => 199765215760947350142338853371525209224127782967635
    | 44 => 190671465357780003508779428851208582245263685003635
    | 45 => 172483964551445310241660579810575328287535489075635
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
    | 9 => 4
    | 10 => 5
    | 11 => 5
    | 12 => 5
    | 13 => 6
    | 14 => 6
    | 15 => 6
    | 16 => 7
    | 17 => 7
    | 18 => 8
    | 19 => 8
    | 20 => 9
    | 21 => 9
    | 22 => 10
    | 23 => 10
    | 24 => 11
    | 25 => 11
    | 26 => 11
    | 27 => 12
    | 28 => 12
    | 29 => 12
    | 30 => 12
    | 31 => 13
    | 32 => 13
    | 33 => 13
    | 34 => 14
    | 35 => 14
    | 36 => 15
    | 37 => 16
    | 38 => 17
    | 39 => 18
    | 40 => 19
    | 41 => 20
    | 42 => 21
    | 43 => 22
    | 44 => 23
    | 45 => 24
    | _ => 0
  f i j := match i,j with
    | 1,0 => 1538
    | 2,0 => 712
    | 3,1 => 988
    | 4,1 => 500
    | 4,2 => 444
    | 5,2 => 218
    | 6,3 => 588
    | 7,3 => 350
    | 7,4 => 560
    | 8,4 => 334
    | 8,5 => 110
    | 9,5 => 58
    | 10,6 => 538
    | 10,7 => 491
    | 11,7 => 369
    | 11,8 => 227
    | 12,8 => 167
    | 12,9 => 8
    | 13,10 => 704
    | 14,10 => 275
    | 14,11 => 359
    | 15,11 => 187
    | 15,12 => 125
    | 16,13 => 654
    | 16,14 => 295
    | 17,14 => 289
    | 17,15 => 262
    | 18,16 => 686
    | 19,16 => 213
    | 19,17 => 501
    | 20,18 => 452
    | 21,18 => 184
    | 21,19 => 664
    | 22,20 => 334
    | 23,20 => 68
    | 23,21 => 798
    | 24,22 => 175
    | 25,22 => 109
    | 25,23 => 56
    | 26,23 => 760
    | 27,24 => 66
    | 28,24 => 59
    | 28,25 => 94
    | 29,25 => 21
    | 29,26 => 525
    | 30,26 => 185
    | 31,27 => 16
    | 31,28 => 55
    | 32,28 => 48
    | 32,29 => 252
    | 33,29 => 244
    | 33,30 => 135
    | 34,31 => 21
    | 34,32 => 93
    | 35,32 => 157
    | 35,33 => 329
    | 36,34 => 64
    | 36,35 => 436
    | 37,36 => 450
    | 38,37 => 400
    | 39,38 => 350
    | 40,39 => 300
    | 41,40 => 250
    | 42,41 => 200
    | 43,42 => 150
    | 44,43 => 100
    | 45,44 => 50
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 229905825410162987847049311742335315463908508004640
    | 2,0 => 193530823797493601312811613661068807548452116148640
    | 3,1 => 242322519718779000805745535079568681299808771804640
    | 4,1 => 205947518106109614271507836998302173384352379948640
    | 4,2 => 205945325752379361042895547135433641008362092582640
    | 5,2 => 169570324139709974508657849054167133092905700726640
    | 6,3 => 256111162816121565194158487554101579041701535054640
    | 7,3 => 219779776764893594496388638811926164874510385336140
    | 7,4 => 219779776764893594496388638811926164874510385336140
    | 8,4 => 183404775152224207962150940730659656959053993480140
    | 8,5 => 183404775152224207962150940730659656959053993480140
    | 9,5 => 147085201352028204005158672912664699977434717206640
    | 10,6 => 256333719388843198447906879715176823299220374627140
    | 10,7 => 235528953287302098116706938860298696873070625326540
    | 11,7 => 199153951674632711582469240779032188957614233470540
    | 11,8 => 199130129835663739587536062137964630880662493948640
    | 12,8 => 162764081357489146476812853120107160285821093006640
    | 12,9 => 162764081357489146476812853120107160285821093006640
    | 13,10 => 257011426218720881341640736337756796379295584199740
    | 14,10 => 220636424606051494807403038256490288463839192343740
    | 14,11 => 211913193544074768585457479991298832028513462064310
    | 15,11 => 176081425248263603059923364108937376114943540583250
    | 15,12 => 167960510159299058838846809988859518559457720414640
    | 16,13 => 257402222598688811390319718446334866347174435330115
    | 16,14 => 233712308762405663037800801316922387241712015486435
    | 17,14 => 197337307149736276503563103235655879326255623630435
    | 17,15 => 175677839958935994799317918257876042158648434763875
    | 18,16 => 259160627026625360632843945622483177777909111207715
    | 19,16 => 222785625413955974098606247541216669862452719351715
    | 19,17 => 187825519996696477814628380656520840124605576351715
    | 20,18 => 270242806818240377813100037311965247973726000271715
    | 21,18 => 233867805205570991278862339230698740058269608415715
    | 21,19 => 197777134790868213594213222153865844560080718076715
    | 22,20 => 277727043875714388759303811474703710885534505675715
    | 23,20 => 241352042263045002225066113393437202970078113819715
    | 23,21 => 204977040650375615690828415312170695054621721963715
    | 24,22 => 292320607396964980961662648429463327833651740731715
    | 25,22 => 255945605784295594427424950348196819918195348875715
    | 25,23 => 232907845460103894636760933481714620775418594281715
    | 26,23 => 204977040650375615690828415312170695054621721963715
    | 27,24 => 309780608171046286498096743508471251633070808822595
    | 28,24 => 273405606558376899963859045427204743717614416966595
    | 28,25 => 247535637150218671418830587512173133734631215036995
    | 29,25 => 243704436705312065889707976698466848894955265869795
    | 29,26 => 209110752559081725103988064785096292629765654112771
    | 30,26 => 191872471321067351413106039034223454948932470156675
    | 31,27 => 296002198469277579477552160901930907725700963422595
    | 31,28 => 265579469847772274376189722506689828378228344779395
    | 32,28 => 243704436705312065889707976698466848894955265869795
    | 32,29 => 210463132169745145513545226814899978220483929507995
    | 33,29 => 207329435092642679355470278617200340979498874013795
    | 33,30 => 192883781333941190422274412907429517144177578331075
    | 34,31 => 259627196856608192943314462820664399810244571566595
    | 34,32 => 224816711442333188625603117345043763202979852478595
    | 35,32 => 207329435092642679355470278617200340979498874013795
    | 35,33 => 204165945071037918435635933879244722378033934436995
    | 36,34 => 223252195243938806409076764739397891894788179710595
    | 36,35 => 205202024119349014144576055514297558025920845093595
    | 37,36 => 205748326145253485348069617599574799514189955358235
    | 38,37 => 203727492722327408318389745483948882407775711366235
    | 39,38 => 201454055121535571659999889353869725663059686875235
    | 40,39 => 198855840720630615478982910919493546526241373171235
    | 41,40 => 195824590586241499934463102746054670866620007183235
    | 42,41 => 192187090424974561281039332937928020075074367997635
    | 43,42 => 187640215223390887964259620677769706585642319015635
    | 44,43 => 181577714954612656875220004330891955266399587039635
    | 45,44 => 172483964551445310241660579810575328287535489075635
    | _,_ => 0

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma near46_valid : near46.test = true := by decide +kernel

lemma near46_win : Wins (by decide : 0 < 46) (15687/5000 - 1/2) := by
  apply (win near46_valid (by decide) ⟨27,by decide⟩).mono
  change 15687/5000 - 1/2 ≤ (314189699275612272744671009942564161683429159350595:ℝ) / (2 * (18187500806334693267118849040633253957728195928000:ℕ)) - (218250009676016319205426188487599047492738351136000:ℝ) / (2 * (18187500806334693267118849040633253957728195928000:ℕ))
  norm_num


def near47 : Grid where
  n := 47
  half := 21912805477747535235409103046086971254097480271701278564000
  mass := 50
  edge := 262953665732970422824909236553043655049169763260415342768000
  x i := match i with
    | 0 => 254953160584073663151725827866429773629588640676109088722080
    | 1 => 269802243460064709828032186485374079672580600074918694842080
    | 2 => 225958963044862638720962604141094169501420823506618076586080
    | 3 => 286386462297987284816642901600848419238448127004993834338080
    | 4 => 242560851342492214345824695508674476730253166461591277210080
    | 5 => 198735240386997143875006489416500534222058205918188720082080
    | 6 => 305306332056825052902911319677653565924151103410999786634080
    | 7 => 261480721101329982432093113585479623415956142867597229506080
    | 8 => 217655110145834911961274907493305680907761182324194672378080
    | 9 => 173829499190339841490456701401131738399566221780792115250080
    | 10 => 287614874463101477484844968007299625191146003585812726405080
    | 11 => 232961520850248079890756589336327843499635064686964899197630
    | 12 => 180019557234901292121928199436749526889424267055284001850080
    | 13 => 303455587174032564835015934759197534653991818184019620988355
    | 14 => 259629976218537494364197728667023592145796857640617063860355
    | 15 => 189605011843873372128830561742766161301093815304730232590925
    | 16 => 290471282963431032350790336530692065041333315141205249004230
    | 17 => 215804365263042423893379522574849649637601897097214506732355
    | 18 => 304061586218477867859522013526558237824813402478988687772230
    | 19 => 246645672007935961879972130438518122533138354597802691876230
    | 20 => 312921981476871436454709172584323839244948470588850509104630
    | 21 => 260235975262982797388703807434384295316618441935586130644230
    | 22 => 330862290055144272319956391452465219219063366717728748864630
    | 23 => 269096370521376365983890966492149896736753510045447951976630
    | 24 => 351908487406653204466959484773565700084580720651001163304630
    | 25 => 302748178933631509381126374741497745448403211891274915485630
    | 26 => 251188558045730167921379825801003010502367245777558498413630
    | 27 => 379381258453381457597920151279107574492702934722984855832630
    | 28 => 317466702945181052353766546129574203900148120990013645410630
    | 29 => 273641091989685981882948340037400261391953160446611088282630
    | 30 => 229815481034190911412130133945226318883758199903208531154630
    | 31 => 335555647497886387127101945186933631984507974179582298704630
    | 32 => 273641091989685981882948340037400261391953160446611088282630
    | 33 => 229815481034190911412130133945226318883758199903208531154630
    | 34 => 291730036542391316656283739094759689476313013636179741576630
    | 35 => 247904425586896246185465533002585746968118053092777184448630
    | 36 => 247904425586896246185465533002585746968118053092777184448630
    | 37 => 270328203653817243294236089427117064734403134786478737425542
    | 38 => 267893447489623072712523966866440734595058970311845262029542
    | 39 => 265154346804904630808097828985679863188296785277882602209042
    | 40 => 262023946022369268631610814264810295866282859524782419557042
    | 41 => 258371811776078012759042630423795800657266612812832206463042
    | 42 => 253989250680528505711960809814578406406447116758491950750242
    | 43 => 248511049311091621903108534053056663592922746690566631109242
    | 44 => 241206780818509110157972166371027673174890253266666204921242
    | 45 => 230250378079635342540267614847984187547841513130815565639242
    | 46 => 208337572601887807304858511801897216293744032859114287075242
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
    | 9 => 4
    | 10 => 5
    | 11 => 5
    | 12 => 5
    | 13 => 6
    | 14 => 6
    | 15 => 6
    | 16 => 7
    | 17 => 7
    | 18 => 8
    | 19 => 8
    | 20 => 9
    | 21 => 9
    | 22 => 10
    | 23 => 10
    | 24 => 11
    | 25 => 11
    | 26 => 11
    | 27 => 12
    | 28 => 12
    | 29 => 12
    | 30 => 12
    | 31 => 13
    | 32 => 13
    | 33 => 13
    | 34 => 14
    | 35 => 14
    | 36 => 15
    | 37 => 16
    | 38 => 17
    | 39 => 18
    | 40 => 19
    | 41 => 20
    | 42 => 21
    | 43 => 22
    | 44 => 23
    | 45 => 24
    | 46 => 25
    | _ => 0
  f i j := match i,j with
    | 1,0 => 1579
    | 2,0 => 721
    | 3,1 => 1019
    | 4,1 => 510
    | 4,2 => 452
    | 5,2 => 219
    | 6,3 => 609
    | 7,3 => 360
    | 7,4 => 573
    | 8,4 => 339
    | 8,5 => 111
    | 9,5 => 58
    | 10,6 => 559
    | 10,7 => 505
    | 11,7 => 378
    | 11,8 => 231
    | 12,8 => 169
    | 12,9 => 8
    | 13,10 => 725
    | 14,10 => 289
    | 14,11 => 369
    | 15,11 => 190
    | 15,12 => 127
    | 16,13 => 675
    | 16,14 => 304
    | 17,14 => 304
    | 17,15 => 267
    | 18,16 => 703
    | 19,16 => 226
    | 19,17 => 521
    | 20,18 => 460
    | 21,18 => 193
    | 21,19 => 697
    | 22,20 => 342
    | 23,20 => 68
    | 23,21 => 840
    | 24,22 => 177
    | 25,22 => 115
    | 25,23 => 56
    | 26,23 => 802
    | 27,24 => 67
    | 28,24 => 60
    | 28,25 => 100
    | 29,25 => 21
    | 29,26 => 556
    | 30,26 => 196
    | 31,27 => 17
    | 31,28 => 54
    | 32,28 => 56
    | 32,29 => 261
    | 33,29 => 266
    | 33,30 => 146
    | 34,31 => 21
    | 34,32 => 99
    | 35,32 => 168
    | 35,33 => 362
    | 36,34 => 70
    | 36,35 => 480
    | 37,36 => 500
    | 38,37 => 450
    | 39,38 => 400
    | 40,39 => 350
    | 41,40 => 300
    | 42,41 => 250
    | 43,42 => 200
    | 44,43 => 150
    | 45,44 => 100
    | 46,45 => 50
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 276865966061821198387134930912516744883686120947810367286080
    | 2,0 => 233040355106326127916316724820342802375491160404407810158080
    | 3,1 => 291715048937812245063441289531461050926678080346619973406080
    | 4,1 => 247889437982317174592623083439287108418483119803217416278080
    | 4,2 => 247871768522610173956371707187181140755518303778319355150080
    | 5,2 => 204046157567115103485553501095007198247323343234916798022080
    | 6,3 => 308255821506477838472200921958624414873557183413745059286080
    | 7,3 => 264473656820239749581233798554761447984350646733292555774080
    | 7,4 => 264457107553103840723901681644662151347279630830696260782080
    | 8,4 => 220648045864744679110415592462587505476155686189889998646080
    | 8,5 => 220648045864744679110415592462587505476155686189889998646080
    | 9,5 => 176851955118305018764306232855764424089786563887233670914080
    | 10,6 => 308519639883012076895214303200213936246491537617926210686080
    | 10,7 => 283393526579077517667502216631566594670053623139298508070080
    | 11,7 => 239567915623582447196684010539392652161858662595895950942080
    | 11,8 => 239516950835223347770354763125191045400055558538395594014080
    | 12,8 => 195742304668087376725865804447218709653663702052493393814080
    | 12,9 => 195742304668087376725865804447218709653663702052493393814080
    | 13,10 => 309527679940849012720254071053386596445243483857514004969080
    | 14,10 => 265702068985353942249435864961212653937048523314111447841080
    | 14,11 => 254874326327995615126165692382414814753732544958666177761630
    | 15,11 => 211517817321620907364239664788853132555191295576431511154925
    | 15,12 => 201932362712648827357337302482836498143521747326985280414080
    | 16,13 => 309977464590242823674716155223326526948299162796291366745430
    | 16,14 => 281542781696285029599606831713110563399894337912318342424355
    | 17,14 => 237717170740789959128788625620936620891699377368915785296355
    | 17,15 => 211061965406070055682194178419715439642917293276451708248980
    | 18,16 => 312384088441178567586199439576779036295430795412906527568230
    | 19,16 => 268558477485683497115381233484605093787235834869503970440230
    | 19,17 => 226159973906849772068385051243927586667668777677739499992230
    | 20,18 => 325974391696225403094931116572645209078910882750689966336230
    | 21,18 => 282148780740730332624112910480471266570715922207287409208230
    | 21,19 => 238437989550697852943624338513172335327279503760000060576230
    | 22,20 => 334834786954618971690118275630410810499045950860551787668630
    | 23,20 => 291009175999123901219300069538236867990850990317149230540630
    | 23,21 => 247183565043628830748481863446062925482656029773746673412630
    | 24,22 => 352775095532891807555365494498552190473160846989430027428630
    | 25,22 => 308949484577396737084547288406378247964965886446027470300630
    | 25,23 => 280835373455883974145717271695410774194305731619573636921630
    | 26,23 => 247183565043628830748481863446062925482656029773746673412630
    | 27,24 => 373821292884400739702368587819652671338678200922702441868630
    | 28,24 => 329995681928905669231550381727478728830483240379299884740630
    | 28,25 => 299119308464324479883412803398483827128649738623409772741230
    | 29,25 => 295553897467433517118357443083487232646050640718312366846630
    | 29,26 => 253136229783056147226192808513900669099480035162803762708130
    | 30,26 => 229275752567982632685970722754916039248269765505857219849630
    | 31,27 => 357468452975633922362511048233020603238605454451283577268630
    | 31,28 => 320135525124656640109591835635983541101994932506903621196630
    | 32,28 => 295553897467433517118357443083487232646050640718312366846630
    | 32,29 => 254055926415844428409409401520776458462109938914739034368630
    | 33,29 => 251728286511938446647539236991313290137855680174909809718630
    | 33,30 => 229090914052157879697559965497960464030636740027312250224630
    | 34,31 => 313642842020138851891692842140846660730410493907881020140630
    | 34,32 => 271587962820421360025756179729164594687193107527848263300630
    | 35,32 => 251728286511938446647539236991313290137855680174909809718630
    | 35,33 => 245624927105196496335587528467210627019211781699870639116630
    | 36,34 => 269817231064643781420874636048672718222215533364478463012630
    | 36,35 => 247523655139045788335408334311544984116059409562706583688580
    | 37,36 => 250606678723844461582367896685638790605715402541947586717942
    | 38,37 => 248415398176069708058826986381030093480305654514777458861542
    | 39,38 => 245980642011875537477114863820353763340961490040143983465542
    | 40,39 => 243241541327157095572688725939592891934199305006181323645042
    | 41,40 => 240111140544621733396201711218723324612185379253081140993042
    | 42,41 => 236459006298330477523633527377708829403169132541130927899042
    | 43,42 => 232076445202780970476551706768491435152349636486790672186242
    | 44,43 => 226598243833344086667699431006969692338825266418865352545242
    | 45,44 => 219293975340761574922563063324940701920792772994964926357242
    | 46,45 => 208337572601887807304858511801897216293744032859114287075242
    | _,_ => 0

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma near47_valid : near47.test = true := by decide +kernel

lemma near47_win : Wins (by decide : 0 < 47) (7891/2500 - 1/2) := by
  apply (win near47_valid (by decide) ⟨27,by decide⟩).mono
  change 7891/2500 - 1/2 ≤ (379381258453381457597920151279107574492702934722984855832630:ℝ) / (2 * (21912805477747535235409103046086971254097480271701278564000:ℕ)) - (262953665732970422824909236553043655049169763260415342768000:ℝ) / (2 * (21912805477747535235409103046086971254097480271701278564000:ℕ))
  norm_num


end BlockStack.Grid

namespace BlockStack.Grid

def peak31 : Grid where
  n := 31
  half := 4571531535228389849766392190050303700
  mass := 40
  edge := 54858378422740678197196706280603644400
  x i := match i with
    | 0 => 52108086063643598497256602592073381045
    | 1 => 54306931653044303995397066667041050245
    | 2 => 43770579210848209079620979831364897645
    | 3 => 56875636437790158653680268954635379445
    | 4 => 47432614120002027677666523786841317645
    | 5 => 59947852801505012194569554651771800845
    | 6 => 50794968823139154128350624149819943485
    | 7 => 40172473021740707070234927438509032308
    | 8 => 63885636731495511639208490713278003450
    | 9 => 54742573661038731939675706333177396050
    | 10 => 45599510590581952240142921953076788650
    | 11 => 60044175382618804943968174735489902375
    | 12 => 45599510590581952240142921953076788650
    | 13 => 62687302759918994945603020957465889175
    | 14 => 50901112312162025244435390355389294975
    | 15 => 65831523544329471222365426445645283575
    | 16 => 53560903507191452237843432578057783695
    | 17 => 69854471295330454290159851572889550831
    | 18 => 58474079747899543820154644113271989095
    | 19 => 49331016677442764120621859733171381695
    | 20 => 75340309137604522109879522200949915271
    | 21 => 63015731992048009553255896485086669895
    | 22 => 53872668921591229853723112104986062495
    | 23 => 44729605851134450154190327724885455095
    | 24 => 67676088358582024158006411808259199495
    | 25 => 58533025288125244458473627428158592095
    | 26 => 49389962217668464758940843048057984695
    | 27 => 40246899147211685059408058667957377295
    | 28 => 63104556823353634308240019618208895795
    | 29 => 53961493752896854608707235238108288395
    | 30 => 44818430682440074909174450858007680995
    | _ => 0
  level i := match i with
    | 0 => 1
    | 1 => 2
    | 2 => 2
    | 3 => 3
    | 4 => 3
    | 5 => 4
    | 6 => 4
    | 7 => 4
    | 8 => 5
    | 9 => 5
    | 10 => 5
    | 11 => 6
    | 12 => 6
    | 13 => 7
    | 14 => 7
    | 15 => 8
    | 16 => 8
    | 17 => 9
    | 18 => 9
    | 19 => 9
    | 20 => 10
    | 21 => 10
    | 22 => 10
    | 23 => 10
    | 24 => 11
    | 25 => 11
    | 26 => 11
    | 27 => 11
    | 28 => 12
    | 29 => 12
    | 30 => 12
    | _ => 0
  f i j := match i,j with
    | 1,0 => 973
    | 2,0 => 227
    | 3,1 => 719
    | 4,1 => 214
    | 4,2 => 187
    | 5,3 => 497
    | 6,3 => 182
    | 6,4 => 253
    | 7,4 => 108
    | 8,5 => 310
    | 9,5 => 147
    | 9,6 => 261
    | 10,6 => 134
    | 10,7 => 68
    | 11,8 => 270
    | 11,9 => 212
    | 12,9 => 156
    | 12,10 => 162
    | 13,11 => 339
    | 14,11 => 103
    | 14,12 => 278
    | 15,13 => 221
    | 16,13 => 78
    | 16,14 => 341
    | 17,15 => 125
    | 18,15 => 56
    | 18,16 => 98
    | 19,16 => 281
    | 20,17 => 50
    | 21,17 => 35
    | 21,18 => 71
    | 22,18 => 43
    | 22,19 => 110
    | 23,19 => 131
    | 24,20 => 10
    | 24,21 => 45
    | 25,21 => 21
    | 25,22 => 57
    | 26,22 => 56
    | 26,23 => 45
    | 27,23 => 46
    | 28,24 => 15
    | 28,25 => 25
    | 29,25 => 13
    | 29,26 => 27
    | 30,26 => 34
    | 30,27 => 6
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 56679617598871988347022994782123684745
    | 2,0 => 47536554528415208647490210402023077345
    | 3,1 => 58878463188272693845163458857091353945
    | 4,1 => 49735400117815914145630674476990746545
    | 4,2 => 48342110746076598929387372021415201345
    | 5,3 => 61447167973018548503446661144685683145
    | 6,3 => 52304104902561768803913876764585075745
    | 6,4 => 52004145655230417527432915976891621345
    | 7,4 => 42861082584773637827900131596791013945
    | 8,5 => 64519384336733402044335946841822104545
    | 9,5 => 55376321266276622344803162461721497145
    | 9,6 => 55366500358367543978117016339870247185
    | 10,6 => 46223437287910764278584231959769639785
    | 10,7 => 44442617621851832391232604631074532555
    | 11,8 => 64613272870842719141391866268273082485
    | 11,9 => 59314105196267121789442098523227699750
    | 12,9 => 50171042125810342089909314143127092350
    | 12,10 => 45629988711374623002027082218513138265
    | 13,11 => 64615706917847194793734566925540206075
    | 14,11 => 55472643847390415094201782545439598675
    | 14,12 => 48182591076423828067440731825913249135
    | 15,13 => 67258834295147384795369413147516192875
    | 16,13 => 58115771224690605095836628767415585475
    | 16,14 => 50065683703931249113413171365303783355
    | 17,15 => 70403055079557861072131818635695587275
    | 18,15 => 61259992009101081372599034255594979875
    | 18,16 => 58132435042419842087609824768108087395
    | 19,16 => 48989371971963062388077040388007479995
    | 20,17 => 74426002830558844139926243762939854531
    | 21,17 => 65282939760102064440393459382839247131
    | 21,18 => 62968527093041742365048283779697174675
    | 22,18 => 53902548212671153970388251923221685395
    | 22,19 => 53902548212671153970388251923221685395
    | 23,19 => 44759485142214374270855467543121077995
    | 24,20 => 70768777602376132260113130010899611571
    | 24,21 => 66838018354097857053970750603525390347
    | 25,21 => 58444200456819619703489504295036366195
    | 25,22 => 58444200456819619703489504295036366195
    | 26,22 => 49301137386362840003956719914935758795
    | 26,23 => 48789372657813270477401868606380040795
    | 27,23 => 40843185869197996778942805475355242995
    | 28,24 => 67223671174325594913970573662484713435
    | 28,25 => 60633088212770457944801687191643405211
    | 29,25 => 53961493752896854608707235238108288395
    | 29,26 => 53961493752896854608707235238108288395
    | 30,26 => 44818430682440074909174450858007680995
    | 30,27 => 44818430682440074909174450858007680995
    | _,_ => 0

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma peak31_valid : peak31.test = true := by decide +kernel

lemma peak31_win : Wins (by decide : 0 < 31) (27401/10000 - 1/2) := by
  apply (win peak31_valid (by decide) ⟨20,by decide⟩).mono
  change 27401/10000 - 1/2 ≤ (75340309137604522109879522200949915271:ℝ) / (2 * (4571531535228389849766392190050303700:ℕ)) - (54858378422740678197196706280603644400:ℝ) / (2 * (4571531535228389849766392190050303700:ℕ))
  norm_num


end BlockStack.Grid

open Real

namespace BlockStack.Strip

variable {N M K : ℕ} {hM : 0 < M} {x y : ℝ}

lemma log_span (h : Wins hM (x-1/2)) (lo : M ≤ N) (hi : N ≤ K) (p : ℕ)
    (price : p*(1733/2500 : ℝ) + Charge.cap K (2^p) + y - 39/50 +
      (1/2)*Charge.cap ((M:ℝ)+1) ((K:ℝ)+1) ≤ x) :
    Wins (hM.trans_le lo) (log N + y - 39/50 - 1/2) := by
  apply (h.pad lo).mono
  have n : 0 < (N:ℝ) := by exact_mod_cast hM.trans_le lo
  have k : 0 < (K:ℝ) := by exact_mod_cast (hM.trans_le lo).trans_le hi
  have z : (N:ℝ) ≤ K := by exact_mod_cast hi
  have a := Charge.log_cap (by positivity : 0 < (M:ℝ)+1) (by positivity : 0 < (K:ℝ)+1)
  have f : log (K+1:ℝ)-log (N+1:ℝ) ≤ log K-log N := by
    rw [← log_div (by positivity) (by positivity),← log_div k.ne' n.ne']
    apply log_le_log (by positivity)
    field_simp
    linarith
  linarith only [price,Drift.log_power p k,credit_log lo,a,f,log_le_log n z]

lemma march (hN : 0 < N) (lo : 131 ≤ N) :
    Wins hN (log N + 12/(N:ℝ) - 39/50 - 1/2) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases small : N ≤ 226
    · have h := log_span Grid.arch131_win lo small 8 (y := 12/131) (by norm_num [Charge.cap])
      apply h.mono
      have j : (131:ℝ) ≤ N := by exact_mod_cast lo
      linarith only [div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 12) (by norm_num) j]
    obtain ⟨m,rfl⟩ : ∃ m, N = m+12 := ⟨N-12,by omega⟩
    apply (Board.stand12_win (ih m (by omega) (by omega) (by omega)) (by omega)).mono
    have mp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
    have g : ((m:ℝ)+12)/m-1+12/(m+12) ≤ 12/(m:ℝ)+(97/8)/(m+12) := by
      field_simp
      linarith
    push_cast
    linarith only [g,log_ratio (by positivity : 0 < (m:ℝ)+12) mp]

theorem large (hN : 0 < N) (lo : 70 ≤ N) :
    Wins hN (log N - 39/50 - 1/2) := by
  by_cases a : N ≤ 94
  · simpa using log_span Grid.arch70_win lo a 6 (y := 0) (by norm_num [Charge.cap])
  by_cases b : N ≤ 130
  · simpa using log_span Grid.arch95_win (by omega : 95 ≤ N) b 7 (y := 0)
      (by norm_num [Charge.cap])
  apply (march hN (by omega)).mono
  linarith only [show (0:ℝ) ≤ 12/(N:ℝ) by positivity]

end BlockStack.Strip

namespace BlockStack

lemma Grid.exact24 : Wins (by decide : 0 < 24) (493/200 - 1/2) := by
  apply (Grid.win Grid.arch24_valid (by decide) ⟨14,by decide⟩).mono
  change 493/200 - 1/2 ≤ (97113957302988457:ℝ) / (2 * (6096277420490400:ℕ)) - (73155329045884800:ℝ) / (2 * (6096277420490400:ℕ))
  norm_num

end BlockStack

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

namespace BlockStack

set_option maxHeartbeats 2000000 in
lemma offer_wins {b : ℕ × ℝ} (hb : b ∈ offers) :
    ∃ h : 0 < b.1, Wins h (b.2-1/2) := by
  simp only [offers,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide,Grid.row12_win⟩
  · exact ⟨by decide,Grid.row14_win⟩
  · exact ⟨by decide,Grid.row16_win⟩
  · exact ⟨by decide,Grid.row18_win⟩
  · exact ⟨by decide,Grid.row20_win⟩
  · exact ⟨by decide,Grid.arch22_win⟩
  · exact ⟨by decide,Grid.row23_win⟩
  · exact ⟨by decide,Grid.exact24⟩
  · exact ⟨by decide,Grid.near25_win⟩
  · exact ⟨by decide,Grid.near26_win⟩
  · exact ⟨by decide,Grid.near27_win⟩
  · exact ⟨by decide,Grid.near28_win⟩
  · exact ⟨by decide,Grid.near29_win⟩
  · exact ⟨by decide,Grid.near30_win⟩
  · exact ⟨by decide,Grid.peak31_win⟩
  · exact ⟨by decide,Grid.near32_win⟩
  · exact ⟨by decide,Grid.near33_win⟩
  · exact ⟨by decide,Grid.near34_win⟩
  · exact ⟨by decide,Grid.near35_win⟩
  · exact ⟨by decide,Grid.near36_win⟩
  · exact ⟨by decide,Grid.near37_win⟩
  · exact ⟨by decide,Grid.near38_win⟩
  · exact ⟨by decide,Grid.near39_win⟩
  · exact ⟨by decide,Grid.near40_win⟩
  · exact ⟨by decide,Grid.near41_win⟩
  · exact ⟨by decide,Grid.near42_win⟩
  · exact ⟨by decide,Grid.near43_win⟩
  · exact ⟨by decide,Grid.near44_win⟩
  · exact ⟨by decide,Grid.near45_win⟩
  · exact ⟨by decide,Grid.near46_win⟩
  · exact ⟨by decide,Grid.near47_win⟩
  · exact ⟨by decide,Grid.arch48_win⟩
  · exact ⟨by decide,Grid.arch53_win⟩
  · exact ⟨by decide,Grid.arch70_win⟩
  · exact ⟨by decide,Grid.arch95_win⟩
  · exact ⟨by decide,Grid.arch131_win⟩

theorem redeem (n : ℕ) (hn : 0 < n) (x : ℝ) (q : quoted n x) :
    ∃ t : Stack n, IsBalanced t ∧ HasSingleBase t ∧ x ≤ overhang hn t := by
  have win : Wins hn (x-1/2) := by
    rcases q with ⟨big,high⟩|⟨b,hb,lo,high⟩
    · exact (Strip.large hn big).mono (by linarith)
    obtain ⟨_,w⟩ := offer_wins hb
    exact (w.pad lo).mono (by linarith)
  obtain ⟨t,ht,bt,e⟩ := win
  exact ⟨t,ht,bt,by linarith⟩

end BlockStack

theorem OMA.solution : OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H4_R1.H2 := by
  exact BlockStack.redeem
