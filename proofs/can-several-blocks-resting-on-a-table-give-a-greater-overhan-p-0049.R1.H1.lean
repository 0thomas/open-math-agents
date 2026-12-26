import OMAReductions.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Continuity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Comparing overhang with one or several blocks on the table

The model is the unmodified statement of the finite multi-root problem.
The lemmas in this file do not use its open declaration.

* BlockStack.upto_eleven proves equality of the two suprema up to eleven blocks.
* BlockStack.five_layers gives a single-base replacement at any block count
  if some furthest-reaching block is in one of the first five layers.
  Layers above it may be present.
* BlockStack.Layout.Good.narrow does the same at arbitrary height if all
  centres of pressure in the second layer fit inside an interval of length one.

* BlockStack.of_no_critical reduces the unrestricted comparison to the absence of
  a smallest obstruction. The lemmas in BlockStack.Critical give necessary
  conditions, including connectivity of the force graph and lower bounds on
  pressure at each cut below the target.
* BlockStack.Layout.Closed.reuse moves the saved blocks into a vertical
  column, transmitting forces through any old blocks that occupy its path.
* BlockStack.Layout.Good.sharp bounds the available moment on the rightmost base.

* BlockStack.Layout.Good.redistribute gives a two-support transfer test.
  BlockStack.Layout.Good.pair_cut applies the same construction at any cut.
* BlockStack.Layout.Good.excess bounds the additional positive moment a
  crossing block can deliver. BlockStack.Layout.Good.lever_reset applies
  this to successive layers in which the rightmost load increases.

* BlockStack.Layout.Good.price_le bounds the pressure needed beneath
  a specified upper assembly. BlockStack.Layout.Landing.exact_price
  builds a row attaining it. BlockStack.Critical.price_barrier applies
  the construction at every cut. BlockStack.Critical.count and spread
  constrain the number of bases and the width of the second row.

* BlockStack.Layout.Closed.supply recycles labels at a chosen position.
  A neighbouring pair can share the added weights at a common endpoint.
  BlockStack.Critical.open_width and open_price give quantitative tests.
* BlockStack.Critical.transmit and two_values restrict the components
  above the bottom row. At most two such components can remain.
* BlockStack.Critical.third_count proves that a smallest obstruction
  must have at least two blocks in each of the first three rows.
  The proof slides a joint between two neighbouring supports while
  retaining the load magnitudes through the block above the joint.

* BlockStack.Critical.third_wide strengthens the third-row restriction.
  Some two pressure centres in that row must be more than a unit apart.
  A short row of pressures fits a single support. Using it as a bridge gives
  one price bound. The complementary regime allows two supports either at a
  common joint with one unit of force on the left, or separated by a gap.

* BlockStack.Critical.twelve uses both the third-row width and the
  balance at the next layer to exclude eleven blocks. It combines
  the two-point pressure estimate with a bound on the remaining reach
  of the last five blocks and a comparison of successive load ratios.

The large construction for the third layer uses nine prescribed blocks, plus
a vertical column. Its parameters come from the positive root of
2 N s^3 (1+s) = 1. The proof includes all force, moment and contact checks.

At height four there are two upper estimates, according to the loads in
rows two and three. Logarithmic bounds compare both estimates to the
reach of three rational constructions extended by a harmonic column.
BlockStack.Grid.floating proves soundness of the integer checks for
these constructions. The Lean kernel checks each set of integers.

The fifth layer uses a two-step estimate, BlockStack.Layout.FirstTwo.rise.
Only one block can straddle the left end of the rightmost support. It can
shift positive moment across that line. Accounting for the gap to the next
support bounds this shift using both contact positions. In combination
with the pressure budget, it gives a quadratic bound. BlockStack.Charge.forms
then identifies six cases. Logarithmic inequalities and the derivative of
a one-variable function give a common bound for all six. Seven more
integer constructions and harmonic gains dominate it at every size.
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

namespace BlockStack.Layout

variable {N : ℕ}

noncomputable def column (N : ℕ) (x : ℝ) : Layout N where
  x i := if i.val = 0 then x else x - 1/2
  level i := i.val + 1
  f i j := if i.val = j.val + 1 then (N : ℝ) - i.val else 0
  p _ _ := x - 1/2

lemma column_down (x : ℝ) (i : Fin N) (hi : 0 < i.val) :
    ∑ j, (column N x).f i j = (N : ℝ) - i.val := by
  let j : Fin N := ⟨i.val - 1, by omega⟩
  have he : i.val = j.val + 1 := by dsimp [j]; omega
  rw [sum_eq_single j]
  · exact if_pos he
  · intro k _ hne
    exact if_neg (by intro e; exact hne (Fin.ext (by omega)))
  · simp

lemma column_up (x : ℝ) (i : Fin N) :
    ∑ j, (column N x).f j i = (N : ℝ) - i.val - 1 := by
  by_cases e : i.val + 1 < N
  · let j : Fin N := ⟨i.val + 1, e⟩
    rw [sum_eq_single j]
    · have h : (column N x).f j i = (N : ℝ) - j.val := if_pos rfl
      rw [h]
      dsimp [j]
      push_cast
      ring
    · intro k _ hne
      exact if_neg (fun eq => hne (Fin.ext eq))
    · simp
  · have hz : ∀ j, (column N x).f j i = 0 := fun j => if_neg (by omega)
    have en : (N : ℝ) = i.val + 1 := by exact_mod_cast (show N = i.val + 1 by omega)
    simp only [hz, sum_const_zero]
    linarith

lemma column_valid {x : ℝ} (hb : (N : ℝ) * (x - 1/2) + 1/2 ≤ 0) :
    (column N x).Good := by
  have load : ∀ i : Fin N, (column N x).load i = (N : ℝ) - i.val := by
    intro i
    unfold Layout.load
    rw [column_up]
    ring
  have mom : ∀ i : Fin N, (column N x).torque i =
      (column N x).x i + ((N : ℝ) - i.val - 1) * (x - 1/2) := by
    intro i
    unfold torque
    rw [← column_up x, sum_mul]
    rfl
  constructor
  · intro i j ne _ he
    exact (ne (Fin.ext (Nat.succ.inj he))).elim
  · intro i j
    simp only [column]
    split
    · exact sub_nonneg.mpr (Nat.cast_le.mpr i.isLt.le)
    · exact le_rfl
  · intro i j hn
    have e : i.val = j.val + 1 := by
      by_contra ht
      exact hn (if_neg ht)
    simp only [column, Set.mem_Icc]
    split_ifs <;> refine ⟨by omega, by omega, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · intro i hi
    have e : i.val = 0 := Nat.succ.inj hi
    rw [mom]
    simp only [column, e, Nat.cast_zero, if_true]
    linarith
  · intro i hi
    rw [load, column_down x i (Nat.lt_of_succ_lt_succ hi)]
  · intro i hi
    have hp : 0 < i.val := Nat.lt_of_succ_lt_succ hi
    rw [mom]
    change ∑ j, (column N x).f i j * (x - 1/2) = _
    rw [← sum_mul, column_down x i hp]
    simp only [column, if_neg hp.ne']
    ring

lemma column_reach (hN : 0 < N) {x : ℝ} (hb : (N : ℝ) * (x - 1/2) + 1/2 ≤ 0) :
    ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ x + 1/2 ≤ overhang hN t := by
  let b : Fin N := ⟨0,hN⟩
  refine ⟨(column N x).stack, (column_valid hb).balanced (fun i => Nat.succ_pos _),
    ⟨b, rfl, fun i e => Fin.ext (Nat.succ.inj e)⟩, ?_⟩
  have he : (column N x).stack.x b = x := by simp [stack, column, b]
  exact le_trans (le_of_eq (congrArg (fun y : ℝ => y + 1/2) he.symm)) <| le_sup' (fun i => (column N x).stack.x i + 1 / 2) (mem_univ b)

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

lemma Good.sum_torque (h : a.Good) (k : ℕ) :
    ∑ i, (if a.level i = k + 2 then a.torque i else 0) =
      ∑ j, (if a.level j = k + 1 then a.torque j - a.x j else 0) := by
  calc
    _ = ∑ i, ∑ j, (if a.level j = k + 1 then a.f i j * a.p i j else 0) := by
      apply sum_congr rfl
      intro i _
      split
      next hi =>
        rw [← h.mom i (by omega)]
        apply sum_congr rfl
        intro j _
        by_cases nz : a.f i j = 0
        · simp [nz]
        have he := (h.edge i j nz).2.1
        exact (if_pos (show a.level j = k+1 by omega)).symm
      next hi =>
        symm
        apply sum_eq_zero
        intro j _
        split
        next hj =>
          have hz : a.f i j = 0 := by
            by_contra hn
            have he := (h.edge i j hn).2.1
            omega
          simp [hz]
        next => rfl
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      by_cases hj : a.level j = k + 1 <;> simp [hj, torque]

lemma Good.left_contact (h : a.Good) (hb : a.level b = 1)
    (hr : ∀ j, a.level j = 1 → a.x j ≤ a.x b)
    (hj : a.level j = 1) (hj' : j ≠ b) : a.x j + 1/2 ≤ 0 := by
  have he := h.sep j b hj' (by omega) (by omega)
  rw [abs_of_nonpos (sub_nonpos.mpr (hr j hj))] at he
  have hp := (h.pivot_mem b).1.trans
    (div_nonpos_of_nonpos_of_nonneg (h.floor b hb) (h.pos b).le)
  linarith

lemma Good.joint (h : a.Good) (hb : a.level b = 1)
    (hr : ∀ j, a.level j = 1 → a.x j ≤ a.x b) :
    a.x b + ∑ i, (if a.level i = 2 then a.torque i else 0) ≤ 0 := by
  rw [h.sum_torque 0]
  have aux : ∀ j, (if a.level j = 1 then a.torque j - a.x j else 0) ≤
      if j = b then -a.x b else 0 := by
    intro j
    by_cases hj : j = b
    · subst j
      simp only [hb, if_true]
      linarith [h.floor b hb]
    rw [if_neg hj]
    split
    next hjl =>
      unfold torque
      rw [add_sub_cancel_left]
      apply sum_nonpos
      intro i _
      by_cases nz : a.f i j = 0
      · simp [nz]
      exact mul_nonpos_of_nonneg_of_nonpos (h.nn i j)
        ((h.edge i j nz).2.2.2.2.trans (h.left_contact hb hr hjl hj))
    next => exact le_rfl
  have he := sum_le_sum (s := univ) (fun j _ => aux j)
  simp only [sum_ite_eq', mem_univ, if_true] at he
  exact (add_le_add le_rfl he).trans (add_neg_cancel (a.x b)).le

end BlockStack.Layout

namespace BlockStack.Layout

variable {N : ℕ} (a : Layout N) (b : Fin N) (x : ℝ)

/-- Route the load of every second layer block through its own pivot to block b.
All other bottom blocks become available. -/
noncomputable def merge : Layout N where
  x i := if i = b then x else a.x i
  level i := if i = b then 1 else if 1 < a.level i then a.level i else 0
  f i j := if a.level i = 2 then (if j = b then a.load i else 0) else a.f i j
  p i j := if a.level i = 2 then a.pivot i else a.p i j

variable {a : Layout N} {i j b : Fin N} {x : ℝ}

lemma merge_root (a : Layout N) (b : Fin N) (x : ℝ) (i : Fin N) :
    (a.merge b x).level i = 1 ↔ i = b := by
  simp only [merge]
  split_ifs <;> simp_all
  omega

lemma above (hb : a.level b = 1) (hi : 1 < a.level i) :
    (a.merge b x).level i = a.level i ∧ (a.merge b x).x i = a.x i := by
  have ne : i ≠ b := by intro e; subst i; omega
  simp [merge, ne, hi]

lemma merge_high (hi : 1 < (a.merge b x).level i) : 1 < a.level i := by
  simp only [merge] at hi
  split_ifs at hi <;> omega

lemma Good.merge_same (h : a.Good) (hb : a.level b = 1) (hi : 1 < a.level i) :
    (a.merge b x).load i = a.load i ∧ (a.merge b x).torque i = a.torque i := by
  have ne : i ≠ b := by intro e; subst i; omega
  have vanish : ∀ k, a.level k = 2 → a.f k i = 0 := by
    intro k hk
    by_contra hn
    have := (h.edge k i hn).2.1
    omega
  unfold load torque
  rw [(above hb hi).2]
  constructor <;> apply congrArg (_ + ·) <;> apply sum_congr rfl <;> intro k hk <;>
    by_cases htwo : a.level k = 2
  · simp [merge, htwo, ne, vanish k htwo]
  · simp [merge, htwo]
  · simp [merge, htwo, ne, vanish k htwo]
  · simp [merge, htwo]

lemma Good.merge_good (h : a.Good) (hb : a.level b = 1)
    (win : ∀ i, a.level i = 2 → a.pivot i ∈ Set.Icc (x - 1/2) (x + 1/2))
    (ok : x + ∑ i, (if a.level i = 2 then a.torque i else 0) ≤ 0) :
    (a.merge b x).Good := by
  constructor
  · intro i j ne hp eq
    have hi : 1 < (a.merge b x).level i := by
      by_contra hn
      have ei := (merge_root a b x i).mp (by omega)
      have ej := (merge_root a b x j).mp (by omega)
      exact ne (ei.trans ej.symm)
    have hia := merge_high hi
    have hja := merge_high (show 1 < (a.merge b x).level j from eq ▸ hi)
    rw [(above hb hia).1, (above hb hja).1] at eq
    rw [(above hb hia).2, (above hb hja).2]
    exact h.sep i j ne (by omega) eq
  · intro i j
    simp only [merge]
    split_ifs
    · exact (h.pos i).le
    · exact le_rfl
    · exact h.nn i j
  · intro i j hn
    by_cases hi : a.level i = 2
    · have e : j = b := by
        by_contra ne
        simp [merge, hi, ne] at hn
      subst j
      have top := above (x := x) hb (show 1 < a.level i by omega)
      rw [top.1, top.2, hi, (merge_root a b x b).mpr rfl]
      have hp : (a.merge b x).p i b = a.pivot i := if_pos hi
      have bx : (a.merge b x).x b = x := by simp [merge]
      rw [hp, bx]
      exact ⟨by decide, rfl, h.pivot_mem i, win i hi⟩
    · have nz : a.f i j ≠ 0 := by simpa only [merge, if_neg hi] using hn
      obtain ⟨hj, he, pm⟩ := h.edge i j nz
      have top := above (x := x) hb (show 1 < a.level i by omega)
      have low := above (x := x) hb (show 1 < a.level j by omega)
      rw [top.1, top.2, low.1, low.2]
      have hp : (a.merge b x).p i j = a.p i j := if_neg hi
      rw [hp]
      exact ⟨hj,he,pm⟩
  · intro j he
    have e := (merge_root a b x j).mp he
    subst j
    have eq : (a.merge b x).torque b = x +
        ∑ i, (if a.level i = 2 then a.torque i else 0) := by
      unfold torque
      rw [show (a.merge b x).x b = x by simp [merge]]
      apply congrArg (x + ·)
      apply sum_congr rfl
      intro i _
      by_cases hi : a.level i = 2
      · simp only [merge, if_pos hi, if_true]
        exact mul_div_cancel₀ _ (h.pos i).ne'
      · have hz : a.f i b = 0 := by
          by_contra hn
          have := (h.edge i b hn).2.1
          omega
        simp [merge, hi, hz]
    exact eq.le.trans ok
  · intro i hi
    have hip := merge_high hi
    rw [(h.merge_same hb hip).1]
    by_cases he : a.level i = 2
    · simp [merge, he]
    · simpa only [merge, if_neg he] using h.wt i hip
  · intro i hi
    have hip := merge_high hi
    rw [(h.merge_same hb hip).2]
    by_cases he : a.level i = 2
    · simp only [merge, if_pos he]
      rw [← sum_mul]
      simp only [sum_ite_eq', mem_univ, if_true, pivot]
      exact mul_div_cancel₀ _ (h.pos i).ne'
    · simpa only [merge, if_neg he] using h.mom i hip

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

/-- The centres of pressure in level two occupy at most a unit of length. -/
def Narrow (a : Layout N) : Prop :=
  ∀ i j, a.level i = 2 → a.level j = 2 → a.pivot i ≤ a.pivot j + 1

lemma Good.narrow (h : a.Good) (hN : 0 < N) (w : a.Narrow)
    (hi : 0 < a.level i) : Wins hN (a.x i) := by
  by_cases bot : a.level i = 1
  · exact column_reach hN (h.base_bound bot)
  have ht : 1 < a.level i := by omega
  obtain ⟨b,hb,hr⟩ := h.base_right hi
  obtain ⟨k,hk⟩ := h.level_range i 1 ht
  let S := univ.filter fun k => a.level k = 2
  obtain ⟨m,hm,hmax⟩ := exists_max_image S a.pivot ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  have em : a.level m = 2 := (mem_filter.mp hm).2
  let x := a.pivot m - 1/2
  have win : ∀ j, a.level j = 2 → a.pivot j ∈ Set.Icc (x - 1/2) (x + 1/2) := by
    intro j hj
    have le := hmax j (mem_filter.mpr ⟨mem_univ _,hj⟩)
    have ge := w m j em hj
    dsimp [x]
    constructor <;> linarith
  have le : x ≤ a.x b := by
    dsimp [x]
    linarith [h.pivot_two hr em]
  have ok := (add_le_add le le_rfl).trans (h.joint hb hr)
  have g := h.merge_good hb win ok
  have hb' : ∃! j, (a.merge b x).level j = 1 :=
    ⟨b,(merge_root a b x b).mpr rfl,fun j => (merge_root a b x j).mp⟩
  have e := above (x := x) hb ht
  exact (g.wins hN hb' (i := i) (by omega)).mono e.2.ge

lemma Good.one_or_narrow (h : a.Good) (hN : 0 < N) (hi : 0 < a.level i)
    (hn : N ≤ 3) : Wins hN (a.x i) := by
  by_cases e : ∃! j, a.level j = 1
  · exact h.wins hN e hi
  apply h.narrow hN _ hi
  intro j k hj hk
  by_cases same : j = k
  · subst k
    linarith
  obtain ⟨b,hb,_⟩ := h.base_right hi
  have other : ∃ c, a.level c = 1 ∧ c ≠ b := by
    by_contra he
    exact e ⟨b, hb, fun c hc => by_contra fun hc' => he ⟨c,hc,hc'⟩⟩
  obtain ⟨c,hc,hcb⟩ := other
  have sz : ({j,k,c,b} : Finset (Fin N)).card = 4 := by
    have jc : j ≠ c := by intro e; subst j; omega
    have jb : j ≠ b := by intro e; subst j; omega
    have kc : k ≠ c := by intro e; subst k; omega
    have kb : k ≠ b := by intro e; subst k; omega
    simp [same, jc, jb, kc, kb, hcb]
  have bd := card_le_univ ({j,k,c,b} : Finset (Fin N))
  rw [sz, Fintype.card_fin] at bd
  omega

end Layout

lemma by_block (hN : 0 < N)
    (step : ∀ a : Layout N, a.Good → (∀ j, 0 < a.level j) →
      ∀ i, (∀ k, a.x k ≤ a.x i) → Wins hN (a.x i)) : D N hN = D1 N hN := by
  apply compare hN
  intro s hs
  obtain ⟨a, ha, hx, hl⟩ := of_balanced hs
  have full : ∀ j, 0 < a.level j := fun j => by rw [hl]; exact (hs.1.1 j).1
  obtain ⟨i,_,hm⟩ := exists_max_image univ a.x ⟨⟨0,hN⟩,mem_univ _⟩
  obtain ⟨t,ht,bt,le⟩ := step a ha full i (fun k => hm k (mem_univ _))
  refine ⟨t,ht,bt,le_trans ?_ le⟩
  unfold overhang
  apply Finset.sup'_le
  intro j hj
  rw [← hx]
  exact add_le_add (hm j hj) le_rfl

theorem upto_three (hN : 0 < N) (hn : N ≤ 3) : D N hN = D1 N hN :=
  by_block hN (fun _ h full i _ => h.one_or_narrow hN (full i) hn)

end BlockStack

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

lemma Good.load_two (h : a.Good) (hb : a.level b = 1) (hi : a.level i = 2) :
    a.load i ≤ (N : ℝ) - 1 := by
  have aux : ∀ j, a.f i j + (if j = b then (1:ℝ) else 0) ≤
      if a.level j = 1 then a.load j else 0 := by
    intro j
    by_cases e : a.level j = 1
    · rw [if_pos e]
      have le := single_le_sum (f := fun k => a.f k j) (fun k _ => h.nn k j) (mem_univ i)
      unfold load
      split <;> linarith
    have ne : j ≠ b := by intro eq; subst j; contradiction
    have hz : a.f i j = 0 := by
      by_contra hn
      have := (h.edge i j hn).2.1
      omega
    simp [e, ne, hz]
  have e := (sum_le_sum (s := univ) (fun j _ => aux j)).trans h.total_bound
  rw [sum_add_distrib, h.wt i (by omega)] at e
  simpa using (le_sub_iff_add_le.mpr e)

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

lemma Good.rightmost (h : a.Good) (hb : a.level b = 1)
    (hr : ∀ j, a.level j = 1 → a.x j ≤ a.x b) (hi : a.level i = 2) :
    a.load i * (a.pivot i - (a.x b - 1/2)) ≤
      ∑ k, a.f k b * (a.p k b - (a.x b - 1/2)) := by
  let z := a.x b - 1/2
  rw [← h.relative (i := i) (by omega) z]
  calc
    _ ≤ ∑ j, (if j = b then a.f i b * (a.p i b - z) else 0) := by
      apply sum_le_sum
      intro j _
      by_cases e : j = b
      · subst j; simp
      rw [if_neg e]
      by_cases nz : a.f i j = 0
      · simp [nz]
      obtain ⟨_, he, _, _, hp⟩ := h.edge i j nz
      have hj : a.level j = 1 := by omega
      have sep := h.sep j b e (by omega) (by omega)
      rw [abs_of_nonpos (sub_nonpos.mpr (hr j hj))] at sep
      exact mul_nonpos_of_nonneg_of_nonpos (h.nn i j) (by dsimp [z]; linarith)
    _ = a.f i b * (a.p i b - z) := by simp
    _ ≤ _ := by
      apply single_le_sum (f := fun k => a.f k b * (a.p k b - z)) _ (mem_univ i)
      intro k _
      by_cases nz : a.f k b = 0
      · simp [nz]
      exact mul_nonneg (h.nn k b) (sub_nonneg.mpr (h.edge k b nz).2.2.2.1)

lemma Good.pressure (h : a.Good) (hb : a.level b = 1)
    (hr : ∀ j, a.level j = 1 → a.x j ≤ a.x b) (hi : a.level i = 2)
    {m : ℝ} (hm : 0 < m) (hm₁ : a.load b ≤ m) (hm₂ : a.load i ≤ m) :
    a.pivot i ≤ 1 - (a.load i + 1/2)/m := by
  have e := h.rightmost hb hr hi
  rw [Good.input_relative] at e
  have h0 := (h.pivot_mem b).1.trans
    (div_nonpos_of_nonpos_of_nonneg (h.floor b hb) (h.pos b).le)
  have e1 := mul_le_mul_of_nonpos_right hm₁ h0
  have e2 := mul_le_mul_of_nonneg_left (h.pivot_two hr hi) (sub_nonneg.mpr hm₂)
  rw [le_sub_comm, div_le_iff₀ hm]
  linarith [h.floor b hb]

lemma Good.second_bound (h : a.Good) (hb : a.level b = 1)
    (hr : ∀ j, a.level j = 1 → a.x j ≤ a.x b) (hi : a.level i = 2)
    {m : ℝ} (hm : 0 < m) (hm₁ : a.load b ≤ m) (hm₂ : a.load i ≤ m) :
    a.x i + 1/2 ≤ 2 - (a.load i + 1/2)/m - 1/(2*a.load i) := by
  linarith [h.lowpoint i,h.pressure hb hr hi hm hm₁ hm₂]

end BlockStack.Layout

namespace BlockStack

/-- Four blocks with n more above the bridge. The second layer transmits
w and u respectively to the right and left corners of the base. -/
structure Beam (n : ℕ) where
  w : ℝ
  u : ℝ
  r : ℝ
  t : ℝ
  d : ℝ
  y : ℝ
  size : w + u = (n : ℝ) + 3
  hW : 1 ≤ w
  hU : 1 ≤ u
  ht : t ≤ 1/2
  hd : 0 ≤ d
  hdt : d ≤ t
  ab : (u-1)*d+t ≤ 1/2
  db : u*d ≤ 1/2
  right : t*w = 1/2
  base : r*((n : ℝ)+4) = u + 1/2
  lo : r-1-t ≤ y
  hi : y ≤ r-t
  mid : (r-1/2-t)+(n : ℝ)*y = (w-1)*(r-t)+(u-1)*(r-1-d)

namespace Beam

noncomputable def four : Beam 0 where
  w := 3/2
  u := 3/2
  r := 1/2
  t := 1/3
  d := 1/3
  y := 0
  size := by norm_num
  hW := by norm_num
  hU := by norm_num
  ht := by norm_num
  hd := by norm_num
  hdt := by norm_num
  ab := by norm_num
  db := by norm_num
  right := by norm_num
  base := by norm_num
  lo := by norm_num
  hi := by norm_num
  mid := by norm_num

lemma choose_load {m w : ℝ} (hm : 5 ≤ m) (hw : 0 < w) :
    ∃ t : ℝ, 3/2 ≤ t ∧ t ≤ m-3 ∧ (t+1/2)/m + 1/(2*t) ≤ (w+1/2)/m + 1/(2*w) := by
  have cmp : ∀ t : ℝ, 0 < t → 0 ≤ (w-t)*(2*w*t-m) →
      (t+1/2)/m + 1/(2*t) ≤ (w+1/2)/m + 1/(2*w) := by
    intro t ht hs
    have mp : 0 < m := by linarith
    field_simp
    linarith
  by_cases lo : w < 3/2
  · refine ⟨3/2, le_rfl, by linarith, cmp _ (by norm_num) ?_⟩
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  by_cases hi : m-3 < w
  · refine ⟨m-3, by linarith, le_rfl, cmp _ (by linarith) ?_⟩
    have he := mul_le_mul_of_nonneg_left (show 2 ≤ m-3 by linarith)
      (show 0 ≤ 2*w by linarith)
    exact mul_nonneg (by linarith) (by linarith)
  exact ⟨w, by linarith, by linarith, le_rfl⟩

lemma make {n : ℕ} (hn : 0 < n) {w : ℝ} (hw : 3/2 ≤ w) (hu : w ≤ (n : ℝ)+1) :
    ∃ b : Beam n, b.r + 1 - b.t = 2 - (w+1/2)/((n : ℝ)+4) - 1/(2*w) := by
  let m := (n : ℝ)
  let t := 1/(2*w)
  let u := m+3-w
  let r := 1-(w+1/2)/(m+4)
  have he : 0 < m := Nat.cast_pos.mpr hn
  have hp : 0 < w := by linarith
  have up : 2 ≤ u := by unfold u m; linarith
  have tp : 0 ≤ t := div_nonneg zero_le_one (by linarith)
  have th : t ≤ 1/2 := by
    unfold t
    rw [div_le_iff₀ (by linarith : 0 < 2*w)]
    linarith
  have tw : t*w = 1/2 := by
    unfold t
    field_simp
  have mass : w + u = m+3 := by unfold u; ring
  have floor : r*(m+4) = u+1/2 := by
    dsimp [r, u]
    have hm : 0 < m+4 := by linarith
    field_simp
    ring
  let q := (u-1)*(1-t)-1/2
  have ql : 0 ≤ q := by
    have hg := mul_le_mul (show 1 ≤ u-1 by linarith) (show 1/2 ≤ 1-t by linarith)
      (show 0 ≤ (1:ℝ)/2 by linarith) (show 0 ≤ u-1 by linarith)
    dsimp [q]
    linarith
  have qh : q ≤ m := by
    have hg := mul_le_mul_of_nonneg_left (show 1-t ≤ 1 by linarith) (show 0 ≤ u-1 by linarith)
    dsimp [q]
    linarith
  let y := r-t-q/m
  have yl : r-1-t ≤ y := by
    have h := (div_le_iff₀ he).mpr (show q ≤ 1*m by simpa using qh)
    dsimp [y]
    linarith
  have yh : y ≤ r-t := sub_le_self _ (div_nonneg ql he.le)
  have mid : (r-1/2-t)+m*y = (w-1)*(r-t)+(u-1)*(r-1-0) := by
    dsimp only [y]
    rw [mul_sub m, mul_div_cancel₀ _ he.ne']
    dsimp only [q, u]
    ring
  let b : Beam n := ⟨w, u, r, t, 0, y, mass, by linarith, by linarith,
    th, le_rfl, tp, by simpa using th, by norm_num, tw, floor, yl, yh, mid⟩
  refine ⟨b, ?_⟩
  change r + 1 - t = _
  dsimp only [r, t, m]
  ring

end Beam
end BlockStack

namespace BlockStack.Beam

variable {n : ℕ} (b : Beam n)

noncomputable def xpos (i : ℕ) : ℝ :=
  if i = 0 then b.r - 1/2
  else if i = 1 then b.r + 1/2 - b.t
  else if i = 2 then b.r - 1 + (b.u-1)*b.d
  else if i = 3 then b.r - 1/2 - b.t
  else b.y

def row (i : ℕ) : ℕ := if i < 2 then i+1 else i

noncomputable def loadAt (g : ℝ → ℝ) (i j : ℕ) : ℝ :=
  if j = 0 then (if i = 1 then b.w*g b.r else 0) +
    (if i = 2 then b.u*g (b.r-1) else 0)
  else if j = 1 then (if i = 3 then (b.w-1)*g (b.r-b.t) else 0)
  else if j = 2 then (if i = 3 then (b.u-1)*g (b.r-1-b.d) else 0)
  else (if i = j+1 then (((n+4:ℕ) : ℝ)-i)*g b.y else 0)

noncomputable def point (i j : ℕ) : ℝ :=
  if j = 0 then (if i = 1 then b.r else b.r-1)
  else if j = 1 then b.r-b.t
  else if j = 2 then b.r-1-b.d
  else b.y

noncomputable def layout : Layout (n+4) where
  x i := b.xpos i.val
  level i := row i.val
  f i j := b.loadAt (fun _ => 1) i.val j.val
  p i j := b.point i.val j.val

lemma loadAt_id (i j : ℕ) :
    b.loadAt id i j = b.loadAt (fun _ => 1) i j * b.point i j := by
  simp only [loadAt, point, id_eq, mul_one]
  split_ifs <;> first | omega | ring

lemma sum_val (k : ℕ) (hk : k < n+4) (q : ℝ) :
    ∑ i : Fin (n+4), (if i.val = k then q else 0) = q := by
  rw [sum_eq_single (⟨k,hk⟩ : Fin (n+4))]
  · simp
  · intro j _ ne
    exact if_neg (fun e => ne (Fin.ext e))
  · simp

lemma incoming (g : ℝ → ℝ) (j : Fin (n+4)) :
    ∑ i : Fin (n+4), b.loadAt g i.val j.val =
      if j.val = 0 then b.w*g b.r + b.u*g (b.r-1)
      else if j.val = 1 then (b.w-1)*g (b.r-b.t)
      else if j.val = 2 then (b.u-1)*g (b.r-1-b.d)
      else (((n+4:ℕ) : ℝ)-j.val-1)*g b.y := by
  by_cases e0 : j.val = 0
  · simp only [loadAt, if_pos e0, sum_add_distrib, sum_val 1 (n := n) (by omega),
      sum_val 2 (n := n) (by omega)]
  by_cases e1 : j.val = 1
  · simp only [loadAt, if_neg e0, if_pos e1, sum_val 3 (n := n) (by omega)]
  by_cases e2 : j.val = 2
  · simp only [loadAt, if_neg e0, if_neg e1, if_pos e2, sum_val 3 (n := n) (by omega)]
  simp only [loadAt, if_neg e0, if_neg e1, if_neg e2]
  rw [← Layout.column_up b.y j, sum_mul]
  apply sum_congr rfl
  intro i _
  simp only [Layout.column]
  split <;> simp

lemma outgoing (g : ℝ → ℝ) (i : Fin (n+4)) (hi : 0 < i.val) :
    ∑ j : Fin (n+4), b.loadAt g i.val j.val =
      if i.val = 1 then b.w*g b.r
      else if i.val = 2 then b.u*g (b.r-1)
      else if i.val = 3 then (b.w-1)*g (b.r-b.t) + (b.u-1)*g (b.r-1-b.d)
      else (((n+4:ℕ) : ℝ)-i.val)*g b.y := by
  by_cases e1 : i.val = 1
  · rw [if_pos e1, ← sum_val 0 (n := n) (by omega) (b.w*g b.r)]
    apply sum_congr rfl
    intro j _
    simp only [loadAt]
    split_ifs <;> first | omega | ring
  by_cases e2 : i.val = 2
  · rw [if_neg e1, if_pos e2, ← sum_val 0 (n := n) (by omega) (b.u*g (b.r-1))]
    apply sum_congr rfl
    intro j _
    simp only [loadAt]
    split_ifs <;> first | omega | ring
  by_cases e3 : i.val = 3
  · rw [if_neg e1, if_neg e2, if_pos e3, ← sum_val 1 (n := n) (by omega) ((b.w-1)*_),
      ← sum_val 2 (n := n) (by omega) ((b.u-1)*_), ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    simp only [loadAt]
    split_ifs <;> first | omega | ring
  rw [if_neg e1, if_neg e2, if_neg e3, ← Layout.column_down b.y i hi, sum_mul]
  apply sum_congr rfl
  intro j _
  simp only [loadAt, Layout.column]
  split_ifs <;> first | omega | ring

lemma in_wt (i : Fin (n+4)) :
    b.layout.load i = 1 + (if i.val = 0 then b.w+b.u
      else if i.val = 1 then b.w-1
      else if i.val = 2 then b.u-1
      else ((n+4:ℕ) : ℝ)-i.val-1) := by
  unfold Layout.load
  simpa only [layout, mul_one] using
    congrArg (fun z : ℝ => 1+z) (b.incoming (fun _ => 1) i)

lemma in_mom (i : Fin (n+4)) :
    b.layout.torque i = b.xpos i.val + (if i.val = 0 then b.w*b.r + b.u*(b.r-1)
      else if i.val = 1 then (b.w-1)*(b.r-b.t)
      else if i.val = 2 then (b.u-1)*(b.r-1-b.d)
      else (((n+4:ℕ) : ℝ)-i.val-1)*b.y) := by
  unfold Layout.torque
  simpa only [layout, ← loadAt_id, id_eq] using
    congrArg (fun z : ℝ => b.xpos i.val + z) (b.incoming id i)

lemma wt (i : Fin (n+4)) (hi : 1 < b.layout.level i) :
    ∑ j, b.layout.f i j = b.layout.load i := by
  have hp : 0 < i.val := by simp only [layout, row] at hi; split at hi <;> omega
  rw [b.in_wt, show (∑ j, b.layout.f i j) =
    ∑ j : Fin (n+4), b.loadAt (fun _ => 1) i.val j.val from rfl, b.outgoing _ i hp]
  simp only [mul_one, if_neg hp.ne']
  split_ifs
  · ring
  · ring
  · rename_i h
    rw [h]
    push_cast
    linarith [b.size]
  · ring

lemma moment (i : Fin (n+4)) (hi : 1 < b.layout.level i) :
    ∑ j, b.layout.f i j * b.layout.p i j = b.layout.torque i := by
  have hp : 0 < i.val := by simp only [layout, row] at hi; split at hi <;> omega
  rw [b.in_mom]
  simp only [layout, ← loadAt_id, b.outgoing id i hp, id_eq, xpos, if_neg hp.ne']
  split_ifs
  · linarith [b.right]
  · ring
  · rename_i h
    rw [h]
    push_cast
    linarith [b.mid]
  · ring

end BlockStack.Beam

namespace BlockStack.Beam

variable {n : ℕ} (b : Beam n)

lemma sep (i j : Fin (n+4)) (ne : i ≠ j) (eq : b.layout.level i = b.layout.level j) :
    1 ≤ |b.layout.x i - b.layout.x j| := by
  have ha : i.val = 1 ∧ j.val = 2 ∨ i.val = 2 ∧ j.val = 1 := by
    have := mt Fin.ext ne
    simp only [layout, row] at eq
    split_ifs at eq <;> omega
  rcases ha with ⟨ei,ej⟩ | ⟨ei,ej⟩
  · simp only [layout, ei, ej]
    norm_num [xpos]
    exact le_trans (by linarith [b.ab]) (le_abs_self _)
  · rw [abs_sub_comm]
    simp only [layout, ei, ej]
    norm_num [xpos]
    exact le_trans (by linarith [b.ab]) (le_abs_self _)

lemma nonneg (i j : Fin (n+4)) : 0 ≤ b.layout.f i j := by
  have h := Nat.cast_le (α := ℝ) |>.mpr i.isLt.le
  simp only [layout, loadAt, mul_one]
  split_ifs <;> linarith [b.hW,b.hU]

lemma contacts (i j : Fin (n+4)) (h : b.layout.f i j ≠ 0) :
    0 < b.layout.level j ∧ b.layout.level i = b.layout.level j + 1 ∧
    b.layout.p i j ∈ Set.Icc (b.layout.x i - 1/2) (b.layout.x i + 1/2) ∧
    b.layout.p i j ∈ Set.Icc (b.layout.x j - 1/2) (b.layout.x j + 1/2) := by
  have cases : (i.val = 1 ∧ j.val = 0) ∨ (i.val = 2 ∧ j.val = 0) ∨
      (i.val = 3 ∧ j.val = 1) ∨ (i.val = 3 ∧ j.val = 2) ∨
      (3 ≤ j.val ∧ i.val = j.val + 1) := by
    simp only [layout, loadAt, mul_one] at h
    split_ifs at h <;> first | omega | exact (h (by ring)).elim
  have tp := b.hd.trans b.hdt
  have ud := mul_nonneg (sub_nonneg.mpr b.hU) b.hd
  rcases cases with ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hj,hi⟩
  · simp only [layout, hi, hj, Set.mem_Icc]
    refine ⟨by decide, rfl, ⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [point, xpos] <;>
      linarith [b.hd,b.hdt,b.ht,b.db,b.ab]
  · simp only [layout, hi, hj, Set.mem_Icc]
    refine ⟨by decide, rfl, ⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [point, xpos] <;>
      linarith [b.hd,b.hdt,b.ht,b.db,b.ab]
  · simp only [layout, hi, hj, Set.mem_Icc]
    refine ⟨by decide, rfl, ⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [point, xpos] <;>
      linarith [b.hd,b.hdt,b.ht,b.db,b.ab]
  · simp only [layout, hi, hj, Set.mem_Icc]
    refine ⟨by decide, rfl, ⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [point, xpos] <;>
      linarith [b.hd,b.hdt,b.ht,b.db,b.ab]
  · have hi0 : i.val ≠ 0 := by omega
    have hi1 : i.val ≠ 1 := by omega
    have hi2 : i.val ≠ 2 := by omega
    have hi3 : i.val ≠ 3 := by omega
    have hj0 : j.val ≠ 0 := by omega
    have hj1 : j.val ≠ 1 := by omega
    have hj2 : j.val ≠ 2 := by omega
    simp only [layout, row, point, xpos, Set.mem_Icc, if_neg hi0, if_neg hi1, if_neg hi2,
      if_neg hi3, if_neg hj0, if_neg hj1, if_neg hj2, if_neg (show ¬i.val < 2 by omega),
      if_neg (show ¬j.val < 2 by omega)]
    refine ⟨by omega, hi, ⟨by linarith, by linarith⟩, ?_⟩
    split <;> constructor <;> linarith [b.lo,b.hi]

lemma good : b.layout.Good := by
  refine ⟨fun i j ne _ => b.sep i j ne, b.nonneg, b.contacts, ?_, b.wt, b.moment⟩
  intro i hi
  have he : i.val = 0 := by
    simp only [layout, row] at hi
    split at hi <;> omega
  rw [b.in_mom]
  simp only [xpos, he, if_true]
  have hs := congrArg (fun w : ℝ => b.r*w) b.size
  linarith [b.base]

lemma win (h : 0 < n+4) : Wins h (b.r + 1/2 - b.t) := by
  let i : Fin (n+4) := ⟨1,by omega⟩
  have e : b.layout.x i = b.r + 1/2 - b.t := by simp [layout, i, xpos]
  rw [← e]
  apply b.good.wins h
  · refine ⟨⟨0,by omega⟩, rfl, ?_⟩
    intro k hk
    simp only [layout, row] at hk
    apply Fin.ext
    dsimp
    split at hk <;> omega
  · exact Nat.succ_pos 1

end BlockStack.Beam

namespace BlockStack

variable {N : ℕ}

lemma beam_bound (hN : 0 < N) (hn : 5 ≤ N) {w x : ℝ} (hw : 0 < w)
    (hx : x + 1/2 ≤ 2 - (w + 1/2)/(N : ℝ) - 1/(2*w)) : Wins hN x := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n+4 := ⟨N-4,by omega⟩
  have hn' : 5 ≤ ((n+4 : ℕ) : ℝ) := by exact_mod_cast hn
  obtain ⟨t,ht,hu,he⟩ := Beam.choose_load hn' hw
  push_cast at hu he hx
  obtain ⟨b,hb⟩ := Beam.make (n := n) (by omega) ht (by linarith)
  exact (b.win hN).mono (by linarith)

lemma beam_four (hN : 0 < 4) {w x : ℝ} (hw : 0 < w)
    (hx : x + 1/2 ≤ 2 - (w + 1/2)/3 - 1/(2*w)) : Wins hN x := by
  have h : 2 - (w + 1/2)/3 - 7/6 ≤ 1/(2*w) := by
    apply (le_div_iff₀ (by linarith : 0 < 2*w)).mpr
    linarith [sq_nonneg (w-1)]
  apply (Beam.four.win hN).mono
  change x ≤ 1/2+1/2-1/3
  linarith

namespace Layout

variable {a : Layout N} {i j b : Fin N}

lemma Good.second (h : a.Good) (hN : 0 < N) (hi : a.level i = 2) :
    Wins hN (a.x i) := by
  have hp : 0 < a.level i := by omega
  by_cases sm : N ≤ 3
  · exact h.one_or_narrow hN hp sm
  obtain ⟨b,hb,hr⟩ := h.base_right hp
  have lw := h.load_two hb hi
  by_cases big : 5 ≤ N
  · exact beam_bound hN big (h.pos i) (h.second_bound hb hr hi (Nat.cast_pos.mpr hN)
      (h.load_bound hb) (by linarith))
  have he : N = 4 := by omega
  subst N
  by_cases e : ∃! k, a.level k = 1
  · exact h.wins hN e hp
  have other : ∃ k, a.level k = 1 ∧ k ≠ b := by
    by_contra ht
    exact e ⟨b,hb,fun j hj => by_contra fun ne => ht ⟨j,hj,ne⟩⟩
  obtain ⟨j,hj,ne⟩ := other
  have lt := h.other_load hb hj ne
  exact beam_four hN (h.pos i) (h.second_bound hb hr hi (by norm_num : (0:ℝ) < 3)
    (by norm_num at lt; exact lt) (by norm_num at lw; exact lw))

lemma Good.low (h : a.Good) (hN : 0 < N) (hi : 0 < a.level i) (hl : a.level i ≤ 2) :
    Wins hN (a.x i) := by
  by_cases ht : a.level i = 1
  · exact column_reach hN (h.base_bound ht)
  exact h.second hN (by omega)

lemma Good.many (h : a.Good) (hi : 3 ≤ a.level i)
    (ne : ¬ ∃! j, a.level j = 1) (wide : ¬ a.Narrow) : 5 ≤ N := by
  obtain ⟨b,hb,_⟩ := h.base_right (i := i) (by omega)
  have other : ∃ c, a.level c = 1 ∧ c ≠ b := by
    by_contra ht
    exact ne ⟨b,hb,fun j hj => by_contra fun n => ht ⟨j,hj,n⟩⟩
  obtain ⟨c,hc,hcb⟩ := other
  have pair : ∃ j k, a.level j = 2 ∧ a.level k = 2 ∧ j ≠ k := by
    by_contra he
    apply wide
    intro j k hj hk
    have e : j = k := by_contra (fun e => he ⟨j,k,hj,hk,e⟩)
    subst j
    linarith
  obtain ⟨j,k,hj,hk,hjk⟩ := pair
  have sz : ({i,j,k,c,b} : Finset (Fin N)).card = 5 := by
    have ij : i ≠ j := by intro e; subst i; omega
    have ik : i ≠ k := by intro e; subst i; omega
    have ic : i ≠ c := by intro e; subst i; omega
    have ib : i ≠ b := by intro e; subst i; omega
    have jc : j ≠ c := by intro e; subst j; omega
    have jb : j ≠ b := by intro e; subst j; omega
    have kc : k ≠ c := by intro e; subst k; omega
    have kb : k ≠ b := by intro e; subst k; omega
    simp [ij,ik,ic,ib,hjk,jc,jb,kc,kb,hcb]
  have bd := card_le_univ ({i,j,k,c,b} : Finset (Fin N))
  rw [sz,Fintype.card_fin] at bd
  exact bd

end Layout

theorem upto_four (hN : 0 < N) (hn : N ≤ 4) : D N hN = D1 N hN := by
  apply by_block hN
  intro a h full i _
  by_cases lo : a.level i ≤ 2
  · exact h.low hN (full i) lo
  by_cases hb : ∃! j, a.level j = 1
  · exact h.wins hN hb (full i)
  by_cases hw : a.Narrow
  · exact h.narrow hN hw (full i)
  have := h.many (i := i) (by omega) hb hw
  omega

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

lemma Good.slice_bound (h : a.Good) (k : ℕ) (hi : k < a.level i) :
    a.load i ≤ ((univ.filter fun j => k < a.level j).card : ℝ) := by
  have e : a.load i ≤ ((univ.filter fun j => a.level i - 1 < a.level j).card : ℝ) := by
    rw [← h.mass_at]
    have hi' : a.level i = a.level i - 1 + 1 := by omega
    exact (if_pos hi' : (if a.level i = a.level i - 1 + 1 then a.load i else 0) = _).symm.le.trans
      (single_le_sum (f := fun j => if a.level j = a.level i - 1 + 1 then a.load j else 0)
        (fun j _ => by split; exact (h.pos j).le; exact le_rfl) (mem_univ i))
  refine e.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro j hj
  have := (mem_filter.mp hj).2
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

lemma two_pairs (h : a.Good) (hi : 0 < a.level i)
    (ne : ¬ ∃! b, a.level b = 1) (hw : ¬ a.Narrow) :
    ∃ b c j k, a.level b = 1 ∧ a.level c = 1 ∧ b ≠ c ∧
      a.level j = 2 ∧ a.level k = 2 ∧ j ≠ k := by
  obtain ⟨b,hb,_⟩ := h.base_right hi
  have other : ∃ c, a.level c = 1 ∧ c ≠ b := by
    by_contra ht
    exact ne ⟨b,hb,fun j hj => by_contra fun n => ht ⟨j,hj,n⟩⟩
  obtain ⟨c,hc,hcb⟩ := other
  have pair : ∃ j k, a.level j = 2 ∧ a.level k = 2 ∧ j ≠ k := by
    by_contra he
    apply hw
    intro j k hj hk
    have e : j = k := by_contra (fun e => he ⟨j,k,hj,hk,e⟩)
    subst j
    linarith
  obtain ⟨j,k,hj,hk,hjk⟩ := pair
  exact ⟨b,c,j,k,hb,hc,hcb.symm,hj,hk,hjk⟩

lemma Good.above_two (h : a.Good) (hi : 0 < a.level i)
    (ne : ¬ ∃! b, a.level b = 1) (hw : ¬ a.Narrow) :
    (univ.filter fun j => 2 < a.level j).card + 4 ≤ N := by
  obtain ⟨b,c,j,k,hb,hc,hbc,hj,hk,hjk⟩ := two_pairs h hi ne hw
  have sz : ({j,k,b,c} : Finset (Fin N)).card = 4 := by
    have jc : j ≠ c := by intro e; subst j; omega
    have jb : j ≠ b := by intro e; subst j; omega
    have kc : k ≠ c := by intro e; subst k; omega
    have kb : k ≠ b := by intro e; subst k; omega
    simp [hjk, jc, jb, kc, kb, hbc]
  have lb : 4 ≤ (univ.filter fun j => ¬2 < a.level j).card := by
    rw [← sz]
    apply card_le_card
    simp [insert_subset_iff, hb, hc, hj, hk]
  have en := card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) (fun j => 2 < a.level j)
  rw [card_univ, Fintype.card_fin] at en
  omega

lemma Good.high_load (h : a.Good) (hi : 2 < a.level i)
    (ne : ¬ ∃! b, a.level b = 1) (hw : ¬ a.Narrow) :
    a.load i ≤ (N : ℝ) - 4 := by
  have bd := h.above_two (i := i) (by omega) ne hw
  have bd' : ((univ.filter fun j => 2 < a.level j).card : ℝ) + 4 ≤ N := by exact_mod_cast bd
  exact (h.slice_bound _ hi).trans (le_sub_iff_add_le.mpr bd')

lemma Good.high_level (h : a.Good) (hi : 2 < a.level i)
    (ne : ¬ ∃! b, a.level b = 1) (hw : ¬ a.Narrow) :
    a.level i + 2 ≤ N := by
  let S := univ.filter fun j => 2 < a.level j
  have sub : range (a.level i - 2) ⊆ S.image (fun j => a.level j - 3) := by
    intro k hk
    have := mem_range.mp hk
    obtain ⟨j,hj⟩ := h.level_range i (k+2) (by omega)
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,by omega⟩,by omega⟩
  have small : a.level i - 2 ≤ S.card := by
    simpa using (card_le_card sub).trans card_image_le
  have big : S.card + 4 ≤ N := h.above_two (i := i) (by omega) ne hw
  omega

end BlockStack.Layout

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j b : Fin N}

lemma Good.under (h : a.Good) (hi : 1 < a.level i) :
    ∃ b, 0 < a.level b ∧ a.level i = a.level b + 1 ∧
      ∀ j, a.level j = a.level b → a.x j ≤ a.x b := by
  obtain ⟨j,hj⟩ := h.below hi
  have he := (h.edge i j hj).2.1
  let S := univ.filter fun k => a.level i = a.level k + 1
  obtain ⟨b,hb,hr⟩ := exists_max_image S a.x ⟨j,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  have ep : a.level i = a.level b + 1 := (mem_filter.mp hb).2
  exact ⟨b,by omega,ep,fun j e => hr j (mem_filter.mpr ⟨mem_univ _, by omega⟩)⟩

lemma Good.higher (h : a.Good) (hb : 0 < a.level b) (hi : a.level i = a.level b + 1)
    (hr : ∀ j, a.level j = a.level b → a.x j ≤ a.x b) (hx : a.x b < a.x i) :
    a.f i b = a.load i ∧ 1 + a.load i ≤ a.load b := by
  have ft : a.f i b = a.load i := by
    rw [← h.wt i (by omega), sum_eq_single b]
    · intro k _ hne
      by_contra hn
      obtain ⟨_, he, ⟨hp,_⟩, _, hq⟩ := h.edge i k hn
      have hk : a.level k = a.level b := by omega
      have sep := h.sep k b hne (by omega) hk
      rw [abs_of_nonpos (sub_nonpos.mpr (hr k hk))] at sep
      linarith
    · simp
  refine ⟨ft, ?_⟩
  have e := single_le_sum (f := fun k => a.f k b) (fun k _ => h.nn k b) (mem_univ i)
  exact add_le_add le_rfl (ft.symm.le.trans e)

lemma Good.pivot_next (h : a.Good) (hb : 0 < a.level b) (hi : a.level i = a.level b + 1)
    (hr : ∀ j, a.level j = a.level b → a.x j ≤ a.x b) : a.pivot i ≤ a.x b + 1/2 := by
  apply (div_le_iff₀ (h.pos i)).mpr
  rw [← h.wt i (by omega), ← h.mom i (by omega), mul_sum]
  apply sum_le_sum
  intro j _
  by_cases e : a.f i j = 0
  · simp [e]
  obtain ⟨_, eq, _, _, hp⟩ := h.edge i j e
  rw [mul_comm (a.x b + 1/2)]
  exact mul_le_mul_of_nonneg_left (hp.trans (by linarith [hr j (by omega)])) (h.nn i j)

lemma Good.rightmost_next (h : a.Good) (hb : 0 < a.level b)
    (hr : ∀ j, a.level j = a.level b → a.x j ≤ a.x b) (hi : a.level i = a.level b + 1) :
    a.load i * (a.pivot i - (a.x b - 1/2)) ≤
      ∑ k, a.f k b * (a.p k b - (a.x b - 1/2)) := by
  let z := a.x b - 1/2
  rw [← h.relative (i := i) (by omega) z]
  calc
    _ ≤ ∑ j, (if j = b then a.f i b * (a.p i b - z) else 0) := by
      apply sum_le_sum
      intro j _
      by_cases e : j = b
      · subst j; simp
      rw [if_neg e]
      by_cases nz : a.f i j = 0
      · simp [nz]
      obtain ⟨_, he, _, _, hp⟩ := h.edge i j nz
      have hj : a.level j = a.level b := by omega
      have sep := h.sep j b e (by omega) (by omega)
      rw [abs_of_nonpos (sub_nonpos.mpr (hr j hj))] at sep
      exact mul_nonpos_of_nonneg_of_nonpos (h.nn i j) (by dsimp [z]; linarith)
    _ = a.f i b * (a.p i b - z) := by simp
    _ ≤ _ := by
      apply single_le_sum (f := fun k => a.f k b * (a.p k b - z)) _ (mem_univ i)
      intro k _
      by_cases nz : a.f k b = 0
      · simp [nz]
      exact mul_nonneg (h.nn k b) (sub_nonneg.mpr (h.edge k b nz).2.2.2.1)

/-- A pressure bound for any two consecutive layers, including a split
reaction between two supports. -/
lemma Good.next_bound (h : a.Good) (hb : 0 < a.level b)
    (hi : a.level i = a.level b + 1) (hr : ∀ j, a.level j = a.level b → a.x j ≤ a.x b) :
    a.pivot i ≤ a.pivot b + 1 - (min (a.load i) (a.load b) + 1/2)/a.load b := by
  let m := min (a.load i) (a.load b)
  let z := a.x b - 1/2
  have e : m * (a.pivot i - z) ≤ ∑ k, a.f k b * (a.p k b - z) := by
    by_cases hz : 0 ≤ a.pivot i - z
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hz).trans (h.rightmost_next hb hr hi)
    refine (mul_nonpos_of_nonneg_of_nonpos (le_min (h.pos i).le (h.pos b).le)
      (le_of_not_ge hz)).trans (sum_nonneg fun k _ => ?_)
    by_cases hn : a.f k b = 0
    · simp [hn]
    exact mul_nonneg (h.nn k b) (sub_nonneg.mpr (h.edge k b hn).2.2.2.1)
  rw [Good.input_relative, ← h.pivot_mul] at e
  have ep : a.pivot i - z ≤ 1 := by dsimp [z]; linarith [h.pivot_next hb hi hr]
  have e2 := mul_le_mul_of_nonneg_left ep (sub_nonneg.mpr (show m ≤ a.load b from min_le_right _ _))
  rw [le_sub_comm, div_le_iff₀ (h.pos b)]
  change m + 1/2 ≤ _
  dsimp only [z] at e e2
  linarith

lemma Good.step_right (h : a.Good) (hb : 0 < a.level b)
    (hi : a.level i = a.level b + 1) (hr : ∀ j, a.level j = a.level b → a.x j ≤ a.x b)
    (hx : a.x b < a.x i) :
    a.pivot i ≤ a.pivot b + 1 - (a.load i + 1/2)/a.load b := by
  have e := h.next_bound hb hi hr
  rw [min_eq_left (show a.load i ≤ a.load b by linarith [(h.higher hb hi hr hx).2])] at e
  exact e

end BlockStack.Layout

namespace BlockStack

lemma ag3 {x y z t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 < z)
    (h : t^3 ≤ x*y*z) : 3*t ≤ x+y+z := by
  by_contra! hlt
  have p := mul_nonneg (sq_nonneg (x-y)) hz.le
  have q := mul_pos
    (mul_pos (by linarith : 0 < 3*t-z-(x+y)) (by linarith : 0 < 3*t-z+(x+y))) hz
  have r := mul_nonneg (sq_nonneg (z-t)) (by linarith : 0 ≤ 4*t-z)
  linarith

lemma three_ratios {w v : ℝ} (hw : 0 < w) (hv : 0 < v) :
    63/40 ≤ w/5 + (v+1/2)/w + 1/(2*v) := by
  have p : 3*(2/5:ℝ) ≤ (16/125)*w + v/w + 1/(2*v) := by
    refine ag3 (mul_nonneg (by norm_num) hw.le) (div_nonneg hv.le hw.le)
      (div_pos zero_lt_one (by linarith)) ?_
    field_simp
    norm_num
  have q : 3/8 ≤ (9/128)*w + (1/2)/w := by
    field_simp
    linarith [sq_nonneg (3*w-8)]
  rw [add_div v]
  linarith

lemma ratio_four {w : ℝ} (hw : 0 < w) :
    7/5 ≤ w/5 + (2+1/2)/w := by
  field_simp
  linarith [sq_nonneg (2*w-7)]

lemma last_gain {w : ℝ} (hw : 0 < w) :
    7/5 ≤ w/5 + (min 2 w + 1/2)/w := by
  by_cases e : 2 ≤ w
  · rw [min_eq_left e]
    linarith [ratio_four hw]
  rw [min_eq_right (le_of_not_ge e)]
  field_simp
  linarith [sq_nonneg (w-1)]

end BlockStack

namespace BlockStack

variable {N : ℕ}

namespace Layout

variable {a : Layout N} {i j b : Fin N}

lemma Good.multi_pressure (h : a.Good) (hi : a.level i = 2)
    (ne : ¬ ∃! j, a.level j = 1) :
    a.pivot i ≤ 1 - (a.load i + 1/2)/((N:ℝ)-1) := by
  obtain ⟨b,hb,hr⟩ := h.base_right (i := i) (by omega)
  have other : ∃ c, a.level c = 1 ∧ c ≠ b := by
    by_contra ht
    exact ne ⟨b,hb,fun j hj => by_contra fun n => ht ⟨j,hj,n⟩⟩
  obtain ⟨c,hc,hcb⟩ := other
  have hw := h.load_two hb hi
  exact h.pressure hb hr hi ((h.pos i).trans_le hw) (h.other_load hb hc hcb) hw

lemma Good.three_upper (h : a.Good) (hi : a.level i = 3)
    (ne : ¬ ∃! k, a.level k = 1) (hj : a.level j = 2)
    (hr : ∀ k, a.level k = a.level j → a.x k ≤ a.x j) (hx : a.x j < a.x i) :
    a.x i + 1/2 ≤ 3 - (a.load j+1/2)/((N:ℝ)-1) - (a.load i+1/2)/a.load j - 1/(2*a.load i) := by
  have e := h.step_right (i := i) (b := j) (by omega) (by omega) hr hx
  linarith [h.multi_pressure hj ne, h.lowpoint i]

lemma Good.third_small (h : a.Good) (hN : 0 < N) (hn : 5 ≤ N) (hn' : N ≤ 6)
    (ne : ¬ ∃! j, a.level j = 1) (hi : a.level i = 3) : Wins hN (a.x i) := by
  obtain ⟨j,hj,he,hr⟩ := h.under (i := i) (by omega)
  have hj' : a.level j = 2 := by omega
  by_cases hx : a.x i ≤ a.x j
  · exact (h.second hN hj').mono hx
  have hu := h.three_upper hi ne hj' hr (lt_of_not_ge hx)
  have ratios := three_ratios (h.pos j) (h.pos i)
  have w := h.load_one j
  apply beam_bound hN hn (by norm_num : (0:ℝ) < 2)
  have sz : (N:ℝ) = 5 ∨ (N:ℝ) = 6 := by exact_mod_cast (show N = 5 ∨ N = 6 by omega)
  rcases sz with e | e <;> rw [e] at hu ⊢ <;> norm_num at hu ratios ⊢ <;> linarith

lemma Good.fourth_small (h : a.Good) (hN : 0 < N) (hn : N = 6)
    (ne : ¬ ∃! j, a.level j = 1) (hw : ¬ a.Narrow)
    (hi : a.level i = 4) : Wins hN (a.x i) := by
  obtain ⟨j,jp,he,hr⟩ := h.under (i := i) (by omega)
  have hj : a.level j = 3 := by omega
  by_cases hx : a.x i ≤ a.x j
  · exact (h.third_small hN (by omega) (by omega) ne hj).mono hx
  have hi' := lt_of_not_ge hx
  have lm := (h.higher jp he hr hi').2
  have bd := h.high_load (i := j) (by omega) ne hw
  have one := h.load_one i
  have sz : (N:ℝ) = 6 := by exact_mod_cast hn
  have wi : a.load i = 1 := by linarith
  have wj : a.load j = 2 := by linarith
  obtain ⟨k,kp,hj',hr'⟩ := h.under (i := j) (by omega)
  have e3 := h.next_bound kp hj' hr'
  have e2 := h.multi_pressure (i := k) (by omega) ne
  have e4 := h.step_right jp he hr hi'
  have up := h.lowpoint i
  rw [sz] at e2
  rw [wj] at e3
  rw [wi,wj] at e4
  rw [wi] at up
  apply beam_bound hN (by omega) (by norm_num : (0:ℝ) < 2)
  rw [sz]
  norm_num at e2 e4 up ⊢
  linarith [last_gain (h.pos k)]

end Layout

theorem upto_six (hN : 0 < N) (hn : N ≤ 6) : D N hN = D1 N hN := by
  apply by_block hN
  intro a h full i _
  by_cases lo : a.level i ≤ 2
  · exact h.low hN (full i) lo
  by_cases hb : ∃! j, a.level j = 1
  · exact h.wins hN hb (full i)
  by_cases hw : a.Narrow
  · exact h.narrow hN hw (full i)
  have ht := h.high_level (i := i) (by omega) hb hw
  by_cases e : a.level i = 3
  · exact h.third_small hN (by omega) hn hb e
  exact h.fourth_small hN (by omega) hb hw (by omega)

end BlockStack

namespace BlockStack

/-- A common arithmetic-geometric mean bound on three consecutive pressure gains.
Splitting w/m in two gives equality at v = 1/(2s), w = 1/(2s^2). -/
lemma loss3 {s w v m : ℝ} (hs : 0 < s) (hw : 0 < w) (hv : 0 < v) (hm : 0 < m)
    (budget : 2*m*s^3*(1+s) ≤ 1) :
    3*s+2*s^2 ≤ w/m+(v+1/2)/w+1/(2*v) := by
  have p : 3*s ≤ (2*s^3*w)+v/w+1/(2*v) := by
    refine ag3 (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hs.le _)) hw.le)
      (div_nonneg hv.le hw.le) (div_pos zero_lt_one (by linarith)) ?_
    field_simp
    exact le_rfl
  have q : 2*s^2 ≤ 2*s^4*w+(1/2)/w := by
    field_simp
    linarith [sq_nonneg (2*s^2*w-1)]
  have price : 2*s^3*w+2*s^4*w ≤ w/m := by
    rw [le_div_iff₀ hm]
    linarith [mul_le_mul_of_nonneg_right budget hw.le]
  rw [add_div v]
  linarith

lemma loss3_small {w v : ℝ} (hw : 0 < w) (hv : 0 < v) {N : ℕ} (a : 7 ≤ N) (b : N ≤ 11) :
    3 - (w+1/2)/((N:ℝ)-1) - (v+1/2)/w - 1/(2*v) ≤ 13/6-9/(2*(N:ℝ)) := by
  have pick : ∃ s : ℝ, 0 < s ∧ 2*((N:ℝ)-1)*s^3*(1+s) ≤ 1 ∧
      3 - (1/2)/((N:ℝ)-1) - (3*s+2*s^2) ≤ 13/6-9/(2*(N:ℝ)) := by
    have e : N = 7 ∨ N = 8 ∨ N = 9 ∨ N = 10 ∨ N = 11 := by omega
    rcases e with rfl | rfl | rfl | rfl | rfl
    · exact ⟨38/100,by norm_num,by norm_num,by norm_num⟩
    · exact ⟨37/100,by norm_num,by norm_num,by norm_num⟩
    · exact ⟨35/100,by norm_num,by norm_num,by norm_num⟩
    · exact ⟨34/100,by norm_num,by norm_num,by norm_num⟩
    · exact ⟨33/100,by norm_num,by norm_num,by norm_num⟩
  have hn : (7:ℝ) ≤ N := by exact_mod_cast a
  obtain ⟨s,hs,e,hg⟩ := pick
  have h := loss3 hs hw hv (by linarith : 0 < (N:ℝ)-1) e
  rw [add_div w]
  linarith

end BlockStack

namespace BlockStack

lemma quartic {m : ℝ} (hm : 12 ≤ m) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1/3 ∧ 2*m*s^3*(1+s) = 1 := by
  let f : ℝ → ℝ := fun s => 2*m*s^3*(1+s)
  have hc : Continuous f := by unfold f; continuity
  have he : (1:ℝ) ∈ Set.Icc (f 0) (f (1/3)) := by
    constructor
    · norm_num [f]
    · unfold f
      linarith
  obtain ⟨s,⟨hs,ht⟩,e⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/3)
    hc.continuousOn he
  refine ⟨s,lt_of_le_of_ne hs ?_,ht,e⟩
  intro z
  subst s
  norm_num [f] at e

/-- Heights 1 to 5 contain nine blocks. The last n lie in a vertical tower.
The variables r, s and t specify the three successive pressure displacements. -/
structure Sizing (n : ℕ) where
  s : ℝ
  t : ℝ
  v : ℝ
  w : ℝ
  u : ℝ
  r : ℝ
  budget : 2*((n:ℝ)+9)*s^3*(1+s) = 1
  ts : t = s+s^2
  vs : v*s = 1/2
  ws : w*s = v
  wt : w*t = v+1/2
  size : u+w = (n:ℝ)+8
  price : w = ((n:ℝ)+9)*t
  base : r*((n:ℝ)+9) = u+1/2
  s0 : 0 < s
  s1 : s ≤ 1/3
  t0 : 0 ≤ t
  t1 : t ≤ 4/9
  v0 : 3/2 ≤ v
  w0 : 9/2 ≤ w
  u0 : 17/3 ≤ u
  gap : 2*v+1 ≤ w
  n0 : 3 ≤ n
  rise : 29/4 ≤ w+4*t+3*s

namespace Sizing

lemma exists_sizing (n : ℕ) (hn : 3 ≤ n) : Nonempty (Sizing n) := by
  let m := (n:ℝ)+9
  have big : 12 ≤ m := by
    have := (Nat.cast_le (α := ℝ)).mpr hn
    dsimp [m]
    push_cast at this
    linarith
  obtain ⟨s,hp,hs,h⟩ := quartic big
  let t := s+s^2
  let w := m*t
  let v := w*s
  let u := m-1-w
  let r := (u+1/2)/m
  have t0 : 0 ≤ t := add_nonneg hp.le (sq_nonneg _)
  have s2 := mul_le_mul hs hs hp.le (by norm_num)
  have t1 : t ≤ 4/9 := by dsimp [t]; linarith
  have mp : 0 < m := by linarith
  have w0 : 0 ≤ w := mul_nonneg mp.le t0
  have v0 : 0 ≤ v := mul_nonneg w0 hp.le
  have vs : v*s = 1/2 := by dsimp only [v,w,t]; linarith
  have wt : w*t = v+1/2 := by dsimp only [t]; dsimp only [v] at vs ⊢; linarith
  have vl : 3/2 ≤ v := by linarith [mul_le_mul_of_nonneg_left hs v0]
  have wl : 9/2 ≤ w := by
    have le : w*s ≤ w*(1/3) := mul_le_mul_of_nonneg_left hs w0
    dsimp only [v] at vl
    linarith
  have ul : 17/3 ≤ u := by
    have le := mul_le_mul_of_nonneg_left t1 mp.le
    dsimp only [u,w]
    linarith
  have gp : 2*v+1 ≤ w := by
    have le := mul_le_mul_of_nonneg_left hs w0
    dsimp only [v]
    linarith
  have rise : 29/4 ≤ w+4*t+3*s := by
    have hg := mul_nonneg (sub_nonneg.mpr wl)
      (sub_nonneg.mpr hs)
    have ws : w*s = v := rfl
    dsimp only [t]
    linarith [sq_nonneg (2*s-1/2)]
  have sum : u+w = (n:ℝ)+8 := by dsimp [u,m]; ring
  exact ⟨⟨s,t,v,w,u,r,h,rfl,vs,rfl,wt,sum,rfl,div_mul_cancel₀ _ mp.ne',
    hp,hs,t0,t1,vl,wl,ul,gp,hn,rise⟩⟩

end Sizing
end BlockStack

namespace BlockStack.Sizing

variable {n : ℕ} (a : Sizing n)

/-- Coordinates are offsets from the right corner r of the bottom block. -/
noncomputable def g : ℝ := -a.t - (1/2-a.s)/(a.w-a.v-2)
noncomputable def k : ℝ := -1 + (5/18)/(a.u-2)
noncomputable def q : ℝ := (4*a.t+3*a.s-3)/(a.w-4)
noncomputable def l : ℝ := -1 + (5/9)/(a.u-3)
noncomputable def y : ℝ := (4*a.t+3*a.s-a.u+19/18)/(n:ℝ)

lemma gn : 0 < a.w-a.v-2 := by linarith [a.gap,a.v0]
lemma kn : 0 < a.u-2 := by linarith [a.u0]
lemma qn : 0 < a.w-4 := by linarith [a.w0]
lemma ln : 0 < a.u-3 := by linarith [a.u0]
lemma yn (a : Sizing n) : 0 < (n:ℝ) := Nat.cast_pos.mpr (by have := a.n0; omega)

lemma g_eq : (a.w-a.v-2)*a.g = -(a.w-a.v-2)*a.t-(1/2-a.s) := by
  unfold g
  rw [mul_sub, mul_div_cancel₀ _ a.gn.ne']
  ring

lemma k_eq : (a.u-2)*a.k = -(a.u-2)+5/18 := by
  unfold k
  rw [mul_add, mul_div_cancel₀ _ a.kn.ne']
  ring

lemma q_eq : (a.w-4)*a.q = 4*a.t+3*a.s-3 := mul_div_cancel₀ _ a.qn.ne'

lemma l_eq : (a.u-3)*a.l = -(a.u-3)+5/9 := by
  unfold l
  rw [mul_add, mul_div_cancel₀ _ a.ln.ne']
  ring

lemma y_eq : (n:ℝ)*a.y = 4*a.t+3*a.s-a.u+19/18 := mul_div_cancel₀ _ a.yn.ne'

lemma g_pos : -a.t-a.s ≤ a.g ∧ a.g ≤ -a.t := by
  unfold g
  have h : (1/2-a.s)/(a.w-a.v-2) ≤ a.s := by
    apply (div_le_iff₀ a.gn).mpr
    linarith [a.ws,a.vs,a.v0,a.s1]
  have e := div_nonneg (show 0 ≤ 1/2-a.s by linarith [a.s1]) a.gn.le
  constructor <;> linarith

lemma k_pos : -1 ≤ a.k ∧ a.k ≤ -7/9 := by
  unfold k
  have h : (5/18)/(a.u-2) ≤ 2/9 := by
    apply (div_le_iff₀ a.kn).mpr
    linarith [a.u0]
  have e := div_nonneg (by norm_num : (0:ℝ) ≤ 5/18) a.kn.le
  constructor <;> linarith

lemma l_pos : -1 ≤ a.l ∧ a.l ≤ -7/9 := by
  unfold l
  have h : (5/9)/(a.u-3) ≤ 2/9 := by
    apply (div_le_iff₀ a.ln).mpr
    linarith [a.u0]
  have e := div_nonneg (by norm_num : (0:ℝ) ≤ 5/9) a.ln.le
  constructor <;> linarith

lemma q_pos : -a.t-a.s ≤ a.q ∧ a.q ≤ 0 := by
  unfold q
  constructor
  · apply (le_div_iff₀ a.qn).mpr
    linarith [a.wt,a.ws,a.v0,a.s1]
  · apply (div_le_iff₀ a.qn).mpr
    linarith [a.t1, a.s1]

lemma y_pos : -1 ≤ a.y ∧ a.y ≤ 0 := by
  unfold y
  constructor
  · apply (le_div_iff₀ a.yn).mpr
    linarith [a.size,a.rise]
  · apply (div_le_iff₀ a.yn).mpr
    linarith [a.t1,a.s1,a.u0]

lemma value :
    a.r+2-a.t-a.s = 3-(1/2)/((n:ℝ)+9)-(3*a.s+2*a.s^2) := by
  have e := a.base
  have h : (1/2)/((n:ℝ)+9) = 1-a.t-a.r := by
    rw [div_eq_iff (by linarith [a.yn] : (n:ℝ)+9 ≠ 0)]
    linarith [a.size,a.price]
  linarith [a.ts]

end BlockStack.Sizing

namespace BlockStack.Layout

variable {k n : ℕ} (a : Layout k) (z : Fin k) (y : ℝ)

/-- Attach n more blocks to the top block z, all centred at y. -/
noncomputable def pile (n : ℕ) : Layout (k+n) where
  x := Fin.append a.x (fun _ => y)
  level := Fin.append a.level (fun i => a.level z + i.val + 1)
  f := Fin.append (fun i => Fin.append (a.f i) (fun _ => 0))
    (fun i => Fin.append (fun j => if i.val = 0 ∧ j = z then (n:ℝ) else 0)
      ((column n y).f i))
  p := Fin.append (fun i => Fin.append (a.p i) (fun _ => y)) (fun _ _ => y)

/-- Balance conditions on a finite support with an additional force of n at y. -/
structure Loaded (n : ℕ) : Prop where
  pos : ∀ i, 0 < a.level i
  root : ∃! b, a.level b = 1
  ht : 1 < a.level z
  high : ∀ i, a.level i ≤ a.level z
  top : y ∈ Set.Icc (a.x z - 1/2) (a.x z + 1/2)
  sep : ∀ i j, i ≠ j → a.level i = a.level j → 1 ≤ |a.x i - a.x j|
  nn : ∀ i j, 0 ≤ a.f i j
  edge : ∀ i j, a.f i j ≠ 0 → a.level i = a.level j + 1 ∧
    a.p i j ∈ Set.Icc (a.x i - 1/2) (a.x i + 1/2) ∧
    a.p i j ∈ Set.Icc (a.x j - 1/2) (a.x j + 1/2)
  base : ∀ i, a.level i = 1 → a.torque i ≤ 0
  wt : ∀ i, 1 < a.level i → ∑ j, a.f i j = a.load i + (if i = z then (n:ℝ) else 0)
  mom : ∀ i, 1 < a.level i → ∑ j, a.f i j * a.p i j =
    a.torque i + (if i = z then (n:ℝ) else 0)*y

lemma pile_sum (i : Fin k) :
    (∑ j : Fin n, if j.val = 0 ∧ i = z then (n:ℝ) else 0) = if i = z then (n:ℝ) else 0 := by
  by_cases hn : 0 < n
  · rw [sum_eq_single (⟨0,hn⟩ : Fin n)]
    · simp
    · intro j _ ne
      have h : j.val ≠ 0 := fun e => ne (Fin.ext e)
      simp [h]
    · simp
  · have e : n = 0 := by omega
    subst n
    simp

lemma pile_load (n : ℕ) (i : Fin k) :
    (a.pile z y n).load (Fin.castAdd n i) = a.load i + if i = z then (n:ℝ) else 0 := by
  unfold load
  rw [Fin.sum_univ_add]
  simp only [pile, Fin.append_left, Fin.append_right, pile_sum, add_assoc]

lemma pile_torque (n : ℕ) (i : Fin k) :
    (a.pile z y n).torque (Fin.castAdd n i) = a.torque i + (if i = z then (n:ℝ) else 0)*y := by
  unfold torque
  rw [Fin.sum_univ_add]
  simp only [pile, Fin.append_left, Fin.append_right, ← sum_mul, pile_sum, add_assoc]

lemma pile_new (i : Fin n) :
    (a.pile z y n).load (Fin.natAdd k i) = (n:ℝ) - i.val ∧
    (a.pile z y n).torque (Fin.natAdd k i) = ((n:ℝ) - i.val)*y := by
  unfold load torque
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [pile, Fin.append_left, Fin.append_right, zero_mul, sum_const_zero, zero_add,
    ← sum_mul, column_up]
  constructor <;> ring

lemma pile_fresh_out (i : Fin n) :
    (∑ j, (a.pile z y n).f (Fin.natAdd k i) j) = (n:ℝ) - i.val := by
  rw [Fin.sum_univ_add]
  simp only [pile, Fin.append_left, Fin.append_right]
  by_cases e : i.val = 0
  · have hz : ∀ j, (column n y).f i j = 0 := fun j => if_neg (by omega)
    simp [e,hz]
  · simp [e, column_down y i (Nat.pos_of_ne_zero e)]

variable {a : Layout k} {z : Fin k} {y : ℝ}

lemma Loaded.good (h : a.Loaded z y n) : (a.pile z y n).Good := by
  have zh := h.ht
  constructor
  · intro i j
    refine Fin.addCases (fun u => ?_) (fun u => ?_) i <;>
      refine Fin.addCases (fun v => ?_) (fun v => ?_) j <;>
      simp only [pile, Fin.append_left, Fin.append_right] <;> intro ne _ he
    · exact h.sep u v (fun e => ne (by rw [e])) he
    · have := h.high u
      omega
    · have := h.high v
      omega
    · exact (ne (congrArg (Fin.natAdd k) (Fin.ext (by omega)))).elim
  · intro i j
    refine Fin.addCases (fun u => ?_) (fun u => ?_) i <;>
      refine Fin.addCases (fun v => ?_) (fun v => ?_) j <;>
      simp only [pile, Fin.append_left, Fin.append_right]
    · exact h.nn u v
    · exact le_rfl
    · split
      · exact Nat.cast_nonneg _
      · exact le_rfl
    · simp only [column]
      split
      · exact sub_nonneg.mpr (Nat.cast_le.mpr u.isLt.le)
      · exact le_rfl
  · intro i j
    refine Fin.addCases (fun u => ?_) (fun u => ?_) i <;>
      refine Fin.addCases (fun v => ?_) (fun v => ?_) j <;>
      simp only [pile, Fin.append_left, Fin.append_right] <;> intro hn
    · exact ⟨h.pos v,h.edge u v hn⟩
    · exact (hn rfl).elim
    · have e : u.val = 0 ∧ v = z := by by_contra ht; exact hn (if_neg ht)
      rw [e.1, e.2]
      exact ⟨h.pos z, by omega, ⟨by linarith, by linarith⟩, h.top⟩
    · have e : u.val = v.val+1 := by by_contra ht; exact hn (if_neg ht)
      exact ⟨by omega,by omega,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · intro i
    refine Fin.addCases (fun u => ?_) (fun u => ?_) i
    · intro he
      simp only [pile, Fin.append_left] at he
      have ne : u ≠ z := by intro e; subst u; omega
      rw [pile_torque, if_neg ne, zero_mul, add_zero]
      exact h.base u he
    · simp only [pile, Fin.append_right]
      omega
  · intro i
    refine Fin.addCases (fun u => ?_) (fun u => ?_) i
    · intro hp
      rw [pile_load, Fin.sum_univ_add]
      simp only [pile, Fin.append_left, Fin.append_right, sum_const_zero, add_zero] at hp ⊢
      exact h.wt u hp
    · intro _
      rw [pile_fresh_out, (pile_new _ _ _ _).1]
  · intro i
    refine Fin.addCases (fun u => ?_) (fun u => ?_) i
    · intro hp
      rw [pile_torque, Fin.sum_univ_add]
      simp only [pile, Fin.append_left, Fin.append_right, zero_mul, sum_const_zero, add_zero] at hp ⊢
      exact h.mom u hp
    · intro _
      rw [(pile_new _ _ _ _).2, ← pile_fresh_out a z y u, sum_mul]
      apply sum_congr rfl
      intro j _
      simp [pile]

lemma Loaded.win (h : a.Loaded z y n) (hn : 0 < k+n) (i : Fin k) :
    Wins hn (a.x i) := by
  have zh := h.ht
  obtain ⟨b,hb,hu⟩ := h.root
  have one : ∃! j, (a.pile z y n).level j = 1 := by
    refine ⟨Fin.castAdd n b, by simp [pile,hb], ?_⟩
    intro j
    refine Fin.addCases (fun v => ?_) (fun v => ?_) j
    · simp only [pile, Fin.append_left]
      exact fun he => congrArg (Fin.castAdd n) (hu v he)
    · simp only [pile, Fin.append_right]
      omega
  have e : (a.pile z y n).x (Fin.castAdd n i) = a.x i := by simp [pile]
  rw [← e]
  exact h.good.wins hn one (by simpa only [pile, Fin.append_left] using h.pos i)

end BlockStack.Layout

namespace BlockStack.Sizing

variable {n : ℕ} (a : Sizing n)

/-- From bottom to top the first five rows have widths 1, 2, 3, 2, 1.
Within a row the labels increase from right to left. -/
noncomputable def wall : Layout 9 where
  x i := a.r + match i.val with
    | 1 => 1/2-a.t
    | 2 => -1
    | 3 => 3/2-a.t-a.s
    | 4 | 6 => 1/2-a.t-a.s
    | 5 | 7 => -23/18
    | _ => -1/2
  level i := match i.val with
    | 0 => 1
    | 1 | 2 => 2
    | 3 | 4 | 5 => 3
    | 6 | 7 => 4
    | _ => 5
  f i j := match i.val, j.val with
    | 1, 0 => a.w
    | 2, 0 => a.u
    | 3, 1 => a.v
    | 4, 1 => a.w-a.v-1
    | 5, 2 => a.u-1
    | 6, 3 => a.v-1
    | 6, 4 => a.w-a.v-2
    | 7, 5 => a.u-2
    | 8, 6 => a.w-4
    | 8, 7 => a.u-3
    | _, _ => 0
  p i j := a.r + match i.val, j.val with
    | 2, 0 => -1
    | 3, 1 => 1-a.t
    | 4, 1 => -a.t
    | 5, 2 => -1
    | 6, 3 => 1-a.t-a.s
    | 6, 4 => a.g
    | 7, 5 => a.k
    | 8, 6 => a.q
    | 8, 7 => a.l
    | _, _ => 0

set_option maxHeartbeats 1500000 in
lemma wall_sep : ∀ i j, i ≠ j → a.wall.level i = a.wall.level j →
    1 ≤ |a.wall.x i - a.wall.x j| := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [wall] <;>
    rw [le_abs] <;> first | left; linarith [a.t1, a.s1] | right; linarith [a.t1, a.s1]

set_option maxHeartbeats 1500000 in
lemma wall_nn : ∀ i j, 0 ≤ a.wall.f i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [wall] <;>
    linarith [a.v0,a.w0,a.u0,a.gap]

set_option maxHeartbeats 2500000 in
lemma wall_edge : ∀ i j, a.wall.f i j ≠ 0 → a.wall.level i = a.wall.level j + 1 ∧
    a.wall.p i j ∈ Set.Icc (a.wall.x i - 1/2) (a.wall.x i + 1/2) ∧
    a.wall.p i j ∈ Set.Icc (a.wall.x j - 1/2) (a.wall.x j + 1/2) := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [wall, Set.mem_Icc]
  all_goals
    intros
    repeat' constructor
    all_goals linarith [a.t0,a.t1,a.s0,a.s1,a.g_pos.1,a.g_pos.2,a.q_pos.1,a.q_pos.2,
      a.k_pos.1,a.k_pos.2,a.l_pos.1,a.l_pos.2]

set_option maxHeartbeats 800000 in
lemma wall_base : ∀ i, a.wall.level i = 1 → a.wall.torque i ≤ 0 := by
  intro i
  fin_cases i <;> norm_num [wall, Layout.torque, Fin.sum_univ_succ]
  have e := congrArg (fun w : ℝ => a.r*w) a.size
  linarith [a.base]

set_option maxHeartbeats 1800000 in
lemma wall_wt : ∀ i, 1 < a.wall.level i →
    ∑ j, a.wall.f i j = a.wall.load i + (if i = 8 then (n:ℝ) else 0) := by
  intro i
  have ei : i = 8 ↔ i.val = 8 := ⟨fun e => by subst i; rfl, fun e => Fin.ext e⟩
  simp only [ei]
  fin_cases i <;> norm_num [wall, Layout.load, Fin.sum_univ_succ] <;> linarith [a.size]

set_option maxHeartbeats 2500000 in
lemma wall_mom : ∀ i, 1 < a.wall.level i →
    ∑ j, a.wall.f i j * a.wall.p i j =
      a.wall.torque i + (if i = 8 then (n:ℝ) else 0)*(a.r+a.y) := by
  intro i
  have ei : i = 8 ↔ i.val = 8 := ⟨fun e => by subst i; rfl, fun e => Fin.ext e⟩
  simp only [ei]
  have e := congrArg (fun w : ℝ => a.r*w) a.size
  fin_cases i <;> norm_num [wall, Layout.torque, Fin.sum_univ_succ]
  all_goals linarith [a.wt,a.vs,a.g_eq,a.k_eq,a.q_eq,a.l_eq,a.y_eq]

lemma wall_loaded : a.wall.Loaded 8 (a.r+a.y) n := by
  refine ⟨?_,?_,by change 1 < 5; decide,?_,?_,a.wall_sep,a.wall_nn,a.wall_edge,a.wall_base,a.wall_wt,
    a.wall_mom⟩
  · intro i; fin_cases i <;> simp only [wall] <;> decide
  · refine ⟨0,rfl,?_⟩
    intro i
    fin_cases i <;> simp only [wall] <;> decide
  · intro i; fin_cases i <;> simp only [wall] <;> decide
  · norm_num [wall,Set.mem_Icc]
    constructor <;> linarith [a.y_pos.1,a.y_pos.2]

lemma win (h : 0 < 9+n) : Wins h (a.r + (3/2-a.t-a.s)) :=
  a.wall_loaded.win h 3

end BlockStack.Sizing

namespace BlockStack

structure Split (n : ℕ) where
  r : ℝ
  d : ℝ
  b : ℝ
  c : ℝ
  y : ℝ
  n0 : 1 ≤ (n:ℝ)
  de : 0 ≤ d
  dl : d ≤ 1/4
  b0 : -1 ≤ b
  b1 : b ≤ -3/4
  c0 : -5/6 ≤ c
  c1 : c ≤ -1/2
  y0 : -5/6 ≤ y
  y1 : y ≤ 1/6
  base : r*((n:ℝ)+6) = (n:ℝ)+3/2
  side : (n:ℝ)*b = d-(n:ℝ)
  mid : ((n:ℝ)+1/2)*c = 1/4+d-(n:ℝ)
  top : (n:ℝ)*y = 2/3+d-(n:ℝ)

namespace Split

lemma sized (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 5) : Nonempty (Split n) := by
  let m := (n:ℝ)
  have he : 1 ≤ m := by dsimp only [m]; exact_mod_cast lo
  have hh : m ≤ 5 := by dsimp only [m]; exact_mod_cast hi
  have hn : 0 < m := by linarith
  have hn' : 0 < m+1/2 := by linarith
  let d := (m-1)/16
  let r := (m+3/2)/(m+6)
  let b := (d-m)/m
  let c := (1/4+d-m)/(m+1/2)
  let y := (2/3+d-m)/m
  have d0 : 0 ≤ d := by unfold d; linarith
  have d1 : d ≤ 1/4 := by unfold d; linarith
  refine ⟨⟨r,d,b,c,y,he,d0,d1,?_,?_,?_,?_,?_,?_,
    div_mul_cancel₀ _ (show m+6 ≠ 0 by linarith),mul_div_cancel₀ _ hn.ne',
    mul_div_cancel₀ _ hn'.ne',mul_div_cancel₀ _ hn.ne'⟩⟩
  · apply (le_div_iff₀ hn).mpr; linarith
  · apply (div_le_iff₀ hn).mpr; linarith
  · apply (le_div_iff₀ hn').mpr; dsimp [d]; linarith
  · apply (div_le_iff₀ hn').mpr; dsimp [d]; linarith
  · apply (le_div_iff₀ hn).mpr; dsimp [d]; linarith
  · apply (div_le_iff₀ hn).mpr; linarith

variable {n : ℕ} (a : Split n)

noncomputable def model : Layout 6 where
  x i := a.r + match i.val with
    | 0 => -1/2
    | 1 => 0
    | 2 => -1-a.d
    | 3 => 2/3
    | 4 => -1
    | _ => -1/3
  level i := match i.val with
    | 0 => 1
    | 1 | 2 => 2
    | 3 | 4 => 3
    | _ => 4
  f i j := match i.val,j.val with
    | 1,0 => 4
    | 2,0 => (n:ℝ)+1
    | 3,1 => 3/2
    | 4,1 => 3/2
    | 4,2 => (n:ℝ)
    | 5,3 => 1/2
    | 5,4 => (n:ℝ)+1/2
    | _,_ => 0
  p i j := a.r + match i.val,j.val with
    | 2,0 => -1
    | 3,1 => 1/2
    | 4,1 => -1/2
    | 4,2 => a.b
    | 5,3 => 1/6
    | 5,4 => a.c
    | _,_ => 0

end Split
end BlockStack

namespace BlockStack.Split

variable {n : ℕ} (a : Split n)

set_option maxHeartbeats 1500000 in
lemma sep : ∀ i j, i ≠ j → a.model.level i = a.model.level j →
    1 ≤ |a.model.x i - a.model.x j| := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [model] <;>
    rw [le_abs] <;> first | left; linarith [a.de] | right; linarith [a.de]

set_option maxHeartbeats 900000 in
lemma nn : ∀ i j, 0 ≤ a.model.f i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [model] <;> linarith [a.n0]

set_option maxHeartbeats 1500000 in
lemma edge : ∀ i j, a.model.f i j ≠ 0 → a.model.level i = a.model.level j + 1 ∧
    a.model.p i j ∈ Set.Icc (a.model.x i - 1/2) (a.model.x i + 1/2) ∧
    a.model.p i j ∈ Set.Icc (a.model.x j - 1/2) (a.model.x j + 1/2) := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [model, Set.mem_Icc]
  all_goals
    intros
    repeat' constructor
    all_goals linarith [a.de,a.dl,a.b0,a.b1,a.c0,a.c1]

set_option maxHeartbeats 1200000 in
lemma wt : ∀ i, 1 < a.model.level i →
    ∑ j, a.model.f i j = a.model.load i + (if i = 5 then (n:ℝ) else 0) := by
  intro i
  have ei : i = 5 ↔ i.val = 5 := ⟨fun e => by subst i; rfl, fun e => Fin.ext e⟩
  simp only [ei]
  fin_cases i <;> norm_num [model, Layout.load, Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 2000000 in
lemma mom : ∀ i, 1 < a.model.level i →
    ∑ j, a.model.f i j * a.model.p i j =
      a.model.torque i + (if i = 5 then (n:ℝ) else 0)*(a.r+a.y) := by
  intro i
  have ei : i = 5 ↔ i.val = 5 := ⟨fun e => by subst i; rfl, fun e => Fin.ext e⟩
  simp only [ei]
  fin_cases i <;> norm_num [model, Layout.torque, Fin.sum_univ_succ]
  all_goals linarith [a.side,a.mid,a.top]

set_option maxHeartbeats 900000 in
lemma loaded : a.model.Loaded 5 (a.r+a.y) n := by
  refine ⟨?_,?_,by change 1 < 4; decide,?_,?_,a.sep,a.nn,a.edge,?_,a.wt,a.mom⟩
  · intro i; fin_cases i <;> simp only [model] <;> decide
  · refine ⟨0,rfl,?_⟩
    intro i
    fin_cases i <;> simp only [model] <;> decide
  · intro i; fin_cases i <;> simp only [model] <;> decide
  · norm_num [model,Set.mem_Icc]
    constructor <;> linarith [a.y0,a.y1]
  · intro i
    fin_cases i <;> norm_num [model,Layout.torque,Fin.sum_univ_succ]
    linarith [a.base]

lemma win (h : 0 < 6+n) : Wins h (a.r + 2/3) := a.loaded.win h 3

lemma value : a.r + 2/3 + 1/2 = 13/6-9/(2*((n:ℝ)+6)) := by
  have hp : (0:ℝ) < (n:ℝ)+6 := by linarith [a.n0]
  field_simp
  linarith [a.base]

end BlockStack.Split

namespace BlockStack

variable {N : ℕ}

lemma bridge3 (hN : 0 < N) (hn : 7 ≤ N) {x w v : ℝ} (hw : 0 < w) (hv : 0 < v)
    (hu : x + 1/2 ≤ 3 - (w+1/2)/((N:ℝ)-1) - (v+1/2)/w - 1/(2*v)) :
    Wins hN x := by
  by_cases sm : N ≤ 11
  · have le := hu.trans (loss3_small hw hv hn sm)
    obtain ⟨n,rfl⟩ : ∃ n, N = 6+n := ⟨N-6,by omega⟩
    obtain ⟨a⟩ := Split.sized n (by omega) (by omega)
    rw [Nat.add_comm 6 n, Nat.cast_add, Nat.cast_ofNat] at le
    exact (a.win hN).mono (by linarith [a.value])
  obtain ⟨n,rfl⟩ : ∃ n, N = 9+n := ⟨N-9,by omega⟩
  obtain ⟨a⟩ := Sizing.exists_sizing n (by omega)
  have nn := a.yn
  have loss := loss3 a.s0 hw hv (by linarith : 0 < (n:ℝ)+9) a.budget.le
  have cost : (w+1/2)/((n:ℝ)+9) ≤ (w+1/2)/((n:ℝ)+9-1) := by
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  rw [Nat.add_comm 9 n, Nat.cast_add, Nat.cast_ofNat] at hu
  simp only [add_div w] at cost hu
  apply (a.win hN).mono
  linarith [a.value]

namespace Layout

variable {a : Layout N} {i : Fin N}

lemma Good.third (h : a.Good) (hN : 0 < N) (hi : a.level i = 3) : Wins hN (a.x i) := by
  by_cases hb : ∃! j, a.level j = 1
  · exact h.wins hN hb (i := i) (by omega)
  by_cases hw : a.Narrow
  · exact h.narrow hN hw (i := i) (by omega)
  have hn := h.many (i := i) (by omega) hb hw
  by_cases sm : N ≤ 6
  · exact h.third_small hN hn sm hb hi
  obtain ⟨j,hj,he,hr⟩ := h.under (i := i) (by omega)
  have hj' : a.level j = 2 := by omega
  by_cases hx : a.x i ≤ a.x j
  · exact (h.second hN hj').mono hx
  exact bridge3 hN (by omega) (h.pos j) (h.pos i)
    (h.three_upper hi hb hj' hr (lt_of_not_ge hx))

lemma Good.low_three (h : a.Good) (hN : 0 < N) (hi : 0 < a.level i)
    (hl : a.level i ≤ 3) : Wins hN (a.x i) := by
  by_cases ht : a.level i = 3
  · exact h.third hN ht
  exact h.low hN hi (by omega)

end Layout

theorem three_layers (hN : 0 < N) {s : Stack N} (h : IsBalanced s)
    (ht : ∃ i, s.layer i ≤ 3 ∧ ∀ j, s.x j ≤ s.x i) :
    ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ overhang hN s ≤ overhang hN t := by
  obtain ⟨a,ha,hx,hl⟩ := of_balanced h
  obtain ⟨i,hi,hr⟩ := ht
  obtain ⟨t,hb,hs,hle⟩ := ha.low_three hN (i := i) (by rw [hl]; exact (h.1.1 i).1)
    (by rw [hl]; exact hi)
  rw [hx] at hle
  refine ⟨t,hb,hs,le_trans ?_ hle⟩
  unfold overhang
  apply Finset.sup'_le
  exact fun j _ => add_le_add (hr j) le_rfl

end BlockStack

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

variable {N M : ℕ} (a : Layout N)

/-- Pass to a subfamily of labels, lower by k layers and shift the table edge to r. -/
def cut (f : Fin M → Fin N) (k : ℕ) (r : ℝ) : Layout M where
  x i := a.x (f i) - r
  level i := a.level (f i) - k
  f i j := a.f (f i) (f j)
  p i j := a.p (f i) (f j) - r

variable {a : Layout N} {f : Fin M → Fin N} {k : ℕ} {r : ℝ}

lemma sum_supported (g : Fin N → ℝ) (hf : Function.Injective f)
    (hg : ∀ i, g i ≠ 0 → i ∈ Set.range f) : ∑ i, g (f i) = ∑ j, g j := by
  rw [← sum_image hf.injOn]
  refine sum_subset (subset_univ _) ?_
  intro j _ hj
  by_contra hn
  obtain ⟨i,hi⟩ := hg j hn
  exact hj (mem_image.mpr ⟨i,mem_univ _,hi⟩)

lemma cut_load (k : ℕ) (r : ℝ) (hf : Function.Injective f)
    (up : ∀ i j, a.f i (f j) ≠ 0 → i ∈ Set.range f) (j : Fin M) :
    (a.cut f k r).load j = a.load (f j) := by
  unfold load
  exact congrArg (fun x : ℝ => 1+x)
    (sum_supported (fun i => a.f i (f j)) hf (fun i => up i j))

lemma cut_torque (k : ℕ) (r : ℝ) (hf : Function.Injective f)
    (up : ∀ i j, a.f i (f j) ≠ 0 → i ∈ Set.range f) (j : Fin M) :
    (a.cut f k r).torque j = a.torque (f j) - a.load (f j)*r := by
  have e := sum_supported (fun i => a.f i (f j)*(a.p i (f j)-r)) hf
    (fun i hn => up i j (left_ne_zero_of_mul hn))
  change a.x (f j) - r + ∑ i, a.f (f i) (f j)*(a.p (f i) (f j)-r) = _
  rw [e, Good.input_relative]
  ring

lemma Good.cut (h : a.Good) (hf : Function.Injective f)
    (live : ∀ i, k < a.level (f i))
    (up : ∀ i j, a.f i (f j) ≠ 0 → i ∈ Set.range f)
    (down : ∀ i j, k+1 < a.level (f i) → a.f (f i) j ≠ 0 → j ∈ Set.range f)
    (edge : ∀ i, a.level (f i) = k+1 → a.pivot (f i) ≤ r) :
    (a.cut f k r).Good := by
  constructor
  · intro i j ne _ he
    change a.level (f i) - k = a.level (f j) - k at he
    have := live i
    have := live j
    have e := h.sep (f i) (f j) (hf.ne ne) (by omega) (by omega)
    simpa [Layout.cut] using e
  · exact fun i j => h.nn _ _
  · intro i j hn
    obtain ⟨_,he,⟨li,ri⟩,lj,rj⟩ := h.edge (f i) (f j) hn
    have := live j
    simp only [Layout.cut,Set.mem_Icc]
    exact ⟨by omega,by omega,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · intro i he
    change a.level (f i)-k = 1 at he
    rw [cut_torque k r hf up i, ← h.pivot_mul]
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (edge i (by omega)) (h.pos _).le)
  · intro i hi
    change 1 < a.level (f i) - k at hi
    rw [cut_load k r hf up i, ← h.wt (f i) (by omega)]
    exact sum_supported (a.f (f i)) hf (fun j => down i j (by omega))
  · intro i hi
    change 1 < a.level (f i) - k at hi
    rw [cut_torque k r hf up i, ← h.pivot_mul, ← mul_sub,
      ← h.relative (i := f i) (by omega)]
    exact sum_supported (fun j => a.f (f i) j * (a.p (f i) j - r)) hf
      (fun j hn => down i j (by omega) (left_ne_zero_of_mul hn))

/-- Closure only concerns positive force contacts. Geometrical touching alone
does not impose a load constraint at the cut. -/
structure Closed (a : Layout N) (S : Finset (Fin N)) (k : ℕ) : Prop where
  live : ∀ i ∈ S, k < a.level i
  up : ∀ i j, j ∈ S → a.f i j ≠ 0 → i ∈ S
  down : ∀ i j, i ∈ S → k+1 < a.level i → a.f i j ≠ 0 → j ∈ S

lemma Good.full_slice (h : a.Good) (k : ℕ) :
    a.Closed (univ.filter fun i => k < a.level i) k := by
  constructor
  · exact fun i hi => (mem_filter.mp hi).2
  · intro i j hj hn
    have := (mem_filter.mp hj).2
    have e := (h.edge i j hn).2.1
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  · intro i j _ hi hn
    have e := (h.edge i j hn).2.1
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩

lemma Good.smaller (h : a.Good) {S : Finset (Fin N)} (c : a.Closed S k) {i : Fin N}
    (hi : i ∈ S) (e : ∀ j ∈ S, a.level j = k+1 → a.pivot j ≤ r) :
    ∃ b : Layout S.card, b.Good ∧ (∀ j, 0 < b.level j) ∧ ∃ j, b.x j = a.x i - r := by
  let f : Fin S.card → Fin N := fun j => (S.equivFin.symm j).val
  have hf : Function.Injective f := Subtype.val_injective.comp S.equivFin.symm.injective
  have mem : ∀ j, f j ∈ S := fun j => (S.equivFin.symm j).property
  have ran : ∀ j ∈ S, j ∈ Set.range f := by
    intro j hj
    exact ⟨S.equivFin ⟨j,hj⟩,by simp [f]⟩
  have live : ∀ j, k < a.level (f j) := fun j => c.live _ (mem j)
  have hc : (a.cut f k r).Good := h.cut hf live
    (fun u j hu => ran u (c.up _ _ (mem j) hu))
    (fun j u hj hu => ran u (c.down _ _ (mem j) hj hu))
    (fun j => e _ (mem j))
  obtain ⟨j,hj⟩ := ran i hi
  refine ⟨_,hc,fun t => Nat.sub_pos_of_lt (live t),j,?_⟩
  simp only [Layout.cut,hj]

end BlockStack.Layout

namespace BlockStack

variable {N : ℕ} {a : Layout N} {i j : Fin N} {hN : 0 < N}

/-- Induction on the number of blocks, retaining labels for every block. -/
def Smaller (N : ℕ) : Prop :=
  ∀ M < N, ∀ hM : 0 < M, ∀ b : Layout M, b.Good → (∀ j, 0 < b.level j) →
    ∀ j, Wins hM (b.x j)

/-- In an obstruction of minimal size choose a furthest block in the lowest
layer possible. -/
structure Critical (hN : 0 < N) (a : Layout N) (i : Fin N) : Prop where
  good : a.Good
  full : ∀ j, 0 < a.level j
  far : ∀ j, a.x j ≤ a.x i
  earlier : ∀ j, a.level j < a.level i → a.x j < a.x i
  lost : ¬ Wins hN (a.x i)
  ih : Smaller N

theorem of_no_critical
    (close : ∀ (M : ℕ) (hM : 0 < M) (b : Layout M) (j : Fin M), Critical hM b j → False)
    (N : ℕ) (hN : 0 < N) : D N hN = D1 N hN := by
  have P : ∀ M, ∀ hM : 0 < M, ∀ b : Layout M, b.Good → (∀ j, 0 < b.level j) →
      ∀ j, Wins hM (b.x j) := by
    intro M
    induction M using Nat.strong_induction_on with
    | h M ih =>
      intro hM b hb full j
      obtain ⟨k,_,hr⟩ := exists_max_image univ b.x ⟨j,mem_univ _⟩
      let S := univ.filter fun t => b.x t = b.x k
      obtain ⟨u,hu,low⟩ := exists_min_image S b.level ⟨k,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
      have max : ∀ t, b.x t ≤ b.x u := fun t => by
        rw [(mem_filter.mp hu).2]
        exact hr t (mem_univ _)
      have early : ∀ t, b.level t < b.level u → b.x t < b.x u := by
        intro t ht
        refine lt_of_le_of_ne (max t) ?_
        intro e
        have htk := e.trans (mem_filter.mp hu).2
        exact ht.not_ge (low t (mem_filter.mpr ⟨mem_univ _,htk⟩))
      by_contra fail
      exact close M hM b u ⟨hb,full,max,early,fun hx => fail (hx.mono (max j)),ih⟩
  exact by_block hN (fun b hb full j _ => P N hN b hb full j)

namespace Critical

lemma big (c : Critical hN a i) : 7 ≤ N := by
  by_contra h
  have small : N ≤ 6 := by omega
  apply c.lost
  by_cases lo : a.level i ≤ 2
  · exact c.good.low hN (c.full i) lo
  by_cases hb : ∃! j, a.level j = 1
  · exact c.good.wins hN hb (c.full i)
  by_cases hw : a.Narrow
  · exact c.good.narrow hN hw (c.full i)
  have ht := c.good.high_level (i := i) (by omega) hb hw
  by_cases e : a.level i = 3
  · exact c.good.third hN e
  exact c.good.fourth_small hN (by omega) hb hw (by omega)

lemma tall (c : Critical hN a i) : 4 ≤ a.level i := by
  by_contra h
  exact c.lost (c.good.low_three hN (c.full i) (by omega))

lemma multi (c : Critical hN a i) : ¬ ∃! j, a.level j = 1 :=
  fun hb => c.lost (c.good.wins hN hb (c.full i))

lemma wide (c : Critical hN a i) : ¬ a.Narrow :=
  fun hw => c.lost (c.good.narrow hN hw (c.full i))

/-- If every remaining root could sit on the translated table, remove the
lower part, use induction and turn the saved blocks into harmonic gain. -/
lemma barrier (c : Critical hN a i) {S : Finset (Fin N)} {k : ℕ}
    (hs : a.Closed S k) (hi : i ∈ S) (small : S.card < N) :
    ∃ j ∈ S, a.level j = k+1 ∧ credit N - credit S.card < a.pivot j := by
  by_contra hn
  have hp : ∀ j ∈ S, a.level j = k+1 → a.pivot j ≤ credit N - credit S.card := by
    intro j hj he
    exact le_of_not_gt (fun e => hn ⟨j,hj,he,e⟩)
  obtain ⟨b,hb,full,j,eq⟩ := c.good.smaller hs hi hp
  have him := c.ih S.card small (card_pos.mpr ⟨i,hi⟩) b hb full j
  have le := him.pad small.le
  rw [eq, sub_add_cancel] at le
  exact c.lost le

lemma connected (c : Critical hN a i) {S : Finset (Fin N)}
    (hs : a.Closed S 0) (hi : i ∈ S) : S = univ := by
  by_contra hn
  have sm : S.card < N := by
    have e := card_lt_card (show S ⊂ univ from Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, hn⟩)
    simpa using e
  obtain ⟨j,_,hj,hp⟩ := c.barrier hs hi sm
  have he : a.pivot j ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (c.good.floor j hj) (c.good.pos _).le
  exact hp.not_ge (he.trans (sub_nonneg.mpr (credit_mono sm.le)))

lemma slice_barrier (c : Critical hN a i) (k : ℕ) (hk : 0 < k) (ht : k < a.level i) :
    ∃ j, a.level j = k+1 ∧
      credit N - credit (univ.filter fun t => k < a.level t).card < a.pivot j := by
  let S := univ.filter fun t => k < a.level t
  have sm : S.card < N := by
    obtain ⟨b,hb⟩ := c.good.level_range i 0 (c.full i)
    have proper : S ⊂ univ := by
      refine ⟨subset_univ _,?_⟩
      intro he
      have := (mem_filter.mp (he (mem_univ b))).2
      omega
    simpa using card_lt_card proper
  obtain ⟨j,_,hj,hp⟩ := c.barrier (c.good.full_slice k) (mem_filter.mpr ⟨mem_univ _,ht⟩) sm
  exact ⟨j,hj,hp⟩

lemma positive (c : Critical hN a i) :
    ∃ j, a.level j = 2 ∧ 0 < a.pivot j := by
  have := c.tall
  obtain ⟨j,hj,hp⟩ := c.slice_barrier 1 (by omega) (by omega)
  have le : (univ.filter fun t => 1 < a.level t).card ≤ N :=
    by simpa using card_filter_le (s := (univ : Finset (Fin N))) (fun t => 1 < a.level t)
  exact ⟨j,hj,lt_of_le_of_lt (sub_nonneg.mpr (credit_mono le)) hp⟩

end Critical
end BlockStack

namespace BlockStack.Critical

variable {N : ℕ} {a : Layout N} {i j : Fin N} {hN : 0 < N}

/-- Every quantity conserved along all positive contact edges is constant. -/
lemma invariant (c : Critical hN a i) {α : Type} (v : Fin N → α)
    (same : ∀ j k, a.f j k ≠ 0 → v j = v k) (t : Fin N) : v t = v i := by
  classical
  let S := univ.filter fun k => v k = v i
  have closed : a.Closed S 0 := by
    constructor
    · exact fun k _ => c.full k
    · intro j k hk hn
      exact mem_filter.mpr ⟨mem_univ _,(same j k hn).trans (mem_filter.mp hk).2⟩
    · intro j k hj _ hn
      exact mem_filter.mpr ⟨mem_univ _,(same j k hn).symm.trans (mem_filter.mp hj).2⟩
  have he := c.connected closed (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  have ht : t ∈ S := he.symm ▸ mem_univ t
  exact (mem_filter.mp ht).2

/-- Assign each block to one of the bases along a chosen path through its
supports. Every such assignment must leave a load crossing between groups. -/
lemma crossing (c : Critical hN a i) (parent : Fin N → Fin N)
    (uses : ∀ k, 1 < a.level k → a.f k (parent k) ≠ 0) :
    ∃ j k, a.f j k ≠ 0 ∧ a.f j (parent j) ≠ 0 ∧
      parent^[a.level k-1] k ≠ parent^[a.level (parent j)-1] (parent j) := by
  let root : Fin N → Fin N := fun k => parent^[a.level k-1] k
  by_contra hn
  have same : ∀ j k, a.f j k ≠ 0 → root j = root k := by
    intro j k hj
    have e := (c.good.edge j k hj).2.1
    have hp := uses j (by have := c.full k; omega)
    have ep := (c.good.edge j _ hp).2.1
    have eq : root k = root (parent j) := by
      by_contra hne
      exact hn ⟨j,k,hj,hp,hne⟩
    rw [eq]
    dsimp only [root]
    rw [show a.level j-1 = (a.level (parent j)-1)+1 by have := c.full (parent j); omega,
      Function.iterate_succ_apply]
  have base : ∀ j, a.level j = 1 → j = root i := by
    intro j hj
    simpa [root,hj] using c.invariant root same j
  obtain ⟨b,hb⟩ := c.good.level_range i 0 (c.full i)
  exact c.multi ⟨b,hb,fun j hj => (base j hj).trans (base b hb).symm⟩

lemma branch (c : Critical hN a i) :
    ∃ j k l, a.f j k ≠ 0 ∧ a.f j l ≠ 0 ∧ k ≠ l := by
  have sel : ∀ k, ∃ t, 1 < a.level k → a.f k t ≠ 0 := by
    intro k
    by_cases h : 1 < a.level k
    · obtain ⟨t,ht⟩ := c.good.below h
      exact ⟨t,fun _ => ht⟩
    exact ⟨k,fun hh => (h hh).elim⟩
  choose parent hp using sel
  obtain ⟨j,k,f,g,ne⟩ := c.crossing parent hp
  exact ⟨j,k,parent j,f,g,fun e => ne (by rw [e])⟩

end BlockStack.Critical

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

namespace Critical

lemma front (c : Critical hN a i) :
    ∃ j, a.level j = 2 ∧ 0 < a.pivot j ∧
      (∀ k, a.level k = 2 → a.x k ≤ a.x j) ∧
      (∀ k, a.level k = 2 → a.pivot k ≤ a.pivot j) ∧
      (∃ k, a.level k = 2 ∧ a.pivot k + 1 < a.pivot j) ∧
      ((N:ℝ)-1)*(a.pivot j-1) + 1/2 + a.lever 2 (a.pivot j-1) ≤ 0 := by
  obtain ⟨u,hu,hp⟩ := c.positive
  let S := univ.filter fun k => a.level k = 2
  obtain ⟨j,hj,hmax⟩ := exists_max_image S a.x ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  have he : a.level j = 2 := (mem_filter.mp hj).2
  have hx : ∀ k, a.level k = 2 → a.x k ≤ a.x j := fun k hk =>
    hmax k (mem_filter.mpr ⟨mem_univ _,hk⟩)
  have hy : ∀ k, a.level k = 2 → a.pivot k ≤ a.pivot j := fun k hk =>
    c.good.peak (c.full j) (fun l hl => hx l (hl.trans he)) k (hk.trans he.symm)
  refine ⟨j,he,hp.trans_le (hy u hu),hx,hy,?_,?_⟩
  · by_contra hn
    apply c.wide
    intro k l hk hl
    exact (hy k hk).trans (le_of_not_gt (fun e => hn ⟨l,hl,e⟩))
  obtain ⟨b,hb,hr⟩ := c.good.base_right (c.full i)
  have other : ∃ t, a.level t = 1 ∧ t ≠ b := by
    by_contra ht
    exact c.multi ⟨b,hb,fun t hl => by_contra fun nt => ht ⟨t,hl,nt⟩⟩
  obtain ⟨t,ht,ne⟩ := other
  refine c.good.budget hb hr (by linarith [c.good.pivot_two hr he])
    (c.good.other_load hb ht ne) ?_
  have sm : (univ.filter fun k => 1 < a.level k).card < N := by
    have e : (univ.filter fun k => 1 < a.level k) ⊂ univ :=
      ⟨subset_univ _,fun h => by have := (mem_filter.mp (h (mem_univ b))).2; omega⟩
    simpa using card_lt_card e
  apply le_sub_iff_add_le.mpr
  exact_mod_cast sm

end Critical
end BlockStack

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j b u : Fin N} {c : ℝ} {t : ℕ}

/-- A vertical line which, in each row, either goes through a block or
leaves room for an additional block centred on the line. -/
def Clear (a : Layout N) (c : ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → (∃ i, a.level i = k ∧ c ∈ Set.Icc (a.x i - 1/2) (a.x i + 1/2)) ∨
    (∀ i, a.level i = k → 1 ≤ |a.x i - c|)

structure Opening (a : Layout N) (c : ℝ) (t : ℕ) : Prop where
  tall : 1 < t
  fit : ∀ i, a.level i = t → 1 ≤ |a.x i - c|
  path : ∀ k, 0 < k → k < t →
    ∃ i, a.level i = k ∧ c ∈ Set.Icc (a.x i - 1/2) (a.x i + 1/2)

lemma Good.opening (h : a.Good) (hc : a.Clear c) (hb : a.level b = 1)
    (p : c ∈ Set.Icc (a.x b - 1/2) (a.x b + 1/2)) :
    ∃ t, a.Opening c t := by
  classical
  let P (k : ℕ) := 1 < k ∧ (∀ i, a.level i = k → 1 ≤ |a.x i - c|)
  have large : ∃ k, P k := ⟨N+2,by omega,fun i hi => by have := h.height i; omega⟩
  let t := Nat.find large
  obtain ⟨ht,hf⟩ := Nat.find_spec large
  refine ⟨t,ht,hf,?_⟩
  intro k hk hkt
  by_cases e : k = 1
  · exact ⟨b,hb.trans e.symm,p⟩
  exact (hc k hk).resolve_right (fun fit => (Nat.find_min large hkt) ⟨by omega,fit⟩)

def insertAt (a : Layout N) (u : Fin N) (c : ℝ) (t : ℕ) : Layout N where
  x i := if i = u then c else a.x i
  level i := if i = u then t else a.level i
  f := a.f
  p := a.p

lemma insert_base (u : Fin N) (c : ℝ) (hu : a.level u = 0)
    (ht : 1 < t) (i : Fin N) :
    (a.insertAt u c t).level i = 1 ↔ a.level i = 1 := by
  by_cases he : i = u
  · subst i; simp [insertAt, hu, ht.ne']
  simp [insertAt,he]

lemma Opening.clear (_ho : a.Opening c t) (hc : a.Clear c)
    (hu : a.level u = 0) : (a.insertAt u c t).Clear c := by
  intro k hk
  by_cases e : k = t
  · subst k
    exact Or.inl ⟨u,by simp [insertAt],by simp [insertAt]⟩
  rcases hc k hk with ⟨j,hj,hp⟩ | he
  · have ne : j ≠ u := fun eq => by subst j; omega
    exact Or.inl ⟨j,by simp [insertAt,ne,hj],by simpa [insertAt,ne] using hp⟩
  right
  intro j hj
  have ne : j ≠ u := by intro eg; subst j; simp [insertAt] at hj; exact e hj.symm
  simp only [insertAt,if_neg ne] at hj ⊢
  exact he j hj

lemma Opening.sep (ho : a.Opening c t) (h : a.Good) (_hu : a.level u = 0)
    (ne : i ≠ j) (hi : 0 < (a.insertAt u c t).level i)
    (eq : (a.insertAt u c t).level i = (a.insertAt u c t).level j) :
    1 ≤ |(a.insertAt u c t).x i - (a.insertAt u c t).x j| := by
  by_cases fi : i = u
  · subst i
    simp only [insertAt, if_true, if_neg ne.symm] at eq ⊢
    rw [abs_sub_comm]
    exact ho.fit j eq.symm
  by_cases fj : j = u
  · subst j
    simp only [insertAt, if_true, if_neg ne] at eq ⊢
    exact ho.fit i eq
  simp only [insertAt, if_neg fi, if_neg fj] at eq hi ⊢
  exact h.sep i j ne hi eq

/-- Select a chain through the installed block and all the obstructing blocks below it. -/
lemma Opening.select (ho : a.Opening c t) (hu : a.level u = 0)
    (_hb : a.level b = 1) (only : ∀ i, a.level i = 1 → i = b) :
    ∃ v : ℕ → Fin N, v 1 = b ∧ v t = u ∧ ∀ k, 0 < k → k ≤ t →
      (a.insertAt u c t).level (v k) = k ∧
      c ∈ Set.Icc ((a.insertAt u c t).x (v k) - 1/2) ((a.insertAt u c t).x (v k) + 1/2) := by
  have every : ∀ k : ℕ, ∃ j, (k = t → j = u) ∧ (0 < k → k ≤ t →
      (a.insertAt u c t).level j = k ∧
      c ∈ Set.Icc ((a.insertAt u c t).x j - 1/2) ((a.insertAt u c t).x j + 1/2)) := by
    intro k
    by_cases e : k = t
    · subst k
      exact ⟨u,fun _ => rfl,fun _ _ => ⟨by simp [insertAt],by simp [insertAt]⟩⟩
    by_cases f : 0 < k ∧ k ≤ t
    · obtain ⟨j,hj,hp⟩ := ho.path k f.1 (lt_of_le_of_ne f.2 e)
      have ne : j ≠ u := fun eq => by subst j; omega
      exact ⟨j,fun ee => (e ee).elim,fun _ _ => by simpa [insertAt,ne] using And.intro hj hp⟩
    exact ⟨b,fun ee => (e ee).elim,fun hk ht => (f ⟨hk,ht⟩).elim⟩
  choose v hv he using every
  have h1 := (he 1 (by decide) ho.tall.le).1
  exact ⟨v,only _ ((insert_base _ _ hu ho.tall _).mp h1),hv t rfl,he⟩

end BlockStack.Layout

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

variable {N : ℕ} {a : Layout N} {i j b u : Fin N} {c : ℝ} {t : ℕ}
  {g : Fin N → Fin N → ℝ}

lemma raw_contact (h : a.Good) (hu : a.level u = 0) (c : ℝ) (t : ℕ) (nz : a.f i j ≠ 0) :
    0 < (a.insertAt u c t).level j ∧
    (a.insertAt u c t).level i = (a.insertAt u c t).level j + 1 ∧
    a.p i j ∈ Set.Icc ((a.insertAt u c t).x i - 1/2) ((a.insertAt u c t).x i + 1/2) ∧
    a.p i j ∈ Set.Icc ((a.insertAt u c t).x j - 1/2) ((a.insertAt u c t).x j + 1/2) := by
  obtain ⟨hl,he,hp⟩ := h.edge i j nz
  have n1 : i ≠ u := fun eq => by subst i; omega
  have n2 : j ≠ u := fun eq => by subst j; omega
  simpa only [insertAt,if_neg n1,if_neg n2] using And.intro hl (And.intro he hp)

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

lemma Good.insert_wt (h : a.Good) (hu : a.level u = 0)
    (hi : 1 < (a.insertAt u c t).level i) :
    (∑ j, a.f i j) + (if i = u then 1 else 0) = (a.insertAt u c t).load i := by
  by_cases e : i = u
  · subst i; simp [load,insertAt,h.bottom_zero (i := u) (by omega),h.unused hu]
  have he : 1 < a.level i := by simpa [insertAt,e] using hi
  rw [if_neg e,add_zero,h.wt i he]
  rfl

lemma Good.insert_mom (h : a.Good) (hu : a.level u = 0)
    (hi : 1 < (a.insertAt u c t).level i) :
    (∑ j, a.f i j*a.p i j) + (if i = u then 1 else 0)*c = (a.insertAt u c t).torque i := by
  by_cases e : i = u
  · subst i; simp [torque,insertAt,h.bottom_zero (i := u) (by omega),h.unused hu]
  have he : 1 < a.level i := by simpa [insertAt,e] using hi
  rw [if_neg e,zero_mul,add_zero,h.mom i he]
  simp [torque,insertAt,e]

lemma Good.carry (h : a.Good) (hu : a.level u = 0) (hb : a.level b = 1)
    (only : ∀ i, a.level i = 1 → i = b) (ho : a.Opening c t) (hn : c ≤ 0)
    (hc : a.Clear c) :
    ∃ d : Layout N, d.Good ∧ (∀ j, d.level j = 1 ↔ a.level j = 1) ∧
      (∀ j, d.level j = 0 ↔ a.level j = 0 ∧ j ≠ u) ∧
      (∀ j, 0 < a.level j → d.x j = a.x j) ∧ d.Clear c ∧
      d.torque b - d.load b*c = a.torque b - a.load b*c := by
  obtain ⟨v,h1,ht,hv⟩ := ho.select hu hb only
  let g := pulse t v
  let d := a.insertAt u c t
  have nn : ∀ i j, 0 ≤ d.f i j := h.nn
  have ng : ∀ i j, 0 ≤ g i j := pulse_nn t v
  have be : ∀ j, d.level j = 1 ↔ a.level j = 1 := insert_base u c hu ho.tall
  have bx : d.torque b = a.torque b := by
    have ne : b ≠ u := fun e => by rw [e,hu] at hb; omega
    simp [d,torque,insertAt,ne]
  have loadmix : ∀ i, (d.mix g c).load i = d.load i + ∑ j, g j i := by
    intro i
    simp [load,mix,sum_add_distrib,add_assoc]
  have flow : ∀ i, 1 < d.level i →
      ∑ j, g i j = (∑ j, g j i) + (if i = u then 1 else 0) := by
    intro i hi
    have ne : i ≠ b := fun he => by subst i; exact hi.ne ((be b).mpr hb).symm
    have e := pulse_eq ho.tall v i
    rw [ht,h1,if_neg ne,sub_zero] at e
    exact (sub_eq_iff_eq_add'.mp e)
  refine ⟨d.mix g c,?_,be,?_,?_,ho.clear hc hu,?_⟩
  · constructor
    · exact fun _ _ ne hp eq => ho.sep h hu ne hp eq
    · exact fun i j => add_nonneg (nn i j) (ng i j)
    · exact fun i j => mix_edge nn ng (raw_contact h hu c t) (pulse_edge hv)
    · intro i hi
      have ei := only i ((be i).mp hi)
      subst i
      rw [mix_in nn ng,bx]
      exact add_nonpos (h.floor b hb) (mul_nonpos_of_nonneg_of_nonpos
        (sum_nonneg fun j _ => ng j b) hn)
    · intro i hi
      rw [loadmix]
      change ∑ j, (a.f i j + g i j) = _
      rw [sum_add_distrib,flow i hi,add_left_comm,← add_assoc]
      have he := h.insert_wt hu (show 1 < (a.insertAt u c t).level i from hi)
      change (∑ j, a.f i j) + _ = d.load i at he
      linarith
    · intro i hi
      rw [mix_in nn ng]
      simp only [mix_mom nn ng,sum_add_distrib,← sum_mul,flow i hi]
      have he := h.insert_mom hu (show 1 < (a.insertAt u c t).level i from hi)
      change (∑ j, d.f i j*d.p i j) + _ = d.torque i at he
      linarith
  · intro j
    change d.level j = 0 ↔ _
    by_cases e : j = u
    · subst j
      simp [d,insertAt,show t ≠ 0 by have := ho.tall; omega]
    simp [d,insertAt,e]
  · intro j hp
    have ne : j ≠ u := fun e => by subst j; omega
    exact if_neg ne
  · rw [mix_in nn ng,bx,loadmix,show d.load b = a.load b by rfl]
    ring

end BlockStack.Layout

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j b : Fin N}

lemma Good.whole (h : a.Good) (hb : a.level b = 1) (only : ∀ i, a.level i = 1 → i = b)
    (full : ∀ i, 0 < a.level i) : a.load b = (N:ℝ) := by
  have he := h.all_loads
  have iff : ∀ j, a.level j = 1 ↔ j = b := fun j =>
    ⟨only j,fun e => e.symm ▸ hb⟩
  simpa [iff,full] using he

/-- Fill unused labels in open positions along a common vertical line, allowing
already occupied positions to pass force through, and shift the entire stack. -/
lemma Good.fill (h : a.Good) (hN : 0 < N) (hb : a.level b = 1)
    (only : ∀ i, a.level i = 1 → i = b) (hi : 0 < a.level i)
    {c r : ℝ} (neg : c ≤ 0) (hit : c ∈ Set.Icc (a.x b - 1/2) (a.x b + 1/2))
    (clear : a.Clear c) (budget : a.torque b - a.load b*c + (N:ℝ)*(r+c) ≤ 0) :
    Wins hN (a.x i + r) := by
  suffices ∀ n : ℕ, ∀ e : Layout N, (univ.filter fun k => e.level k = 0).card ≤ n →
      e.Good → e.level b = 1 → (∀ j, e.level j = 1 → j = b) → 0 < e.level i →
      c ∈ Set.Icc (e.x b - 1/2) (e.x b + 1/2) → e.Clear c →
      e.torque b - e.load b*c + (N:ℝ)*(r+c) ≤ 0 → Wins hN (e.x i + r) from
    this _ a le_rfl h hb only hi hit clear budget
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro e en he eb eu ei ep ec em
    by_cases full : ∀ j, 0 < e.level j
    · have hmove : (e.move r).Good := by
        apply he.move
        intro j hj
        rw [eu j hj,he.whole eb eu full]
        rw [he.whole eb eu full] at em
        linarith
      exact hmove.wins hN ⟨b,eb,eu⟩ (i := i) ei
    obtain ⟨u,hu⟩ := not_forall.mp full
    have ue : e.level u = 0 := by omega
    obtain ⟨t,ht⟩ := he.opening ec eb ep
    obtain ⟨d,hd,root,vac,hx,dc,dm⟩ := he.carry ue eb eu ht neg ec
    have sub : (univ.filter fun j => d.level j = 0) ⊂ (univ.filter fun j => e.level j = 0) := by
      refine ⟨fun j hj => mem_filter.mpr ⟨mem_univ _,((vac j).mp (mem_filter.mp hj).2).1⟩,?_⟩
      intro rev
      exact ((vac u).mp (mem_filter.mp (rev (mem_filter.mpr ⟨mem_univ u,ue⟩))).2).2 rfl
    have db : d.level b = 1 := (root b).mpr eb
    have du : ∀ j, d.level j = 1 → j = b := fun j hj => eu j ((root j).mp hj)
    have di : 0 < d.level i := Nat.pos_of_ne_zero
      (fun z => ei.ne' ((vac i).mp z).1)
    have dp : c ∈ Set.Icc (d.x b - 1/2) (d.x b + 1/2) := by
      rw [hx b (by omega)]
      exact ep
    rw [← hx i ei]
    exact ih _ ((card_lt_card sub).trans_le en) d le_rfl hd db du di dp dc (by rw [dm]; exact em)

end BlockStack.Layout

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j b : Fin N} {S : Finset (Fin N)} {k : ℕ} {r : ℝ}

/-- Put a closed substack on one new base of right endpoint zero, translating
the old substack so that its root pressures lie on that base. -/
noncomputable def mount (a : Layout N) (S : Finset (Fin N)) (b : Fin N)
    (k : ℕ) (r : ℝ) : Layout N where
  x i := if i = b then -1/2 else a.x i-r
  level i := if i ∈ S then a.level i-k+1 else if i = b then 1 else 0
  f i j := if i ∈ S then
      if a.level i = k+1 then (if j = b then a.load i else 0) else a.f i j
    else 0
  p i j := if a.level i = k+1 then a.pivot i-r else a.p i j-r

lemma Closed.on (s : a.Closed S k) (t : b ∉ S) (hi : i ∈ S) (r : ℝ) :
    (a.mount S b k r).x i = a.x i - r ∧ (a.mount S b k r).level i = a.level i-k+1 ∧
      1 < (a.mount S b k r).level i := by
  have ne : i ≠ b := fun e => t (e ▸ hi)
  have := s.live i hi
  simp [mount,hi,ne]
  omega

lemma Closed.mount_root (s : a.Closed S k) (t : b ∉ S) (r : ℝ) (i : Fin N) :
    (a.mount S b k r).level i = 1 ↔ i = b := by
  by_cases hi : i ∈ S
  · have ne : i ≠ b := fun e => t (e ▸ hi)
    exact iff_of_false (s.on t hi r).2.2.ne' ne
  simp [mount,hi]

lemma mount_high (h : 1 < (a.mount S b k r).level i) : i ∈ S := by
  by_contra hn
  simp only [mount, if_neg hn] at h
  split at h <;> omega

lemma Closed.mount_in (s : a.Closed S k) (h : a.Good) (t : b ∉ S)
    (hi : i ∈ S) (r : ℝ) :
    (a.mount S b k r).load i = a.load i ∧
    (a.mount S b k r).torque i = a.torque i - a.load i*r := by
  have ne : i ≠ b := fun e => t (e ▸ hi)
  have e : ∀ j, (a.mount S b k r).f j i = a.f j i ∧
      (a.mount S b k r).f j i * (a.mount S b k r).p j i = a.f j i * (a.p j i-r) := by
    intro j
    by_cases hz : a.f j i = 0
    · simp [mount,ne,hz]
    have hj := s.up j i hi hz
    have he := (h.edge j i hz).2.1
    have level : a.level j ≠ k+1 := by have := s.live i hi; omega
    simp [mount,hj,level]
  constructor
  · unfold load
    exact congrArg (1 + ·) (sum_congr rfl fun j _ => (e j).1)
  · unfold torque
    rw [(s.on t hi r).1,sum_congr rfl (fun j _ => (e j).2),Good.input_relative]
    unfold torque
    ring

lemma Closed.mount_base (s : a.Closed S k) (t : b ∉ S) (r z : ℝ) :
    (a.mount S b k r).torque b - (a.mount S b k r).load b*(z-r) =
      (r-1/2-z) + ∑ j ∈ S, if a.level j = k+1 then a.load j*(a.pivot j-z) else 0 := by
  have vanish : ∀ j ∈ S, a.level j ≠ k+1 → a.f j b = 0 := by
    intro j hj ne
    by_contra nz
    exact t (s.down j b hj (by have := s.live j hj; omega) nz)
  have eq : ∀ j, (a.mount S b k r).f j b * ((a.mount S b k r).p j b - (z-r)) =
      if j ∈ S then (if a.level j = k+1 then a.load j*(a.pivot j-z) else 0) else 0 := by
    intro j
    by_cases hj : j ∈ S
    · by_cases he : a.level j = k+1
      · simp only [mount,if_pos hj,if_pos he,if_true]
        ring
      simp [mount,he,vanish j hj he]
    simp [mount,hj]
  have e := sum_congr (s₁ := univ) rfl (fun j _ => eq j)
  rw [Good.input_relative,← sum_filter] at e
  have bx : (a.mount S b k r).x b = -1/2 := by simp [mount]
  rw [bx,show univ.filter (fun j => j ∈ S) = S from by ext; simp] at e
  linarith

end BlockStack.Layout

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j b : Fin N} {S : Finset (Fin N)} {k : ℕ} {r : ℝ}

lemma Closed.mounted (s : a.Closed S k) (h : a.Good) (t : b ∉ S)
    (win : ∀ i ∈ S, a.level i = k+1 → a.pivot i ∈ Set.Icc (r-1) r) :
    (a.mount S b k r).Good := by
  have bx : (a.mount S b k r).x b = -1/2 := by simp [mount]
  have hb : (a.mount S b k r).level b = 1 := (s.mount_root t r b).mpr rfl
  constructor
  · intro i j ne hp eq
    have hi : 1 < (a.mount S b k r).level i := by
      by_contra hn
      have ei := (s.mount_root t r i).mp (by omega)
      have ej := (s.mount_root t r j).mp (by omega)
      exact ne (ei.trans ej.symm)
    have mi := mount_high hi
    have mj := mount_high (show 1 < (a.mount S b k r).level j from eq ▸ hi)
    have := s.live i mi
    have := s.live j mj
    rw [(s.on t mi r).2.1,(s.on t mj r).2.1] at eq
    rw [(s.on t mi r).1,(s.on t mj r).1,sub_sub_sub_cancel_right]
    exact h.sep i j ne (by omega) (by omega)
  · intro i j
    simp only [mount]
    split_ifs <;> first | exact le_rfl | exact (h.pos _).le | exact h.nn _ _
  · intro i j nz
    have mi : i ∈ S := by by_contra hn; simp [mount,hn] at nz
    have high := s.on t mi r
    rw [high.1,high.2.1]
    by_cases bot : a.level i = k+1
    · have eq : j = b := by by_contra hn; simp [mount,bot,hn] at nz
      subst j
      rw [bx,hb]
      have hpi : (a.mount S b k r).p i b = a.pivot i-r := by simp [mount,bot]
      rw [hpi]
      obtain ⟨hl,hu⟩ := h.pivot_mem i
      obtain ⟨hv,hw⟩ := win i mi bot
      exact ⟨by omega,by omega,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
    have hn : a.f i j ≠ 0 := by simpa [mount,mi,bot] using nz
    have mj := s.down i j mi (by have := s.live i mi; omega) hn
    obtain ⟨_,he,⟨il,iu⟩,jl,ju⟩ := h.edge i j hn
    have low := s.on t mj r
    have hp : (a.mount S b k r).p i j = a.p i j-r := by simp [mount,bot]
    rw [low.1,low.2.1,hp]
    have := s.live j mj
    exact ⟨by omega,by omega,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · intro i hi
    have he := (s.mount_root t r i).mp hi
    subst i
    have e := s.mount_base t r r
    have small : (∑ j ∈ S, if a.level j = k+1 then a.load j*(a.pivot j-r) else 0) ≤ 0 := by
      apply sum_nonpos
      intro j hj
      split
      next eq =>
        exact mul_nonpos_of_nonneg_of_nonpos (h.pos j).le
          (sub_nonpos.mpr (win j hj eq).2)
      next => exact le_rfl
    simp only [sub_self,mul_zero,sub_zero] at e
    linarith
  · intro i hi
    have mi := mount_high hi
    rw [(s.mount_in h t mi r).1]
    by_cases bot : a.level i = k+1
    · simp [mount,mi,bot]
    have := s.live i mi
    simpa [mount,mi,bot] using h.wt i (by omega)
  · intro i hi
    have mi := mount_high hi
    rw [(s.mount_in h t mi r).2,← h.pivot_mul,← mul_sub]
    by_cases bot : a.level i = k+1
    · simp only [mount,if_pos mi,if_pos bot]
      rw [← sum_mul]
      simp
    have := s.live i mi
    simpa [mount,mi,bot] using h.relative (i := i) (by omega) r

/-- Only the retained labels are tested for obstruction. -/
def Corridor (a : Layout N) (S : Finset (Fin N)) (k : ℕ) (z : ℝ) : Prop :=
  ∀ y, k < y → (∃ i ∈ S, a.level i = y ∧ z ∈ Set.Icc (a.x i - 1/2) (a.x i + 1/2)) ∨
    (∀ i ∈ S, a.level i = y → 1 ≤ |a.x i - z|)

lemma Closed.mount_clear (s : a.Closed S k) (t : b ∉ S) {z : ℝ}
    (hc : a.Corridor S k z) (hz : z ∈ Set.Icc (r-1) r) :
    (a.mount S b k r).Clear (z-r) := by
  intro y hyp
  by_cases e : y = 1
  · subst y
    have bx : (a.mount S b k r).x b = -1/2 := by simp [mount]
    exact Or.inl ⟨b,(s.mount_root t r b).mpr rfl,by rw [bx]; constructor <;> linarith [hz.1,hz.2]⟩
  rcases hc (k+y-1) (by omega) with ⟨j,hj,hjl,hl,hr⟩ | he
  · have high := s.on t hj r
    exact Or.inl ⟨j,by rw [high.2.1]; omega,by rw [high.1]; constructor <;> linarith⟩
  right
  intro i hi
  have mi := mount_high (show 1 < (a.mount S b k r).level i by omega)
  have := s.live i mi
  rw [(s.on t mi r).2.1] at hi
  rw [(s.on t mi r).1,sub_sub_sub_cancel_right]
  exact he i mi (by omega)

end BlockStack.Layout

namespace BlockStack

variable {N : ℕ} {a : Layout N} {i j b : Fin N} {S : Finset (Fin N)} {k : ℕ}
    {r z : ℝ} {hN : 0 < N}

namespace Layout

/-- Re-use every label outside a chosen upper substack. One label becomes the
new base. All others provide ballast, one at a time, along the line z. -/
lemma Closed.reuse (s : a.Closed S k) (h : a.Good) (t : b ∉ S)
    (hi : i ∈ S) (hN : 0 < N)
    (win : ∀ j ∈ S, a.level j = k+1 → a.pivot j ∈ Set.Icc (r-1) r)
    (hz : z ∈ Set.Icc (r-1) r) (clear : a.Corridor S k z)
    (cost : (r-1/2-z) + (N:ℝ)*z +
        ∑ j ∈ S, (if a.level j = k+1 then a.load j*(a.pivot j-z) else 0) ≤ 0) :
    Wins hN (a.x i) := by
  let d := a.mount S b k r
  have hb : d.level b = 1 := (s.mount_root t r b).mpr rfl
  have only : ∀ j, d.level j = 1 → j = b := fun j => (s.mount_root t r j).mp
  have hit : z-r ∈ Set.Icc (d.x b - 1/2) (d.x b + 1/2) := by
    rw [show d.x b = -1/2 by simp [d,mount]]
    constructor <;> linarith [hz.1,hz.2]
  have budget : d.torque b - d.load b*(z-r) + (N:ℝ)*(r+(z-r)) ≤ 0 := by
    have e := s.mount_base t r z
    dsimp only [d]
    rw [e]
    linarith
  have good := s.mounted h t win
  have high := s.on t hi r
  have ok := good.fill hN hb only (show 0 < d.level i by have := high.2.2; exact lt_trans zero_lt_one this)
    (sub_nonpos.mpr hz.2) hit (s.mount_clear t clear hz) budget
  rw [high.1,sub_add_cancel] at ok
  exact ok

lemma Closed.reuse_left (s : a.Closed S k) (h : a.Good) (t : b ∉ S)
    (hi : i ∈ S) (hN : 0 < N)
    (win : ∀ j ∈ S, a.level j = k+1 → a.pivot j ∈ Set.Icc (r-1) r)
    (clear : a.Corridor S k (r-1))
    (cost : (N:ℝ)*(r-1) + 1/2 + a.lever (k+1) (r-1) ≤ 0) : Wins hN (a.x i) := by
  have small : (∑ j ∈ S, if a.level j = k+1 then a.load j*(a.pivot j-(r-1)) else 0)
      ≤ a.lever (k+1) (r-1) := by
    refine le_trans (b := ∑ j ∈ S, if a.level j = k+1 then
      a.load j * max (a.pivot j-(r-1)) 0 else 0) (sum_le_sum fun j _ => ?_) ?_
    · split
      · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (h.pos _).le
      · exact le_rfl
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro j _ _
    split
    · exact mul_nonneg (h.pos _).le (le_max_right _ _)
    · exact le_rfl
  exact s.reuse h t hi hN win ⟨le_rfl,by linarith⟩ clear (by linarith)

end Layout

namespace Critical

/-- In a smallest obstruction, a narrow component above the table blocks
cannot have a free vertical route for the discarded material. -/
lemma obstructs (c : Critical hN a i) (s : a.Closed S 1) (hi : i ∈ S)
    {j : Fin N} (hj : a.level j = 2) (hr : ∀ l, a.level l = 2 → a.pivot l ≤ a.pivot j)
    (low : ∀ l ∈ S, a.level l = 2 → a.pivot j-1 ≤ a.pivot l) :
    ¬ a.Corridor S 1 (a.pivot j-1) := by
  obtain ⟨m,hm,_,_,max,_,bound⟩ := c.front
  have eq := le_antisymm (max j hj) (hr m hm)
  rw [← eq] at bound
  have h0 := c.good.lever_nn 2 (a.pivot j-1)
  have hn : (0:ℝ) < (N:ℝ)-1 := by
    have h7 : (7:ℝ) ≤ N := by exact_mod_cast c.big
    linarith
  have hl : a.pivot j-1 ≤ 0 := by
    by_contra ht
    linarith [mul_pos hn (lt_of_not_ge ht)]
  obtain ⟨b,hb⟩ := c.good.level_range i 0 (c.full i)
  have out : b ∉ S := fun e => by have := s.live b e; omega
  intro clear
  apply c.lost
  exact s.reuse_left c.good out hi hN
    (fun l mem e => ⟨low l mem e,hr l e⟩) clear (by linarith)

end Critical
end BlockStack

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j b : Fin N} {z : ℝ}

/-- The maximum amount of this block's reaction that can occur at or to the
right of z. All remaining force could, in the best case, sit at its left end. -/
noncomputable def capacity (a : Layout N) (i : Fin N) (z : ℝ) : ℝ :=
  if a.x i + 1/2 < z then 0
  else if a.pivot i < z then
    a.load i * (a.pivot i - (a.x i - 1/2)) / (z-(a.x i-1/2))
  else a.load i

lemma Good.cap_nn (h : a.Good) (i : Fin N) (z : ℝ) : 0 ≤ a.capacity i z := by
  have hp := (h.pivot_strict i).1
  unfold capacity
  split_ifs
  · exact le_rfl
  · exact div_nonneg (mul_nonneg (h.pos _).le (sub_nonneg.mpr hp.le)) (by linarith)
  · exact (h.pos i).le

lemma Good.cap_strict (h : a.Good) (hz : a.pivot i < z) :
    a.capacity i z < a.load i := by
  unfold capacity
  rw [if_pos hz]
  split
  · exact h.pos i
  have hp := (h.pivot_strict i).1
  apply (div_lt_iff₀ (by linarith : 0 < z-(a.x i-1/2))).mpr
  exact mul_lt_mul_of_pos_left (by linarith) (h.pos i)

lemma Good.cap_full (h : a.Good) (hz : z ≤ a.pivot i) : a.capacity i z = a.load i := by
  have hl := hz.trans (h.pivot_mem i).2
  rw [capacity,if_neg hl.not_gt,if_neg hz.not_gt]

lemma Good.cap_le (h : a.Good) (i : Fin N) (z : ℝ) : a.capacity i z ≤ a.load i := by
  rcases lt_or_ge (a.pivot i) z with ht|ht
  · exact (h.cap_strict ht).le
  exact (h.cap_full ht).le

lemma Good.load_part (h : a.Good) (hi : 1 < a.level i) (j : Fin N) :
    a.f i j ≤ a.load i := by
  rw [← h.wt i hi]
  exact single_le_sum (f := a.f i) (fun k _ => h.nn i k) (mem_univ j)

lemma Good.cap_part (h : a.Good) (hi : 1 < a.level i) (hz : z ≤ a.x b - 1/2) :
    a.f i b ≤ a.capacity i z := by
  by_cases hn : a.f i b = 0
  · rw [hn]; exact h.cap_nn i z
  have he := h.edge i b hn
  have hp := hz.trans he.2.2.2.1
  have ineq := hp.trans he.2.2.1.2
  by_cases ht : a.pivot i < z
  · let l := a.x i - 1/2
    have low : 0 < z - l := sub_pos.mpr ((h.pivot_strict i).1.trans ht)
    unfold capacity
    rw [if_neg ineq.not_gt,if_pos ht]
    apply (le_div_iff₀ low).mpr
    rw [← h.relative hi]
    refine le_trans (b := a.f i b * (a.p i b-l))
      (mul_le_mul_of_nonneg_left (by dsimp only [l]; linarith) (h.nn i b)) ?_
    apply single_le_sum (f := fun k => a.f i k * (a.p i k-l)) _ (mem_univ b)
    intro k _
    by_cases nz : a.f i k = 0
    · simp [nz]
    exact mul_nonneg (h.nn i k) (sub_nonneg.mpr (h.edge i k nz).2.2.1.1)
  rw [h.cap_full (le_of_not_gt ht)]
  exact h.load_part hi b

/-- An upper bound for the weight borne by a base block with left edge at
least z, even if some of the upper blocks span several supports. -/
noncomputable def effective (a : Layout N) (z : ℝ) : ℝ :=
  1 + ∑ j, if a.level j = 2 then a.capacity j z else 0

lemma Good.effective_pos (h : a.Good) (z : ℝ) : 0 < a.effective z := by
  apply add_pos_of_pos_of_nonneg zero_lt_one
  apply sum_nonneg
  intro i _
  split
  · exact h.cap_nn i z
  · exact le_rfl

lemma Good.lost_mass (h : a.Good) (hi : a.level i = 2) (hz : a.pivot i < z) :
    a.effective z < 1 + ((univ.filter fun k => 1 < a.level k).card : ℝ) := by
  rw [effective,← h.mass_at]
  apply add_lt_add_right
  refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ _,?_⟩
  · by_cases hj : a.level j = 2
    · simpa only [hj,if_true] using h.cap_le j z
    simp [hj]
  · simpa [hi] using h.cap_strict hz

end BlockStack.Layout

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j b : Fin N} {z : ℝ}

lemma Good.supported (h : a.Good) (hb : a.level b = 1) (hz : z ≤ a.x b - 1/2) :
    a.load b ≤ a.effective z := by
  refine add_le_add le_rfl (sum_le_sum fun i _ => ?_)
  split
  next hi => exact h.cap_part (by omega) hz
  next hi =>
    by_contra ht
    have := (h.edge i b (ne_of_not_le ht)).2.1
    omega

lemma Good.lever_effective (h : a.Good) {u : ℝ} (hz : z ≤ u) :
    a.lever 2 z ≤ a.lever 2 u + (a.effective z-1)*(u-z) := by
  rw [effective,add_sub_cancel_left,sum_mul]
  unfold lever
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases he : a.level i = 2
  · rw [if_pos he,if_pos he,if_pos he]
    rcases lt_or_ge (a.pivot i) z with hl|hl
    · rw [max_eq_right (sub_nonpos.mpr hl.le),mul_zero]
      exact add_nonneg (mul_nonneg (h.pos _).le (le_max_right _ _))
        (mul_nonneg (h.cap_nn _ _) (sub_nonneg.mpr hz))
    rw [h.cap_full hl,← mul_add,max_eq_left (sub_nonneg.mpr hl)]
    apply mul_le_mul_of_nonneg_left _ (h.pos _).le
    linarith [le_max_left (a.pivot i-u) 0]
  simp [he]

lemma Good.sharp (h : a.Good) (hb : a.level b = 1)
    (hr : ∀ j, a.level j = 1 → a.x j ≤ a.x b) (hz : z ≤ a.x b - 1/2) :
    a.effective z*z + 1/2 + a.lever 2 z + (a.x b - 1/2 - z) ≤ 0 := by
  have hn := (h.pivot_mem b).1.trans
    (div_nonpos_of_nonpos_of_nonneg (h.floor b hb) (h.pos b).le)
  linarith [h.lever_base hb hr,h.lever_effective hz,
    mul_le_mul_of_nonpos_right (h.supported hb hz) hn]

lemma Good.peak_pair (h : a.Good) (_hi : a.level i = 2)
    (_hr : ∀ j, a.level j = 2 → a.x j ≤ a.x i) (j : Fin N)
    (_hj : a.level j = 2) (hp : 0 < a.capacity j (a.pivot i-1)) :
    a.x i - 2 < a.x j := by
  by_contra hn
  have e : a.x j + 1/2 < a.pivot i-1 := by linarith [(h.pivot_strict i).1]
  rw [capacity,if_pos e] at hp
  exact lt_irrefl _ hp

/-- Only one other second-row block besides its rightmost member can have
nonzero capacity on the best placed base. -/
lemma Good.neighbor (h : a.Good) (hi : a.level i = 2)
    (hr : ∀ j, a.level j = 2 → a.x j ≤ a.x i)
    {k : Fin N} (hj : a.level j = 2) (hk : a.level k = 2) (nj : j ≠ i) (nk : k ≠ i)
    (pj : 0 < a.capacity j (a.pivot i-1)) (pk : 0 < a.capacity k (a.pivot i-1)) :
    j = k := by
  by_contra hn
  have sj := h.sep j i nj (by omega) (by omega)
  have sk := h.sep k i nk (by omega) (by omega)
  rw [abs_of_nonpos (sub_nonpos.mpr (hr j hj))] at sj
  rw [abs_of_nonpos (sub_nonpos.mpr (hr k hk))] at sk
  have sep := h.sep j k hn (by omega) (by omega)
  have ej := h.peak_pair hi hr j hj pj
  have ek := h.peak_pair hi hr k hk pk
  exact sep.not_gt (abs_lt.mpr ⟨by linarith,by linarith⟩)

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

lemma Good.row_cases (h : a.Good) (hi : 0 < a.level i) :
    a.load i = (a.stock (a.level i) : ℝ) ∨
    (a.load i + 1 ≤ (a.stock (a.level i) : ℝ) ∧
      a.stock (a.level i+1) + 2 ≤ a.stock (a.level i)) := by
  by_cases other : ∃ j, a.level j = a.level i ∧ j ≠ i
  · obtain ⟨j,hj,ne⟩ := other
    refine Or.inr ⟨?_,stock_two hj ne⟩
    rw [← h.row_load hi]
    have aux : ∀ l, (if l = i then a.load i else 0) + (if l = j then (1:ℝ) else 0) ≤
        if a.level l = a.level i then a.load l else 0 := by
      intro l
      by_cases ei : l = i
      · subst l; simp [ne.symm]
      by_cases ej : l = j
      · subst l; simpa [ne,hj] using h.load_one j
      rw [if_neg ei,if_neg ej,zero_add]
      split
      · exact (h.pos _).le
      · exact le_rfl
    simpa [sum_add_distrib] using sum_le_sum (s := univ) (fun l _ => aux l)
  left
  rw [← h.row_load hi,sum_eq_single i]
  · simp
  · intro j _ nj
    exact if_neg (fun e => other ⟨j,e,nj⟩)
  · simp

lemma Good.row_above (h : a.Good) (ht : a.level b < a.level i) :
    ∃ j, a.level j = a.level b+1 ∧ ∀ l, a.level l = a.level j → a.x l ≤ a.x j := by
  obtain ⟨t,he⟩ := h.level_range i (a.level b) ht
  let S := univ.filter fun l => a.level l = a.level b+1
  obtain ⟨j,hj,hm⟩ := exists_max_image S a.x ⟨t,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  have eq := (mem_filter.mp hj).2
  exact ⟨j,eq,fun l hl => hm l (mem_filter.mpr ⟨mem_univ _,hl.trans eq⟩)⟩

end BlockStack.Layout

namespace BlockStack

lemma final_slope {w : ℝ} (hw : 0 < w) :
    1-1/(2*w) ≤ (27/100)*(w+1) := by
  field_simp
  linarith [sq_nonneg (54*w-73)]

lemma slope_step {w v : ℝ} (hw : 0 < w) (hv : 1 ≤ v) (le : v ≤ w) :
    1 - (v+1/2)/w + (27/100)*(v+1) ≤ (27/100)*(w+1) := by
  field_simp
  by_cases h : 27*w ≤ 100
  · linarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr h),sq_nonneg (54*w-127)]
  linarith [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr (le_of_not_ge h))]

lemma slope_reset {w v : ℝ} (hw : 0 < w) (hv : v ≤ 2) :
    1 - (w+1/2)/w + (27/100)*(v+1) ≤ (27/100)*(w+1) := by
  field_simp
  linarith [mul_le_mul_of_nonneg_right hv hw.le,sq_nonneg (w-1)]

namespace Layout

variable {N : ℕ} {a : Layout N} {i j b : Fin N}

/-- With at most four blocks left, changes of the rightmost block's load
have a linear upper bound on the remaining reach, at any height. -/
lemma Good.four_slope (h : a.Good) (hb : 0 < a.level b) (hi : a.level b ≤ a.level i)
    (hr : ∀ l, a.level l = a.level b → a.x l ≤ a.x b)
    (small : a.stock (a.level b) ≤ 4) :
    a.x i + 1/2 ≤ a.pivot b + 27/100*(a.load b+1) := by
  suffices ∀ m : ℕ, m ≤ 4 → ∀ u, 0 < a.level u → a.level u ≤ a.level i →
      (∀ l, a.level l = a.level u → a.x l ≤ a.x u) → a.stock (a.level u) = m →
      a.x i + 1/2 ≤ a.pivot u + 27/100*(a.load u+1) from
    this _ small b hb hi hr rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro sm u hu hi hr hm
    rcases hi.eq_or_lt with he|ht
    · linarith [hr i he.symm,h.lowpoint u,final_slope (h.pos u)]
    obtain ⟨j,hj,hmax⟩ := h.row_above ht
    have down : a.stock (a.level j) < m := by rw [hj,← hm]; exact stock_falls a u
    have jpos : 0 < a.level j := by omega
    have reach := ih _ down (by omega) j jpos (by omega) hmax rfl
    have bound := h.next_bound hu hj hr
    rcases le_total (a.load j) (a.load u) with le|le
    · rw [min_eq_left le] at bound
      linarith [slope_step (h.pos u) (h.load_one j) le]
    rw [min_eq_right le] at bound
    have lim : a.load j ≤ 2 := by
      have jload := h.in_stock jpos
      rcases h.row_cases hu with big|⟨_,two⟩
      · have d : (a.stock (a.level j) : ℝ) < (m:ℝ) := by exact_mod_cast down
        rw [hm] at big
        linarith
      have c : a.stock (a.level j) ≤ 2 := by rw [hj]; omega
      exact jload.trans (by exact_mod_cast c)
    linarith [slope_reset (h.pos u) lim]

lemma Good.four_top (h : a.Good) (hb : 0 < a.level b) (hi : a.level b ≤ a.level i)
    (hr : ∀ l, a.level l = a.level b → a.x l ≤ a.x b)
    (small : a.stock (a.level b) ≤ 4) (four : a.load b = 4) :
    a.x i + 1/2 ≤ a.pivot b + 241/200 := by
  rcases hi.eq_or_lt with he|ht
  · have := h.lowpoint b
    rw [four] at this
    linarith [hr i he.symm]
  obtain ⟨j,hj,hmax⟩ := h.row_above ht
  have sm : a.stock (a.level j) ≤ 3 := by rw [hj]; have := stock_falls a b; omega
  have jp : 0 < a.level j := by omega
  have jl := (h.in_stock jp).trans (show (a.stock (a.level j) : ℝ) ≤ 3 by exact_mod_cast sm)
  have bd := h.next_bound hb hj hr
  rw [four,min_eq_left (by linarith : a.load j ≤ 4)] at bd
  linarith [h.four_slope jp (by omega : a.level j ≤ a.level i) hmax (by omega)]

lemma Good.four_load (h : a.Good) (hb : 0 < a.level b)
    (small : a.stock (a.level b) ≤ 4) : a.load b ≤ 3 ∨ a.load b = 4 := by
  have top : (a.stock (a.level b) : ℝ) ≤ 4 := by exact_mod_cast small
  rcases h.row_cases hb with eq|⟨lo,_⟩
  · by_cases big : a.stock (a.level b) = 4
    · right; rw [eq,big]; norm_num
    left
    rw [eq]
    exact_mod_cast (show a.stock (a.level b) ≤ 3 by omega)
  left
  linarith

end Layout
end BlockStack

namespace BlockStack

variable {N : ℕ}

lemma slope_small {w v : ℝ} (hw : 0 < w) (hv : 1 ≤ v) (hv' : v ≤ 3)
    (size : (N:ℝ) = 7 ∨ (N:ℝ) = 8) :
    2 - (w+1/2)/((N:ℝ)-1) - (min v w + 1/2)/w + (27/100)*(v+1) ≤
      13/6-9/(2*(N:ℝ)) := by
  rcases le_total v w with le|le
  · rw [min_eq_left le]
    by_cases sm : 27*w ≤ 100
    · have h := mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr sm)
      rcases size with e|e <;> rw [e] <;> norm_num <;> field_simp
      · linarith [sq_nonneg (w-3*(2-1/12+54/100-(13/6-9/14)))]
      · linarith [sq_nonneg (w-7/2*(2-1/14+54/100-(13/6-9/16)))]
    have h := mul_nonneg (sub_nonneg.mpr hv') (sub_nonneg.mpr (le_of_not_ge sm))
    rcases size with e|e <;> rw [e] <;> norm_num <;> field_simp
    · linarith [sq_nonneg (w-3*(2-1/12+108/100-(13/6-9/14)))]
    · linarith [sq_nonneg (w-7/2*(2-1/14+108/100-(13/6-9/16)))]
  rw [min_eq_right le]
  have h := mul_le_mul_of_nonneg_right hv' hw.le
  rcases size with e|e <;> rw [e] <;> norm_num <;> field_simp <;>
    linarith [sq_nonneg (w-3/2)]

lemma slope_eight {w : ℝ} (hw : 0 < w) :
    2 - (w+1/2)/7 - (min 4 w + 1/2)/w + 241/200 ≤ 13/6-9/16 := by
  rcases le_total 4 w with le|le
  · rw [min_eq_left le]
    field_simp
    linarith [sq_nonneg (w-11/2)]
  rw [min_eq_right le]
  field_simp
  linarith [sq_nonneg (w-37/20)]

namespace Layout

variable {a : Layout N} {i : Fin N}

lemma Good.eight_upper (h : a.Good) (hn : 7 ≤ N) (hn' : N ≤ 8) (hi : 3 ≤ a.level i)
    (hb : ¬ ∃! j, a.level j = 1) (hw : ¬ a.Narrow) :
    a.x i + 1/2 ≤ 13/6 - 9/(2*(N:ℝ)) := by
  obtain ⟨b,hb'⟩ := h.level_range i 0 (by omega)
  obtain ⟨k,hk,hkr⟩ := h.row_above (b := b) (i := i) (by omega)
  obtain ⟨j,hj,hjr⟩ := h.row_above (b := k) (i := i) (by omega)
  have hk2 : a.level k = 2 := by omega
  have hj3 : a.level j = 3 := by omega
  have upper := h.multi_pressure hk2 hb
  have step := h.next_bound (by omega : 0 < a.level k) hj hkr
  have stock : a.stock (a.level j) ≤ 4 := by
    rw [hj3,show 3 = 2+1 from rfl,stock_succ]
    have := h.above_two (i := i) (by omega) hb hw
    omega
  have pos : 0 < a.level j := by omega
  have le : a.level j ≤ a.level i := by omega
  rcases h.four_load pos stock with sml|big
  · have size : (N:ℝ) = 7 ∨ (N:ℝ) = 8 := by exact_mod_cast (show N = 7 ∨ N = 8 by omega)
    linarith [slope_small (h.pos k) (h.load_one j) sml size,h.four_slope pos le hjr stock]
  have reach := h.four_top pos le hjr stock big
  have bd := h.high_load (i := j) (by omega) hb hw
  have sz : (N:ℝ) = 8 := by linarith [show (N:ℝ) ≤ 8 by exact_mod_cast hn']
  rw [sz] at upper ⊢
  rw [big] at step
  norm_num at upper ⊢
  have endpt := slope_eight (h.pos k)
  norm_num at endpt
  linarith

end Layout

theorem upto_eight (hN : 0 < N) (hn : N ≤ 8) : D N hN = D1 N hN := by
  by_cases sm : N ≤ 6
  · exact upto_six hN sm
  apply by_block hN
  intro a h full i _
  by_cases lo : a.level i ≤ 2
  · exact h.low hN (full i) lo
  by_cases hb : ∃! j, a.level j = 1
  · exact h.wins hN hb (full i)
  by_cases hw : a.Narrow
  · exact h.narrow hN hw (full i)
  have le := h.eight_upper (i := i) (by omega) hn (by omega) hb hw
  obtain ⟨n,rfl⟩ : ∃ n, N = 6+n := ⟨N-6,by omega⟩
  obtain ⟨s⟩ := Split.sized n (by omega) (by omega)
  rw [Nat.cast_add, Nat.cast_ofNat, add_comm (6:ℝ) (n:ℝ)] at le
  exact (s.win hN).mono (by linarith [s.value])

end BlockStack

namespace BlockStack.Layout

variable {N M : ℕ} {a : Layout N} {i j : Fin N}

/-- An assembly which can be placed on a suitable system of supports.
All labels are used. Its lowest row has yet to be supported. -/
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

variable {S : Finset (Fin N)} {k : ℕ}

noncomputable def tail (a : Layout N) (S : Finset (Fin N)) (k : ℕ) : Layout S.card :=
  a.cut (fun i => (S.equivFin.symm i).val) k 0

lemma Closed.cut_data (hs : a.Closed S k) (h : a.Good) :
    (a.tail S k).Floating ∧
    ∀ i, let j := (S.equivFin.symm i).val
         (a.tail S k).load i = a.load j ∧ (a.tail S k).pivot i = a.pivot j := by
  let f : Fin S.card → Fin N := fun i => (S.equivFin.symm i).val
  have hf : Function.Injective f := Subtype.val_injective.comp S.equivFin.symm.injective
  have mem : ∀ j, f j ∈ S := fun j => (S.equivFin.symm j).property
  have ran : ∀ j ∈ S, j ∈ Set.range f := by
    intro j hj
    exact ⟨S.equivFin ⟨j,hj⟩,by simp [f]⟩
  have live : ∀ i, k < a.level (f i) := fun i => hs.live _ (mem i)
  have up : ∀ i j, a.f i (f j) ≠ 0 → i ∈ Set.range f :=
    fun i j hi => ran i (hs.up _ _ (mem j) hi)
  have down : ∀ i j, k+1 < a.level (f i) → a.f (f i) j ≠ 0 → j ∈ Set.range f :=
    fun i j hi hn => ran j (hs.down _ _ (mem i) hi hn)
  have wt : ∀ i, (a.cut f k 0).load i = a.load (f i) := cut_load k 0 hf up
  have tq : ∀ i, (a.cut f k 0).torque i = a.torque (f i) := by
    intro i
    rw [cut_torque k 0 hf up,mul_zero,sub_zero]
  refine ⟨?_,fun i => ⟨wt i,?_⟩⟩
  · change (a.cut f k 0).Floating
    constructor
    · exact fun i => Nat.sub_pos_of_lt (live i)
    · intro i j ne he
      change a.level (f i) - k = a.level (f j) - k at he
      have := live i
      have := live j
      simpa only [cut,sub_zero] using h.sep (f i) (f j) (hf.ne ne) (by omega) (by omega)
    · exact fun i j => h.nn _ _
    · intro i j hn
      obtain ⟨_,he,hh⟩ := h.edge (f i) (f j) hn
      have := live j
      simp only [cut,sub_zero]
      exact ⟨by omega,hh⟩
    · intro i hi
      change 1 < a.level (f i)-k at hi
      rw [wt,← h.wt (f i) (by omega)]
      exact sum_supported (a.f (f i)) hf (fun j => down i j (by omega))
    · intro i hi
      change 1 < a.level (f i)-k at hi
      rw [tq,← h.mom (f i) (by omega)]
      simp only [cut,sub_zero]
      exact sum_supported (fun j => a.f (f i) j * a.p (f i) j) hf
        (fun j hn => down i j (by omega) (left_ne_zero_of_mul hn))
  change (a.cut f k 0).pivot i = a.pivot (f i)
  rw [pivot,wt,tq]
  rfl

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

/-- Linear constraints for a force f and moment m in the intersection of
two unit intervals centred at x and y. This allows zero force even when
the two intervals do not intersect. -/
structure Fits (x y f m : ℝ) : Prop where
  nn : 0 ≤ f
  xl : f*(x-1/2) ≤ m
  xr : m ≤ f*(x+1/2)
  yl : f*(y-1/2) ≤ m
  yr : m ≤ f*(y+1/2)

namespace Fits
variable {x y f g m n w s p : ℝ}

lemma zero (x y : ℝ) : Fits x y 0 0 := by
  constructor <;> simp

lemma moment (h : Fits x y f m) : f * (m / f) = m := by
  by_cases e : f = 0
  · subst f
    linarith [h.xl,h.xr]
  exact mul_div_cancel₀ _ e

lemma point (h : Fits x y f m) (hf : f ≠ 0) :
    m/f ∈ Set.Icc (x-1/2) (x+1/2) ∧ m/f ∈ Set.Icc (y-1/2) (y+1/2) := by
  have hp := lt_of_le_of_ne h.nn hf.symm
  simp only [Set.mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
  exact ⟨⟨by linarith [h.xl],by linarith [h.xr]⟩,by linarith [h.yl],by linarith [h.yr]⟩

/-- Move the two resultants towards the common endpoint while keeping
their magnitudes and total moment fixed. There is then no simultaneous
positive lever arm on the right and negative lever arm on the left. -/
lemma normalize (hr : Fits x (s+1/2) f m) (hl : Fits x (s-1/2) g n)
    (e : f+g=w) (t : m+n=w*p) :
    Fits x (s+1/2) f (f*s+w*max (p-s) 0) ∧
    Fits x (s-1/2) g (g*s-w*max (s-p) 0) ∧
    f*s+w*max (p-s) 0 ≤ m ∧ n ≤ g*s-w*max (s-p) 0 := by
  have hw : 0 ≤ w := e ▸ add_nonneg hr.nn hl.nn
  have ws := congrArg (· * s) e
  have r : f*s+w*max (p-s) 0 ≤ m := by
    rw [mul_max_of_nonneg _ _ hw,mul_zero]
    rw [add_comm]; exact le_sub_iff_add_le.mp (max_le (by linarith [hl.yr]) (by linarith [hr.yl]))
  have l : n ≤ g*s-w*max (s-p) 0 := by
    rw [mul_max_of_nonneg _ _ hw,mul_zero]
    exact le_sub_comm.mpr (max_le (by linarith [hr.yl]) (by linarith [hl.yr]))
  have fr := mul_nonneg hw (le_max_right (p-s) 0)
  have gl := mul_nonneg hw (le_max_right (s-p) 0)
  refine ⟨⟨hr.nn,?_,r.trans hr.xr,by linarith,r.trans hr.yr⟩,
    ⟨hl.nn,hl.xl.trans l,?_,hl.yl.trans l,by linarith⟩,r,l⟩
  · rcases le_total (x-1/2) s with le|le
    · linarith [mul_le_mul_of_nonneg_left le hr.nn]
    linarith [mul_le_mul_of_nonneg_left le hl.nn,
      mul_le_mul_of_nonneg_left (le_max_left (p-s) 0) hw,hr.xl,hl.xl]
  rcases le_total s (x+1/2) with le|le
  · linarith [mul_le_mul_of_nonneg_left le hl.nn]
  linarith [mul_le_mul_of_nonneg_left le hr.nn,
    mul_le_mul_of_nonneg_left (le_max_left (s-p) 0) hw,hr.xr,hl.xr]

end Fits

variable {N : ℕ} (a : Layout N) (s : ℝ) (d : Fin N → ℝ)

def due (i : Fin N) : ℝ := if a.level i = 1 then a.load i else 0

def leftShare (i : Fin N) : ℝ := a.due i - d i

noncomputable def plusMoment (i : Fin N) : ℝ :=
  d i*s+a.due i*max (a.pivot i-s) 0

noncomputable def minusMoment (i : Fin N) : ℝ :=
  a.leftShare d i*s-a.due i*max (s-a.pivot i) 0

lemma moment_total (i : Fin N) :
    a.plusMoment s d i + a.minusMoment s d i = a.due i * a.pivot i := by
  simp only [plusMoment,minusMoment,leftShare]
  rcases le_total (a.pivot i) s with le|le
  · rw [max_eq_right (sub_nonpos.mpr le),max_eq_left (sub_nonneg.mpr le)]
    ring
  rw [max_eq_left (sub_nonneg.mpr le),max_eq_right (sub_nonpos.mpr le)]
  ring

/-- Each component of d is the part of one reaction assigned to the right
support. Only linear inequalities in d appear at fixed seam s. -/
structure Shares : Prop where
  right : ∀ i, Fits (a.x i) (s+1/2) (d i) (a.plusMoment s d i)
  left : ∀ i, Fits (a.x i) (s-1/2) (a.leftShare d i) (a.minusMoment s d i)

variable {a : Layout N} {s : ℝ} {d : Fin N → ℝ}

lemma Shares.off (h : a.Shares s d) {i : Fin N} (hi : a.level i ≠ 1) :
    d i = 0 ∧ a.leftShare d i = 0 := by
  have l := (h.left i).nn
  have e : a.leftShare d i = -d i := by simp [leftShare,due,hi]
  rw [e] at l ⊢
  constructor <;> linarith [(h.right i).nn]

end BlockStack.Layout

namespace BlockStack.Layout

variable {N : ℕ} (a : Layout N) (s : ℝ) (d : Fin N → ℝ)

def eastMass (d : Fin N → ℝ) : ℝ := 1 + ∑ i, d i
def westMass : ℝ := 1 + ∑ i, a.leftShare d i

noncomputable def east : ℝ := ((s+1/2) + ∑ i, a.plusMoment s d i) / eastMass d
noncomputable def west : ℝ := ((s-1/2) + ∑ i, a.minusMoment s d i) / a.westMass d

/-- Two touching upper supports and one base whose right edge is at the
centre of pressure of the right support. -/
noncomputable def pair : Layout 3 where
  x i := if i = 0 then a.east s d - 1/2 else if i = 1 then s+1/2 else s-1/2
  level i := if i = 0 then 1 else 2
  f i j := if j = 0 then
    (if i = 0 then 0 else if i = 1 then eastMass d else a.westMass d) else 0
  p i _ := if i = 1 then a.east s d else a.west s d

def transfer (i : Fin N) (j : Fin 3) : ℝ :=
  if j = 0 then 0 else if j = 1 then d i else a.leftShare d i

noncomputable def point (i : Fin N) (j : Fin 3) : ℝ :=
  if j = 1 then a.plusMoment s d i / d i else a.minusMoment s d i / a.leftShare d i

lemma sum3 (g : Fin 3 → ℝ) : ∑ i, g i = g 0 + (g 1 + g 2) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  rfl

variable {a : Layout N} {s : ℝ} {d : Fin N → ℝ}

lemma f10 : (1:Fin 3) ≠ 0 := by decide
lemma f20 : (2:Fin 3) ≠ 0 := by decide
lemma f21 : (2:Fin 3) ≠ 1 := by decide

namespace Shares

lemma ep (h : a.Shares s d) : 0 < eastMass d :=
  add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ => (h.right i).nn)

lemma wp (h : a.Shares s d) : 0 < a.westMass d :=
  add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ => (h.left i).nn)

lemma em (h : a.Shares s d) :
    eastMass d * a.east s d = (s+1/2) + ∑ i, a.plusMoment s d i :=
  mul_div_cancel₀ _ h.ep.ne'

lemma wm (h : a.Shares s d) :
    a.westMass d * a.west s d = (s-1/2) + ∑ i, a.minusMoment s d i :=
  mul_div_cancel₀ _ h.wp.ne'

lemma east_range (h : a.Shares s d) : s < a.east s d ∧ a.east s d < s+1 := by
  have lower := sum_le_sum (s := univ) (fun i _ => (h.right i).yl)
  have upper := sum_le_sum (s := univ) (fun i _ => (h.right i).yr)
  rw [← sum_mul] at lower upper
  unfold east
  rw [lt_div_iff₀ h.ep,div_lt_iff₀ h.ep]
  unfold eastMass
  constructor <;> linarith

lemma west_range (h : a.Shares s d) : s-1 < a.west s d ∧ a.west s d < s := by
  have lower := sum_le_sum (s := univ) (fun i _ => (h.left i).yl)
  have upper := sum_le_sum (s := univ) (fun i _ => (h.left i).yr)
  rw [← sum_mul] at lower upper
  unfold west
  rw [lt_div_iff₀ h.wp,div_lt_iff₀ h.wp]
  unfold westMass
  constructor <;> linarith

lemma through (h : a.Shares s d) (i : Fin N) :
    ∑ j, a.transfer d i j * a.point s d i j = a.due i * a.pivot i := by
  rw [sum3,← a.moment_total s d i]
  simp [transfer,point,f20,f21,(h.right i).moment,(h.left i).moment]

lemma table (h : a.Shares s d) (u : a.Floating) :
    (a.pair s d).torque 0 = 2*s + (a.east s d - 1/2) +
      ∑ i, if a.level i = 1 then a.torque i else 0 := by
  have e : (∑ i, a.plusMoment s d i) + (∑ i, a.minusMoment s d i) =
      ∑ i, if a.level i = 1 then a.torque i else 0 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [moment_total,due]
    split <;> simp only [u.pivot_mul,zero_mul]
  rw [torque,sum3]
  simp only [pair,f10,f20,f21,if_true,if_false,zero_mul,zero_add]
  rw [h.em,h.wm]
  linarith

lemma load (a : Layout N) (s : ℝ) (d : Fin N → ℝ) (u : a.Floating) :
    (a.pair s d).load 0 = (3:ℝ) + N := by
  have sum : ∑ i, a.due i = (N:ℝ) := by
    have e : ∀ i, 0 < a.level i := u.full
    have count : (univ.filter fun i => 0 < a.level i) = univ :=
      filter_true_of_mem (fun i _ => e i)
    let t := ∑ i, max (a.pivot i) 0
    have lim : ∀ i, a.level i = 1 → a.torque i ≤ a.load i * t := by
      intro i _
      rw [← u.pivot_mul]
      exact mul_le_mul_of_nonneg_left ((le_max_left _ _).trans
        (single_le_sum (f := fun i => max (a.pivot i) 0)
          (fun i _ => le_max_right _ _) (mem_univ i))) (u.positive i).le
    have eq := (u.at_table lim).mass_at 0
    change (∑ i, a.due i) = ((univ.filter fun i => 0 < a.level i).card : ℝ) at eq
    simpa [count] using eq
  have mass : eastMass d + a.westMass d = 2+(N:ℝ) := by
    unfold eastMass westMass leftShare
    rw [sum_sub_distrib,sum]
    ring
  unfold Layout.load
  rw [sum3]
  simp [pair,f20,f21]
  linarith

end Shares
end BlockStack.Layout

namespace BlockStack.Layout

lemma tri (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide

variable {N K : ℕ} {a : Layout N} {s : ℝ} {d : Fin N → ℝ}

namespace Shares

lemma pair_inside (h : a.Shares s d) (span : a.east s d - a.west s d ≤ 1) :
    ∀ i j, (a.pair s d).f i j ≠ 0 →
      (a.pair s d).level i = (a.pair s d).level j+1 ∧
      (a.pair s d).p i j ∈ Set.Icc ((a.pair s d).x i - 1/2) ((a.pair s d).x i + 1/2) ∧
      (a.pair s d).p i j ∈ Set.Icc ((a.pair s d).x j - 1/2) ((a.pair s d).x j + 1/2) := by
  intro i j
  have he := h.east_range
  have hw := h.west_range
  rcases tri j with rfl|rfl|rfl
  · rcases tri i with rfl|rfl|rfl <;>
      simp [pair,f20,f21,Set.mem_Icc] <;> intro _ <;> repeat' first | constructor | linarith
  · simp [pair]
  simp [pair,f20]

lemma pair_out (h : a.Shares s d) :
    ∀ i, 1 < (a.pair s d).level i →
      ∑ j, (a.pair s d).f i j * (a.pair s d).p i j =
        (a.pair s d).torque i + ∑ j, a.transfer d j i * a.point s d j i := by
  intro i
  rcases tri i with rfl|rfl|rfl
  · simp [pair]
  · have eq : ∀ j, d j * (a.plusMoment s d j / d j) = a.plusMoment s d j :=
      fun j => (h.right j).moment
    simp [pair,torque,transfer,point,h.em,eq]
  have eq : ∀ j, a.leftShare d j * (a.minusMoment s d j / a.leftShare d j) =
      a.minusMoment s d j := fun j => (h.left j).moment
  simp [pair,torque,transfer,point,f20,f21,h.wm,eq]

lemma support (h : a.Shares s d) (u : a.Floating)
    (span : a.east s d - a.west s d ≤ 1) :
    (a.pair s d).Support a 2 (a.transfer d) (a.point s d) := by
  constructor
  · decide
  · intro i; simp only [pair]; split <;> decide
  · intro i; simp only [pair]; split <;> decide
  · intro i j
    rcases tri i with rfl|rfl|rfl <;> rcases tri j with rfl|rfl|rfl <;>
      simp [pair,f20,f21,f20.symm,f21.symm] <;>
      first | exact le_trans (by linarith) (le_abs_self _) |
        exact le_trans (by linarith) (neg_le_abs _)
  · intro i j
    simp only [pair]
    split_ifs <;> first | exact le_rfl | exact h.ep.le | exact h.wp.le
  · exact h.pair_inside span
  · intro i
    rcases tri i with rfl|rfl|rfl <;> simp [pair,sum3,Layout.load,f20,f21,transfer,eastMass,westMass]
  · exact h.pair_out
  · intro i j
    rcases tri j with rfl|rfl|rfl
    · simp [transfer]
    · simpa [transfer] using (h.right i).nn
    simpa [transfer,f20,f21] using (h.left i).nn
  · intro i j hn
    have low : a.level i = 1 := by
      by_contra ht
      obtain ⟨e,l⟩ := h.off ht
      simp [transfer,e,l] at hn
    rcases tri j with rfl|rfl|rfl
    · simp [transfer] at hn
    · have ne : d i ≠ 0 := by simpa [transfer] using hn
      simpa only [pair,point,low,f10,if_true,if_false,true_and] using (h.right i).point ne
    have ne : a.leftShare d i ≠ 0 := by simpa [transfer,f20,f21] using hn
    simpa only [pair,point,low,f20,f21,if_true,if_false,true_and] using (h.left i).point ne
  · intro i hi
    simp [sum3,transfer,f20,f21,leftShare,due,hi]
  intro i hi
  rw [h.through,due,if_pos hi,u.pivot_mul]

lemma price (h : a.Shares s d) (u : a.Floating)
    (span : a.east s d - a.west s d ≤ 1) (hK : 0 < K) (small : 3 + N ≤ K)
    (i : Fin N) (t : ℝ)
    (budget : 2*s + (a.east s d - 1/2) +
      (∑ j, if a.level j = 1 then a.torque j else 0) ≤ (3+(N:ℝ))*t) :
    Wins hK (a.x i - t + (credit K - credit (3+N))) := by
  have root : ∀ j, (a.pair s d).level j = 1 ↔ j = 0 := by
    intro j
    simp only [pair]
    split <;> simp_all
  refine (h.support u span).extend u
    ⟨0,(root 0).mpr rfl,fun j hj => (root j).mp hj⟩ (r := t) ?_ hK small i
  intro j hj
  rw [(root j).mp hj,h.table u,Shares.load a s d u]
  simpa only [transfer,if_true,zero_mul,sum_const_zero,add_zero] using budget

end Shares
end BlockStack.Layout

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j u v : Fin N} {k : ℕ} {S : Finset (Fin N)} {s t : ℝ}

lemma Closed.use_pair (hs : a.Closed S k) (h : a.Good) (hN : 0 < N)
    (hi : i ∈ S) (small : 3 + S.card ≤ N) {d : Fin S.card → ℝ}
    (sh : (a.tail S k).Shares s d)
    (span : (a.tail S k).east s d - (a.tail S k).west s d ≤ 1)
    (budget : 2*s + ((a.tail S k).east s d - 1/2) +
      (∑ j, if (a.tail S k).level j = 1 then (a.tail S k).torque j else 0) ≤
        (3+(S.card:ℝ))*t) :
    Wins hN (a.x i - t + (credit N - credit (3+S.card))) := by
  let j := S.equivFin ⟨i,hi⟩
  have eq : (a.tail S k).x j = a.x i := by simp [j,tail,cut]
  have ok := sh.price (hs.cut_data h).1 span hN small j t budget
  rwa [eq] at ok

noncomputable def crown (a : Layout N) (k : ℕ) : Layout (a.stock (k+1)) :=
  a.tail (univ.filter fun i => k < a.level i) k

lemma Good.crown_sum (h : a.Good) (k : ℕ) (g : ℝ → ℝ → ℝ) :
    (∑ i, if (a.crown k).level i = 1 then
       g ((a.crown k).load i) ((a.crown k).pivot i) else 0) =
    ∑ i, if a.level i = k+1 then g (a.load i) (a.pivot i) else 0 := by
  let S := univ.filter fun i => k < a.level i
  let f : Fin S.card → Fin N := fun i => (S.equivFin.symm i).val
  have hf : Function.Injective f := Subtype.val_injective.comp S.equivFin.symm.injective
  let T (i : Fin N) := if a.level i = k+1 then g (a.load i) (a.pivot i) else 0
  have ran : ∀ i, T i ≠ 0 → i ∈ Set.range f := by
    intro i hi
    have e : a.level i = k+1 := by by_contra hn; simp [T,hn] at hi
    have mem : i ∈ S := mem_filter.mpr ⟨mem_univ _,by omega⟩
    exact ⟨S.equivFin ⟨i,mem⟩,by simp [f]⟩
  refine Eq.trans ?_ (sum_supported T hf ran)
  apply sum_congr rfl
  intro i _
  have data := ((h.full_slice k).cut_data h).2 i
  change (a.crown k).load i = a.load (f i) ∧ (a.crown k).pivot i = a.pivot (f i) at data
  have lev : (a.crown k).level i = 1 ↔ a.level (f i) = k+1 := by
    change a.level (f i) - k = 1 ↔ _
    omega
  simp only [data.1,data.2,lev,T]

lemma Good.crown_torque (h : a.Good) (k : ℕ) :
    (∑ i, if (a.crown k).level i = 1 then (a.crown k).torque i else 0) =
      ∑ i, if a.level i = k+1 then a.torque i else 0 := by
  have u : (a.crown k).Floating := ((h.full_slice k).cut_data h).1
  simpa only [u.pivot_mul,h.pivot_mul] using h.crown_sum k (fun w p => w*p)

lemma Good.crown_lever (h : a.Good) (k : ℕ) (s : ℝ) :
    (∑ i, (a.crown k).due i * max ((a.crown k).pivot i - s) 0) = a.lever (k+1) s := by
  simpa only [due,ite_mul,zero_mul,lever] using h.crown_sum k (fun w p => w*max (p-s) 0)

lemma Good.pair_cut (h : a.Good) (hN : 0 < N) (hi : k < a.level i)
    (small : 3 + a.stock (k+1) ≤ N) {d : Fin (a.stock (k+1)) → ℝ}
    (sh : (a.crown k).Shares s d)
    (span : (a.crown k).east s d - (a.crown k).west s d ≤ 1)
    (budget : 2*s + ((a.crown k).east s d - 1/2) +
      (∑ j, if a.level j = k+1 then a.torque j else 0) ≤ (3+(a.stock (k+1):ℝ))*t)
    (gain : t ≤ credit N - credit (3+a.stock (k+1))) : Wins hN (a.x i) := by
  rw [← h.crown_torque] at budget
  exact ((h.full_slice k).use_pair h hN (mem_filter.mpr ⟨mem_univ i,hi⟩)
    small sh span budget).mono (by rw [stock_succ] at gain; linarith)

lemma Good.pair_cost (h : a.Good) (ne : u ≠ v)
    (row : ∀ i, a.level i = 2 ↔ i = u ∨ i = v) :
    a.x u + a.x v + (a.pivot u - 1/2) + (∑ i, if a.level i = 3 then a.torque i else 0) ≤ 0 := by
  have hu := (row u).mpr (Or.inl rfl)
  obtain ⟨b,hb,hr⟩ := h.base_right (i := u) (by omega)
  have old := h.joint hb hr
  have pivot := h.pivot_two hr hu
  rw [show 3 = 1+2 from rfl,h.sum_torque]
  have eq : (univ.filter fun i => a.level i = 2) = {u,v} := by
    ext j
    simp [row]
  change a.x u + a.x v + (a.pivot u - 1/2) +
    (∑ j, if a.level j = 2 then a.torque j - a.x j else 0) ≤ 0
  rw [← sum_filter,eq,sum_pair ne] at old ⊢
  linarith

lemma Good.replace_pair (h : a.Good) (hN : 0 < N) (hi : 2 < a.level i)
    (ne : u ≠ v) (row : ∀ j, a.level j = 2 ↔ j = u ∨ j = v)
    {d : Fin (a.stock 3) → ℝ} (sh : (a.crown 2).Shares s d)
    (span : (a.crown 2).east s d - (a.crown 2).west s d ≤ 1)
    (cost : 2*s + (a.crown 2).east s d ≤ a.x u + a.x v + a.pivot u) :
    Wins hN (a.x i) := by
  by_cases hb : ∃! j, a.level j = 1
  · exact h.wins hN hb (i := i) (by omega)
  by_cases hw : a.Narrow
  · exact h.narrow hN hw (i := i) (by omega)
  have many : a.stock 3 + 4 ≤ N := h.above_two (i := i) (by omega) hb hw
  have sm : 3 + a.stock 3 ≤ N := by omega
  refine h.pair_cut hN hi sm sh span (t := 0) ?_ (sub_nonneg.mpr (credit_mono sm))
  rw [mul_zero]
  linarith [h.pair_cost ne row]

end BlockStack.Layout

namespace BlockStack

variable {N : ℕ} {a : Layout N} {i j u v : Fin N} {k : ℕ} {s : ℝ} {hN : 0 < N}

namespace Layout

lemma Good.lever_right (h : a.Good) (hu : a.level u = k+1)
    (hr : ∀ i, a.level i = k+1 → a.x i ≤ a.x u) :
    a.lever (k+2) (a.x u - 1/2) + 1/2 ≤ a.load u * (a.pivot u - (a.x u - 1/2)) := by
  let z := a.x u - 1/2
  have e := h.lever_contact k z
  have est : a.lever (k+2) z ≤ ∑ i, a.f i u * (a.p i u-z) := by
    refine e.trans ?_
    rw [sum_eq_single u]
    · rw [if_pos hu]
      exact le_of_eq (sum_congr rfl fun i _ => by
        by_cases f : a.f i u = 0
        · simp [f]
        rw [max_eq_left (sub_nonneg.mpr (show z ≤ a.p i u from (h.edge i u f).2.2.2.1))])
    · intro j _ ne
      split
      next hj =>
        apply sum_eq_zero
        intro i _
        by_cases f : a.f i j = 0
        · simp [f]
        have e := h.sep j u ne (by omega) (by omega)
        rw [abs_of_nonpos (sub_nonpos.mpr (hr j hj))] at e
        have le : a.p i j ≤ z := by dsimp [z]; linarith [(h.edge i j f).2.2.2.2]
        rw [max_eq_right (sub_nonpos.mpr le),mul_zero]
      next => rfl
    · simp
  rw [Good.input_relative,← h.pivot_mul] at est
  dsimp only [z] at est
  linarith

lemma Good.crown_east (h : a.Good) (k : ℕ) {d : Fin (a.stock (k+1)) → ℝ}
    (sh : (a.crown k).Shares s d) :
    eastMass d * ((a.crown k).east s d - s) = 1/2 + a.lever (k+1) s := by
  rw [mul_sub,sh.em]
  simp only [plusMoment,sum_add_distrib,← sum_mul,h.crown_lever,eastMass]
  ring

/-- At the joint between two touching second-row blocks, transferring enough
load to the right while keeping the two pressure centres within a unit gives
a single base without any loss of reach. All blocks above the pair stay put. -/
lemma Good.redistribute (h : a.Good) (hN : 0 < N) (hi : 2 < a.level i)
    (row : ∀ j, a.level j = 2 ↔ j = u ∨ j = v)
    (hu : a.x u = s+1/2) (hv : a.x v = s-1/2)
    {d : Fin (a.stock 3) → ℝ} (sh : (a.crown 2).Shares s d)
    (weight : a.load u ≤ eastMass d)
    (span : (a.crown 2).east s d - (a.crown 2).west s d ≤ 1) :
    Wins hN (a.x i) := by
  have ne : u ≠ v := by intro e; subst v; linarith
  have hu' : a.level u = 1+1 := (row u).mpr (Or.inl rfl)
  have hr : ∀ j, a.level j = 1+1 → a.x j ≤ a.x u := by
    intro j hj
    rcases (row j).mp hj with rfl|rfl <;> linarith
  have left : a.x u - 1/2 = s := by linarith
  have lev := h.lever_right hu' hr
  rw [left] at lev
  have more := mul_le_mul_of_nonneg_right weight (sub_nonneg.mpr sh.east_range.1.le)
  have east := h.crown_east 2 sh
  change a.lever 3 s + 1/2 ≤ _ at lev
  change _ = 1/2+a.lever 3 s at east
  have e : (a.crown 2).east s d ≤ a.pivot u := by
    apply le_of_mul_le_mul_left _ (h.pos u)
    linarith
  exact h.replace_pair hN hi ne row sh span (by linarith)

end Layout

lemma Critical.pair_barrier (c : Critical hN a i)
    (row : ∀ j, a.level j = 2 ↔ j = u ∨ j = v)
    (hu : a.x u = s+1/2) (hv : a.x v = s-1/2)
    {d : Fin (a.stock 3) → ℝ} (sh : (a.crown 2).Shares s d)
    (weight : a.load u ≤ Layout.eastMass d) :
    1 < (a.crown 2).east s d - (a.crown 2).west s d := by
  have := c.tall
  exact lt_of_not_ge (fun span =>
    c.lost (c.good.redistribute hN (by omega : 2 < a.level i) row hu hv sh weight span))

end BlockStack

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j : Fin N} {z : ℝ}

noncomputable def incoming (a : Layout N) (j : Fin N) (z : ℝ) : ℝ :=
  ∑ i, a.f i j * max (a.p i j-z) 0

lemma Good.incoming_right (h : a.Good) (hz : z ≤ a.x j-1/2) :
    a.incoming j z + 1/2 ≤ a.load j * max (a.pivot j-z) 0 := by
  have e : a.incoming j z = ∑ i, a.f i j * (a.p i j-z) := by
    apply sum_congr rfl
    intro i _
    by_cases zero : a.f i j = 0
    · simp [zero]
    have ge := hz.trans (h.edge i j zero).2.2.2.1
    rw [max_eq_left (sub_nonneg.mpr ge)]
  rw [e,input_relative,← h.pivot_mul]
  linarith [mul_le_mul_of_nonneg_left (le_max_left (a.pivot j-z) 0) (h.pos j).le]

lemma Good.incoming_left (h : a.Good) (hz : a.x j+1/2 ≤ z) :
    a.incoming j z = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases zero : a.f i j = 0
  · simp [zero]
  have ge := (h.edge i j zero).2.2.2.2.trans hz
  rw [max_eq_right (sub_nonpos.mpr ge),mul_zero]

/-- On a block straddling a vertical line, bound the positive part of
the lever arm by the chord joining its endpoint values. -/
lemma secant {x p z : ℝ} (hz : z ∈ Set.Icc (x-1/2) (x+1/2))
    (hp : p ∈ Set.Icc (x-1/2) (x+1/2)) :
    max (p-z) 0 ≤ (p-(x-1/2))*(x+1/2-z) := by
  refine max_le ?_ (mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hz.2))
  linarith [mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hz.1)]

lemma Good.incoming_mid (h : a.Good) (hz : z ∈ Set.Icc (a.x j-1/2) (a.x j+1/2)) :
    a.incoming j z ≤ (a.load j * (a.pivot j - (a.x j-1/2)) - 1/2)*(a.x j+1/2-z) := by
  have e : a.incoming j z ≤
      (∑ i, a.f i j * (a.p i j-(a.x j-1/2))) * (a.x j+1/2-z) := by
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    rw [mul_assoc]
    by_cases zero : a.f i j = 0
    · simp [zero]
    exact mul_le_mul_of_nonneg_left (secant hz (h.edge i j zero).2.2.2) (h.nn i j)
  rw [input_relative,← h.pivot_mul] at e
  linarith

lemma max_product {w t : ℝ} (hw : 1 ≤ w) :
    (w*t-1/2)*(1-t) ≤ w/4-3/16 := by
  linarith [mul_nonneg (sub_nonneg.mpr hw) (sq_nonneg (t-1/2)),sq_nonneg (t-3/4)]

/-- Excess positive moment at the top face, compared with the resultant
on the bottom face. The subtraction is uniform even at unit weight. -/
lemma Good.excess (h : a.Good) (j : Fin N) (z : ℝ) :
    a.incoming j z ≤ a.load j * max (a.pivot j-z) 0 + (a.load j/4-3/16) := by
  rcases le_total z (a.x j-1/2) with le|le
  · linarith [h.incoming_right le,h.load_one j]
  rcases le_total (a.x j+1/2) z with ge|ge
  · rw [h.incoming_left ge]
    linarith [mul_nonneg (h.pos j).le (le_max_right (a.pivot j-z) 0),h.load_one j]
  have mid := h.incoming_mid (j := j) (z := z) ⟨le,ge⟩
  have sl := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_left (a.pivot j-z) 0) (h.pos j).le)
    (sub_nonneg.mpr ge)
  have pay := mul_nonneg (mul_nonneg (h.pos j).le (le_max_right (a.pivot j-z) 0))
    (sub_nonneg.mpr le)
  linarith [max_product (t := z-(a.x j-1/2)) (h.load_one j)]

end BlockStack.Layout

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j b c : Fin N} {k : ℕ} {z : ℝ}

lemma Good.second_in_row (h : a.Good) (hb : 0 < a.level b)
    (hi : a.level i = a.level b+1) (w : a.load b ≤ a.load i) :
    ∃ c, a.level c = a.level b ∧ c ≠ b := by
  by_contra hn
  have eq : a.load b = (a.stock (a.level b) : ℝ) := by
    rw [← h.row_load hb,sum_eq_single b]
    · simp
    · intro j _ nj
      exact if_neg (fun e => hn ⟨j,e,nj⟩)
    · simp
  have e : (a.stock (a.level i):ℝ) < (a.stock (a.level b):ℝ) :=
    Nat.cast_lt.mpr (by rw [hi]; exact stock_falls a b)
  linarith [h.in_stock (by omega : 0 < a.level i)]

lemma Good.reset_stock (h : a.Good) (hb : 0 < a.level b)
    (hi : a.level i = a.level b+1) (w : a.load b ≤ a.load i) :
    a.stock (a.level i) + 2 ≤ a.stock (a.level b) := by
  obtain ⟨c,hc,ne⟩ := h.second_in_row hb hi w
  rw [hi]
  exact stock_two hc ne

lemma Good.row_charge (h : a.Good) (hb : a.level b = k+1)
    (hc : a.level c = a.level b) (ne : c ≠ b) (hz : z ≤ a.x b-1/2) :
    a.lever (k+2) z + 1/2 ≤ a.lever (k+1) z +
      (((a.stock (k+1):ℝ)-a.load b)/4-3/16) := by
  have e : ∀ j, (if a.level j = k+1 then a.incoming j z else 0) +
      (if j = b then a.load b*(1/4) + 1/2 else 0) + (if j = c then (3/16:ℝ) else 0) ≤
      (if a.level j = k+1 then a.load j * max (a.pivot j-z) 0 else 0) +
      (if a.level j = k+1 then a.load j else 0)*(1/4) := by
    intro j
    by_cases eb : j = b
    · subst j
      rw [if_pos hb,if_pos rfl,if_neg ne.symm,if_pos hb,if_pos hb]
      linarith [h.incoming_right hz]
    rw [if_neg eb]
    by_cases ec : j = c
    · subst j
      rw [if_pos (hc.trans hb),if_pos rfl,if_pos (hc.trans hb),if_pos (hc.trans hb)]
      linarith [h.excess c z]
    rw [if_neg ec]
    by_cases ej : a.level j = k+1
    · rw [if_pos ej,if_pos ej,if_pos ej]
      linarith [h.excess j z]
    simp [ej]
  have sum := sum_le_sum (s := univ) (fun j _ => e j)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,← sum_mul,
    h.row_load (Nat.succ_pos k)] at sum
  have upper : a.lever (k+2) z ≤
      ∑ j, if a.level j = k+1 then a.incoming j z else 0 := h.lever_contact k z
  unfold lever at upper ⊢
  linarith

/-- Two-level estimate in the case where the upper rightmost load equals
or exceeds the one directly below. -/
lemma Good.lever_reset (h : a.Good) (hb : a.level b = k+1)
    (hi : a.level i = a.level b+1)
    (hr : ∀ j, a.level j = a.level b → a.x j ≤ a.x b)
    (w : a.load b ≤ a.load i) (z : ℝ) :
    a.load i*(a.pivot i-z) + 1/2 ≤ a.lever (k+1) z +
      (((a.stock (k+1):ℝ)-a.load b)/4-3/16) := by
  have hp : 0 < a.level b := by omega
  have ip : 0 < a.level i := by omega
  have one : a.load b + 1 ≤ (a.stock (k+1):ℝ) := by
    have mass := h.in_stock ip
    have le : (a.stock (a.level i):ℝ) + 1 ≤ (a.stock (k+1):ℝ) := by
      exact_mod_cast (show a.stock (a.level i) + 1 ≤ a.stock (k+1) from
        by rw [← hb]; have := h.reset_stock hp hi w; omega)
    linarith
  by_cases hz : z ≤ a.x b-1/2
  · obtain ⟨c,hc,ne⟩ := h.second_in_row hp hi w
    have cap : a.load i * (a.pivot i-z) ≤ a.lever (k+2) z := by
      refine le_trans (mul_le_mul_of_nonneg_left (le_max_left _ 0) (h.pos i).le) ?_
      unfold lever
      refine le_trans (b := if a.level i = k+2 then a.load i * max (a.pivot i-z) 0 else 0)
        (by rw [if_pos (by omega : a.level i = k+2)]) ?_
      apply single_le_sum (f := fun j => if a.level j = k+2 then
        a.load j*max (a.pivot j-z) 0 else 0) _ (mem_univ i)
      intro j _
      split
      · exact mul_nonneg (h.pos _).le (le_max_right _ _)
      exact le_rfl
    linarith [h.row_charge hb hc ne hz]
  have cap : a.load b*(a.pivot b-z) ≤ a.lever (k+1) z := by
    refine le_trans (mul_le_mul_of_nonneg_left (le_max_left _ 0) (h.pos b).le) ?_
    unfold lever
    refine le_trans (b := if a.level b = k+1 then a.load b * max (a.pivot b-z) 0 else 0)
      (by rw [if_pos hb]) ?_
    apply single_le_sum (f := fun j => if a.level j = k+1 then
      a.load j*max (a.pivot j-z) 0 else 0) _ (mem_univ b)
    intro j _
    split
    · exact mul_nonneg (h.pos _).le (le_max_right _ _)
    exact le_rfl
  have prev := h.rightmost_next hp hr hi
  rw [Good.input_relative,← h.pivot_mul] at prev
  linarith [mul_le_mul_of_nonneg_right w (sub_nonneg.mpr (le_of_not_ge hz))]

end BlockStack.Layout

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

lemma Good.reset_fall (h : a.Good) (hb : 0 < a.level b)
    (hi : a.level i = a.level b+1) (hr : ∀ l, a.level l = a.level b → a.x l ≤ a.x b)
    (w : a.load b ≤ a.load i) :
    a.pivot i ≤ a.pivot b - 1/(2*a.load b) := by
  have up := h.next_bound hb hi hr
  rw [min_eq_right w] at up
  have e : (a.load b+1/2)/a.load b = 1+1/(2*a.load b) := by
    have := h.pos b
    field_simp
  linarith

lemma Good.reset_two (h : a.Good) (hb : a.level b = 2)
    (hi : a.level i = 3) (hr : ∀ l, a.level l = a.level b → a.x l ≤ a.x b)
    (w : a.load b ≤ a.load i) (many : ¬ ∃! k, a.level k = 1) :
    ((N:ℝ)-1)*a.pivot i ≤
      ((N:ℝ)-1-a.load i)*(1-1/(2*a.load b))-1+((N:ℝ)-2-a.load b)/4-3/16 := by
  obtain ⟨top,lim⟩ := h.base_budget hb many
  have up := h.lever_reset (k := 1) hb (by omega : a.level i = a.level b+1) hr w (a.pivot b-1)
  have fall := h.reset_fall (by omega : 0 < a.level b)
    (by omega : a.level i = a.level b+1) hr w
  have nonneg : 0 ≤ (N:ℝ)-1-a.load i := by
    have side : a.load i ≤ (a.stock 2:ℝ) := h.slice_bound 1 (by omega)
    linarith
  change a.load i*(a.pivot i-(a.pivot b-1)) + 1/2 ≤ a.lever 2 (a.pivot b-1) +
    (((a.stock 2:ℝ)-a.load b)/4-3/16) at up
  linarith [mul_le_mul_of_nonneg_left fall nonneg]

lemma Good.reset_nine (h : a.Good) (hb : a.level b = 2)
    (hi : a.level i = 3) (hr : ∀ l, a.level l = a.level b → a.x l ≤ a.x b)
    (w : a.load b ≤ a.load i) (many : ¬ ∃! k, a.level k = 1) (hn : (N:ℝ) = 9) :
    a.pivot i ≤ 7/16 ∧ (a.load i = 5 → a.pivot i ≤ 3/10) := by
  have pos := h.pos b
  constructor
  · have fall := h.reset_fall (by omega : 0 < a.level b)
      (by omega : a.level i = a.level b+1) hr w
    have lim := h.multi_pressure hb many
    rw [hn] at lim
    norm_num at lim
    have price : 1/2 ≤ a.load b/8 + 1/(2*a.load b) := by
      field_simp
      linarith [sq_nonneg (a.load b-2)]
    linarith
  intro five
  have lim := h.reset_two hb hi hr w many
  rw [hn,five] at lim
  norm_num at lim
  have price : 6/5 ≤ a.load b/4 + 3*(1/(2*a.load b)) := by
    field_simp
    linarith [sq_nonneg (a.load b-12/5)]
  norm_num at price
  linarith

end BlockStack.Layout

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j b : Fin N}

lemma Good.top_weight (h : a.Good) (hb : 0 < a.level b) {m : ℕ}
    (small : a.stock (a.level b) ≤ m+1) :
    a.load b ≤ (m:ℝ) ∨ a.load b = (m:ℝ)+1 := by
  have sm : (a.stock (a.level b):ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast small
  rcases h.row_cases hb with eq|⟨le,_⟩
  · rcases small.eq_or_lt with e|e
    · right; rw [eq,e,Nat.cast_succ]
    left
    rw [eq]
    exact Nat.cast_le.mpr (by omega)
  left
  linarith

lemma Good.two_top_weights (h : a.Good) (hb : 0 < a.level b)
    (small : a.stock (a.level b) ≤ 2) : a.load b = 1 ∨ a.load b = 2 := by
  have e := h.top_weight hb (m := 1) small
  norm_num at e
  exact e.imp_left (fun le => le_antisymm le (h.load_one b))

lemma Good.two_top (h : a.Good) (hb : 0 < a.level b) (hi : a.level b ≤ a.level i)
    (hr : ∀ l, a.level l = a.level b → a.x l ≤ a.x b)
    (small : a.stock (a.level b) ≤ 2) :
    a.x i + 1/2 ≤ a.pivot b + 1 - 1/(2*a.load b) := by
  rcases hi.eq_or_lt with he|ht
  · linarith [hr i he.symm,h.lowpoint b]
  obtain ⟨j,hj,hjr⟩ := h.row_above ht
  have jp : 0 < a.level j := by omega
  have down : a.stock (a.level j) ≤ 1 := by rw [hj]; have := stock_falls a b; omega
  have eq : a.level j = a.level i := by
    by_contra hn
    obtain ⟨k,hk,_⟩ := h.row_above (b := j) (i := i) (by omega)
    have more := stock_falls a k
    have := stock_falls a j
    rw [← hk] at this
    omega
  have lo : a.load j = 1 := le_antisymm
    ((h.in_stock jp).trans (show (a.stock (a.level j):ℝ) ≤ 1 by exact_mod_cast down))
    (h.load_one j)
  have bd := h.next_bound hb hj hr
  have endpt := h.lowpoint j
  have high := hjr i eq.symm
  rcases h.two_top_weights hb small with w|w <;> rw [lo,w] at bd <;>
    rw [lo] at endpt <;> rw [w] <;> norm_num at bd endpt ⊢ <;> linarith

lemma Good.three_of_four (h : a.Good) (hb : 0 < a.level b) (hi : a.level b ≤ a.level i)
    (hr : ∀ l, a.level l = a.level b → a.x l ≤ a.x b)
    (small : a.stock (a.level b) ≤ 4) (lim : a.load b ≤ 3) :
    a.x i + 1/2 ≤ a.pivot b + 1 := by
  rcases hi.eq_or_lt with he|ht
  · linarith [hr i he.symm,h.lowpoint b,one_div_pos.mpr (show 0 < 2*a.load b by linarith [h.pos b])]
  obtain ⟨j,hj,hjr⟩ := h.row_above ht
  have jp : 0 < a.level j := by omega
  have sm : a.stock (a.level j) ≤ 2 := by
    rw [hj]
    rcases h.row_cases hb with big|⟨_,two⟩
    · have h3 : a.stock (a.level b) ≤ 3 := by rw [big] at lim; exact_mod_cast lim
      have := stock_falls a b; omega
    omega
  have step := h.next_bound hb hj hr
  have reach := h.two_top jp (by omega : a.level j ≤ a.level i) hjr sm
  rcases le_total (a.load b) (a.load j) with le|le
  · have := h.reset_fall hb hj hr le
    linarith [one_div_pos.mpr (show 0 < 2*a.load j by linarith [h.pos j]),
      one_div_pos.mpr (show 0 < 2*a.load b by linarith [h.pos b])]
  rw [min_eq_left le] at step
  have loss : (a.load j+1/2)/3 ≤ (a.load j+1/2)/a.load b :=
    div_le_div_of_nonneg_left (by linarith [h.load_one j]) (h.pos b) lim
  rcases h.two_top_weights jp sm with e|e <;> rw [e] at step reach loss <;>
    norm_num at reach loss step <;> linarith

lemma Good.four_of_five (h : a.Good) (hb : 0 < a.level b) (hi : a.level b ≤ a.level i)
    (hr : ∀ l, a.level l = a.level b → a.x l ≤ a.x b)
    (small : a.stock (a.level b) ≤ 5) (lim : a.load b ≤ 4) :
    a.x i + 1/2 ≤ a.pivot b + 241/200 := by
  rcases hi.eq_or_lt with he|ht
  · linarith [hr i he.symm,h.lowpoint b,one_div_pos.mpr (show 0 < 2*a.load b by linarith [h.pos b])]
  obtain ⟨j,hj,hjr⟩ := h.row_above ht
  have jp : 0 < a.level j := by omega
  have sm : a.stock (a.level j) ≤ 3 := by
    rw [hj]
    rcases h.row_cases hb with big|⟨_,two⟩
    · have h4 : a.stock (a.level b) ≤ 4 := by rw [big] at lim; exact_mod_cast lim
      have := stock_falls a b; omega
    omega
  have jl := (h.in_stock jp).trans (show (a.stock (a.level j):ℝ) ≤ 3 by exact_mod_cast sm)
  rcases le_total (a.load b) (a.load j) with le|le
  · have := h.reset_fall hb hj hr le
    linarith [h.three_of_four jp (by omega : a.level j ≤ a.level i) hjr (by omega) jl,
      one_div_pos.mpr (show 0 < 2*a.load b by linarith [h.pos b])]
  have step := h.next_bound hb hj hr
  rw [min_eq_left le] at step
  have loss : (a.load j+1/2)/4 ≤ (a.load j+1/2)/a.load b :=
    div_le_div_of_nonneg_left (by linarith [h.load_one j]) (h.pos b) lim
  linarith [h.four_slope jp (by omega : a.level j ≤ a.level i) hjr (by omega)]

lemma Good.five_top (h : a.Good) (hb : 0 < a.level b) (hi : a.level b ≤ a.level i)
    (hr : ∀ l, a.level l = a.level b → a.x l ≤ a.x b)
    (small : a.stock (a.level b) ≤ 5) (five : a.load b = 5) :
    a.x i + 1/2 ≤ a.pivot b + 34/25 := by
  rcases hi.eq_or_lt with he|ht
  · linarith [hr i he.symm,h.lowpoint b,one_div_pos.mpr (show 0 < 2*a.load b by linarith [h.pos b])]
  obtain ⟨j,hj,hjr⟩ := h.row_above ht
  have jp : 0 < a.level j := by omega
  have sm : a.stock (a.level j) ≤ 4 := by rw [hj]; have := stock_falls a b; omega
  have up : a.load j ≤ 5 := (h.in_stock jp).trans (by exact_mod_cast
    (show a.stock (a.level j) ≤ 5 by omega))
  have step := h.next_bound hb hj hr
  rw [five,min_eq_left up] at step
  have e : a.level j ≤ a.level i := by omega
  rcases h.four_load jp sm with le|four
  · linarith [h.four_slope jp e hjr sm,h.three_of_four jp e hjr sm le]
  linarith [h.four_top jp e hjr sm four]

end BlockStack.Layout

namespace BlockStack

/-- Three variable losses, with the coefficient of the last controlled by K. -/
lemma loss3_scaled {s w v m K : ℝ} (hs : 0 < s) (hw : 0 < w) (hv : 0 < v)
    (hm : 0 < m) (hk : 0 < K) (budget : 2*m*s^3*(1+s/K) ≤ K) :
    3*s+2*s^2/K ≤ w/m+(v+1/2)/w+K/(2*v) := by
  have p : 3*s ≤ (2*s^3*w/K)+v/w+K/(2*v) := by
    refine ag3 (by positivity) (div_nonneg hv.le hw.le) (by positivity) ?_
    field_simp
    exact le_rfl
  have q : 2*s^2/K ≤ 2*s^4*w/K^2+(1/2)/w := by
    field_simp
    linarith [sq_nonneg (2*s^2*w-K)]
  have price : 2*s^3*w/K+2*s^4*w/K^2 ≤ w/m := by
    field_simp at budget ⊢
    linarith [mul_le_mul_of_nonneg_right budget hw.le]
  rw [add_div v]
  linarith

lemma nine_gain {w v t : ℝ} (hw : 0 < w) (hv : 0 < v) (ht : 1 ≤ t) (ht' : t ≤ 3) :
    3-(w+1/2)/8-(v+1/2)/w-(t+1/2)/v+27/100*(t+1) ≤ 5/3 := by
  by_cases sm : 27/100 ≤ 1/v
  · have h := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr sm)
    have lo := loss3_scaled (by norm_num : (0:ℝ) < 54/100) hw hv
      (by norm_num : (0:ℝ) < 8) (by norm_num : (0:ℝ) < 3) (by norm_num)
    simp only [div_eq_mul_inv,mul_inv_rev] at h lo ⊢
    linarith
  have h := mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr (le_of_not_ge sm))
  have lo := loss3_scaled (by norm_num : (0:ℝ) < 734/1000) hw hv
    (by norm_num : (0:ℝ) < 8) (by norm_num : (0:ℝ) < 7) (by norm_num)
  simp only [div_eq_mul_inv,mul_inv_rev] at h lo ⊢
  linarith

lemma nine_four {w v : ℝ} (hw : 0 < w) (hv : 0 < v) :
    3-(w+1/2)/8-(v+1/2)/w-(4+1/2)/v+241/200 ≤ 5/3 := by
  have lo := loss3_scaled (by norm_num : (0:ℝ) < 8/10) hw hv
    (by norm_num : (0:ℝ) < 8) (by norm_num : (0:ℝ) < 9) (by norm_num)
  have e : (4+1/2)/v = 9/(2*v) := by field_simp; norm_num
  rw [e]
  linarith

lemma nine_back {w v : ℝ} (hw : 0 < w) (hv : 0 < v) :
    2-(w+1/2)/8-(v+1/2)/w-1/(2*v)+1 ≤ 5/3 := by
  have lo := loss3 (by norm_num : (0:ℝ) < 35/100) hw hv
    (by norm_num : (0:ℝ) < 8) (by norm_num)
  linarith

end BlockStack

namespace BlockStack

variable {N : ℕ}

namespace Layout

variable {a : Layout N} {i j b : Fin N}

lemma Good.nine_chain (h : a.Good) (hj : 0 < a.level j)
    (hi : a.level j < a.level i) (hr : ∀ l, a.level l = a.level j → a.x l ≤ a.x j)
    (small : a.stock (a.level j) ≤ 5) {w : ℝ} (hw : 0 < w)
    (low : a.pivot j ≤ 2-(w+1/2)/8-(a.load j+1/2)/w) :
    a.x i + 1/2 ≤ 5/3 := by
  obtain ⟨t,ht,htr⟩ := h.row_above hi
  have sm : a.stock (a.level t) ≤ 4 := by rw [ht]; have := stock_falls a j; omega
  have tp : 0 < a.level t := by omega
  have ti : a.level t ≤ a.level i := by omega
  rcases le_total (a.load t) (a.load j) with le|le
  · have step := h.next_bound hj ht hr
    rw [min_eq_left le] at step
    rcases h.four_load tp sm with lim|eq
    · linarith [nine_gain hw (h.pos j) (h.load_one t) lim,h.four_slope tp ti htr sm]
    rw [eq] at step
    linarith [nine_four hw (h.pos j),h.four_top tp ti htr sm eq]
  have st := h.reset_stock hj ht le
  have lim : a.load t ≤ 3 := (h.in_stock tp).trans (by exact_mod_cast
    (show a.stock (a.level t) ≤ 3 by omega))
  linarith [h.reset_fall hj ht hr le,h.three_of_four tp ti htr sm lim,nine_back hw (h.pos j)]

lemma Good.nine_upper (h : a.Good) (hn : N = 9) (hi : 3 < a.level i)
    (hb : ¬ ∃! j, a.level j = 1) (hw : ¬ a.Narrow) : a.x i + 1/2 ≤ 5/3 := by
  obtain ⟨b,hb'⟩ := h.level_range i 0 (by omega)
  obtain ⟨k,hk,hkr⟩ := h.row_above (b := b) (i := i) (by omega)
  obtain ⟨j,hj,hjr⟩ := h.row_above (b := k) (i := i) (by omega)
  have hk2 : a.level k = 2 := by omega
  have hj3 : a.level j = 3 := by omega
  have sm : a.stock (a.level j) ≤ 5 := by
    rw [hj3,show 3 = 2+1 from rfl,stock_succ]
    have := h.above_two (i := i) (by omega) hb hw
    omega
  have jp : 0 < a.level j := by omega
  have ji : a.level j < a.level i := by omega
  have size : (N:ℝ) = 9 := by exact_mod_cast hn
  rcases le_total (a.load j) (a.load k) with le|le
  · have prev := h.multi_pressure hk2 hb
    have step := h.next_bound (by omega : 0 < a.level k) hj hkr
    rw [size] at prev
    rw [min_eq_left le] at step
    exact h.nine_chain jp ji hjr sm (h.pos k) (by linarith)
  obtain ⟨lim,five⟩ := h.reset_nine hk2 hj3 hkr le hb size
  have cut := h.top_weight jp (m := 4) sm
  norm_num at cut
  rcases cut with less|eq
  · linarith [h.four_of_five jp ji.le hjr sm less]
  linarith [h.five_top jp ji.le hjr sm eq,five eq]

lemma Good.close_nine (h : a.Good) (hN : 0 < N) (hn : N = 9) (hi : 3 < a.level i)
    (hb : ¬ ∃! j, a.level j = 1) (hw : ¬ a.Narrow) : Wins hN (a.x i) := by
  have le := h.nine_upper hn hi hb hw
  subst N
  obtain ⟨s⟩ := Split.sized 3 (by decide) (by decide)
  have e := s.value
  norm_num at e
  exact (s.win hN).mono (by linarith)

end Layout

theorem upto_nine (hN : 0 < N) (hn : N ≤ 9) : D N hN = D1 N hN := by
  by_cases sm : N ≤ 8
  · exact upto_eight hN sm
  apply by_block hN
  intro a h full i _
  by_cases lo : a.level i ≤ 3
  · exact h.low_three hN (full i) lo
  by_cases hb : ∃! j, a.level j = 1
  · exact h.wins hN hb (full i)
  by_cases hw : a.Narrow
  · exact h.narrow hN hw (full i)
  exact h.close_nine hN (by omega) (by omega) hb hw

end BlockStack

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

def ten : Grid where
  n := 10
  half := 100100
  mass := 4
  edge := 800800
  x i := match i with
    | 0 => 765765
    | 1 => 845845
    | 2 => 938245
    | 3 => 1058365
    | 4 => 604604
    | 5 => 652652
    | 6 => 740740
    | 7 => 860860
    | 8 => 770462
    | 9 => 770462
    | _ => 0
  level i := match i with
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | 3 => 4
    | 4 => 2
    | 5 => 3
    | 6 => 4
    | 7 => 5
    | 8 => 6
    | 9 => 7
    | _ => 0
  f i j := match i,j with
    | 4,0 => 11
    | 1,0 => 25
    | 5,1 => 8
    | 5,4 => 7
    | 2,1 => 13
    | 6,2 => 4
    | 6,5 => 11
    | 3,2 => 5
    | 7,3 => 1
    | 7,6 => 11
    | 8,7 => 8
    | 9,8 => 4
    | _,_ => 0
  p i j := match i,j with
    | 4,0 => 665665
    | 1,0 => 865865
    | 5,1 => 745745
    | 5,4 => 700557
    | 2,1 => 945945
    | 6,2 => 838145
    | 6,5 => 750841
    | 3,2 => 1038345
    | 7,3 => 958265
    | 7,6 => 786261
    | 8,7 => 770462
    | 9,8 => 770462
    | _,_ => 0

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 2000 in
lemma ten_valid : ten.test = true := by decide +kernel

lemma ten_win : Wins (by decide : 0 < 10) (893/500 - 1/2) := by
  apply (win ten_valid (by decide) ⟨3,by decide⟩).mono
  change 893/500 - 1/2 ≤ (1058365:ℝ) / (2 * (100100:ℕ)) - (800800:ℝ) / (2 * (100100:ℕ))
  norm_num

def eleven : Grid where
  n := 11
  half := 36960
  mass := 4
  edge := 295680
  x i := match i with
    | 0 => 275520
    | 1 => 296310
    | 2 => 320950
    | 3 => 351750
    | 4 => 396102
    | 5 => 221760
    | 6 => 236544
    | 7 => 251328
    | 8 => 280896
    | 9 => 325248
    | 10 => 296072
    | _ => 0
  level i := match i with
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | 3 => 4
    | 4 => 5
    | 5 => 2
    | 6 => 3
    | 7 => 4
    | 8 => 5
    | 9 => 6
    | 10 => 7
    | _ => 0
  f i j := match i,j with
    | 5,0 => 8
    | 1,0 => 32
    | 6,1 => 7
    | 6,5 => 4
    | 2,1 => 21
    | 7,2 => 5
    | 7,6 => 7
    | 3,2 => 12
    | 8,3 => 3
    | 8,7 => 8
    | 4,3 => 5
    | 9,4 => 1
    | 9,8 => 7
    | 10,9 => 4
    | _,_ => 0
  p i j := match i,j with
    | 5,0 => 238560
    | 1,0 => 312480
    | 6,1 => 259350
    | 6,5 => 255360
    | 2,1 => 333270
    | 7,2 => 283990
    | 7,6 => 270102
    | 3,2 => 357910
    | 8,3 => 314790
    | 8,7 => 288169
    | 4,3 => 388710
    | 9,4 => 359142
    | 9,8 => 303734
    | 10,9 => 296072
    | _,_ => 0

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 2000 in
lemma eleven_valid : eleven.test = true := by decide +kernel

lemma eleven_win : Wins (by decide : 0 < 11) (929/500 - 1/2) := by
  apply (win eleven_valid (by decide) ⟨4,by decide⟩).mono
  change 929/500 - 1/2 ≤ (396102:ℝ) / (2 * (36960:ℕ)) - (295680:ℝ) / (2 * (36960:ℕ))
  norm_num

def sixteen : Grid where
  n := 16
  half := 9424800
  mass := 2
  edge := 75398400
  x i := match i with
    | 0 => 70096950
    | 1 => 74809350
    | 2 => 80353350
    | 3 => 87207750
    | 4 => 96632550
    | 5 => 106057350
    | 6 => 54663840
    | 7 => 58433760
    | 8 => 62203680
    | 9 => 69743520
    | 10 => 79168320
    | 11 => 65973600
    | 12 => 75257595
    | 13 => 75257595
    | 14 => 75257595
    | 15 => 75257595
    | _ => 0
  level i := match i with
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | 3 => 4
    | 4 => 5
    | 5 => 6
    | 6 => 2
    | 7 => 3
    | 8 => 4
    | 9 => 5
    | 10 => 6
    | 11 => 7
    | 12 => 8
    | 13 => 9
    | 14 => 10
    | 15 => 11
    | _ => 0
  f i j := match i,j with
    | 6,0 => 6
    | 1,0 => 24
    | 7,1 => 5
    | 7,6 => 4
    | 2,1 => 17
    | 8,2 => 4
    | 8,7 => 7
    | 3,2 => 11
    | 9,3 => 3
    | 9,8 => 9
    | 4,3 => 6
    | 10,4 => 2
    | 10,9 => 10
    | 5,4 => 2
    | 11,10 => 10
    | 12,11 => 8
    | 13,12 => 6
    | 14,13 => 4
    | 15,14 => 2
    | _,_ => 0
  p i j := match i,j with
    | 6,0 => 60672150
    | 1,0 => 79521750
    | 7,1 => 65384550
    | 7,6 => 63676305
    | 2,1 => 84234150
    | 8,2 => 70928550
    | 8,7 => 66394350
    | 3,2 => 89778150
    | 9,3 => 77782950
    | 9,8 => 69340810
    | 4,3 => 96632550
    | 10,4 => 87207750
    | 10,9 => 71792910
    | 5,4 => 106057350
    | 11,10 => 73400796
    | 12,11 => 75257595
    | 13,12 => 75257595
    | 14,13 => 75257595
    | 15,14 => 75257595
    | _,_ => 0

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 2000 in
lemma sixteen_valid : sixteen.test = true := by decide +kernel

lemma sixteen_win : Wins (by decide : 0 < 16) (17/8 - 1/2) := by
  apply (win sixteen_valid (by decide) ⟨5,by decide⟩).mono
  change 17/8 - 1/2 ≤ (106057350:ℝ) / (2 * (9424800:ℕ)) - (75398400:ℝ) / (2 * (9424800:ℕ))
  norm_num

end BlockStack.Grid

namespace BlockStack

variable {N : ℕ}

namespace Layout

variable {a : Layout N} {i j b : Fin N}

lemma Good.fast_reset (h : a.Good) (hb : a.level b = 2)
    (hi : a.level i = 3) (hr : ∀ l, a.level l = a.level b → a.x l ≤ a.x b)
    (w : a.load b ≤ a.load i) (many : ¬ ∃! k, a.level k = 1) (wide : ¬ a.Narrow) :
    a.pivot i ≤ 5/4 - (211/80)/((N:ℝ)-1) - a.load i/((N:ℝ)-1) := by
  have pos := h.pos b
  have lim := h.reset_two hb hi hr w many
  have bd := h.high_load (i := i) (by omega) many wide
  have hm : 0 < (N:ℝ)-1 := by linarith [h.pos i]
  have price : 6/5 ≤ a.load b/4 + 3*(1/(2*a.load b)) := by
    field_simp
    linarith [sq_nonneg (a.load b-12/5)]
  have rem : 3*(1/(2*a.load b)) ≤ ((N:ℝ)-1-a.load i)*(1/(2*a.load b)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have e : ((N:ℝ)-1)*a.pivot i ≤ 5/4*((N:ℝ)-1)-a.load i-211/80 := by
    linarith only [lim,price,rem]
  field_simp
  linarith only [e]

/-- At height four the possible gains take just two forms. A load
increase from the second to the third row is charged across both rows. -/
lemma Good.four_forms (h : a.Good) (hi : a.level i = 4)
    (many : ¬ ∃! k, a.level k = 1) (wide : ¬ a.Narrow)
    (hj : a.level j = 3) (hr : ∀ l, a.level l = a.level j → a.x l ≤ a.x j)
    (hx : a.x j < a.x i) :
    ∃ u w v : ℝ, 0 < u ∧ 0 < w ∧ 0 < v ∧
      (a.x i + 1/2 ≤ 4-(u+1/2)/((N:ℝ)-1)-(w+1/2)/u-(v+1/2)/w-1/(2*v) ∨
       a.x i + 1/2 ≤ 13/4-(211/80)/((N:ℝ)-1)-w/((N:ℝ)-1)-(v+1/2)/w-1/(2*v)) := by
  obtain ⟨b,hb,hbj,hbr⟩ := h.under (i := j) (by omega)
  have hb' : a.level b = 2 := by omega
  have last := h.step_right (by omega : 0 < a.level j)
    (by omega : a.level i = a.level j+1) hr hx
  refine ⟨a.load b,a.load j,a.load i,h.pos b,h.pos j,h.pos i,?_⟩
  rcases le_total (a.load j) (a.load b) with le|le
  · have step := h.next_bound hb hbj hbr
    rw [min_eq_left le] at step
    left
    linarith [h.multi_pressure hb' many,h.lowpoint i]
  right
  linarith [h.fast_reset hb' hj hbr le many wide,h.lowpoint i]

lemma Good.close_small (h : a.Good) (hN : 0 < N) (hn : N ≤ 9)
    (hi : 0 < a.level i) : Wins hN (a.x i) := by
  by_cases lo : a.level i ≤ 3
  · exact h.low_three hN hi lo
  by_cases hb : ∃! j, a.level j = 1
  · exact h.wins hN hb hi
  by_cases hw : a.Narrow
  · exact h.narrow hN hw hi
  by_cases tiny : N ≤ 6
  · have ht := h.high_level (i := i) (by omega) hb hw
    exact h.fourth_small hN (by omega) hb hw (by omega)
  by_cases last : N = 9
  · exact h.close_nine hN last (by omega) hb hw
  have le := h.eight_upper (i := i) (by omega) (by omega) (by omega) hb hw
  obtain ⟨n,rfl⟩ : ∃ n, N = 6+n := ⟨N-6,by omega⟩
  obtain ⟨s⟩ := Split.sized n (by omega) (by omega)
  rw [Nat.cast_add, Nat.cast_ofNat, add_comm (6:ℝ) (n:ℝ)] at le
  exact (s.win hN).mono (by linarith [s.value])

end Layout

lemma Critical.ten {a : Layout N} {i : Fin N} {hN : 0 < N} (c : Critical hN a i) :
    10 ≤ N := by
  by_contra hn
  exact c.lost (c.good.close_small hN (by omega) (c.full i))

lemma first_bench (hN : 0 < N) (lo : 10 ≤ N) (hi : N ≤ 15) :
    Wins hN (391/200 + (61/100)*(((N:ℝ)-1)/13-1)-1/2) := by
  have e : N = 10 ∨ N = 11 ∨ N = 12 ∨ N = 13 ∨ N = 14 ∨ N = 15 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Grid.ten_win.mono (by norm_num)
  · exact Grid.eleven_win.mono (by norm_num)
  · exact Grid.eleven_win.succ.mono (by norm_num)
  · exact Grid.eleven_win.succ.succ.mono (by norm_num)
  · exact Grid.eleven_win.succ.succ.succ.mono (by norm_num)
  exact Grid.eleven_win.succ.succ.succ.succ.mono (by norm_num)

end BlockStack

namespace BlockStack

/-- Rational lower supports for a ratio in logarithmic coordinates.
For the logarithm this follows by applying log t ≤ t-1 twice. -/
def Tangent (L : ℝ → ℝ) : Prop :=
  ∀ {u v a b p : ℝ}, 0 < u → 0 < v → 0 < a → 0 < b → 0 < p →
    2*p-p^2*(b/a) + p*((L u - L a)-(L v - L b)) ≤ u / v

variable {L : ℝ → ℝ} {u w v m a b c d U W V M B : ℝ}

/- The internal log terms cancel. The freedom to choose the reference
loads and the slopes separately keeps every numerical check rational. -/
set_option maxHeartbeats 650000 in
lemma Tangent.four (h : Tangent L)
    (hu : 0 < u) (hw : 0 < w) (hv : 0 < v) (hm : 0 < m)
    (hU : 0 < U) (hW : 0 < W) (hV : 0 < V) (hM : 0 < M)
    (hc : 0 < c) (hb : c < b) (ha : b < a) (hd : a < d)
    (cost : 4 - (2*a-a^2*(M/U)) - (2*b-b^2*(U/W)) - (2*c-c^2*(W/V))
       - (2*c-c^2*(V/(1/2))) - (2*(b-c)-(b-c)^2*(W/(1/2)))
       - (2*(a-b)-(a-b)^2*(U/(1/2))) - (2*(d-a)-(d-a)^2*(M/(1/2))) ≤ B) :
    4-(u+1/2)/m-(w+1/2)/u-(v+1/2)/w-1/(2*v) ≤ B+d*(L m-L M) := by
  have hh : (0:ℝ) < 1/2 := by norm_num
  have e1 := h hu hm hU hM ((hc.trans hb).trans ha)
  have e2 := h hw hu hW hU (hc.trans hb)
  have e3 := h hv hw hV hW hc
  have e4 := h hh hv hh hV hc
  have e5 := h hh hw hh hW (sub_pos.mpr hb)
  have e6 := h hh hu hh hU (sub_pos.mpr ha)
  have e7 := h hh hm hh hM (sub_pos.mpr hd)
  rw [add_div u,add_div w,add_div v,← div_div]
  linarith only [cost,e1,e2,e3,e4,e5,e6,e7]

set_option maxHeartbeats 500000 in
lemma Tangent.reset (h : Tangent L) (hw : 0 < w) (hv : 0 < v) (hm : 0 < m)
    (hW : 0 < W) (hV : 0 < V) (hM : 0 < M)
    (hb : 0 < b) (ha : b < a) (hd : a < d)
    (cost : 13/4 - (2*a-a^2*(M/W)) - (2*b-b^2*(W/V)) - (2*b-b^2*(V/(1/2)))
       - (2*(a-b)-(a-b)^2*(W/(1/2))) - (2*(d-a)-(d-a)^2*(M/(211/80))) ≤ B) :
    13/4-(211/80)/m-w/m-(v+1/2)/w-1/(2*v) ≤ B+d*(L m-L M) := by
  have hh : (0:ℝ) < 1/2 := by norm_num
  have ht : (0:ℝ) < 211/80 := by norm_num
  have e1 := h hw hm hW hM (hb.trans ha)
  have e2 := h hv hw hV hW hb
  have e3 := h hh hv hh hV hb
  have e4 := h hh hw hh hW (sub_pos.mpr ha)
  have e5 := h ht hm ht hM (sub_pos.mpr hd)
  rw [add_div v,← div_div]
  linarith only [cost,e1,e2,e3,e4,e5]

def FourthPrice (m x : ℝ) : Prop :=
  ∃ u w v : ℝ, 0 < u ∧ 0 < w ∧ 0 < v ∧
    (x + 1/2 ≤ 4-(u+1/2)/m-(w+1/2)/u-(v+1/2)/w-1/(2*v) ∨
     x + 1/2 ≤ 13/4-(211/80)/m-w/m-(v+1/2)/w-1/(2*v))

lemma Tangent.first (h : Tangent L) (hm : 0 < m) {x : ℝ} (p : FourthPrice m x) :
    x + 1/2 ≤ 391/200 + (61/100)*(L m-L 13) := by
  obtain ⟨u,w,v,hu,hw,hv,le|le⟩ := p
  · apply le.trans
    exact h.four hu hw hv hm (U := 74/10) (W := 371/100) (V := 136/100)
      (a := 57/100) (b := 1/2) (c := 37/100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply le.trans
  exact h.reset hw hv hm (W := 525/100) (V := 162/100) (a := 41/100) (b := 31/100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma Tangent.last (h : Tangent L) (hm : 0 < m) {x : ℝ} (p : FourthPrice m x) :
    x + 1/2 ≤ 17/8 + (1/2)*(L m-L 17) := by
  obtain ⟨u,w,v,hu,hw,hv,le|le⟩ := p
  · apply le.trans
    exact h.four hu hw hv hm (U := 89/10) (W := 415/100) (V := 144/100)
      (a := 48/100) (b := 433/1000) (c := 327/1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply le.trans
  exact h.reset hw hv hm (W := 62/10) (V := 176/100) (a := 36/100) (b := 28/100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end BlockStack

namespace BlockStack

lemma log_ratio {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log x - Real.log y ≤ x/y - 1 := by
  rw [← Real.log_div hx.ne' hy.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hx hy)

lemma logarithmic : Tangent Real.log := by
  intro u v a b p hu hv ha hb hp
  have x := log_ratio (div_pos hu hv) hp
  have y := log_ratio hp (div_pos ha hb)
  rw [Real.log_div hu.ne' hv.ne'] at x
  rw [Real.log_div ha.ne' hb.ne'] at y
  have e := mul_le_mul_of_nonneg_left (add_le_add x y) hp.le
  have r : p * (u/v/p - 1 + (p/(a/b) - 1)) = u/v - 2*p + p^2*(b/a) := by
    field_simp
    ring
  rw [r] at e
  linarith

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

lemma FourthPrice.win {N : ℕ} (hN : 0 < N) (hn : 10 ≤ N) {x : ℝ}
    (h : FourthPrice ((N:ℝ)-1) x) : Wins hN x := by
  have hm : 0 < (N:ℝ)-1 := by linarith [show (10:ℝ) ≤ N by exact_mod_cast hn]
  by_cases sm : N ≤ 15
  · have le := logarithmic.first hm h
    apply (first_bench hN hn sm).mono
    linarith only [le,log_ratio hm (show (0:ℝ) < 13 by norm_num)]
  have more : 16 ≤ N := by omega
  have le := logarithmic.last hm h
  have bound := credit_log more
  rw [show ((16:ℕ):ℝ)+1 = 17 by norm_num] at bound
  apply (Grid.sixteen_win.pad more).mono
  linarith only [le,bound,Real.log_le_log hm (show (N:ℝ)-1 ≤ (N:ℝ)+1 by linarith)]

end BlockStack

namespace BlockStack

variable {N : ℕ} {a : Layout N} {i : Fin N}

lemma Layout.Good.low_four (h : a.Good) (hN : 0 < N) (hi : 0 < a.level i)
    (hl : a.level i ≤ 4) : Wins hN (a.x i) := by
  by_cases sm : N ≤ 9
  · exact h.close_small hN sm hi
  by_cases lo : a.level i ≤ 3
  · exact h.low_three hN hi lo
  by_cases hb : ∃! j, a.level j = 1
  · exact h.wins hN hb hi
  by_cases hw : a.Narrow
  · exact h.narrow hN hw hi
  obtain ⟨j,hj,he,hr⟩ := h.under (i := i) (by omega)
  have hj' : a.level j = 3 := by omega
  by_cases hx : a.x i ≤ a.x j
  · exact (h.third hN hj').mono hx
  exact FourthPrice.win hN (by omega)
    (h.four_forms (by omega) hb hw hj' hr (lt_of_not_ge hx))

lemma Critical.taller {hN : 0 < N} (c : Critical hN a i) : 5 ≤ a.level i := by
  by_contra hn
  exact c.lost (c.good.low_four hN (c.full i) (by omega))

theorem four_layers (hN : 0 < N) {s : Stack N} (h : IsBalanced s)
    (ht : ∃ i, s.layer i ≤ 4 ∧ ∀ j, s.x j ≤ s.x i) :
    ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ overhang hN s ≤ overhang hN t := by
  obtain ⟨a,ha,hx,hl⟩ := of_balanced h
  obtain ⟨i,hi,hr⟩ := ht
  obtain ⟨t,hb,hs,hle⟩ := ha.low_four hN (i := i) (by rw [hl]; exact (h.1.1 i).1)
    (by rw [hl]; exact hi)
  rw [hx] at hle
  refine ⟨t,hb,hs,le_trans ?_ hle⟩
  unfold overhang
  apply Finset.sup'_le
  exact fun j _ => add_le_add (hr j) le_rfl

end BlockStack

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j : Fin N} {z : ℝ}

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

/-- The rightmost new support occupies [z,z+1]. All other supports are
unit translates to its left, with empty intervals omitted. -/
noncomputable def slot (a : Layout N) (z : ℝ) (i : Fin N) : ℕ := ⌈z-a.pivot i⌉₊

noncomputable def foot (a : Layout N) (z : ℝ) (i : Fin N) : ℝ :=
  if a.x i + 1/2 < z then a.pivot i else a.x i - 1/2

/-- Two contact resultants realizing the full capacity. -/
structure SplitAt (a : Layout N) (z : ℝ) (i : Fin N) : Prop where
  nn : 0 ≤ a.capacity i z
  le : a.capacity i z ≤ a.load i
  moment : a.capacity i z * max (a.pivot i) z +
    (a.load i - a.capacity i z) * a.foot z i = a.torque i
  right : a.capacity i z ≠ 0 →
    max (a.pivot i) z ∈ Set.Icc (a.x i-1/2) (a.x i+1/2)
  left : a.load i ≠ a.capacity i z →
    0 < a.slot z i ∧ a.foot z i ∈ Set.Icc (a.x i-1/2) (a.x i+1/2) ∧
      a.foot z i ∈ Set.Icc (z-(a.slot z i:ℝ)) (z+1-(a.slot z i:ℝ))

lemma Floating.split_at (h : a.Floating) (i : Fin N) (z : ℝ) : a.SplitAt z i := by
  obtain ⟨hl,hr⟩ := h.interior i
  have hw := h.positive i
  by_cases low : a.pivot i < z
  · have hs : 0 < a.slot z i := Nat.ceil_pos.mpr (sub_pos.mpr low)
    by_cases out : a.x i + 1/2 < z
    · have eq : a.capacity i z = 0 := by rw [capacity,if_pos out]
      refine ⟨eq.ge,eq.le.trans hw.le,?_,fun ne => (ne eq).elim,?_⟩
      · rw [eq,zero_mul,zero_add,sub_zero,foot,if_pos out,h.pivot_mul]
      intro _
      rw [foot,if_pos out]
      refine ⟨hs,⟨hl.le,hr.le⟩,?_⟩
      unfold slot
      constructor
      · linarith [Nat.le_ceil (z-a.pivot i)]
      linarith [Nat.ceil_lt_add_one (sub_nonneg.mpr low.le)]
    have den : 0 < z - (a.x i-1/2) := by linarith
    have eq : a.capacity i z =
        a.load i * (a.pivot i-(a.x i-1/2))/(z-(a.x i-1/2)) := by
      rw [capacity,if_neg out,if_pos low]
    have one : a.slot z i = 1 := by
      apply le_antisymm _ hs
      exact Nat.ceil_le.mpr (by rw [Nat.cast_one]; linarith)
    constructor
    · rw [eq]
      exact div_nonneg (mul_nonneg hw.le (sub_nonneg.mpr hl.le)) den.le
    · rw [eq,div_le_iff₀ den]
      exact mul_le_mul_of_nonneg_left (by linarith) hw.le
    · rw [max_eq_right low.le,foot,if_neg out,← h.pivot_mul]
      have t := (div_eq_iff den.ne').mp eq.symm
      linarith
    · intro _
      rw [max_eq_right low.le]
      exact ⟨by linarith,by linarith⟩
    intro _
    rw [foot,if_neg out,one,Nat.cast_one]
    exact ⟨by decide,⟨le_rfl,by linarith⟩,by linarith,by linarith⟩
  have eq : a.capacity i z = a.load i := by rw [capacity,if_neg (by linarith),if_neg low]
  refine ⟨eq.symm ▸ hw.le,eq.le,?_,?_,fun ne => (ne eq.symm).elim⟩
  · rw [eq,sub_self,zero_mul,add_zero,max_eq_left (le_of_not_gt low),h.pivot_mul]
  intro _
  rw [max_eq_left (le_of_not_gt low)]
  exact ⟨hl.le,hr.le⟩

end BlockStack.Layout

namespace BlockStack.Layout

/-- Only indices used by the interface require actual blocks. -/
noncomputable def sites {N : ℕ} (a : Layout N) (z : ℝ) : Finset ℕ :=
  (univ.filter fun i => a.level i = 1).image (a.slot z)

variable {N : ℕ} {a : Layout N} {i : Fin N} {z : ℝ}

lemma slot_mem (hi : a.level i = 1) (z : ℝ) : a.slot z i ∈ a.sites z :=
  mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩

lemma zero_site (hi : a.level i = 1) (hr : z ≤ a.pivot i) : 0 ∈ a.sites z := by
  have eq : a.slot z i = 0 := Nat.ceil_eq_zero.mpr (sub_nonpos.mpr hr)
  exact eq ▸ slot_mem hi z

lemma sites_le (a : Layout N) (z : ℝ) :
    (a.sites z).card ≤ (univ.filter fun i => a.level i = 1).card := card_image_le

namespace Landing

variable (s : Finset ℕ)

noncomputable def index (j : Fin s.card) : ℕ := (s.equivFin.symm j).val

lemma unique : Function.Injective (index s) :=
  Subtype.val_injective.comp s.equivFin.symm.injective

lemma add_both {k : ℕ} (hz : 0 ∈ s) (hk : k ∈ s)
    (x y : ℝ) (zero : k = 0 → y = 0) :
    (∑ j, if index s j = 0 then x else if index s j = k then y else 0) = x+y := by
  have split : ∀ j, (if index s j = 0 then x else if index s j = k then y else 0) =
      (if index s j = 0 then x else 0) + (if index s j = k then y else 0) := by
    intro j
    by_cases h : index s j = 0
    · by_cases e : k = 0
      · simp [h,e,zero e]
      simp [h,Ne.symm e]
    simp [h]
  have at_k : ∀ n ∈ s, ∀ t : ℝ, (∑ j, if index s j = n then t else 0) = t := by
    intro n hn t
    let j := s.equivFin ⟨n,hn⟩
    have eq : index s j = n := by simp [index,j]
    have iff : ∀ i, index s i = n ↔ i = j := by
      intro i
      rw [← eq, (unique s).eq_iff]
    simp [iff]
  simp only [split,sum_add_distrib,at_k 0 hz,at_k k hk]

noncomputable def row (z : ℝ) : Layout s.card where
  x j := z+1/2-(index s j:ℝ)
  level _ := 1
  f _ _ := 0
  p _ _ := 0

lemma sep (z : ℝ) (i j : Fin s.card) (ne : i ≠ j) :
    1 ≤ |(row s z).x i - (row s z).x j| := by
  simp only [row]
  rcases Nat.lt_or_gt_of_ne ((unique s).ne ne) with le|le
  · have h : (index s i:ℝ)+1 ≤ index s j := by exact_mod_cast le
    exact le_trans (by linarith) (le_abs_self _)
  have h : (index s j:ℝ)+1 ≤ index s i := by exact_mod_cast le
  exact le_trans (by linarith) (neg_le_abs _)

noncomputable def force (a : Layout N) (z : ℝ) (i : Fin N) (j : Fin s.card) : ℝ :=
  if a.level i = 1 then
    if index s j = 0 then a.capacity i z
    else if index s j = a.slot z i then a.load i - a.capacity i z else 0
  else 0

noncomputable def point (a : Layout N) (z : ℝ) (i : Fin N) (j : Fin s.card) : ℝ :=
  if index s j = 0 then max (a.pivot i) z else a.foot z i

lemma nonneg (h : a.Floating) (z : ℝ) (i : Fin N) (j : Fin s.card) :
    0 ≤ force s a z i j := by
  have d := h.split_at i z
  unfold force
  split_ifs <;> first | exact d.nn | exact sub_nonneg.mpr d.le | exact le_rfl

lemma contact (h : a.Floating) (hr : ∀ i, a.level i = 1 → a.pivot i ≤ z+1)
    (i : Fin N) (j : Fin s.card) (ne : force s a z i j ≠ 0) :
    a.level i = 1 ∧ (row s z).level j = 1 ∧
    point s a z i j ∈ Set.Icc (a.x i-1/2) (a.x i+1/2) ∧
    point s a z i j ∈ Set.Icc ((row s z).x j-1/2) ((row s z).x j+1/2) := by
  have d := h.split_at i z
  have hi : a.level i = 1 := by by_contra ht; simp [force,ht] at ne
  refine ⟨hi,rfl,?_⟩
  rw [force,if_pos hi] at ne
  by_cases e : index s j = 0
  · rw [if_pos e] at ne
    rw [point,if_pos e]
    refine ⟨d.right ne,?_⟩
    simp only [row,e,Nat.cast_zero,Set.mem_Icc]
    exact ⟨by linarith [le_max_right (a.pivot i) z],
      max_le (by linarith [hr i hi]) (by linarith)⟩
  rw [if_neg e] at ne
  have f : index s j = a.slot z i := by by_contra ht; exact ne (if_neg ht)
  rw [if_pos f] at ne
  obtain ⟨_,p,l,r⟩ := d.left (sub_ne_zero.mp ne)
  rw [point,if_neg e]
  refine ⟨p,?_⟩
  simp only [row,f,Set.mem_Icc]
  constructor <;> linarith

end Landing
end BlockStack.Layout

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i : Fin N} {z : ℝ}

noncomputable def capSum (a : Layout N) (k : ℕ) (z : ℝ) : ℝ :=
  1 + ∑ i, if a.level i = k then a.capacity i z else 0

/-- Position of the table edge when the rightmost base carries the
largest possible force, at minimum possible moment about its left end. -/
noncomputable def price (a : Layout N) (k : ℕ) (z : ℝ) : ℝ :=
  z + (1/2+a.lever k z) / a.capSum k z

lemma Floating.capSum_pos (h : a.Floating) (k : ℕ) (z : ℝ) : 0 < a.capSum k z := by
  apply add_pos_of_pos_of_nonneg zero_lt_one
  apply sum_nonneg
  intro i _
  split
  · exact (h.split_at i z).nn
  exact le_rfl

lemma Floating.price_gt (h : a.Floating) (k : ℕ) (z : ℝ) : z < a.price k z := by
  have n : 0 ≤ a.lever k z := by
    apply sum_nonneg
    intro i _
    split
    · exact mul_nonneg (h.positive _).le (le_max_right _ _)
    exact le_rfl
  exact lt_add_of_pos_right _ (div_pos (by linarith) (h.capSum_pos k z))

namespace Landing

lemma off (h : a.Floating) (i : Fin N) (zero : a.slot z i = 0) :
    a.load i - a.capacity i z = 0 := by
  apply sub_eq_zero.mpr
  by_contra ht
  exact (h.split_at i z).left ht |>.1.ne' <| zero

lemma support (h : a.Floating) (hz : 0 ∈ a.sites z)
    (hr : ∀ i, a.level i = 1 → a.pivot i ≤ z+1) :
    (row (a.sites z) z).Support a 1 (force (a.sites z) a z) (point (a.sites z) a z) := by
  constructor
  · decide
  · exact fun _ => zero_lt_one
  · exact fun _ => le_rfl
  · exact fun i j ne _ => sep _ _ i j ne
  · exact fun _ _ => le_rfl
  · exact fun _ _ hn => (hn rfl).elim
  · exact fun _ h => (lt_irrefl _ h).elim
  · exact fun _ h => (lt_irrefl _ h).elim
  · exact nonneg _ h z
  · exact contact _ h hr
  · intro i hi
    simp only [force,if_pos hi]
    rw [add_both _ hz (slot_mem hi z) _ _ (off h i)]
    ring
  intro i hi
  let s := a.sites z
  have e : ∀ j, force s a z i j * point s a z i j =
      if index s j = 0 then a.capacity i z * max (a.pivot i) z
      else if index s j = a.slot z i then (a.load i - a.capacity i z)*a.foot z i else 0 := by
    intro j
    simp only [force,point,if_pos hi]
    split_ifs <;> first | rfl | exact zero_mul _
  dsimp only [s] at e
  simp only [e]
  rw [add_both _ hz (slot_mem hi z) _ _ (fun eq => by rw [off h i eq,zero_mul])]
  exact (h.split_at i z).moment

lemma right_mass (s : Finset ℕ) {j : Fin s.card} (eq : index s j = 0)
    (a : Layout N) (z : ℝ) :
    (row s z).load j + ∑ i, force s a z i j = a.capSum 1 z := by
  simp [load,row,eq,force,capSum]

lemma right_moment (s : Finset ℕ) {j : Fin s.card} (eq : index s j = 0)
    (h : a.Floating) (z : ℝ) :
    (row s z).torque j + ∑ i, force s a z i j * point s a z i j =
      a.capSum 1 z * z + (1/2 + a.lever 1 z) := by
  have e : ∀ i, force s a z i j * point s a z i j =
      (if a.level i = 1 then a.capacity i z else 0) * z +
      (if a.level i = 1 then a.load i * max (a.pivot i-z) 0 else 0) := by
    intro i
    by_cases hi : a.level i = 1
    · simp only [force,point,eq,if_pos hi,if_true]
      rcases le_total (a.pivot i) z with le|le
      · rw [max_eq_right le,max_eq_right (sub_nonpos.mpr le),mul_zero,add_zero]
      have high : z ≤ a.x i + 1/2 := le.trans (h.interior i).2.le
      have full : a.capacity i z = a.load i := by
        rw [capacity,if_neg high.not_gt,if_neg le.not_gt]
      rw [max_eq_left le,max_eq_left (sub_nonneg.mpr le),full]
      ring
    simp [force,hi]
  simp only [e,torque,row,zero_mul,sum_const_zero,eq,Nat.cast_zero,capSum,
    lever,sum_add_distrib,← sum_mul]
  ring

end Landing
end BlockStack.Layout

namespace BlockStack

variable {N M : ℕ}

namespace Layout

variable {a : Layout N} {i : Fin N} {z : ℝ}

namespace Landing

noncomputable def assembly (a : Layout N) (z : ℝ) : Layout ((a.sites z).card+N) :=
  (row (a.sites z) z).join a 1 (force (a.sites z) a z) (point (a.sites z) a z)

lemma torque (h : a.Floating) {j : Fin (a.sites z).card} (eq : index _ j = 0) :
    (assembly a z).torque (Fin.castAdd N j) =
      (assembly a z).load (Fin.castAdd N j) * a.price 1 z := by
  unfold assembly
  rw [(join_low _ _ _ _ _ _).1,(join_low _ _ _ _ _ _).2,
    right_mass _ eq,right_moment _ eq h, price,mul_add,
    mul_div_cancel₀ _ (h.capSum_pos _ _).ne']

lemma left (h : a.Floating) (hz : 0 ∈ a.sites z)
    (hr : ∀ i, a.level i = 1 → a.pivot i ≤ z+1)
    {j : Fin (a.sites z).card} (ne : index _ j ≠ 0) :
    (assembly a z).torque (Fin.castAdd N j) ≤ (assembly a z).load (Fin.castAdd N j) * z := by
  unfold assembly
  rw [(join_low _ _ _ _ _ _).1,(join_low _ _ _ _ _ _).2,add_mul,sum_mul]
  have low : (1:ℝ) ≤ index (a.sites z) j := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr ne
  have bound : (row (a.sites z) z).x j + 1/2 ≤ z := by
    unfold row
    dsimp only
    linarith
  apply add_le_add
  · simp only [Layout.torque,load,row,zero_mul,sum_const_zero,add_zero,one_mul]
    linarith
  apply sum_le_sum
  intro i _
  by_cases eq : force (a.sites z) a z i j = 0
  · simp [eq]
  have p := ((support h hz hr).link i j eq).2.2.2.2
  exact mul_le_mul_of_nonneg_left (p.trans bound) (nonneg _ h z i j)

lemma exact_price (h : a.Floating) (hz : 0 ∈ a.sites z)
    (hr : ∀ i, a.level i = 1 → a.pivot i ≤ z+1) :
    (assembly a z).Floating ∧
    (∀ i, (assembly a z).level i = 1 →
      (assembly a z).torque i ≤ (assembly a z).load i * a.price 1 z) ∧
    (∃ i, (assembly a z).level i = 1 ∧ (assembly a z).pivot i = a.price 1 z) := by
  have good : (assembly a z).Floating := (support h hz hr).floating h
  refine ⟨good,?_,?_⟩
  · intro j
    refine Fin.addCases (fun t => ?_) (fun t => ?_) j <;> intro he
    · by_cases eq : index _ t = 0
      · exact (torque h eq).le
      exact (left h hz hr eq).trans (mul_le_mul_of_nonneg_left (h.price_gt 1 z).le
        (good.positive _).le)
    simp only [assembly,join,Fin.append_right] at he
    have := h.full t
    omega
  let j := (a.sites z).equivFin ⟨0,hz⟩
  have eq : index _ j = 0 := by simp [j,index]
  refine ⟨Fin.castAdd N j,by simp [assembly,join,row],?_⟩
  apply mul_left_cancel₀ (good.positive _).ne'
  rw [good.pivot_mul,torque h eq]

end Landing

/-- If the interface uses fewer blocks than the discarded layers, the
induction hypothesis and the harmonic gain apply to the rebuilt stack. -/
lemma Floating.platform (h : a.Floating) (hz : 0 ∈ a.sites z)
    (hr : ∀ i, a.level i = 1 → a.pivot i ≤ z+1) (hm : Smaller M)
    (small : (a.sites z).card + N < M) (i : Fin N) (hM : 0 < M) :
    Wins hM (a.x i - a.price 1 z + (credit M-credit ((a.sites z).card+N))) := by
  obtain ⟨p,lim,_⟩ := Landing.exact_price h hz hr
  let j := Fin.natAdd (a.sites z).card i
  have e := hm _ small (Nat.zero_lt_of_lt j.isLt) _ (p.at_table lim) p.full j
  have win := e.pad small.le
  simpa only [j,move,Landing.assembly,join,Fin.append_right,sub_eq_add_neg] using win

end Layout
end BlockStack

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j b : Fin N} {z : ℝ} {k : ℕ}

lemma Good.capSum_pos (h : a.Good) (k : ℕ) (z : ℝ) : 0 < a.capSum k z := by
  apply add_pos_of_pos_of_nonneg zero_lt_one
  apply sum_nonneg
  intro i _
  split
  · exact h.cap_nn i z
  exact le_rfl

lemma Good.capSum_load (h : a.Good) (hb : a.level b = k+1) (hz : z ≤ a.x b-1/2) :
    a.load b ≤ a.capSum (k+2) z := by
  refine add_le_add le_rfl (sum_le_sum fun i _ => ?_)
  split
  next hi => exact h.cap_part (by omega) hz
  next hi =>
    by_contra ht
    have := (h.edge i b (ne_of_not_le ht)).2.1
    omega

lemma Good.capSum_shift (h : a.Good) (k : ℕ) {u : ℝ} (hz : z ≤ u) :
    a.lever k z ≤ a.lever k u + (a.capSum k z-1)*(u-z) := by
  rw [capSum,add_sub_cancel_left,sum_mul]
  unfold lever
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases he : a.level i = k
  · rw [if_pos he,if_pos he,if_pos he]
    rcases lt_or_ge (a.pivot i) z with hl|hl
    · rw [max_eq_right (sub_nonpos.mpr hl.le),mul_zero]
      exact add_nonneg (mul_nonneg (h.pos _).le (le_max_right _ _))
        (mul_nonneg (h.cap_nn _ _) (sub_nonneg.mpr hz))
    rw [h.cap_full hl,← mul_add,max_eq_left (sub_nonneg.mpr hl)]
    apply mul_le_mul_of_nonneg_left _ (h.pos i).le
    linarith [le_max_left (a.pivot i-u) 0]
  simp [he]

lemma Good.minimum_cost (h : a.Good) (hb : a.level b = k+1)
    (hr : ∀ i, a.level i = k+1 → a.x i ≤ a.x b) (hz : z ≤ a.x b-1/2) :
    1/2 + a.lever (k+2) z + (a.x b-1/2-z) ≤
      a.capSum (k+2) z * (a.pivot b - z) := by
  have cmp := mul_le_mul_of_nonneg_right (h.capSum_load hb hz)
    (sub_nonneg.mpr (h.pivot_mem b).1)
  linarith only [cmp,h.lever_right hb hr,h.capSum_shift (k+2) hz]

/-- Every way of supporting a row needs a pressure at least this far
right in the next row below. The platform construction attains the bound. -/
lemma Good.price_le (h : a.Good) (hb : a.level b = k+1)
    (hr : ∀ i, a.level i = k+1 → a.x i ≤ a.x b) (hi : a.level i = k+2) :
    a.price (k+2) (a.pivot i-1) ≤ a.pivot b := by
  have p := h.pivot_next (by omega : 0 < a.level b) (by omega : a.level i = a.level b+1)
    (fun j hj => hr j (hj.trans hb))
  have hz : a.pivot i - 1 ≤ a.x b-1/2 := by linarith
  rw [price,add_comm,← le_sub_iff_add_le,div_le_iff₀ (h.capSum_pos _ _)]
  linarith only [hz,h.minimum_cost hb hr hz]

lemma Good.table_price (h : a.Good) (hi : a.level i = 2) :
    a.price 2 (a.pivot i-1) ≤ 0 := by
  obtain ⟨b,hb,hr⟩ := h.base_right (i := i) (by omega)
  exact (h.price_le (k := 0) hb hr hi).trans
    (div_nonpos_of_nonpos_of_nonneg (h.floor b hb) (h.pos b).le)

end BlockStack.Layout

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j : Fin N} {k : ℕ} {z : ℝ}

def countRow (a : Layout N) (k : ℕ) : ℕ := (univ.filter fun i => a.level i = k).card

noncomputable def occupied (a : Layout N) (k : ℕ) (z : ℝ) : Finset ℕ :=
  (univ.filter fun i => a.level i = k).image (a.slot z)

lemma occupied_le (a : Layout N) (k : ℕ) (z : ℝ) :
    (a.occupied k z).card ≤ a.countRow k := card_image_le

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

lemma Good.crown_price (h : a.Good) (k : ℕ) (z : ℝ) :
    (a.crown k).price 1 z = a.price (k+1) z := by
  let g (x w p : ℝ) := if x+1/2 < z then 0 else
    if p < z then w * (p - (x-1/2))/(z-(x-1/2)) else w
  let S := univ.filter fun i => k < a.level i
  let f : Fin S.card → Fin N := fun i => (S.equivFin.symm i).val
  have hf : Function.Injective f := Subtype.val_injective.comp S.equivFin.symm.injective
  let T (i : Fin N) := if a.level i = k+1 then a.capacity i z else 0
  have ran : ∀ i, T i ≠ 0 → i ∈ Set.range f := by
    intro i hi
    have e : a.level i = k+1 := by by_contra hn; simp [T,hn] at hi
    have mem : i ∈ S := mem_filter.mpr ⟨mem_univ _,by omega⟩
    exact ⟨S.equivFin ⟨i,mem⟩,by simp [f]⟩
  have cap : (a.crown k).capSum 1 z = a.capSum (k+1) z := by
    refine congrArg (fun w : ℝ => 1+w) (Eq.trans ?_ (sum_supported T hf ran))
    apply sum_congr rfl
    intro i _
    have data := ((h.full_slice k).cut_data h).2 i
    change (a.crown k).load i = a.load (f i) ∧ (a.crown k).pivot i = a.pivot (f i) at data
    have lev : (a.crown k).level i = 1 ↔ a.level (f i) = k+1 := by
      change a.level (f i)-k = 1 ↔ _
      omega
    have xc : (a.crown k).x i = a.x (f i) := sub_zero _
    change (if (a.crown k).level i = 1 then
      g ((a.crown k).x i) ((a.crown k).load i) ((a.crown k).pivot i) else 0) = T (f i)
    simp only [lev,xc,data.1,data.2]
    rfl
  have lev : (a.crown k).lever 1 z = a.lever (k+1) z :=
    h.crown_sum k (fun w p => w*max (p-z) 0)
  rw [price,price,cap,lev]

lemma Good.crown_slots (h : a.Good) (k : ℕ) (z : ℝ) :
    (a.crown k).sites z = a.occupied (k+1) z := by
  let S := univ.filter fun i => k < a.level i
  let f : Fin S.card → Fin N := fun i => (S.equivFin.symm i).val
  have data : ∀ i, (a.crown k).pivot i = a.pivot (f i) :=
    fun i => (((h.full_slice k).cut_data h).2 i).2
  have lev : ∀ i, (a.crown k).level i = 1 ↔ a.level (f i) = k+1 := by
    intro i
    change a.level (f i)-k = 1 ↔ _
    omega
  ext n
  simp only [sites,occupied,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨i,hi,he⟩
    refine ⟨f i,(lev i).mp hi,?_⟩
    simpa only [slot,data] using he
  rintro ⟨i,hi,he⟩
  have mem : i ∈ S := mem_filter.mpr ⟨mem_univ _,by omega⟩
  let j := S.equivFin ⟨i,mem⟩
  have eq : f j = i := by simp [j,f]
  refine ⟨j,(lev j).mpr (by rw [eq,hi]),?_⟩
  have ident : (a.crown k).pivot j = a.pivot i := (data j).trans (congrArg a.pivot eq)
  exact (congrArg (fun t : ℝ => ⌈z-t⌉₊) ident).trans he

end BlockStack.Layout

namespace BlockStack

variable {N : ℕ} {a : Layout N} {i j : Fin N} {k : ℕ} {hN : 0 < N}

namespace Critical

/-- At every cut, count the distinct support intervals which actually
receive force in the optimal row. If fewer blocks suffice than the number
discarded, the new edge must cost more than the harmonic gain. -/
lemma price_barrier (c : Critical hN a i) (hi : k < a.level i) (hj : a.level j = k+1)
    (hr : ∀ l, a.level l = k+1 → a.pivot l ≤ a.pivot j)
    (sm : (a.occupied (k+1) (a.pivot j-1)).card + a.stock (k+1) < N) :
    credit N-credit ((a.occupied (k+1) (a.pivot j-1)).card+a.stock (k+1)) <
      a.price (k+1) (a.pivot j-1) := by
  let z := a.pivot j-1
  let S := univ.filter fun t => k < a.level t
  let f : Fin S.card → Fin N := fun t => (S.equivFin.symm t).val
  have data : ∀ t, (a.crown k).pivot t = a.pivot (f t) :=
    fun t => (((c.good.full_slice k).cut_data c.good).2 t).2
  have lev : ∀ t, (a.crown k).level t = 1 ↔ a.level (f t) = k+1 := by
    intro t
    change a.level (f t)-k = 1 ↔ _
    omega
  let v := S.equivFin ⟨j,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
  let u := S.equivFin ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have eq : f v = j := by simp [v,f]
  have xv : (a.crown k).x u = a.x i := by
    change a.x (f u)-0 = _
    simp [f,u]
  have hz : 0 ∈ (a.crown k).sites z :=
    Layout.zero_site ((lev v).mpr (by rw [eq,hj]))
      (le_trans (by dsimp only [z]; linarith : z ≤ a.pivot j)
        ((data v).trans (congrArg a.pivot eq)).ge)
  have lim : ∀ t, (a.crown k).level t = 1 → (a.crown k).pivot t ≤ z+1 := by
    intro t ht
    have := hr (f t) ((lev t).mp ht)
    rw [data]
    dsimp [z]
    linarith
  have h : (a.crown k).Floating := ((c.good.full_slice k).cut_data c.good).1
  have enough : ((a.crown k).sites z).card + a.stock (k+1) < N := by
    rw [c.good.crown_slots]
    exact sm
  have win := h.platform hz lim c.ih enough u hN
  rw [xv,c.good.crown_price,c.good.crown_slots] at win
  apply lt_of_not_ge
  intro le
  apply c.lost
  apply win.mono
  dsimp only [z]
  linarith

lemma stock_one (c : Critical hN a i) : a.stock 1 = N := by
  have e : ∀ t, 1 ≤ a.level t := c.full
  simp [Layout.stock,e]

lemma few_bases (c : Critical hN a i) (hj : a.level j = 2)
    (hr : ∀ l, a.level l = 2 → a.pivot l ≤ a.pivot j) :
    a.countRow 1 ≤ (a.occupied 2 (a.pivot j-1)).card := by
  have eq := Layout.count_stock a 1
  rw [c.stock_one,show 1+1 = (2:ℕ) from rfl] at eq
  by_contra ht
  have sm : (a.occupied 2 (a.pivot j-1)).card + a.stock 2 < N := by omega
  have ht := c.tall
  have le := c.price_barrier (by omega : 1 < a.level i) hj hr sm
  exact (not_lt_of_ge (c.good.table_price hj)) ((sub_nonneg.mpr (credit_mono sm.le)).trans_lt le)

lemma count (c : Critical hN a i) : a.countRow 1 ≤ a.countRow 2 := by
  obtain ⟨j,hj,_,_,hr,_⟩ := c.front
  exact (c.few_bases hj hr).trans (Layout.occupied_le a 2 _)

lemma several (c : Critical hN a i) : 2 ≤ a.countRow 1 := by
  obtain ⟨b,t,_,_,hb,ht,ne,_⟩ := Layout.two_pairs c.good (c.full i) c.multi c.wide
  have sub : ({b,t} : Finset (Fin N)) ⊆ univ.filter (fun j => a.level j = 1) := by
    intro j hj
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl <;> simp [hb,ht]
  simpa [Layout.countRow,ne] using card_le_card sub

lemma spread (c : Critical hN a i) (hj : a.level j = 2)
    (hr : ∀ l, a.level l = 2 → a.pivot l ≤ a.pivot j) :
    ∃ t, a.level t = 2 ∧ a.pivot t+(a.countRow 1:ℝ)-1 < a.pivot j := by
  obtain ⟨n,hn⟩ : ∃ n, a.countRow 1 = n+2 := ⟨a.countRow 1 - 2,by have := c.several; omega⟩
  by_contra h
  have sub : a.occupied 2 (a.pivot j-1) ⊆ range (n+1) := by
    intro m hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    have he := (mem_filter.mp ht).2
    have le := le_of_not_gt (fun e => h ⟨t,he,e⟩)
    rw [hn,Nat.cast_add,Nat.cast_ofNat] at le
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.ceil_le.mpr (by linarith)))
  have cap := card_le_card sub
  rw [card_range] at cap
  have := c.few_bases hj hr
  omega

end Critical
end BlockStack

namespace BlockStack

lemma ten_gain {w v t : ℝ} (hw : 0 < w) (hv : 0 < v) (ht : 1 ≤ t) (ht' : t ≤ 3) :
    3-(w+1/2)/9-(v+1/2)/w-(t+1/2)/v+27/100*(t+1) ≤ 893/500 := by
  by_cases sm : 27/100 ≤ 1/v
  · have h := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr sm)
    have lo := loss3_scaled (by norm_num : (0:ℝ) < 52/100) hw hv
      (by norm_num : (0:ℝ) < 9) (by norm_num : (0:ℝ) < 3) (by norm_num)
    simp only [div_eq_mul_inv,mul_inv_rev] at h lo ⊢
    linarith
  have h := mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr (le_of_not_ge sm))
  have lo := loss3_scaled (by norm_num : (0:ℝ) < 706/1000) hw hv
    (by norm_num : (0:ℝ) < 9) (by norm_num : (0:ℝ) < 7) (by norm_num)
  simp only [div_eq_mul_inv,mul_inv_rev] at h lo ⊢
  linarith

lemma ten_four {w v : ℝ} (hw : 0 < w) (hv : 0 < v) :
    3-(w+1/2)/9-(v+1/2)/w-(4+1/2)/v+241/200 ≤ 893/500 := by
  have lo := loss3_scaled (by norm_num : (0:ℝ) < 77/100) hw hv
    (by norm_num : (0:ℝ) < 9) (by norm_num : (0:ℝ) < 9) (by norm_num)
  have e : (4+1/2)/v = 9/(2*v) := by field_simp; norm_num
  rw [e]
  linarith

lemma ten_back {w v : ℝ} (hw : 0 < w) (hv : 0 < v) :
    2-(w+1/2)/9-(v+1/2)/w-1/(2*v)+1 ≤ 893/500 := by
  have lo := loss3 (by norm_num : (0:ℝ) < 345/1000) hw hv
    (by norm_num : (0:ℝ) < 9) (by norm_num)
  linarith

lemma ten_fall_gain {w v : ℝ} (hw : 0 < w) (hv : 1 ≤ v) (hv' : v ≤ 3) :
    9/4-(227/80+w)/9-(v+1/2)/w+27/100*(v+1) ≤ 893/500 := by
  field_simp
  by_cases sm : 27*w ≤ 100
  · linarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr sm),
      sq_nonneg (w-9/2*(9/4-227/720+54/100-893/500))]
  linarith [mul_nonneg (sub_nonneg.mpr hv') (sub_nonneg.mpr (le_of_not_ge sm)),
    sq_nonneg (w-9/2*(9/4-227/720+108/100-893/500))]

lemma ten_fall_four {w : ℝ} (hw : 0 < w) :
    9/4-(227/80+w)/9-(4+1/2)/w+241/200 ≤ 893/500 := by
  field_simp
  linarith [sq_nonneg (w-9/2*(9/4-227/720+241/200-893/500))]

lemma ten_fall_back {w : ℝ} (hw : 0 < w) :
    5/4-(227/80+w)/9-1/(2*w)+1 ≤ 893/500 := by
  field_simp
  linarith [sq_nonneg (w-2)]

lemma six_gain {v t : ℝ} (hv : 0 < v) (ht : 1 ≤ t) (ht' : t ≤ 3) :
    2-(v+1/2)/6-(t+1/2)/v+27/100*(t+1) ≤ 37/25 := by
  field_simp
  by_cases sm : 27*v ≤ 100
  · linarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr sm),
      sq_nonneg (v-3*(2-1/12+54/100-37/25))]
  linarith [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr (le_of_not_ge sm)),
    sq_nonneg (v-3*(2-1/12+108/100-37/25))]

lemma six_back {v : ℝ} (hv : 0 < v) :
    1-(v+1/2)/6-1/(2*v)+1 ≤ 37/25 := by
  field_simp
  linarith [sq_nonneg (v-3*(2-1/12-37/25))]

end BlockStack

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j b : Fin N}

lemma Good.six_top (h : a.Good) (hb : 0 < a.level b) (hi : a.level b ≤ a.level i)
    (hr : ∀ l, a.level l = a.level b → a.x l ≤ a.x b)
    (small : a.stock (a.level b) ≤ 6) (six : a.load b = 6) :
    a.x i + 1/2 ≤ a.pivot b + 37/25 := by
  rcases hi.eq_or_lt with he|ht
  · have := h.lowpoint b
    rw [six] at this
    linarith [hr i he.symm]
  obtain ⟨j,hj,hjr⟩ := h.row_above ht
  have sm : a.stock (a.level j) ≤ 5 := by rw [hj]; have := stock_falls a b; omega
  have jp : 0 < a.level j := by omega
  have ji : a.level j ≤ a.level i := by omega
  have up : a.load j ≤ 5 := (h.in_stock jp).trans (by exact_mod_cast sm)
  have st := h.next_bound hb hj hr
  rw [six,min_eq_left (by linarith : a.load j ≤ 6)] at st
  have cut := h.top_weight jp (m := 4) sm
  norm_num at cut
  rcases cut with le|five
  · rcases ji.eq_or_lt with eq|lt
    · have low := h.lowpoint j
      linarith [hjr i eq.symm,six_back (h.pos j)]
    obtain ⟨t,he,htop⟩ := h.row_above lt
    have ts : a.stock (a.level t) ≤ 3 := by
      rw [he]
      rcases h.row_cases jp with lone|⟨_,two⟩
      · rw [lone] at le
        have l : a.stock (a.level j) ≤ 4 := by exact_mod_cast le
        have := stock_falls a j
        omega
      omega
    have tp : 0 < a.level t := by omega
    have ti : a.level t ≤ a.level i := by omega
    have tl : a.load t ≤ 3 := (h.in_stock tp).trans (by exact_mod_cast ts)
    rcases le_total (a.load t) (a.load j) with rel|rel
    · have step := h.next_bound jp he hjr
      rw [min_eq_left rel] at step
      linarith [six_gain (h.pos j) (h.load_one t) tl,h.four_slope tp ti htop (by omega)]
    linarith [h.reset_fall jp he hjr rel,h.three_of_four tp ti htop (by omega) tl,six_back (h.pos j)]
  rw [five] at st
  linarith [h.five_top jp ji hjr sm five]

lemma Good.ten_middle (h : a.Good) (hb : a.level b = 2) (hj : a.level j = 3)
    (hr : ∀ l, a.level l = a.level b → a.x l ≤ a.x b)
    (many : ¬ ∃! k, a.level k = 1) (hn : (N:ℝ) = 10) (small : a.load j ≤ 5) :
    a.pivot j ≤ 2-(a.load b+1/2)/9-(a.load j+1/2)/a.load b ∨
      a.pivot j ≤ 5/4-(227/80+a.load j)/9 := by
  rcases le_total (a.load j) (a.load b) with le|le
  · have up := h.multi_pressure hb many
    have next := h.next_bound (by omega : 0 < a.level b)
      (by omega : a.level j = a.level b+1) hr
    rw [min_eq_left le] at next
    rw [hn] at up
    norm_num at up
    left
    linarith
  right
  have pos := h.pos b
  have bd := h.reset_two hb hj hr le many
  rw [hn] at bd
  rw [show (10:ℝ)-1=9 by norm_num] at bd
  have cost : 7/5 ≤ a.load b/4 + 4*(1/(2*a.load b)) := by
    field_simp
    linarith [sq_nonneg (a.load b-14/5)]
  have rem : 4*(1/(2*a.load b)) ≤ (9-a.load j)*(1/(2*a.load b)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith only [cost,rem,bd]

lemma Good.six_middle (h : a.Good) (hb : a.level b = 2) (hj : a.level j = 3)
    (hr : ∀ l, a.level l = a.level b → a.x l ≤ a.x b) (many : ¬ ∃! k, a.level k = 1)
    (wide : ¬ a.Narrow) (hn : (N:ℝ) = 10) (six : a.load j = 6) :
    a.pivot j ≤ 3/10 := by
  rcases le_total (a.load j) (a.load b) with le|le
  · have up := h.multi_pressure hb many
    have next := h.next_bound (by omega : 0 < a.level b)
      (by omega : a.level j = a.level b+1) hr
    rw [min_eq_left le,six] at next
    rw [hn] at up
    norm_num at up
    have pos := h.pos b
    have price : 5/3 ≤ a.load b/9 + (6+1/2)/a.load b := by
      field_simp
      linarith [sq_nonneg (a.load b-15/2)]
    linarith
  have bd := h.fast_reset hb hj hr le many wide
  rw [hn,six] at bd
  norm_num at bd
  linarith

end BlockStack.Layout

namespace BlockStack

lemma skip_four {u w t r : ℝ} (hu : 0 < u) (hw : 1 ≤ w) (le : w ≤ u)
    (a : 4*(r+t) ≤ u*t+5/16-w/4) (b : w*(r+t) ≤ u*t-1)
    (c : r+t ≤ 1-1/(2*w)) :
    1-(u+1/2)/9+r ≤ 581/1000 := by
  have wp : 0 < w := by linarith
  by_cases sm : u ≤ 4
  · have e : r ≤ 17/64-1/u := by
      by_cases sh : t ≤ 1/u
      · have d : r ≤ -(1/u) := by
          apply le_of_mul_le_mul_left _ wp
          have f := mul_le_mul_of_nonneg_left sh (sub_nonneg.mpr le)
          have p := mul_div_cancel₀ (1:ℝ) hu.ne'
          linarith
        linarith
      have f := mul_le_mul_of_nonneg_left (le_of_not_ge sh) (sub_nonneg.mpr sm)
      have p := mul_div_cancel₀ (1:ℝ) hu.ne'
      linarith
    have low : 2/3 ≤ u/9+1/u := by field_simp; linarith [sq_nonneg (u-3)]
    linarith
  have d := mul_le_mul_of_nonneg_left c (sub_nonneg.mpr (le_of_not_ge sm))
  have p := mul_nonneg (sub_nonneg.mpr (le_of_not_ge sm))
    (by positivity : 0 ≤ 1/(2*w))
  by_cases small : u ≤ 9/2
  · have low : 2-1/18-581/1000 ≤ u/9+(63/16)/u := by
      field_simp
      linarith [sq_nonneg (u-9/2)]
    have r' : r ≤ 1-(63/16)/u := by field_simp; linarith
    linarith
  have e : 1/2 ≤ (u-4)*(1/(2*w)) + w/4 := by
    field_simp
    linarith [sq_nonneg (w-1)]
  have low : 2-1/18-581/1000 ≤ u/9+(67/16)/u := by
    field_simp
    linarith [sq_nonneg (u-9/2*(2-1/18-581/1000))]
  have r' : r ≤ 1-(67/16)/u := by field_simp; linarith
  linarith

namespace Layout

variable {N : ℕ} {a : Layout N} {i j b : Fin N}

lemma Good.second_reset (h : a.Good) (hb : a.level b = 2) (hj : a.level j = 3)
    (hi : a.level i = 4) (hr : ∀ l, a.level l = a.level b → a.x l ≤ a.x b)
    (hr' : ∀ l, a.level l = a.level j → a.x l ≤ a.x j)
    (le : a.load j ≤ a.load i) (four : a.load i = 4)
    (sm : a.stock 3 ≤ 6) (many : ¬ ∃! k, a.level k = 1) (hn : (N:ℝ) = 10) :
    a.pivot i ≤ 581/1000 := by
  let z := a.x b - 1/2
  have prev := h.multi_pressure hb many
  rw [hn,show (10:ℝ)-1=9 by norm_num] at prev
  have step := h.reset_fall (by omega : 0 < a.level j)
    (by omega : a.level i = a.level j+1) hr' le
  have q : a.pivot j ≤ a.x b+1/2 :=
    h.pivot_next (by omega : 0 < a.level b) (by omega) hr
  have jp := h.pos j
  have bp := h.pos b
  rcases le_total (a.load j) (a.load b) with down|up
  · have a1 := h.lever_reset (k := 2) hj (by omega : a.level i = a.level j+1) hr' le z
    have a2 := h.lever_right (k := 1) hb (fun l hl => hr l (by omega))
    rw [four,show 2+1 = (3:ℕ) from rfl] at a1
    rw [show 1+2 = (3:ℕ) from rfl] at a2
    have a3 : (a.stock 3 : ℝ) ≤ 6 := by exact_mod_cast sm
    have bd := h.rightmost_next (by omega : 0 < a.level b) hr
      (by omega : a.level j = a.level b+1)
    rw [Good.input_relative,← h.pivot_mul] at bd
    have s := skip_four bp (h.load_one j) down (t := a.pivot b - z)
      (r := a.pivot i - a.pivot b)
      (by dsimp only [z] at *; linarith only [a1,a2,a3])
      (by dsimp only [z]; linarith only [bd,mul_le_mul_of_nonneg_left step jp.le,
        mul_div_cancel₀ (1:ℝ) (show 2*a.load j ≠ 0 by positivity)])
      (by dsimp only [z]; linarith)
    linarith
  have fall := h.reset_fall (by omega : 0 < a.level b)
    (by omega : a.level j = a.level b+1) hr up
  have price : 2/5 ≤ a.load b/9 + 1/(2*a.load b) := by
    field_simp
    linarith [sq_nonneg (a.load b-9/5)]
  have hq : 0 < 1/(2*a.load j) := by positivity
  linarith

end Layout
end BlockStack

namespace BlockStack

variable {N : ℕ} {a : Layout N} {i : Fin N}

namespace Layout

lemma Good.ten_upper (h : a.Good) (hn : N = 10) (hi : 3 < a.level i)
    (hb : ¬ ∃! j, a.level j = 1) (hw : ¬ a.Narrow) : a.x i + 1/2 ≤ 893/500 := by
  obtain ⟨b,hb'⟩ := h.level_range i 0 (by omega)
  obtain ⟨k,hk,hkr⟩ := h.row_above (b := b) (i := i) (by omega)
  obtain ⟨j,hj,hjr⟩ := h.row_above (b := k) (i := i) (by omega)
  have hk2 : a.level k = 2 := by omega
  have hj3 : a.level j = 3 := by omega
  have sm : a.stock (a.level j) ≤ 6 := by
    rw [hj3,show 3 = 2+1 from rfl,stock_succ]
    have := h.above_two (i := i) (by omega) hb hw
    omega
  have jp : 0 < a.level j := by omega
  have ji : a.level j < a.level i := by omega
  have size : (N:ℝ) = 10 := by exact_mod_cast hn
  have cut := h.top_weight jp (m := 5) sm
  norm_num at cut
  rcases cut with less|six
  · have pivot := h.ten_middle hk2 hj3 hkr hb size less
    obtain ⟨t,ht,htr⟩ := h.row_above ji
    have ts : a.stock (a.level t) ≤ 4 := by
      rw [ht]
      rcases h.row_cases jp with lone|⟨_,two⟩
      · rw [lone] at less
        have l : a.stock (a.level j) ≤ 5 := by exact_mod_cast less
        have := stock_falls a j
        omega
      omega
    have tp : 0 < a.level t := by omega
    have ti : a.level t ≤ a.level i := by omega
    rcases le_total (a.load t) (a.load j) with le|le
    · have step := h.next_bound jp ht hjr
      rw [min_eq_left le] at step
      rcases h.four_load tp ts with lim|eq
      · have rest := h.four_slope tp ti htr ts
        rcases pivot with d|e
        · linarith only [rest,d,step,ten_gain (h.pos k) (h.pos j) (h.load_one t) lim]
        linarith only [rest,e,step,ten_fall_gain (h.pos j) (h.load_one t) lim]
      rw [eq] at step
      have rest := h.four_top tp ti htr ts eq
      rcases pivot with d|e
      · linarith only [rest,d,step,ten_four (h.pos k) (h.pos j)]
      linarith only [rest,e,step,ten_fall_four (h.pos j)]
    rcases h.four_load tp ts with lim|eq
    · have fall := h.reset_fall jp ht hjr le
      have rest := h.three_of_four tp ti htr ts lim
      rcases pivot with d|e
      · linarith only [fall,rest,d,ten_back (h.pos k) (h.pos j)]
      linarith only [fall,rest,e,ten_fall_back (h.pos j)]
    rw [hj3] at sm
    linarith only [h.second_reset hk2 hj3 (by omega : a.level t = 4) hkr hjr le eq sm hb size,
      h.four_top tp ti htr ts eq]
  linarith only [h.six_middle hk2 hj3 hkr hb hw size six,h.six_top jp ji.le hjr sm six]

lemma Good.close_ten (h : a.Good) (hN : 0 < N) (hn : N ≤ 10)
    (hi : 0 < a.level i) : Wins hN (a.x i) := by
  by_cases sm : N ≤ 9
  · exact h.close_small hN sm hi
  by_cases lo : a.level i ≤ 3
  · exact h.low_three hN hi lo
  by_cases hb : ∃! j, a.level j = 1
  · exact h.wins hN hb hi
  by_cases hw : a.Narrow
  · exact h.narrow hN hw hi
  have eq : N = 10 := by omega
  subst N
  exact Grid.ten_win.mono (by linarith [h.ten_upper rfl (by omega : 3 < a.level i) hb hw])

end Layout

lemma Critical.eleven {hN : 0 < N} (c : Critical hN a i) : 11 ≤ N := by
  by_contra hn
  exact c.lost (c.good.close_ten hN (by omega) (c.full i))

theorem upto_ten (hN : 0 < N) (hn : N ≤ 10) : D N hN = D1 N hN :=
  by_block hN fun _ h full i _ => h.close_ten hN hn (full i)

end BlockStack

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j : Fin N} {c : ℝ} {t : ℕ}

/-- An extra block in a vacant space, before routing its weight. -/
noncomputable def drop (a : Layout N) (c : ℝ) (t : ℕ) : Layout (N+1) where
  x := Fin.cases c a.x
  level := Fin.cases t a.level
  f := a.vacant.f
  p := a.vacant.p

lemma Clear.gap (hc : a.Clear c) (hj : a.level j = 1) (hit : c ∈ Set.Icc (a.x j-1/2) (a.x j+1/2)) : ∃ t, a.Opening c t := by
  classical
  let P (k : ℕ) := 1 < k ∧ ∀ i, a.level i = k → 1 ≤ |a.x i - c|
  have yes : ∃ k, P k := by
    refine ⟨(∑ j, a.level j)+2, by omega, ?_⟩
    intro i hi
    have := single_le_sum (f := a.level) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  refine ⟨Nat.find yes,(Nat.find_spec yes).1,(Nat.find_spec yes).2,?_⟩
  intro k hk lt
  by_cases e : k = 1
  · exact ⟨j,hj.trans e.symm,hit⟩
  exact (hc k hk).resolve_right (fun h => Nat.find_min yes lt ⟨by omega,h⟩)

lemma Opening.box (ho : a.Opening c t) (ha : a.Floating) :
    (∀ i, 0 < (a.drop c t).level i) ∧
    (∀ i j, i ≠ j → (a.drop c t).level i = (a.drop c t).level j →
      1 ≤ |(a.drop c t).x i - (a.drop c t).x j|) ∧
    (∀ i j, 0 ≤ (a.drop c t).f i j) ∧
    (∀ i j, (a.drop c t).f i j ≠ 0 →
      0 < (a.drop c t).level j ∧ (a.drop c t).level i = (a.drop c t).level j + 1 ∧
      (a.drop c t).p i j ∈ Set.Icc ((a.drop c t).x i - 1/2) ((a.drop c t).x i + 1/2) ∧
      (a.drop c t).p i j ∈ Set.Icc ((a.drop c t).x j - 1/2) ((a.drop c t).x j + 1/2)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    cases j using Fin.cases
    · simpa only [drop,Fin.cases_zero] using (zero_lt_one.trans ho.tall)
    · simpa only [drop,Fin.cases_succ] using ha.full _
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [drop,Fin.cases_zero,Fin.cases_succ] <;> intro ne e
    · exact (ne rfl).elim
    · rw [abs_sub_comm]; exact ho.fit _ e.symm
    · exact ho.fit _ e
    exact ha.sep _ _ (fun eq => ne (congrArg Fin.succ eq)) e
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [drop,vacant,Fin.cases_zero,Fin.cases_succ] <;>
      first | exact le_rfl | exact ha.nn _ _
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [drop,vacant,Fin.cases_zero,Fin.cases_succ] <;> intro ne <;>
    first | exact (ne rfl).elim | exact ⟨ha.full _,ha.edge _ _ ne⟩

lemma drop_old (a : Layout N) (c : ℝ) (t : ℕ) (j : Fin N) :
    (a.drop c t).load j.succ = a.load j ∧
      (a.drop c t).torque j.succ = a.torque j := by
  simp [drop,load,torque,vacant,Fin.sum_univ_succ]

lemma drop_flow (h : a.Floating) {k : Fin (N+1)} (hk : 1 < (a.drop c t).level k) :
    (∑ j, (a.drop c t).f k j) + (if k = 0 then 1 else 0) = (a.drop c t).load k ∧
    (∑ j, (a.drop c t).f k j * (a.drop c t).p k j) +
      (if k = 0 then 1 else 0)*c = (a.drop c t).torque k := by
  cases k using Fin.cases
  · simp [drop,vacant,load,torque,Fin.sum_univ_succ]
  · rename_i k
    have e : 1 < a.level k := by simpa only [drop,Fin.cases_succ] using hk
    rw [(drop_old _ _ _ _).1,(drop_old _ _ _ _).2]
    simp [drop,vacant,Fin.sum_univ_succ,h.wt k e,h.mom k e]

end BlockStack.Layout

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j : Fin N} {c : ℝ} {t : ℕ}

/-- A unit of weight can be shared between neighbours when the line
passes through their common endpoint. -/
structure Delivery (a : Layout N) (c : ℝ) (w : Fin N → ℝ) : Prop where
  nn : ∀ i, 0 ≤ w i
  unit : ∑ i, w i = 1
  hit : ∀ i, w i ≠ 0 → a.level i = 1 ∧ c ∈ Set.Icc (a.x i-1/2) (a.x i+1/2)

structure Routing (a : Layout (N+1)) (c : ℝ) (w : Fin N → ℝ)
    (g : Fin (N+1) → Fin (N+1) → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ g i j
  edge : ∀ i j, g i j ≠ 0 → 0 < a.level j ∧ a.level i = a.level j + 1 ∧
    c ∈ Set.Icc (a.x i-1/2) (a.x i+1/2) ∧ c ∈ Set.Icc (a.x j-1/2) (a.x j+1/2)
  give : ∀ i, (∑ j, g i j) - ∑ j, g j i = (if i = 0 then 1 else 0) -
    ∑ k, (if i = Fin.succ k then w k else 0)

variable {w : Fin N → ℝ} {g : Fin (N+1) → Fin (N+1) → ℝ}

lemma Delivery.exists (h : a.Delivery c w) : ∃ i, w i ≠ 0 := by
  by_contra ht
  have he : ∀ i, w i = 0 := fun i => by by_contra e; exact ht ⟨i,e⟩
  have := h.unit
  simp [he] at this

lemma Delivery.route (h : a.Delivery c w) (ho : a.Opening c t) :
    ∃ g, Routing (a.drop c t) c w g := by
  let d := a.drop c t
  have sel : ∀ k : ℕ, ∃ j : Fin (N+1), (k = t → j = 0) ∧
      (1 < k → k ≤ t → d.level j = k ∧ c ∈ Set.Icc (d.x j-1/2) (d.x j+1/2)) := by
    intro k
    by_cases e : k = t
    · subst k
      exact ⟨0,fun _ => rfl,fun _ _ => ⟨by simp [d,drop],by simp [d,drop]⟩⟩
    by_cases lt : 1 < k ∧ k ≤ t
    · obtain ⟨j,hj,hp⟩ := ho.path k (by omega) (by omega)
      exact ⟨j.succ,fun eq => (e eq).elim,fun _ _ => by
        simpa [d,drop] using And.intro hj hp⟩
    exact ⟨0,fun _ => rfl,fun hk kt => (lt ⟨hk,kt⟩).elim⟩
  choose v hv line using sel
  let u := fun (i : Fin N) (k : ℕ) => if k = 1 then i.succ else v k
  let G := fun j k => ∑ i, w i * pulse t (u i) j k
  refine ⟨G,fun j k => sum_nonneg (fun i _ => mul_nonneg (h.nn i) (pulse_nn _ _ _ _)),?_,?_⟩
  · intro j k nz
    by_contra hn
    apply nz
    apply sum_eq_zero
    intro i _
    by_cases e : w i = 0
    · rw [e,zero_mul]
    have path : ∀ m, 0 < m → m ≤ t →
        d.level (u i m) = m ∧ c ∈ Set.Icc (d.x (u i m) - 1/2) (d.x (u i m) + 1/2) := by
      intro m hm mt
      by_cases me : m = 1
      · subst m
        simpa [d,drop,u] using h.hit i e
      rw [show u i m = v m from if_neg me]
      exact line m (by omega) mt
    exact mul_eq_zero_of_right _ (by by_contra ne; exact hn (pulse_edge path ne))
  intro i
  have ht := ho.tall
  unfold G
  rw [sum_comm (s := univ) (t := univ),sum_comm (f := fun j k => w k * pulse t (u k) j i)]
  have he : (if i = 0 then (1:ℝ) else 0) =
      ∑ k, w k * (if i = 0 then 1 else 0) := by rw [← sum_mul,h.unit,one_mul]
  rw [he,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  rw [← mul_sum,← mul_sum,← mul_sub,pulse_eq ht]
  simp only [u,if_neg ht.ne',hv t rfl,if_true,mul_sub]
  split <;> simp

lemma Routing.balance {b : Layout (N+1)} (r : b.Routing c w g) {k : Fin (N+1)}
    (hw : ∀ i, w i ≠ 0 → b.level i.succ = 1) (hk : 1 < b.level k) :
    ∑ j, g k j = (∑ j, g j k) + (if k = 0 then 1 else 0) := by
  have eq : ∑ i, (if k = i.succ then w i else 0) = 0 := by
    apply sum_eq_zero
    intro i _
    split
    next e =>
      subst k
      by_contra hn
      exact hk.ne (hw i hn).symm
    rfl
  have e := r.give k
  rw [eq,sub_zero] at e
  exact sub_eq_iff_eq_add'.mp e

lemma Routing.received {b : Layout (N+1)} (r : b.Routing c w g) (hi : b.level i.succ = 1) :
    ∑ j, g j i.succ = w i := by
  have leave : ∑ j, g i.succ j = 0 := by
    apply sum_eq_zero
    intro j _
    by_contra hn
    have := (r.edge _ _ hn).1
    have := (r.edge _ _ hn).2.1
    omega
  have e := r.give i.succ
  simpa [leave] using e

end BlockStack.Layout

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j : Fin N} {c : ℝ} {w : Fin N → ℝ}

/-- The rest of the assembly remains in place. The chosen reactions at
the bottom are the only changes visible to the supports underneath. -/
lemma Floating.feed (h : a.Floating) (hc : a.Clear c) (hw : a.Delivery c w) :
    ∃ b : Layout (N+1), b.Floating ∧ b.Clear c ∧ 1 < b.level 0 ∧
      (∀ j, b.level j.succ = a.level j ∧ b.x j.succ = a.x j) ∧
      ∀ j, a.level j = 1 → b.load j.succ = a.load j+w j ∧
        b.torque j.succ = a.torque j + w j*c := by
  obtain ⟨i,hi⟩ := hw.exists
  obtain ⟨t,ho⟩ := hc.gap (hw.hit i hi).1 (hw.hit i hi).2
  obtain ⟨g,r⟩ := hw.route ho
  obtain ⟨live,sep,nn,edge⟩ := ho.box h
  let d := a.drop c t
  have ea : ∀ i, w i ≠ 0 → d.level i.succ = 1 := fun i hn => by
    simpa [d,drop] using (hw.hit i hn).1
  have mass : ∀ i, (d.mix g c).load i = d.load i + ∑ j, g j i := by
    intro i
    simp [load,mix,sum_add_distrib,add_assoc]
  refine ⟨d.mix g c,?_,?_,by simpa only [mix,d,drop,Fin.cases_zero] using ho.tall,
    fun j => by simp [mix,d,drop],?_⟩
  · refine ⟨live,sep,fun i j => add_nonneg (nn i j) (r.nn i j),?_,?_,?_⟩
    · intro i j nz
      exact (mix_edge nn r.nn (edge i j) (r.edge i j) nz).2
    · intro j hj
      change 1 < d.level j at hj
      rw [mass]
      change ∑ k, (d.f j k + g j k) = _
      rw [sum_add_distrib,r.balance ea hj]
      have e : (∑ k, d.f j k) + (if j = 0 then 1 else 0) = d.load j :=
        (drop_flow h hj).1
      linarith
    intro j hj
    change 1 < d.level j at hj
    rw [mix_in nn r.nn]
    have nd : ∀ i j, 0 ≤ d.f i j := nn
    simp only [mix_mom nd r.nn,sum_add_distrib,← sum_mul,r.balance ea hj]
    have e : (∑ k, d.f j k*d.p j k) + (if j = 0 then 1 else 0)*c = d.torque j :=
      (drop_flow h hj).2
    linarith
  · intro k hk
    by_cases kt : k = t
    · subst k
      left
      exact ⟨0,by simp [mix,d,drop],by simp [mix,d,drop]⟩
    rcases hc k hk with ⟨j,hj,hp⟩|hs
    · left
      exact ⟨j.succ,by simpa [mix,d,drop] using hj,by simpa [mix,d,drop] using hp⟩
    right
    intro j
    cases j using Fin.cases <;> simp only [mix,d,drop,Fin.cases_zero,Fin.cases_succ] <;> intro he
    · exact (kt he.symm).elim
    exact hs _ he
  intro j hj
  have e : d.level j.succ = 1 := by simpa [d,drop] using hj
  rw [mass,mix_in nn r.nn,r.received e]
  simp only [d,(drop_old a c t j).1,(drop_old a c t j).2,and_self]

/-- A single new support can hold a floating row if every resultant
lies on its interval and the combined torque fits the table. -/
lemma Floating.single {K : ℕ} {z : ℝ} (h : a.Floating) (hK : 0 < K) (small : 1 + N ≤ K)
    (hi : Fin N)
    (span : ∀ j, a.level j = 1 → a.pivot j ∈ Set.Icc z (z+1))
    (cost : z+1/2 + ∑ j, (if a.level j = 1 then a.torque j else 0) ≤ 0) :
    Wins hK (a.x hi) := by
  let b := column 1 (z+1/2)
  let g := fun (i : Fin N) (_ : Fin 1) => if a.level i = 1 then a.load i else 0
  let p := fun (i : Fin N) (_ : Fin 1) => a.pivot i
  have e : b.Support a 1 g p := by
    constructor
    · decide
    · intro i; simp [b,column]
    · intro i; simp [b,column]
    · intro i j ne
      exact (ne (Subsingleton.elim _ _)).elim
    · intro i j; simp [b,column]
    · intro i j hn
      have ei : i = 0 := Subsingleton.elim _ _
      have ej : j = 0 := Subsingleton.elim _ _
      simp [b,column,ei,ej] at hn
    · intro i he
      simp only [b,column] at he
      omega
    · intro i he
      simp only [b,column] at he
      omega
    · intro i j
      dsimp only [g]
      split
      · exact (h.positive _).le
      exact le_rfl
    · intro i j hn
      have hi : a.level i = 1 := by by_contra ht; simp [g,ht] at hn
      have ej : j = 0 := Subsingleton.elim _ _
      have it := h.interior i
      have ht := span i hi
      refine ⟨hi,by simp [b,column,ej],⟨it.1.le,it.2.le⟩,?_⟩
      simp [p,b,column,ej,Set.mem_Icc]
      constructor <;> linarith [ht.1,ht.2]
    · intro i he; simp [g,he]
    intro i he; simp [g,p,he,h.pivot_mul]
  have only : ∃! j, b.level j = 1 := ⟨0,by simp [b,column],fun _ _ => Subsingleton.elim _ _⟩
  have pay : ∀ j, b.level j = 1 →
      b.torque j + ∑ i, g i j * p i j ≤ (b.load j + ∑ i, g i j)*0 := by
    intro j _
    have ej : j = 0 := Subsingleton.elim _ _
    have eq : ∀ i, g i j * p i j = if a.level i = 1 then a.torque i else 0 := by
      intro i
      dsimp only [g,p]
      split
      · exact h.pivot_mul i
      simp
    simp only [eq,mul_zero]
    simpa [b,column,torque,ej] using cost
  have v := e.extend h only pay hK small hi
  exact v.mono (by linarith [credit_mono small])

end BlockStack.Layout

namespace BlockStack.Layout

variable {N K : ℕ} {a : Layout N} {i j : Fin N} {c z : ℝ} {w : Fin N → ℝ}

lemma Delivery.total (hw : a.Delivery c w) :
    (∑ i, if a.level i = 1 then a.torque i + w i * c else 0) =
      (∑ i, if a.level i = 1 then a.torque i else 0) + c := by
  have eq : ∀ i, (if a.level i = 1 then a.torque i + w i * c else 0) =
      (if a.level i = 1 then a.torque i else 0) + w i*c := by
    intro i
    by_cases h : a.level i = 1
    · simp [h]
    have zero : w i = 0 := by by_contra hn; exact h (hw.hit i hn).1
    simp [zero]
  simp only [eq,sum_add_distrib,← sum_mul,hw.unit,one_mul]

/-- Re-use n labels at a common abscissa. Each label adds a prescribed
distribution to the loads on the bottom row. -/
lemma Floating.stacked (n : ℕ) (hK : 0 < K) (h : a.Floating) (hc : a.Clear c)
    (hw : a.Delivery c w) (small : 1+N+n ≤ K) (i : Fin N)
    (span : ∀ j, a.level j = 1 →
      a.torque j + (n:ℝ)*(w j*c) ∈
        Set.Icc (z*(a.load j+n*w j)) ((z+1)*(a.load j+n*w j)))
    (cost : z+1/2 + (∑ j, if a.level j = 1 then a.torque j else 0) + n*c ≤ 0) :
    Wins hK (a.x i) := by
  induction n generalizing N with
  | zero =>
    apply h.single (z := z) hK (by omega) i
    · intro j hj
      have e := span j hj
      simp only [Nat.cast_zero,zero_mul,add_zero] at e
      exact ⟨(le_div_iff₀ (h.positive j)).mpr e.1,(div_le_iff₀ (h.positive j)).mpr e.2⟩
    simpa only [Nat.cast_zero,zero_mul,add_zero] using cost
  | succ n ih =>
    obtain ⟨b,hb,bc,tall,same,weights⟩ := h.feed hc hw
    let u : Fin (N+1) → ℝ := Fin.cases 0 w
    have hu : b.Delivery c u := by
      constructor
      · intro j
        cases j using Fin.cases
        · exact le_rfl
        · simpa only [u,Fin.cases_succ] using hw.nn _
      · simp [u,Fin.sum_univ_succ,hw.unit]
      intro j
      cases j using Fin.cases
      · simp [u]
      · rename_i j
        simp only [u,Fin.cases_succ,(same j).1,(same j).2]
        exact hw.hit j
    rw [← (same i).2]
    apply ih hb bc hu (by omega) i.succ
    · intro j
      cases j using Fin.cases
      · intro e; exact (tall.ne e.symm).elim
      · rename_i j
        rw [(same j).1]
        intro hj
        have e := span j hj
        rw [(weights j hj).1,(weights j hj).2]
        simp only [u,Fin.cases_succ,Set.mem_Icc,Nat.cast_succ] at e ⊢
        constructor <;> linarith [e.1,e.2]
    have sum : (∑ j, if b.level j = 1 then b.torque j else 0) =
        (∑ j, if a.level j = 1 then a.torque j else 0) + c := by
      rw [Fin.sum_univ_succ,if_neg tall.ne',zero_add,← hw.total]
      apply sum_congr rfl
      intro j _
      rw [(same j).1]
      split
      next he => exact (weights j he).2
      rfl
    rw [sum]
    rw [Nat.cast_succ] at cost
    linarith

end BlockStack.Layout

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j : Fin N} {S : Finset (Fin N)} {k : ℕ} {c z : ℝ}

lemma Corridor.tail_clear (d : a.Corridor S k c) : (a.tail S k).Clear c := by
  intro y hy
  rcases d (y+k) (by omega) with ⟨j,hj,hjl,hp⟩|hs
  · left
    exact ⟨S.equivFin ⟨j,hj⟩,by simp [tail,cut,hjl],by simpa [tail,cut] using hp⟩
  right
  intro j hj
  change a.level (S.equivFin.symm j).val - k = y at hj
  simpa only [tail,cut,sub_zero] using hs _ (S.equivFin.symm j).property (by omega)

lemma section_sum (f : Fin N → ℝ) (S : Finset (Fin N)) :
    ∑ i, f (S.equivFin.symm i).val = ∑ j ∈ S, f j := by
  rw [← sum_attach S]
  exact Equiv.sum_comp S.equivFin.symm (fun i => f i.val)

/-- At any horizontal cut, turn spare blocks into a chosen combination
of downward reactions. Only the resulting total moment and the modified
pressure centres matter on the new base. -/
lemma Closed.supply (s : a.Closed S k) (h : a.Good) (hN : 0 < N) (hi : i ∈ S)
    (n : ℕ) (small : 1+S.card+n ≤ N) (path : a.Corridor S k c)
    (w : Fin N → ℝ) (nn : ∀ j ∈ S, 0 ≤ w j) (unit : ∑ j ∈ S, w j = 1)
    (hit : ∀ j ∈ S, w j ≠ 0 → a.level j = k+1 ∧ c ∈ Set.Icc (a.x j-1/2) (a.x j+1/2))
    (span : ∀ j ∈ S, a.level j = k+1 →
      a.torque j + (n:ℝ)*(w j*c) ∈
        Set.Icc (z*(a.load j+n*w j)) ((z+1)*(a.load j+n*w j)))
    (cost : z+1/2 + (∑ j ∈ S, if a.level j = k+1 then a.torque j else 0) + n*c ≤ 0) :
    Wins hN (a.x i) := by
  let f : Fin S.card → Fin N := fun j => (S.equivFin.symm j).val
  have mem : ∀ j, f j ∈ S := fun j => (S.equivFin.symm j).property
  have ex : ∀ j, (a.tail S k).x j = a.x (f j) := fun j => sub_zero _
  have level : ∀ j, (a.tail S k).level j = 1 ↔ a.level (f j) = k+1 := by
    intro j
    change a.level (f j)-k = 1 ↔ _
    omega
  obtain ⟨u,hv⟩ := s.cut_data h
  have data : ∀ j, (a.tail S k).load j = a.load (f j) ∧
      (a.tail S k).torque j = a.torque (f j) := by
    intro j
    have e : (a.tail S k).load j = a.load (f j) ∧
        (a.tail S k).pivot j = a.pivot (f j) := hv j
    exact ⟨e.1,by rw [← u.pivot_mul,e.1,e.2,h.pivot_mul]⟩
  have hw : (a.tail S k).Delivery c (w ∘ f) := by
    refine ⟨fun j => nn _ (mem j),(section_sum w S).trans unit,?_⟩
    intro j hj
    rw [level,ex]
    exact hit _ (mem j) hj
  let m := S.equivFin ⟨i,hi⟩
  have eq : (a.tail S k).x m = a.x i := by simp [m,tail,cut]
  rw [← eq]
  apply Floating.stacked (z := z) n hN u path.tail_clear hw small m
  · intro j hj
    rw [(data j).1,(data j).2]
    exact span _ (mem j) ((level j).mp hj)
  have e : (∑ j, if (a.tail S k).level j = 1 then (a.tail S k).torque j else 0) =
      (∑ j ∈ S, if a.level j = k+1 then a.torque j else 0) := by
    rw [← section_sum _ S]
    apply sum_congr rfl
    intro j _
    simp only [level,(data j).2,f]
  rwa [e]

end BlockStack.Layout

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j b u v : Fin N} {k : ℕ} {c z : ℝ}

/-- No clearance condition is needed at the bottom of the column,
where the new load meets its destination. -/
def AboveLine (a : Layout N) (k : ℕ) (c : ℝ) : Prop :=
  ∀ y, k < y → (∃ i, a.level i = y ∧ c ∈ Set.Icc (a.x i - 1/2) (a.x i + 1/2)) ∨
    (∀ i, a.level i = y → 1 ≤ |a.x i - c|)

lemma AboveLine.through (path : a.AboveLine (k+1) c) (hb : a.level b = k+1)
    (hit : c ∈ Set.Icc (a.x b-1/2) (a.x b+1/2)) :
    a.Corridor (univ.filter fun i => k < a.level i) k c := by
  intro y hy
  by_cases e : y = k+1
  · exact Or.inl ⟨b,mem_filter.mpr ⟨mem_univ _,by omega⟩,hb.trans e.symm,hit⟩
  rcases path y (by omega) with ⟨j,hj,hp⟩|hs
  · exact Or.inl ⟨j,mem_filter.mpr ⟨mem_univ _,by omega⟩,hj,hp⟩
  exact Or.inr (fun j _ => hs j)

lemma upper_sum (a : Layout N) (k : ℕ) :
    (∑ j ∈ univ.filter (fun j => k < a.level j),
      if a.level j = k+1 then a.torque j else 0) =
      (∑ j, if a.level j = k+1 then a.torque j else 0) := by
  rw [sum_filter]
  apply sum_congr rfl
  intro j _
  by_cases e : a.level j = k+1
  · simp [e]
  simp [e]

lemma Good.direct (h : a.Good) (hN : 0 < N) (hi : k < a.level i)
    (n : ℕ) (small : 1 + a.stock (k+1) + n ≤ N)
    (hb : a.level b = k+1) (hit : c ∈ Set.Icc (a.x b-1/2) (a.x b+1/2))
    (path : a.AboveLine (k+1) c)
    (span : ∀ j, a.level j = k+1 → j ≠ b → a.pivot j ∈ Set.Icc z (z+1))
    (gain : a.torque b + (n:ℝ)*c ∈ Set.Icc (z*(a.load b+n)) ((z+1)*(a.load b+n)))
    (cost : z+1/2 + (∑ j, if a.level j = k+1 then a.torque j else 0) + n*c ≤ 0) :
    Wins hN (a.x i) := by
  let S := univ.filter (fun i => k < a.level i)
  have mem : b ∈ S := mem_filter.mpr ⟨mem_univ _,by omega⟩
  let w := fun j => if j = b then (1:ℝ) else 0
  refine (h.full_slice k).supply (z := z) h hN (mem_filter.mpr ⟨mem_univ _,hi⟩) n small
    (path.through hb hit) w ?_ ?_ ?_ ?_ ?_
  · intro j _
    dsimp only [w]
    split <;> norm_num
  · simp only [w,sum_ite_eq']
    exact if_pos mem
  · intro j _ nz
    have e : j = b := by by_contra ht; simp [w,ht] at nz
    subst j
    exact ⟨hb,hit⟩
  · intro j _ he
    by_cases e : j = b
    · subst j; simpa [w] using gain
    have hp := span j he e
    simp only [w,if_neg e,zero_mul,mul_zero,add_zero]
    exact ⟨(le_div_iff₀ (h.pos j)).mp hp.1,(div_le_iff₀ (h.pos j)).mp hp.2⟩
  rwa [upper_sum]

lemma Good.below_cost (h : a.Good) (hb : a.level b = 2)
    (hz : z ≤ a.pivot b - 1) (hc : c ≤ 0) (n : ℕ) :
    z+1/2 + (∑ j, if a.level j = 2 then a.torque j else 0) + n*c ≤ 0 := by
  obtain ⟨d,hd,hr⟩ := h.base_right (i := b) (by omega)
  linarith [h.pivot_two hr hb,h.joint hd hr,mul_nonpos_of_nonneg_of_nonpos
    (Nat.cast_nonneg (α := ℝ) n) hc]

lemma Good.room (_h : a.Good) {n : ℕ} (size : 1+n ≤ a.countRow 1) :
    1+a.stock 2+n ≤ N := by
  have sm : a.stock 1 ≤ N := by
    simpa [stock] using card_filter_le (s := (univ : Finset (Fin N))) (fun j => 1 ≤ a.level j)
  have e := count_stock a 1
  rw [show 1+1 = (2:ℕ) from rfl] at e
  omega

end BlockStack.Layout

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j b u v : Fin N} {c z : ℝ}

/-- The available moment remains nonnegative even after every low
pressure is raised to the left edge of the new base. -/
lemma Good.funded (h : a.Good) (hu : a.level u = 2) (hz : z ≤ a.pivot u - 1) :
    z+1/2 + (∑ j, if a.level j = 2 then a.load j * max (a.pivot j) z else 0) ≤ 0 := by
  obtain ⟨b,hb,hr⟩ := h.base_right (i := u) (by omega)
  have lim : a.load b ≤ 1 + (a.stock 2:ℝ) := by
    rw [← h.row_load (by decide : 0 < (2:ℕ))]
    apply add_le_add le_rfl
    apply sum_le_sum
    intro j _
    split
    next hj => exact h.load_part (by omega) _
    next hj =>
      by_contra ht
      have := (h.edge j b (ne_of_not_le ht)).2.1
      omega
  have p := h.budget hb hr (show z ≤ a.x b-1/2 from by linarith [h.pivot_two hr hu]) lim
    (by change (a.stock 2:ℝ) ≤ _; linarith)
  have eq : (∑ j, if a.level j = 2 then a.load j * max (a.pivot j) z else 0) =
      a.lever 2 z + (a.stock 2:ℝ)*z := by
    rw [← h.row_load (by decide : 0 < (2:ℕ)),sum_mul,lever,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    split
    · rcases le_total (a.pivot j) z with hl|hl
      · rw [max_eq_right hl,max_eq_right (sub_nonpos.mpr hl)]
        ring
      rw [max_eq_left hl,max_eq_left (sub_nonneg.mpr hl)]
      ring
    simp
  rw [eq]
  linarith

lemma Good.reserve_at (h : a.Good) (hu : a.level u = 2) (hv : a.level v = 2)
    (hz : z ≤ a.pivot u-1) :
    z+1/2 + (∑ j, if a.level j = 2 then a.torque j else 0) +
      a.load v * (z-a.pivot v) ≤ 0 := by
  refine le_trans ?_ (h.funded hu hz)
  rw [add_assoc]
  apply add_le_add le_rfl
  have e : a.load v * (z-a.pivot v) =
      ∑ j : Fin N, if j = v then a.load j*(z-a.pivot j) else 0 := by simp
  rw [e,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases eq : j = v
  · subst j
    rw [if_pos hv,if_pos rfl,if_pos hv,← h.pivot_mul,mul_sub,add_sub_cancel]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (h.pos _).le
  rw [if_neg eq,add_zero]
  split
  · rw [← h.pivot_mul]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (h.pos _).le
  exact le_rfl

end BlockStack.Layout

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j u v : Fin N} {c : ℝ} {n : ℕ}

lemma Good.left_of (h : a.Good) (hu : a.level u = 2) (hv : a.level v = 2)
    (wide : a.pivot v + 1 < a.pivot u) : a.x v + 1/2 ≤ a.x u - 1/2 := by
  have hx : a.x v < a.x u := (h.right_iff (by omega) (hv.trans hu.symm)).mp (by linarith)
  have he := h.sep _ _ (ne_of_apply_ne a.x hx.ne) (by omega) (hv.trans hu.symm)
  rw [abs_of_nonpos (sub_nonpos.mpr hx.le)] at he
  linarith

/-- If the left pressure misses the new base by g, its load times g is
the moment which the recycled blocks have to provide about the left edge. -/
lemma Good.raise_west (h : a.Good) (hN : 0 < N) (hi : 1 < a.level i)
    (row : ∀ j, a.level j = 2 ↔ j = u ∨ j = v)
    (wide : a.pivot v + 1 < a.pivot u) (size : 1+n ≤ a.countRow 1)
    (hit : c ∈ Set.Icc (a.x v-1/2) (a.x v+1/2)) (path : a.AboveLine 2 c)
    (low : a.load v * (a.pivot u-1-a.pivot v) ≤ n*(c-(a.pivot u-1)))
    (high : (n:ℝ)*c ≤ a.load v * (a.pivot u-1-a.pivot v)) :
    Wins hN (a.x i) := by
  have hu := (row u).mpr (Or.inl rfl)
  have hv := (row v).mpr (Or.inr rfl)
  refine h.direct (z := a.pivot u-1) hN hi n (h.room size) hv hit path ?_ ?_ ?_
  · intro j hj ne
    have e := ((row j).mp hj).resolve_right ne
    subst j
    constructor <;> linarith
  · have le : c ≤ a.pivot u := by linarith [hit.2,h.left_of hu hv wide,(h.pivot_mem u).1]
    constructor
    · linarith [h.pivot_mul v]
    linarith [h.pivot_mul v,mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left (show a.pivot v ≤ a.pivot u from by linarith) (h.pos v).le]
  exact (add_le_add le_rfl high).trans (h.reserve_at hu hv le_rfl)

/-- Alternatively the same spare weight may lower the right pressure.
Moving the new base left gives an extra allowance equal to the old gap. -/
lemma Good.lower_east (h : a.Good) (hN : 0 < N) (hi : 1 < a.level i)
    (row : ∀ j, a.level j = 2 ↔ j = u ∨ j = v)
    (wide : a.pivot v + 1 < a.pivot u) (size : 1+n ≤ a.countRow 1)
    (hit : c ∈ Set.Icc (a.x u-1/2) (a.x u+1/2)) (path : a.AboveLine 2 c)
    (pull : a.load u * (a.pivot u-1-a.pivot v) ≤ n*(a.pivot v+1-c))
    (cost : (n:ℝ)*c ≤ (a.load v+1) * (a.pivot u-1-a.pivot v)) :
    Wins hN (a.x i) := by
  have hu := (row u).mpr (Or.inl rfl)
  have hv := (row v).mpr (Or.inr rfl)
  refine h.direct (z := a.pivot v) hN hi n (h.room size) hu hit path ?_ ?_ ?_
  · intro j hj ne
    have e := ((row j).mp hj).resolve_left ne
    subst j
    constructor <;> linarith
  · have le : a.pivot v ≤ c := by linarith [hit.1,h.left_of hu hv wide,(h.pivot_mem v).2]
    constructor
    · linarith [h.pivot_mul u,mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α := ℝ) n),
        mul_le_mul_of_nonneg_left (show a.pivot v ≤ a.pivot u from by linarith) (h.pos u).le]
    linarith [h.pivot_mul u]
  have budget := h.reserve_at (z := a.pivot u-1) hu hv le_rfl
  change a.pivot v + 1/2 + (∑ j, if a.level j = 2 then a.torque j else 0) + n*c ≤ 0
  linarith

end BlockStack.Layout

namespace BlockStack

variable {N : ℕ} {a : Layout N} {i j u v : Fin N} {s : ℝ} {hN : 0 < N}

lemma Layout.Good.pivot_ceiling (h : a.Good) (hu : a.level u = 2) :
    a.pivot u - 1 < 0 := by
  obtain ⟨b,hb,hr⟩ := h.base_right (i := u) (by omega)
  have he : a.pivot b ≤ 0 := div_nonpos_of_nonpos_of_nonneg (h.floor b hb) (h.pos b).le
  linarith [h.pivot_two hr hu,(h.pivot_strict b).1]

namespace Critical

lemma two_data (d : Critical hN a i) (row : ∀ j, a.level j = 2 ↔ j = u ∨ j = v)
    (ord : a.x v < a.x u) :
    a.countRow 1 = 2 ∧ a.load u + a.load v = (N:ℝ)-2 ∧
      a.pivot v + 1 < a.pivot u := by
  have ne := (ne_of_apply_ne a.x ord.ne).symm
  have eq : (univ.filter fun i => a.level i = 2) = {u,v} := by
    ext j
    simp [row]
  have cnt : a.countRow 2 = 2 := by simp [Layout.countRow,eq,ne]
  have bot : a.countRow 1 = 2 := le_antisymm (d.count.trans_eq cnt) d.several
  have stk := Layout.count_stock a 1
  rw [d.stock_one,bot,show 1+1 = (2:ℕ) from rfl] at stk
  have cast : (2:ℝ)+a.stock 2 = N := by exact_mod_cast stk
  have load := d.good.row_load (by decide : 0 < (2:ℕ))
  rw [← sum_filter,eq,sum_pair ne] at load
  refine ⟨bot,by linarith,?_⟩
  have hu := (row u).mpr (Or.inl rfl)
  have hv := (row v).mpr (Or.inr rfl)
  have hp := (d.good.right_iff (i := v) (by omega) (hv.trans hu.symm)).mpr ord
  by_contra hn
  apply d.wide
  intro j l hj hl
  rcases (row j).mp hj with rfl|rfl <;> rcases (row l).mp hl with rfl|rfl <;> linarith

/-- If the joint is accessible, placing the spare on the left or on
the right gives two separate strict obstructions. -/
lemma open_joint (d : Critical hN a i) (row : ∀ j, a.level j = 2 ↔ j = u ∨ j = v)
    (xu : a.x u = s+1/2) (xv : a.x v = s-1/2)
    (path : ∀ p ∈ Set.Icc (a.pivot u-1) s, a.AboveLine 2 p) :
    s-(a.pivot u-1) < a.load v*(a.pivot u-1-a.pivot v) ∧
      a.pivot u-s < (a.load u+1)*(a.pivot u-1-a.pivot v) := by
  obtain ⟨nb,_,wide⟩ := d.two_data row (by linarith)
  have hu := (row u).mpr (Or.inl rfl)
  have z := d.good.pivot_ceiling hu
  have ps := d.good.pivot_strict u
  have pv := d.good.pivot_strict v
  have hi : 1 < a.level i := by have := d.tall; omega
  have size : 1+1 ≤ a.countRow 1 := by omega
  have vg : 0 < a.load v*(a.pivot u-1-a.pivot v) := mul_pos (d.good.pos _) (by linarith)
  have left : s-(a.pivot u-1) < a.load v*(a.pivot u-1-a.pivot v) := by
    by_contra hn
    let c := a.pivot u-1 + a.load v*(a.pivot u-1-a.pivot v)
    have mem : c ∈ Set.Icc (a.pivot u-1) s := by dsimp [c]; constructor <;> linarith
    have hit : c ∈ Set.Icc (a.x v-1/2) (a.x v+1/2) := by
      constructor <;> linarith [mem.1,mem.2,pv.1]
    apply d.lost
    refine d.good.raise_west hN hi row wide size hit (path c mem) ?_ ?_ <;>
      rw [Nat.cast_one,one_mul] <;> dsimp only [c] <;> linarith
  refine ⟨left,?_⟩
  by_contra hn
  have hit : s ∈ Set.Icc (a.x u-1/2) (a.x u+1/2) := by constructor <;> linarith
  have clear := path s ⟨by linarith [ps.2],le_rfl⟩
  apply d.lost
  refine d.good.lower_east hN hi row wide size hit clear ?_ ?_ <;>
    rw [Nat.cast_one,one_mul] <;> linarith

end Critical
end BlockStack

namespace BlockStack.Critical

variable {N : ℕ} {a : Layout N} {i j u v : Fin N} {s : ℝ} {hN : 0 < N}

lemma open_width (d : Critical hN a i) (row : ∀ j, a.level j = 2 ↔ j = u ∨ j = v)
    (xu : a.x u = s+1/2) (xv : a.x v = s-1/2)
    (path : ∀ p ∈ Set.Icc (a.pivot u-1) s, a.AboveLine 2 p) :
    1 < ((N:ℝ)-1)*(a.pivot u-1-a.pivot v) := by
  obtain ⟨_,load,_⟩ := d.two_data row (by linarith)
  obtain ⟨l,r⟩ := d.open_joint row xu xv path
  rw [show (N:ℝ)-1 = a.load v+(a.load u+1) from by linarith,add_mul]
  linarith

lemma open_loss (d : Critical hN a i) (row : ∀ j, a.level j = 2 ↔ j = u ∨ j = v)
    (xu : a.x u = s+1/2) (xv : a.x v = s-1/2)
    (path : ∀ p ∈ Set.Icc (a.pivot u-1) s, a.AboveLine 2 p) :
    a.load v < (a.load u+1)*(a.load v - a.capacity v (a.pivot u-1)) := by
  have wide := (d.two_data row (by linarith)).2.2
  have r := (d.open_joint row xu xv path).2
  have pu := d.good.pivot_strict u
  have pv := d.good.pivot_strict v
  have gap : 0 < a.pivot u-s := by linarith [pu.1]
  have e : (a.load v - a.capacity v (a.pivot u-1)) * (a.pivot u-s) =
      a.load v*(a.pivot u-1-a.pivot v) := by
    rw [Layout.capacity,if_neg (by linarith [pu.2] : ¬ a.x v + 1/2 < a.pivot u-1),
      if_pos (by linarith : a.pivot v < a.pivot u-1),
      show a.pivot u-1-(a.x v-1/2) = a.pivot u-s from by linarith,
      sub_mul,div_mul_cancel₀ _ gap.ne',xv]
    ring
  apply lt_of_mul_lt_mul_right _ gap.le
  rw [mul_assoc,e]
  linarith [mul_lt_mul_of_pos_left r (d.good.pos v)]

lemma open_capacity (d : Critical hN a i) (row : ∀ j, a.level j = 2 ↔ j = u ∨ j = v)
    (xu : a.x u = s+1/2) (xv : a.x v = s-1/2)
    (path : ∀ p ∈ Set.Icc (a.pivot u-1) s, a.AboveLine 2 p) :
    (a.load u+1)*a.effective (a.pivot u-1) < N*a.load u+1 := by
  obtain ⟨_,load,_⟩ := d.two_data row (by linarith)
  have loss := d.open_loss row xu xv path
  have ne : u ≠ v := by intro e; subst v; linarith
  have eq : (univ.filter fun i => a.level i = 2) = {u,v} := by
    ext j
    simp [row]
  rw [Layout.effective,← sum_filter,eq,sum_pair ne,d.good.cap_full (by linarith :
    a.pivot u-1 ≤ a.pivot u)]
  linarith [congrArg (fun w : ℝ => w*a.load u) load]

/-- The gap at the joint entails an explicit extra cost for the right
support, even if the second row has fractional loads. -/
lemma open_price (d : Critical hN a i) (row : ∀ j, a.level j = 2 ↔ j = u ∨ j = v)
    (xu : a.x u = s+1/2) (xv : a.x v = s-1/2)
    (path : ∀ p ∈ Set.Icc (a.pivot u-1) s, a.AboveLine 2 p) :
    (a.load u+1)*(a.load u+1/2) < ((N:ℝ)*a.load u+1)*(1-a.pivot u) := by
  have hu := (row u).mpr (Or.inl rfl)
  obtain ⟨b,hb,hr⟩ := d.good.base_right (d.full i)
  have z : a.pivot u-1 ≤ a.x b-1/2 := by linarith [d.good.pivot_two hr hu]
  have lev : a.load u ≤ a.lever 2 (a.pivot u-1) := by
    unfold Layout.lever
    refine le_trans ?_ (single_le_sum (f := fun j => if a.level j = 2 then
      a.load j * max (a.pivot j-(a.pivot u-1)) 0 else 0) ?_ (mem_univ u))
    · rw [if_pos hu,sub_sub_cancel,max_eq_left zero_le_one,mul_one]
    intro j _
    split
    · exact mul_nonneg (d.good.pos j).le (le_max_right _ _)
    exact le_rfl
  have e : a.load u+1/2 ≤ a.effective (a.pivot u-1)*(1-a.pivot u) := by
    linarith [d.good.sharp hb hr z]
  have ep : 0 < 1-a.pivot u := by linarith [d.good.pivot_ceiling hu]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left e (by linarith [d.good.pos u] :
    0 ≤ a.load u+1)) ?_
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_right (d.open_capacity row xu xv path) ep

end BlockStack.Critical

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j b : Fin N} {S : Finset (Fin N)} {k : ℕ}

lemma Closed.outside (s : a.Closed S k) (h : a.Good) :
    a.Closed (univ.filter fun j => k < a.level j ∧ j ∉ S) k := by
  constructor
  · intro j hj
    exact (mem_filter.mp hj).2.1
  · intro i j hj nz
    obtain ⟨hl,ne⟩ := (mem_filter.mp hj).2
    have := (h.edge i j nz).2.1
    exact mem_filter.mpr ⟨mem_univ _,by omega,fun he => ne (s.down _ _ he (by omega) nz)⟩
  intro i j hi ht nz
  have := (h.edge i j nz).2.1
  exact mem_filter.mpr ⟨mem_univ _,by omega,fun hj => (mem_filter.mp hi).2.2 (s.up _ _ hj nz)⟩

/-- Keep all old bases and the indicated part of the assembly. -/
def prune (a : Layout N) (S : Finset (Fin N)) : Layout N where
  x := a.x
  level i := if i ∈ S then a.level i else if a.level i = 1 then 1 else 0
  f i j := if i ∈ S then a.f i j else 0
  p := a.p

lemma Closed.pruned (s : a.Closed S 1) (h : a.Good) (hb : a.level b = 1)
    (hr : ∀ j, a.level j = 1 → a.x j ≤ a.x b)
    (root : ∀ j, a.f j b ≠ 0 → j ∈ S) :
    (a.prune S).Good := by
  let d := a.prune S
  have live : ∀ i, 0 < d.level i → d.level i = a.level i := by
    intro i hi
    simp only [d,prune] at hi ⊢
    split_ifs at hi ⊢ <;> omega
  have mem : ∀ i, 1 < d.level i → i ∈ S := by
    intro i hi
    by_contra hn
    simp only [d,prune,if_neg hn] at hi
    split at hi <;> omega
  have keep : ∀ i j, j ∈ S → d.f i j = a.f i j := by
    intro i j hj
    by_cases hn : a.f i j = 0
    · simp [d,prune,hn]
    exact if_pos (s.up i j hj hn)
  have nn : ∀ i j, 0 ≤ d.f i j := fun i j => by
    simp only [d,prune]
    split <;> first | exact h.nn _ _ | exact le_rfl
  change d.Good
  constructor
  · intro i j ne hp e
    have ei := live i hp
    have ej := live j (by omega)
    exact h.sep _ _ ne (by omega) (by omega)
  · exact nn
  · intro i j nz
    have im : i ∈ S := by by_contra hn; simp [d,prune,hn] at nz
    have f : a.f i j ≠ 0 := by simpa [d,prune,im] using nz
    obtain ⟨p,e,hit⟩ := h.edge i j f
    have ei : d.level i = a.level i := if_pos im
    have ej : d.level j = a.level j := by
      by_cases hj : a.level j = 1
      · simp [d,prune,hj]
      exact if_pos (s.down _ _ im (by omega) f)
    exact ⟨by omega,by omega,hit⟩
  · intro j hj
    have eq : a.level j = 1 := (live j (by omega)).symm.trans hj
    by_cases e : j = b
    · subst j
      have same : ∀ i, d.f i b = a.f i b := by
        intro i
        by_cases f : a.f i b = 0
        · simp [d,prune,f]
        exact if_pos (root i f)
      unfold torque
      simp only [same]
      exact h.floor _ hb
    have left := h.left_contact hb hr eq e
    have x : d.x j ≤ 0 := by change a.x j ≤ 0; linarith
    refine add_nonpos x (sum_nonpos fun i _ => ?_)
    by_cases f : a.f i j = 0
    · simp [d,prune,f]
    exact mul_nonpos_of_nonneg_of_nonpos (nn i j) ((h.edge i j f).2.2.2.2.trans left)
  · intro i hi
    have e := mem i hi
    have up : 1 < a.level i := s.live _ e
    unfold load
    rw [show (∑ j, d.f i j) = ∑ j, a.f i j from sum_congr rfl fun j _ => if_pos e,h.wt _ up]
    simp only [keep _ _ e,load]
  intro i hi
  have e := mem i hi
  have up : 1 < a.level i := s.live _ e
  have same : ∀ j, d.f i j = a.f i j := fun j => if_pos e
  change (∑ j, d.f i j * a.p i j) = a.x i + ∑ j, d.f j i * a.p j i
  simp only [same,keep _ _ e,h.mom i up,torque]

end BlockStack.Layout

namespace BlockStack.Critical

variable {N : ℕ} {a : Layout N} {i j b : Fin N} {S : Finset (Fin N)} {hN : 0 < N}

/-- Losing even a single block while keeping the same reach and table
edge contradicts minimality. -/
lemma all_needed (c : Critical hN a i) {d : Layout N} (h : d.Good)
    (hi : 0 < d.level i) (hx : a.x i ≤ d.x i) (j : Fin N) : 0 < d.level j := by
  by_contra ht
  let T := univ.filter (fun k => 0 < d.level k)
  have im : i ∈ T := mem_filter.mpr ⟨mem_univ _,hi⟩
  have sm : T.card < N := by
    have e : T ⊂ univ :=
      ⟨subset_univ _, fun he => ht (mem_filter.mp (he (mem_univ j))).2⟩
    simpa using card_lt_card e
  have floor : ∀ k ∈ T, d.level k = 0+1 → d.pivot k ≤ 0 := fun k _ hk =>
    div_nonpos_of_nonpos_of_nonneg (h.floor k hk) (h.pos _).le
  obtain ⟨e,he,live,k,eq⟩ := h.smaller (h.full_slice 0) im floor
  have p := (c.ih _ sm (card_pos.mpr ⟨i,im⟩) e he live k).pad sm.le
  apply c.lost
  apply p.mono
  linarith [credit_mono sm.le]

lemma retain (c : Critical hN a i) (hb : a.level b = 1)
    (hr : ∀ j, a.level j = 1 → a.x j ≤ a.x b)
    (s : a.Closed S 1) (hi : i ∈ S) (root : ∀ j, a.f j b ≠ 0 → j ∈ S)
    (hj : 1 < a.level j) : j ∈ S := by
  have live : 0 < (a.prune S).level i := by
    simpa [Layout.prune,hi] using c.full i
  have h := c.all_needed (s.pruned c.good hb hr root) live le_rfl j
  by_contra hn
  simp [Layout.prune,hn,hj.ne'] at h

/-- Every nonempty union of components above the table-contacting
blocks must pass some weight to the rightmost base. -/
lemma transmit (c : Critical hN a i) (hb : a.level b = 1)
    (hr : ∀ j, a.level j = 1 → a.x j ≤ a.x b)
    (s : a.Closed S 1) (ne : S.Nonempty) :
    ∃ j ∈ S, a.f j b ≠ 0 := by
  by_contra ht
  by_cases hi : i ∈ S
  · have sm : S.card < N := by
      have e : S ⊂ univ := ⟨subset_univ _,fun he => by
        have := s.live b (he (mem_univ b)); omega⟩
      simpa using card_lt_card e
    obtain ⟨j,hj,he,hp⟩ := c.barrier s hi sm
    have pos := (sub_nonneg.mpr (credit_mono sm.le)).trans_lt hp
    have eq : a.f j b = 0 := by by_contra hn; exact ht ⟨j,hj,hn⟩
    have neg : a.torque j ≤ 0 := by
      rw [← c.good.mom j (by omega)]
      apply sum_nonpos
      intro k _
      by_cases f : a.f j k = 0
      · simp [f]
      have ne : k ≠ b := by intro e; subst k; contradiction
      have level := (c.good.edge j k f).2.1
      exact mul_nonpos_of_nonneg_of_nonpos (c.good.nn j k)
        ((c.good.edge j k f).2.2.2.2.trans (c.good.left_contact hb hr (by omega) ne))
    exact pos.not_ge (div_nonpos_of_nonpos_of_nonneg neg (c.good.pos _).le)
  have root : ∀ k, a.f k b ≠ 0 → k ∈ univ.filter fun l => 1 < a.level l ∧ l ∉ S := by
    intro k hk
    have := (c.good.edge k b hk).2.1
    exact mem_filter.mpr ⟨mem_univ _,by omega,fun he => ht ⟨k,he,hk⟩⟩
  obtain ⟨j,hj⟩ := ne
  have e := c.retain hb hr (s.outside c.good)
    (mem_filter.mpr ⟨mem_univ _,by have := c.tall; omega,hi⟩) root (s.live j hj)
  exact (mem_filter.mp e).2.2 hj

lemma value_on_base (c : Critical hN a i) (hb : a.level b = 1)
    (hr : ∀ j, a.level j = 1 → a.x j ≤ a.x b) {α : Type} (v : Fin N → α)
    (same : ∀ j k, 1 < a.level k → a.f j k ≠ 0 → v j = v k)
    (hj : 1 < a.level j) : ∃ t, v t = v j ∧ a.f t b ≠ 0 := by
  classical
  let S := univ.filter fun k => 1 < a.level k ∧ v k = v j
  have s : a.Closed S 1 := by
    constructor
    · exact fun _ h => (mem_filter.mp h).2.1
    · intro k l hl nz
      obtain ⟨ht,he⟩ := (mem_filter.mp hl).2
      have := (c.good.edge k l nz).2.1
      exact mem_filter.mpr ⟨mem_univ _,by omega,(same k l ht nz).trans he⟩
    intro k l hk ht nz
    have := (c.good.edge k l nz).2.1
    exact mem_filter.mpr ⟨mem_univ _,by omega,
      (same k l (by omega) nz).symm.trans (mem_filter.mp hk).2.2⟩
  obtain ⟨t,ht,hn⟩ := c.transmit hb hr s ⟨j,mem_filter.mpr ⟨mem_univ _,hj,rfl⟩⟩
  exact ⟨t,(mem_filter.mp ht).2.2,hn⟩

end BlockStack.Critical

namespace BlockStack.Critical

variable {N : ℕ} {a : Layout N} {i j u v b : Fin N} {hN : 0 < N}

/-- At most two components can remain after removing the bottom row.
Use an arbitrary function that is constant across contacts above it. -/
lemma two_values (c : Critical hN a i) :
    ∃ u v, a.level u = 2 ∧ a.level v = 2 ∧
      (∀ j, a.level j = 2 → a.x j ≤ a.x u) ∧
      0 < a.capacity v (a.pivot u-1) ∧
      ∀ {α : Type} (f : Fin N → α),
        (∀ j k, 1 < a.level k → a.f j k ≠ 0 → f j = f k) →
        ∀ j, 1 < a.level j → f j = f u ∨ f j = f v := by
  classical
  obtain ⟨u,hu,_,hr,_⟩ := c.front
  obtain ⟨b,hb,hb'⟩ := c.good.base_right (c.full i)
  let z := a.pivot u-1
  have hz : z ≤ a.x b-1/2 := by dsimp [z]; linarith [c.good.pivot_two hb' hu]
  have allowed : ∀ t, a.f t b ≠ 0 → a.level t = 2 ∧ 0 < a.capacity t z := by
    intro t ht
    have := (c.good.edge t b ht).2.1
    have pos := lt_of_le_of_ne (c.good.nn t b) ht.symm
    exact ⟨by omega,pos.trans_le (c.good.cap_part (by omega) hz)⟩
  have two : ∃ v, a.level v = 2 ∧ 0 < a.capacity v z ∧
      ∀ t, a.f t b ≠ 0 → t = u ∨ t = v := by
    by_cases h : ∃ v, a.f v b ≠ 0 ∧ v ≠ u
    · obtain ⟨v,hv,ne⟩ := h
      obtain ⟨lev,cap⟩ := allowed v hv
      refine ⟨v,lev,cap,?_⟩
      intro t ht
      obtain ⟨l,p⟩ := allowed t ht
      exact or_iff_not_imp_left.mpr fun e => c.good.neighbor hu hr l lev e ne p cap
    refine ⟨u,hu,?_,fun t ht => Or.inl (by by_contra ne; exact h ⟨t,ht,ne⟩)⟩
    rw [c.good.cap_full (by dsimp [z]; linarith : z ≤ a.pivot u)]
    exact c.good.pos _
  obtain ⟨v,hv,hp,all⟩ := two
  refine ⟨u,v,hu,hv,hr,hp,?_⟩
  intro α f same j hj
  obtain ⟨t,e,hn⟩ := c.value_on_base hb hb' f same hj
  rcases all t hn with rfl|rfl
  · exact Or.inl e.symm
  exact Or.inr e.symm

/-- If all second-layer resultants belong to different components,
there can only be two, and there are exactly two table contacts. -/
lemma separate (c : Critical hN a i) {α : Type} (f : Fin N → α)
    (same : ∀ j k, 1 < a.level k → a.f j k ≠ 0 → f j = f k)
    (unique : ∀ j k, a.level j = 2 → a.level k = 2 → f j = f k → j = k) :
    a.countRow 1 = 2 ∧ a.countRow 2 = 2 := by
  obtain ⟨u,v,hu,hv,_,_,all⟩ := c.two_values
  have sub : (univ.filter fun k => a.level k = 2) ⊆ {u,v} := by
    intro j hj
    have e := (mem_filter.mp hj).2
    rw [mem_insert,mem_singleton]
    exact (all f same j (by omega)).imp (unique j u e hu) (unique j v e hv)
  have size : a.countRow 2 ≤ 2 := (card_le_card sub).trans (by
    by_cases ne : u = v
    · simp [ne]
    simp [ne])
  exact ⟨le_antisymm (c.count.trans size) c.several,
    le_antisymm size (c.several.trans c.count)⟩

end BlockStack.Critical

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

variable {N : ℕ} {a : Layout N} {i j u v : Fin N} {hN : 0 < N}

lemma Layout.Good.lone_top (h : a.Good) (hv : a.level v = 2)
    (one : a.load v = 1) : a.Closed {v} 1 := by
  constructor
  · intro j hj
    rw [mem_singleton.mp hj,hv]
    decide
  · intro j l hl nz
    have e := mem_singleton.mp hl
    subst l
    have le := single_le_sum (f := fun k => a.f k v) (fun k _ => h.nn k v) (mem_univ j)
    unfold Layout.load at one
    exact (nz (le_antisymm (by linarith) (h.nn j v))).elim
  intro j l hj ht
  rw [mem_singleton.mp hj,hv] at ht
  omega

namespace Critical

/-- After removing any unloaded block of the second row there would
have to be another resultant far enough to pay for three new bases. -/
lemma isolated (d : Critical hN a i) (hv : a.level v = 2) (one : a.load v = 1) :
    ∃ j, a.level j = 2 ∧ j ≠ v ∧ (3/2)/((N:ℝ)-1) < a.pivot j := by
  let S := univ.filter fun k => 1 < a.level k ∧ k ∉ ({v} : Finset _)
  have im : i ∈ S := mem_filter.mpr ⟨mem_univ _,by
    have := d.tall
    simp only [mem_singleton]
    exact ⟨by omega,fun he => by subst i; omega⟩⟩
  have size : S.card + 3 ≤ N := by
    have e : S ⊂ (univ.filter fun k => 1 < a.level k) := by
      refine ⟨fun j hj => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.1⟩,?_⟩
      intro sub
      exact (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ v,by omega⟩))).2.2 (mem_singleton_self v)
    have sm : S.card < a.stock 2 := card_lt_card e
    have le := Layout.count_stock a 1
    rw [d.stock_one,show 1+1 = (2:ℕ) from rfl] at le
    have := d.several
    omega
  obtain ⟨j,hj,he,hp⟩ := d.barrier ((d.good.lone_top hv one).outside d.good) im (show S.card < N by omega)
  have hcast : (S.card:ℝ)+3 ≤ N := by exact_mod_cast size
  refine ⟨j,he,fun eq => (mem_filter.mp hj).2.2 (mem_singleton.mpr eq),?_⟩
  have pos : 0 < (S.card:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) S.card]
  have cmp : (3/2)/((N:ℝ)-1) ≤ (3/2)/((S.card:ℝ)+2) :=
    div_le_div_of_nonneg_left (by norm_num) pos (by linarith)
  exact lt_of_le_of_lt (cmp.trans (credit_three S.card)) (by linarith [credit_mono size])

end Critical
end BlockStack

namespace BlockStack.Critical

variable {N : ℕ} {a : Layout N} {i j u v : Fin N} {hN : 0 < N}

lemma isolated_loss (d : Critical hN a i) (hv : a.level v = 2) (one : a.load v = 1) :
    ∃ j, a.level j = 2 ∧ j ≠ v ∧ a.load j < (N:ℝ)-3 := by
  obtain ⟨j,hj,ne,hp⟩ := d.isolated hv one
  refine ⟨j,hj,ne,?_⟩
  have pos : 0 < (N:ℝ)-1 := by
    have e : (7:ℝ) ≤ N := by exact_mod_cast d.big
    linarith
  have ht := hp.trans_le (d.good.multi_pressure hj d.multi)
  rw [lt_sub_iff_add_lt,← add_div,div_lt_iff₀ pos] at ht
  linarith

lemma pair_mass (d : Critical hN a i) (row : ∀ j, a.level j = 2 ↔ j = u ∨ j = v)
    (ne : u ≠ v) : a.load u + a.load v = (N:ℝ)-2 := by
  have hu := (row u).mpr (Or.inl rfl)
  have hv := (row v).mpr (Or.inr rfl)
  rcases lt_or_ge (a.x v) (a.x u) with h|h
  · exact (d.two_data row h).2.1
  have e := d.good.sep u v ne (d.full u) (hu.trans hv.symm)
  rw [abs_of_nonpos (sub_nonpos.mpr h)] at e
  have swap : ∀ j, a.level j = 2 ↔ j = v ∨ j = u := fun j => (row j).trans or_comm
  rw [add_comm]
  exact (d.two_data swap (by linarith)).2.1

/-- Neither block of a two-block second layer can be free of incoming load. -/
lemma pair_used (d : Critical hN a i) (row : ∀ j, a.level j = 2 ↔ j = u ∨ j = v) :
    1 < a.load v := by
  by_contra ht
  have one := le_antisymm (le_of_not_gt ht) (d.good.load_one v)
  obtain ⟨j,hj,ne,hp⟩ := d.isolated_loss ((row v).mpr (Or.inr rfl)) one
  have eq := ((row j).mp hj).resolve_right ne
  subst j
  linarith [d.pair_mass row ne]

lemma pair_third (d : Critical hN a i) (row : ∀ j, a.level j = 2 ↔ j = u ∨ j = v) :
    ∃ j, a.level j = 3 ∧ a.f j v ≠ 0 := by
  have hv := (row v).mpr (Or.inr rfl)
  have hp := d.pair_used row
  by_contra ht
  have e : ∀ j, a.f j v = 0 := by
    intro j
    by_contra hn
    have := (d.good.edge j v hn).2.1
    exact ht ⟨j,by omega,hn⟩
  simp [Layout.load,e] at hp

end BlockStack.Critical

namespace BlockStack

variable {N : ℕ} {a : Layout N} {i j u v t : Fin N} {hN : 0 < N}

namespace Layout

lemma Good.sole_mass (h : a.Good) (sole : ∀ j, a.level j = 3 ↔ j = t) :
    a.load t = (a.stock 3:ℝ) ∧
    (∑ j, if a.level j = 3 then a.torque j else 0) = a.load t * a.pivot t := by
  constructor
  · simpa [sole] using h.row_load (by decide : 0 < (3:ℕ))
  simp [sole,h.pivot_mul]

lemma Good.sole_feed (h : a.Good) (sole : ∀ j, a.level j = 3 ↔ j = t)
    (hj : a.level j = 2) : a.load j = 1+a.f t j ∧
      a.torque j = a.x j + a.f t j * a.p t j := by
  have off : ∀ l, l ≠ t → a.f l j = 0 := by
    intro l ne
    by_contra hn
    have := (h.edge l j hn).2.1
    exact ne ((sole l).mp (by omega))
  unfold load torque
  constructor
  · rw [sum_eq_single t (fun l _ => off l) (by simp)]
  rw [sum_eq_single t]
  · intro l _ ne; rw [off l ne,zero_mul]
  simp

end Layout

namespace Critical

lemma right_pair (c : Critical hN a i) :
    ∃ u v, a.level u = 2 ∧ a.level v = 2 ∧
      (∀ j, a.level j = 2 → a.x j ≤ a.x u) ∧ a.x v + 1 ≤ a.x u ∧
      ∀ j, a.level j = 2 → j ≠ u → j ≠ v → a.x j + 1 ≤ a.x v := by
  obtain ⟨u,hu,_,hr,_,⟨j,hj,hp⟩,_⟩ := c.front
  have ne : j ≠ u := by intro e; subst j; linarith
  let S := univ.filter fun k => a.level k = 2 ∧ k ≠ u
  obtain ⟨v,hv,mx⟩ := exists_max_image S a.x ⟨j,mem_filter.mpr ⟨mem_univ _,hj,ne⟩⟩
  obtain ⟨hit,vu⟩ := (mem_filter.mp hv).2
  have e := c.good.sep v u vu (c.full v) (hit.trans hu.symm)
  rw [abs_of_nonpos (sub_nonpos.mpr (hr v hit))] at e
  refine ⟨u,v,hu,hit,hr,by linarith,?_⟩
  intro l hl lu lv
  have le := mx l (mem_filter.mpr ⟨mem_univ _,hl,lu⟩)
  have f := c.good.sep l v lv (c.full l) (hl.trans hit.symm)
  rw [abs_of_nonpos (sub_nonpos.mpr le)] at f
  linarith

lemma solo_high (c : Critical hN a i) (sole : ∀ j, a.level j = 3 ↔ j = t) :
    0 < a.pivot t ∧ 3/2 < (a.load t+3)*a.pivot t := by
  have ht := c.tall
  obtain ⟨j,hj,hp⟩ := c.slice_barrier 2 (by decide) (by omega)
  have eq := (sole j).mp hj
  subst j
  have sm : a.stock 3 + 3 ≤ N := by
    have e : a.stock 3 + 4 ≤ N := c.good.above_two (c.full i) c.multi c.wide
    omega
  change credit N-credit (a.stock 3) < a.pivot t at hp
  have le := credit_mono sm
  have cmp := credit_three (a.stock 3)
  rw [← (c.good.sole_mass sole).1] at cmp
  have pos := c.good.pos t
  have e : (3/2)/(a.load t+2) < a.pivot t := by linarith
  have h := (div_lt_iff₀ (by linarith : 0 < a.load t+2)).mp e
  have p := lt_trans (div_pos (by norm_num) (by linarith : 0 < a.load t+2)) e
  exact ⟨p,by linarith⟩

end Critical
end BlockStack

namespace BlockStack.Critical

variable {N : ℕ} {a : Layout N} {i j u v l t : Fin N} {hN : 0 < N}

/-- Every second-row block outside the range of the rightmost base
has to support a block of the third row. -/
lemma outer (c : Critical hN a i) (hu : a.level u = 2) (hl : a.level l = 2)
    (far : a.x l+2 ≤ a.x u) : ∃ t, a.level t = 3 ∧ a.f t l ≠ 0 := by
  by_contra ht
  have off : ∀ t, a.f t l = 0 := by
    intro t
    by_contra nz
    have := (c.good.edge t l nz).2.1
    exact ht ⟨t,by omega,nz⟩
  have one : a.load l = 1 := by simp [Layout.load,off]
  obtain ⟨b,hb,hr⟩ := c.good.base_right (c.full i)
  obtain ⟨j,hj,hf⟩ := c.transmit hb hr (c.good.lone_top hl one) (singleton_nonempty l)
  have he := mem_singleton.mp hj
  subst j
  obtain ⟨_,_,⟨_,p⟩,q,_⟩ := c.good.edge l b hf
  linarith [(c.good.pivot_strict u).1,c.good.pivot_two hr hu]

lemma outer_near (c : Critical hN a i) (sole : ∀ j, a.level j = 3 ↔ j = t)
    (hu : a.level u = 2) (hl : a.level l = 2)
    (far : a.x l+2 ≤ a.x u) :
    a.f t l ≠ 0 ∧ a.pivot t < a.x l+3/2 ∧ a.x l+2 ≤ a.x u ∧ a.x u < 3/2 := by
  obtain ⟨j,hj,hf⟩ := c.outer hu hl far
  have he := (sole j).mp hj
  subst j
  obtain ⟨_,_,⟨p,_⟩,_,q⟩ := c.good.edge t l hf
  exact ⟨hf,by linarith [(c.good.pivot_strict t).2],far,
    by linarith [c.good.pivot_ceiling hu,(c.good.pivot_strict u).1]⟩

lemma one_outer (c : Critical hN a i) (sole : ∀ j, a.level j = 3 ↔ j = t)
    (hu : a.level u = 2) (hl : a.level l = 2) (hj : a.level j = 2)
    (fl : a.x l+2 ≤ a.x u) (fj : a.x j+2 ≤ a.x u) : j = l := by
  by_contra hn
  obtain ⟨_,p,_,lim⟩ := c.outer_near sole hu hl fl
  have q := (c.outer_near sole hu hj fj).2.1
  have tp := (c.solo_high sole).1
  have e := c.good.sep j l hn (c.full j) (hj.trans hl.symm)
  exact e.not_gt (abs_lt.mpr ⟨by linarith,by linarith⟩)

/-- When a third upper contact reaches an outer block, the part of its
weight carried there lies to the left of the new base. -/
lemma triple_cost (c : Critical hN a i) (sole : ∀ j, a.level j = 3 ↔ j = t)
    (hu : a.level u = 2) (hv : a.level v = 2) (hl : a.level l = 2)
    (vu : a.x v+1 ≤ a.x u) (lv : a.x l+1 ≤ a.x v)
    (all : ∀ j, a.level j = 2 → j = u ∨ j = v ∨ j = l) :
    a.pivot u-1/2 + a.x u + a.x v + a.load t*a.pivot t + (a.pivot u-1) ≤ 0 := by
  have ne : u ≠ v := by intro e; subst v; linarith
  have nu : u ≠ l := by intro e; subst l; linarith
  have nv : v ≠ l := by intro e; subst l; linarith
  have eq : (univ.filter fun i => a.level i = 2) = {u,v,l} := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    exact ⟨all j,by rintro (rfl|rfl|rfl) <;> assumption⟩
  let z := a.pivot u-1
  have pay := c.good.funded (z := z) hu le_rfl
  have sum := (c.good.sole_mass sole).2
  rw [show 3 = 1+2 from rfl,c.good.sum_torque] at sum
  change (∑ j, if a.level j = 2 then a.torque j - a.x j else 0) = _ at sum
  have off : u ∉ ({v,l} : Finset (Fin N)) := by simp [ne,nu]
  rw [← sum_filter,eq,sum_insert off,sum_pair nv] at sum pay
  have torque : ∀ j, a.torque j ≤ a.load j * max (a.pivot j) z := by
    intro j
    rw [← c.good.pivot_mul]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (c.good.pos _).le
  have hf := (c.outer_near sole hu hl (by linarith)).1
  have le : a.p t l ≤ z := by
    dsimp [z]
    linarith [(c.good.edge t l hf).2.2.2.2,(c.good.pivot_strict u).1]
  have low : (a.torque l - a.x l) + z ≤ a.load l * max (a.pivot l) z := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) (c.good.pos _).le)
    obtain ⟨w,m⟩ := c.good.sole_feed sole hl
    rw [w,m]
    linarith [mul_le_mul_of_nonneg_left le (c.good.nn t l)]
  have ez : a.pivot u = z+1 := by dsimp [z]; ring
  linarith [torque u,torque v]

end BlockStack.Critical

namespace BlockStack.Critical

variable {N : ℕ} {a : Layout N} {i j u v l t : Fin N} {hN : 0 < N}

lemma solo_pair (c : Critical hN a i) (sole : ∀ j, a.level j = 3 ↔ j = t) :
    ∃ u v, (∀ j, a.level j = 2 ↔ j = u ∨ j = v) ∧ a.x v+1 ≤ a.x u := by
  obtain ⟨u,v,hu,hv,_,vu,more⟩ := c.right_pair
  refine ⟨u,v,?_,vu⟩
  intro l
  refine ⟨?_,by rintro (rfl|rfl) <;> assumption⟩
  intro hl
  by_contra ht
  have lv := more l hl (fun e => ht (Or.inl e)) (fun e => ht (Or.inr e))
  have all : ∀ j, a.level j = 2 → j = u ∨ j = v ∨ j = l := by
    intro j hj
    by_cases ju : j = u
    · exact Or.inl ju
    by_cases jv : j = v
    · exact Or.inr (Or.inl jv)
    have := more j hj ju jv
    exact Or.inr (Or.inr (c.one_outer sole hu hl hj (by linarith) (by linarith)))
  have cost := c.triple_cost sole hu hv hl vu lv all
  have pt := (c.outer_near sole hu hl (by linarith)).2.1
  obtain ⟨pos,lim⟩ := c.solo_high sole
  linarith [(c.good.pivot_strict u).1]

lemma solo_size (c : Critical hN a i) (sole : ∀ j, a.level j = 3 ↔ j = t) :
    a.stock 3 + 4 = N ∧ (a.load t:ℝ)+4=N ∧ 7 ≤ a.load t := by
  obtain ⟨u,v,row,vu⟩ := c.solo_pair sole
  have ne : u ≠ v := by intro e; subst v; linarith
  have bot := (c.two_data row (by linarith)).1
  have eq : (univ.filter fun i => a.level i = 2) = {u,v} := by
    ext j
    simp [row]
  have two : a.countRow 2 = 2 := by simp [Layout.countRow,eq,ne]
  have e := Layout.count_stock a 1
  have f := Layout.count_stock a 2
  rw [c.stock_one,bot,show 1+1 = (2:ℕ) from rfl] at e
  rw [two,show 2+1 = (3:ℕ) from rfl] at f
  have num : a.stock 3+4 = N := by omega
  rw [(c.good.sole_mass sole).1]
  refine ⟨num,by exact_mod_cast num,?_⟩
  exact_mod_cast (show 7 ≤ a.stock 3 by have := c.eleven; omega)

lemma solo_contact (c : Critical hN a i) (sole : ∀ j, a.level j = 3 ↔ j = t)
    (row : ∀ j, a.level j = 2 ↔ j = u ∨ j = v) : a.f t v ≠ 0 := by
  obtain ⟨j,hj,hf⟩ := c.pair_third row
  rwa [← (sole j).mp hj]

lemma solo_above (c : Critical hN a i) (sole : ∀ j, a.level j = 3 ↔ j = t)
    (row : ∀ j, a.level j = 2 ↔ j = u ∨ j = v) (vu : a.x v+1 ≤ a.x u) :
    a.x t-1/2 ≤ a.x v+1/2 ∧ a.x v+1/2 < a.pivot t := by
  obtain ⟨_,_,⟨p,_⟩,_,q⟩ := c.good.edge t v (c.solo_contact sole row)
  refine ⟨p.trans q,?_⟩
  by_contra hn
  have ne : u ≠ v := by intro e; subst v; linarith
  have pay := c.good.pair_cost ne row
  rw [(c.good.sole_mass sole).2] at pay
  linarith [(c.solo_high sole).2,(c.good.pivot_strict u).1]

end BlockStack.Critical

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j u v : Fin N} {z q : ℝ}

lemma Good.unused_share (h : a.Good) (nq : 0 ≤ q) (hq : q ≤ 1) (le : q ≤ z-a.pivot v) :
    q ≤ a.load v - a.capacity v z := by
  rcases nq.eq_or_lt with e|e
  · rw [← e]
    exact sub_nonneg.mpr (h.cap_le _ _)
  have miss : a.pivot v < z := by linarith
  have pos : 0 < z-(a.x v-1/2) := by linarith [(h.pivot_strict v).1]
  rw [capacity,if_pos miss]
  split
  next => rw [sub_zero]; exact hq.trans (h.load_one v)
  next inside =>
    rw [le_sub_comm,div_le_iff₀ pos]
    have f := mul_le_mul_of_nonneg_left (show z-(a.x v-1/2) ≤ 1 from by linarith) nq
    linarith [mul_le_mul_of_nonneg_left (h.load_one v) (sub_nonneg.mpr miss.le)]

lemma Good.slack_pair (h : a.Good) (row : ∀ j, a.level j = 2 ↔ j = u ∨ j = v)
    (wide : a.pivot v+1 < a.pivot u)
    (nq : 0 ≤ q) (hq : q ≤ 1) (le : q ≤ a.pivot u-1-a.pivot v)
    (ord : 0 < q → a.load v ≤ a.load u) :
    a.pivot u-1/2 + a.torque u + a.torque v ≤ -(3/2)*q := by
  have hu := (row u).mpr (Or.inl rfl)
  have hv := (row v).mpr (Or.inr rfl)
  have ne : u ≠ v := by intro e; subst v; linarith
  have eq : (univ.filter fun i => a.level i = 2) = {u,v} := by
    ext j
    simp [row]
  let z := a.pivot u-1
  obtain ⟨b,hb,hr⟩ := h.base_right (i := u) (by omega)
  rcases nq.eq_or_lt with e|e
  · have pay := h.joint hb hr
    rw [← sum_filter,eq,sum_pair ne] at pay
    linarith [h.pivot_two hr hu]
  have low : a.pivot v < z := by dsimp [z]; linarith
  have high : z ≤ a.pivot u := by dsimp [z]; linarith
  have l : z ≤ a.x b-1/2 := by dsimp [z]; linarith [h.pivot_two hr hu]
  have p := h.sharp hb hr l
  rw [effective,lever,← sum_filter,eq,sum_pair ne,← sum_filter,eq,sum_pair ne,
    h.cap_full high,max_eq_left (sub_nonneg.mpr high),max_eq_right (sub_nonpos.mpr low.le),
    mul_zero,add_zero] at p
  have eu : a.pivot u-z = 1 := by dsimp [z]; ring
  rw [eu,mul_one] at p
  have left : z ≤ -(1/2) := by
    by_contra hn
    have mul := mul_lt_mul_of_pos_left (lt_of_not_ge hn)
      (by linarith [h.pos u,h.cap_nn v z] : 0 < 1+(a.load u+a.capacity v z))
    linarith [h.cap_le v z,ord e]
  have extra := h.unused_share nq hq le
  have first := mul_le_mul_of_nonneg_right extra (by linarith : 0 ≤ -z)
  have second := mul_le_mul_of_nonneg_left left nq
  have third := mul_le_mul_of_nonneg_left (h.load_one v) (sub_nonneg.mpr low.le)
  rw [← h.pivot_mul,← h.pivot_mul]
  have ez : a.pivot u = z+1 := by linarith
  rw [ez]
  change q ≤ a.load v - a.capacity v z at extra
  have lg : q ≤ z-a.pivot v := le
  change (a.load v - a.capacity v z) * (-z) ≥ q * (-z) at first
  linarith

end BlockStack.Layout

namespace BlockStack.Slide

variable {m u v d p r l a q e : ℝ}

/-- The shift of the joint is e, and the decrease of the right support's
pressure relative to the joint is q. A half-harmonic step pays for the
remaining increase of the total moment. -/
lemma bill (hm : 7 ≤ m) (hu : 1 ≤ u) (hv : 1 ≤ v) (mass : u+v = m+2) (nq : 0 ≤ q)
    (tiny : u*q ≤ u/2-1/2) (move : m*e = u*q) :
    3*e-5/2*q ≤ 9/20 := by
  have cmp : 0 ≤ m+1-u := by linarith
  have first : q ≤ 1/2 := by
    by_contra ht
    linarith [mul_lt_mul_of_pos_left (lt_of_not_ge ht) (by linarith : 0 < u)]
  have second : (m+1)*q ≤ m/2 := by
    linarith [mul_nonneg cmp (sub_nonneg.mpr first)]
  have third : m*e ≤ (m+1)*q := by linarith [mul_nonneg cmp nq]
  have fourth : m*(3*e-5/2*q) ≤ (m/2+3)*q := by linarith
  have fifth : m/2+3 ≤ 9/10*(m+1) := by linarith
  apply le_of_mul_le_mul_left _ (by linarith : 0 < m)
  linarith [mul_le_mul_of_nonneg_right fifth nq]

structure Plan (m u v d p r l e q : ℝ) : Prop where
  right : 0 ≤ e
  cover : d+e ≤ p
  nonneg : 0 ≤ q
  upper : q ≤ 1
  bound : q ≤ r-1-l
  order : 0 < q → v ≤ u
  width : (1/2+m*(p-(d+e)))/u + (1/2)/v ≤ 1
  new : d+e+(1/2+m*(p-(d+e)))/u ≤ r+e-q
  cost : 3*e-5/2*q ≤ 9/20

lemma plan (hm : 7 ≤ m) (hu : 1 ≤ u) (hv : 1 ≤ v) (mass : u+v = m+2)
    (above : d ≤ p) (inside : m*(p-d) ≤ u-1)
    (right : d+(1/2+m*(p-d))/u ≤ r) (left : l ≤ d-(1/2)/v)
    (wide : l+1 < r) : ∃ e q, Plan m u v d p r l e q := by
  let A := (1/2+m*(p-d))/u
  let B := (1/2)/v
  let q := max (A+B-1) 0
  let e := u*q/m
  have mp : 0 < m := by linarith
  have up : 0 < u := by linarith
  have vp : 0 < v := by linarith
  have Aeq : u*A = 1/2+m*(p-d) := mul_div_cancel₀ _ up.ne'
  have Beq : v*B = 1/2 := mul_div_cancel₀ _ vp.ne'
  have Ble : B ≤ 1/2 := (div_le_iff₀ vp).mpr (by linarith)
  have nq : 0 ≤ q := le_max_right _ _
  have move : m*e = u*q := mul_div_cancel₀ _ mp.ne'
  have tiny : u*q ≤ u/2-1/2 := by
    dsimp only [q]
    rw [mul_max_of_nonneg _ _ up.le,mul_zero]
    exact max_le (by linarith [mul_le_mul_of_nonneg_left Ble up.le]) (by linarith)
  have less : q ≤ 1 := by
    apply le_of_mul_le_mul_left _ up
    linarith
  have no_pass : d+e ≤ p := by
    apply le_of_mul_le_mul_left _ mp
    have f : u*q ≤ m*(p-d) := by
      dsimp only [q]
      rw [mul_max_of_nonneg _ _ up.le,mul_zero]
      exact max_le (by linarith [mul_le_mul_of_nonneg_left Ble up.le])
        (mul_nonneg mp.le (sub_nonneg.mpr above))
    linarith
  change d + A ≤ r at right
  change l ≤ d-B at left
  have next : (1/2+m*(p-(d+e)))/u = A-q := by
    apply (div_eq_iff up.ne').mpr
    linarith
  have pos : 0 < q → v ≤ u := by
    intro ht
    by_contra h
    have z : u*B ≤ 1/2 := by
      have bp : 0 ≤ B := div_nonneg (by norm_num) vp.le
      linarith [mul_le_mul_of_nonneg_right (lt_of_not_ge h).le bp]
    have neg : A+B-1 ≤ 0 := by
      apply le_of_mul_le_mul_left _ up
      linarith
    exact ht.not_ge (max_le neg le_rfl)
  refine ⟨e,q,div_nonneg (mul_nonneg up.le nq) mp.le,no_pass,nq,less,?_,pos,?_,?_,
    bill hm hu hv mass nq tiny move⟩
  · exact max_le (by linarith) (by linarith)
  · rw [next]
    change A-q + B ≤ 1
    have le : A+B-1 ≤ q := le_max_left _ _
    linarith
  rw [next]
  linarith

end BlockStack.Slide

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {t : Fin N} {s f g : ℝ}

lemma Floating.solo_share (h : a.Floating) (row : ∀ j, a.level j = 1 ↔ j = t)
    (nf : 0 ≤ f) (ng : 0 ≤ g) (mass : f+g = a.load t)
    (pos : a.x t-1/2 ≤ s) (pr : s ≤ a.pivot t)
    (contact : a.load t*(a.pivot t-s) ≤ f*(a.x t+1/2-s)) :
    a.Shares s (fun j => if j=t then f else 0) := by
  have above := (h.interior t).2
  have right : s ≤ a.x t+1/2 := pr.trans above.le
  have near : a.x t+1/2 ≤ s+1 := by linarith
  have shift := mul_nonneg (h.positive t).le (sub_nonneg.mpr pr)
  constructor
  · intro j
    by_cases eq : j = t
    · subst j
      simp only [plusMoment,due,row,if_true,max_eq_left (sub_nonneg.mpr pr)]
      refine ⟨nf,?_,?_,?_,?_⟩ <;> linarith [mul_le_mul_of_nonneg_left pos nf,
        mul_le_mul_of_nonneg_left near nf]
    simp only [plusMoment,due,row,if_neg eq,zero_mul,add_zero]
    exact Fits.zero _ _
  intro j
  by_cases eq : j = t
  · subst j
    simp only [minusMoment,leftShare,due,row,if_true,max_eq_right (sub_nonpos.mpr pr),
      mul_zero,sub_zero,show a.load t-f = g from by linarith]
    refine ⟨ng,?_,?_,?_,?_⟩ <;> linarith [mul_le_mul_of_nonneg_left pos ng,
      mul_le_mul_of_nonneg_left right ng]
  simp only [minusMoment,leftShare,due,row,if_neg eq,zero_mul,sub_zero]
  exact Fits.zero _ _

lemma Floating.solo_pivots (h : a.Floating) (row : ∀ j, a.level j = 1 ↔ j = t)
    (nf : 0 ≤ f) (ng : 0 ≤ g) (mass : f+g = a.load t)
    (pos : a.x t-1/2 ≤ s) (pr : s ≤ a.pivot t)
    (contact : a.load t*(a.pivot t-s) ≤ f*(a.x t+1/2-s)) :
    ∃ d, a.Shares s d ∧ a.east s d = s+(1/2+a.load t*(a.pivot t-s))/(1+f) ∧
      a.west s d = s-(1/2)/(1+g) := by
  let d := fun j => if j=t then f else 0
  have sh : a.Shares s d := h.solo_share row nf ng mass pos pr contact
  have w : ∀ j, a.leftShare d j = if j=t then g else 0 := by
    intro j
    simp only [leftShare,due,d,row]
    split
    next hj => subst j; linarith
    simp
  have em : eastMass d = 1+f := by simp [eastMass,d]
  have wm : a.westMass d = 1+g := by simp [westMass,w]
  have R : ∀ j, a.plusMoment s d j =
      if j=t then f*s+a.load t*(a.pivot t-s) else 0 := by
    intro j
    by_cases e : j = t
    · subst j; simp [plusMoment,due,d,row,max_eq_left (sub_nonneg.mpr pr)]
    simp [plusMoment,due,d,row,e]
  have L : ∀ j, a.minusMoment s d j = if j=t then g*s else 0 := by
    intro j
    by_cases e : j = t
    · subst j; simp [minusMoment,w,due,row,max_eq_right (sub_nonpos.mpr pr)]
    simp [minusMoment,w,due,row,e]
  refine ⟨d,sh,?_,?_⟩
  · have u := sh.em
    simp only [R,sum_ite_eq',mem_univ,if_true,em] at u
    apply mul_left_cancel₀ (by linarith : 1+f ≠ 0)
    rw [u,mul_add,mul_div_cancel₀ _ (by linarith : 1+f ≠ 0)]
    ring
  have v := sh.wm
  simp only [L,sum_ite_eq',mem_univ,if_true,wm] at v
  apply mul_left_cancel₀ (by linarith : 1+g ≠ 0)
  rw [v,mul_sub,mul_div_cancel₀ _ (by linarith : 1+g ≠ 0)]
  ring

end BlockStack.Layout

namespace BlockStack

lemma final_step (m : ℕ) (hm : 7 ≤ m) :
    (9/20 : ℝ) ≤ (3+(m:ℝ))*(credit (m+4) - credit (3+m)) := by
  rw [credit_succ,show 3+m = m+3 by omega,add_sub_cancel_left]
  push_cast
  have pos : 0 < (m:ℝ)+3+1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [← mul_div_assoc,le_div_iff₀ pos]
  have ge : (7:ℝ) ≤ m := by exact_mod_cast hm
  linarith

namespace Critical
variable {N : ℕ} {a : Layout N} {i t : Fin N} {s f g : ℝ} {hN : 0 < N}

lemma solo_cut (c : Critical hN a i) (sole : ∀ j, a.level j = 3 ↔ j = t)
    (nf : 0 ≤ f) (ng : 0 ≤ g) (mass : f+g = a.load t)
    (pos : a.x t-1/2 ≤ s) (pr : s ≤ a.pivot t)
    (contact : a.load t*(a.pivot t-s) ≤ f*(a.x t+1/2-s))
    (span : (1/2+a.load t*(a.pivot t-s))/(1+f) + (1/2)/(1+g) ≤ 1) :
    9/20 < 2*s+(s+(1/2+a.load t*(a.pivot t-s))/(1+f)-1/2) + a.load t*a.pivot t := by
  by_contra ht
  let S := univ.filter (fun j => 2 < a.level j)
  let b := a.tail S 2
  have level := (sole t).mpr rfl
  have mem : t ∈ S := mem_filter.mpr ⟨mem_univ _,by omega⟩
  let j := S.equivFin ⟨t,mem⟩
  have same : (S.equivFin.symm j).val = t := by simp [j]
  have row : ∀ l, b.level l = 1 ↔ l = j := by
    intro l
    change a.level (S.equivFin.symm l).val-2 = 1 ↔ _
    constructor
    · intro he
      apply S.equivFin.symm.injective
      apply Subtype.ext
      rw [same]
      exact (sole _).mp (by omega)
    intro he
    subst l
    rw [same,level]
  have hb : b.Floating := ((c.good.full_slice 2).cut_data c.good).1
  have data : b.load j = a.load t ∧ b.pivot j = a.pivot t := by
    have e := ((c.good.full_slice 2).cut_data c.good).2 j
    change b.load j = a.load (S.equivFin.symm j).val ∧ b.pivot j = a.pivot (S.equivFin.symm j).val at e
    rwa [same] at e
  have x : b.x j = a.x t := by simp [b,Layout.tail,Layout.cut,same]
  obtain ⟨d,sh,r,l⟩ := hb.solo_pivots (s := s) row nf ng (by rwa [data.1])
    (by rwa [x]) (by rwa [data.2]) (by rwa [data.1,data.2,x])
  rw [data.1,data.2] at r
  have valid : b.east s d - b.west s d ≤ 1 := by linarith
  have size : S.card + 4 = N := (c.solo_size sole).1
  have pay : (9/20:ℝ) ≤ (3+(S.card:ℝ))*(credit N-credit (3+S.card)) := by
    have h := final_step S.card (by have := c.eleven; omega)
    rwa [size] at h
  have sum : (∑ l, if b.level l = 1 then b.torque l else 0) = a.load t * a.pivot t := by
    simp [row,← hb.pivot_mul,data.1,data.2]
  have budget : 2*s + (b.east s d-1/2) + (∑ l, if b.level l = 1 then b.torque l else 0) ≤
      (3+(S.card:ℝ))*(credit N-credit (3+S.card)) := by
    rw [sum,r]
    exact (le_of_not_gt ht).trans pay
  have im : i ∈ S := mem_filter.mpr ⟨mem_univ _,by have := c.tall; omega⟩
  have win := (c.good.full_slice 2).use_pair c.good hN im (show 3+S.card ≤ N by omega)
    sh valid budget
  apply c.lost
  apply win.mono
  change a.x i ≤ a.x i - (credit N-credit (3+S.card)) + (credit N-credit (3+S.card))
  linarith

end Critical
end BlockStack

namespace BlockStack.Critical

variable {N : ℕ} {a : Layout N} {i t u v : Fin N} {hN : 0 < N} {s : ℝ}

lemma solo_shift (c : Critical hN a i) (sole : ∀ j, a.level j = 3 ↔ j = t)
    (row : ∀ j, a.level j = 2 ↔ j = u ∨ j = v)
    (vu : a.x v+1 ≤ a.x u) (edge : s = a.x v+1/2) :
    ∃ e q, Slide.Plan (a.load t) (a.load u) (a.load v) s (a.pivot t)
      (a.pivot u) (a.pivot v) e q ∧
      a.load t*(a.pivot t-(s+e)) ≤ a.f t u*(a.x t+1/2-(s+e)) := by
  obtain ⟨_,m,hm⟩ := c.solo_size sole
  obtain ⟨_,load,wide⟩ := c.two_data row (by linarith)
  have hu := (row u).mpr (Or.inl rfl)
  have hv := (row v).mpr (Or.inr rfl)
  have ht := (sole t).mpr rfl
  have ne : u ≠ v := by intro e; subst v; linarith
  have fu := c.solo_contact sole (show ∀ j, a.level j = 2 ↔ j = v ∨ j = u from
    fun j => (row j).trans or_comm)
  have fv := c.solo_contact sole row
  obtain ⟨nu,mu⟩ := c.good.sole_feed sole hu
  obtain ⟨nv,mv⟩ := c.good.sole_feed sole hv
  obtain ⟨lt,pr⟩ := c.solo_above sole row vu
  have p := (c.good.edge t u fu).2.2.1.2
  have b := (c.good.edge t v fv).2.2.2.2
  have l : a.f t v*(a.p t v-s) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (c.good.nn t v) (by linarith)
  have main : a.load t*(a.pivot t-s) ≤ a.f t u*(a.p t u-s) := by
    have eq : (univ.filter fun j => a.level j = 2) = {u,v} := by ext j; simp [row]
    have sum := c.good.relative (i := t) (by omega) s
    have filter : (∑ j, if a.level j = 2 then a.f t j*(a.p t j-s) else 0) =
        ∑ j, a.f t j*(a.p t j-s) := by
      apply sum_congr rfl
      intro j _
      split
      · rfl
      next he =>
        have nz : a.f t j = 0 := by
          by_contra hn
          have := (c.good.edge t j hn).2.1
          omega
        simp [nz]
    rw [← sum_filter,eq,sum_pair ne,sum] at filter
    linarith
  have turn := main.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right p s) (c.good.nn t u))
  have ineq : a.load t*(a.pivot t-s) ≤ a.load u-1 := by
    linarith [mul_le_mul_of_nonneg_left (show a.x t+1/2-s ≤ 1 from by linarith)
      (c.good.nn t u)]
  have right : s+(1/2+a.load t*(a.pivot t-s))/a.load u ≤ a.pivot u := by
    rw [← le_sub_iff_add_le',div_le_iff₀ (c.good.pos u)]
    linarith [c.good.pivot_mul u,congrArg (fun w : ℝ => w*s) nu]
  have left : a.pivot v ≤ s-(1/2)/a.load v := by
    rw [le_sub_comm,div_le_iff₀ (c.good.pos v)]
    linarith [c.good.pivot_mul v,congrArg (fun w : ℝ => w*s) nv]
  obtain ⟨e,q,plan⟩ := Slide.plan hm (c.good.load_one u) (c.good.load_one v)
    (by linarith) (by linarith : s ≤ a.pivot t) ineq right left wide
  refine ⟨e,q,plan,?_⟩
  have mass : a.f t u ≤ a.load t := c.good.load_part (by omega) _
  linarith [mul_le_mul_of_nonneg_right mass plan.right]

end BlockStack.Critical

namespace BlockStack.Critical

variable {N : ℕ} {a : Layout N} {i t : Fin N} {hN : 0 < N}

/-- If there is a single third-row block, slide the joint of its two
supports to the right, retaining the relative loads and moving both
contact resultants inward. The old unused moment plus the gain from
placing one block underneath pay for the displacement. -/
lemma no_solo (c : Critical hN a i) (sole : ∀ j, a.level j = 3 ↔ j = t) : False := by
  obtain ⟨u,v,row,vu⟩ := c.solo_pair sole
  obtain ⟨_,load,wide⟩ := c.two_data row (by linarith)
  have ne : u ≠ v := by intro e; subst v; linarith
  have hu := (row u).mpr (Or.inl rfl)
  have hv := (row v).mpr (Or.inr rfl)
  let s := a.x v+1/2
  obtain ⟨e,q,plan,link⟩ := c.solo_shift sole row vu (show s = a.x v+1/2 from rfl)
  have nu := (c.good.sole_feed sole hu).1
  have nv := (c.good.sole_feed sole hv).1
  have mass : a.f t u + a.f t v = a.load t := by linarith [(c.solo_size sole).2.1]
  have lt : a.x t-1/2 ≤ s+e := le_trans (c.solo_above sole row vu).1 (le_add_of_nonneg_right plan.right)
  have lim := c.solo_cut sole (c.good.nn t u) (c.good.nn t v) mass lt plan.cover link
    (by rw [← nu,← nv]; exact plan.width)
  rw [← nu] at lim
  have pay := c.good.slack_pair row wide plan.nonneg plan.upper plan.bound plan.order
  have eq : (univ.filter fun i => a.level i = 2) = {u,v} := by ext j; simp [row]
  have mom := (c.good.sole_mass sole).2
  rw [show 3 = 1+2 from rfl,c.good.sum_torque] at mom
  change (∑ j, if a.level j = 2 then a.torque j - a.x j else 0) = _ at mom
  rw [← sum_filter,eq,sum_pair ne] at mom
  have height : 2*s ≤ a.x u+a.x v := by dsimp [s]; linarith
  linarith [plan.new,plan.cost]

lemma third_count (c : Critical hN a i) : 2 ≤ a.countRow 3 := by
  obtain ⟨t,ht⟩ := c.good.level_range i 2 (by have := c.tall; omega)
  have other : ∃ j, a.level j = 3 ∧ j ≠ t := by
    by_contra hn
    apply c.no_solo (t := t)
    intro j
    exact ⟨fun hj => by by_contra ne; exact hn ⟨j,hj,ne⟩,
      fun e => e.symm ▸ ht⟩
  obtain ⟨j,hj,ne⟩ := other
  have sub : ({j,t} : Finset (Fin N)) ⊆ univ.filter (fun k => a.level k = 3) := by
    simp [insert_subset_iff,hj,ht]
  simpa [Layout.countRow,ne] using card_le_card sub

lemma third_distinct (c : Critical hN a i) :
    ∃ j t, a.level j = 3 ∧ a.level t = 3 ∧ j ≠ t := by
  obtain ⟨j,hj,t,ht,ne⟩ := Finset.one_lt_card.mp c.third_count
  exact ⟨j,t,(mem_filter.mp hj).2,(mem_filter.mp ht).2,ne⟩

end BlockStack.Critical

namespace BlockStack.Bracket

variable {m v r K E F c : ℝ}

/-- The two inequalities from the footprint of the left block and the
moment balance of the rightmost base, with untransmitted load charged E. -/
structure Account (m v r K E F : ℝ) : Prop where
  mass : 2 ≤ m
  west : 1 ≤ v
  loss : 0 ≤ E
  fee : 1/2 ≤ v*K
  price : v+1/2 ≤ (m+3)*r+E
  bill : F ≤ 2-2*r-K-E

namespace Account

lemma charge (h : Account m v r K E F) :
    2*v+1+(m+3)/(2*v) ≤ (m+3)*(2-F) := by
  have pm : 0 < m+3 := by linarith [h.mass]
  have pv : 0 < 2*v := by linarith [h.west]
  have a : (m+3)/(2*v) ≤ (m+3)*K := by
    rw [div_le_iff₀ pv]
    linarith [mul_le_mul_of_nonneg_left h.fee pm.le]
  linarith [h.price,mul_le_mul_of_nonneg_left h.bill pm.le,
    mul_nonneg (show 0 ≤ m+1 by linarith [h.mass]) h.loss]

lemma root_bound (h : Account m v r K E F) (sq : c^2 ≤ 4*(m+3)) :
    c + 1 ≤ (m+3)*(2-F) := by
  have vp : 0 < 2*v := by linarith [h.west]
  have aux : c-2*v ≤ (m+3)/(2*v) := by
    rw [le_div_iff₀ vp]
    linarith [sq_nonneg (4*v-c)]
  linarith [h.charge]

lemma five (h : Account m v r K E F) : (m+4)*F ≤ 2*(m+1) := by
  have ge := h.mass
  have hp : 0 < m+4 := by linarith
  have sq : ((5*m+14)/(m+4))^2 ≤ 4*(m+3) := by
    rw [div_pow,div_le_iff₀ (sq_pos_of_pos hp)]
    have t : 0 ≤ m-2 := by linarith
    linarith [sq_nonneg (m-2),pow_nonneg t 3]
  have bound := h.root_bound sq
  rw [← le_sub_iff_add_le,div_le_iff₀ hp] at bound
  apply le_of_mul_le_mul_left _ (by linarith : 0 < m+3)
  linarith

lemma eight (h : Account m v r K E F) (hm : 7 ≤ m) : (m+4)*F ≤ 2*(m+4)-8 := by
  have hp : 0 < m+4 := by linarith
  have sq : ((7*m+20)/(m+4))^2 ≤ 4*(m+3) := by
    rw [div_pow,div_le_iff₀ (sq_pos_of_pos hp)]
    have t : 0 ≤ m-7 := by linarith
    linarith [sq_nonneg (m-7),pow_nonneg t 3]
  have bound := h.root_bound sq
  rw [← le_sub_iff_add_le,div_le_iff₀ hp] at bound
  apply le_of_mul_le_mul_left _ (by linarith : 0 < m+3)
  linarith

lemma linear (h : Account m v r K E F) (hm : 7 ≤ m) (small : m ≤ 15) :
    (10*(m+3))*F ≤ 18*m+1 := by
  have sq : (m/5+49/10)^2 ≤ 4*(m+3) := by
    linarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr small)]
  linarith [h.root_bound sq]

end Account
end BlockStack.Bracket

namespace BlockStack.Bracket

variable {m v r K E F t R : ℝ}

structure Tight (m v r K E F t : ℝ) : Prop extends Account m v r K E F where
  many : 7 ≤ m
  edge : 0 ≤ r
  middle : t-r ≤ K
  costly : 3/2*(m+1) < (m+3)*F
  failed : 5/2 < F+2*t+(F+1/2)/(m+1)

namespace Tight

lemma sum (h : Tight m v r K E F t) : F+t+r+E ≤ 2 := by
  linarith [h.middle,h.bill]

lemma extra (h : Tight m v r K E F t) : 3/2 ≤ F+2*r+2*E := by
  have pm : 0 < m+3 := by linarith [h.many]
  apply le_of_mul_le_mul_left _ pm
  linarith [h.costly,h.west,h.price,mul_le_mul_of_nonneg_right
    (by linarith [h.many] : 1 ≤ m+3) h.loss]

lemma far (h : Tight m v r K E F t) : 5/2*(m+1) < (F+2*t)*(m+1)+F+1/2 := by
  have q := h.failed
  rw [← sub_lt_iff_lt_add',lt_div_iff₀ (by linarith [h.many] : 0 < m+1)] at q
  linarith

lemma cap (h : Tight m v r K E F t) : F ≤ 3/2 := by
  have hm := h.many
  have e : 2*r+2*E ≤ 4-2*F-2*t := by linarith [h.sum]
  have low : 3 ≤ (m+3)*(2*r+2*E) := by
    linarith [h.west,h.price,mul_le_mul_of_nonneg_right (by linarith : 1 ≤ m+3) h.loss]
  have charge : 2 ≤ (m+1)*(2*r+2*E) := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < m+3)
    linarith [mul_le_mul_of_nonneg_left low (by linarith : 0 ≤ m+1)]
  have turn := mul_le_mul_of_nonneg_right e (by linarith : 0 ≤ m+1)
  apply le_of_mul_le_mul_left _ (by linarith : 0 < m)
  linarith [h.far]

lemma shift (h : Tight m v r K E F t) (turn : m*R = F+1-t) :
    1/4 ≤ t-R := by
  have main := h.toAccount.eight h.many
  apply le_of_mul_le_mul_left _ (by linarith [h.many] : 0 < m)
  linarith [h.far]

lemma poly (h : Tight m v r K E F t) :
    (15*m^3+60*m^2+45*m-20)*F ≤ 27*m^3+30*m^2-7*m := by
  have ge := h.many
  have pos : 0 ≤ 15*m^3+60*m^2+45*m-20 := by
    linarith [sq_nonneg m,pow_nonneg (by linarith : 0 ≤ m) 3]
  rcases le_total m 15 with small|large
  · have u : 0 ≤ m-7 := by linarith
    have bill := mul_le_mul_of_nonneg_left (h.toAccount.linear ge small) pos
    apply le_of_mul_le_mul_left _ (by linarith : 0 < 10*(m+3))
    linarith [sq_nonneg (m-7),pow_nonneg u 3]
  have u : 0 ≤ m-15 := by linarith
  linarith [mul_le_mul_of_nonneg_left h.cap pos,sq_nonneg (m-15),pow_nonneg u 3]

set_option maxHeartbeats 600000 in
lemma delivery (h : Tight m v r K E F t) (turn : m*R = F+1-t) :
    F-1-t+2*((F+1-2*t)/(m-1))+R ≤ 9/20 := by
  have ge := h.many
  have hp : 0 < m := by linarith
  have hm : 0 < m-1 := by linarith
  have qp : 0 < m+1 := by linarith
  have pos : 0 ≤ m^2+4*m-1 := by linarith [sq_nonneg m]
  have a := mul_le_mul_of_nonneg_left h.far.le pos
  have b := congrArg (fun y : ℝ => y*(m-1)*(m+1)) turn
  rw [← mul_div_assoc]
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos hp hm) qp)
  have cut : (m-1)*(2*(F+1-2*t)/(m-1))=2*(F+1-2*t) :=
    mul_div_cancel₀ _ hm.ne'
  have d := congrArg (fun y : ℝ => y*m*(m+1)) cut
  linarith only [h.poly,a,b,d]

end Tight
end BlockStack.Bracket

namespace BlockStack.Bracket.Tight

variable {m v r K E F t R w p k : ℝ}

lemma corner (h : Tight m v r K E F t) (turn : m*R = F+1-t)
    (low : k ≤ r-1+K) :
    F+2*(t-1)-t+R ≤ 9/20 ∧ F+2*k-t+R ≤ 9/20 := by
  have shift := h.shift turn
  have high : R ≤ 9/20 := by
    by_contra ht
    have := mul_le_mul_of_nonneg_right h.many (by linarith : 0 ≤ R)
    linarith [h.cap]
  constructor
  · linarith [h.sum,h.edge,h.loss]
  linarith [h.extra,h.bill]

lemma support_cost (h : Tight m v r K E F t) (turn : m*R = F+1-t)
    (mass : 1 ≤ w) (cap : w ≤ m-1)
    (mom : w*(t-p) = (m+1)*t-F-1/2) :
    F+2*(p-1/2+(1/2)/w)-t+R ≤ 9/20 := by
  have wp : 0 < w := by linarith
  have pm : 0 < m-1 := by linarith [h.many]
  have sep : 0 ≤ w*(t-p)-1/2 := by
    linarith [mul_le_mul_of_nonneg_left (h.shift turn)
      (by linarith [h.many] : 0 ≤ m)]
  have comp : p+(1/2)/w ≤ (F+1-2*t)/(m-1) := by
    rw [le_div_iff₀ pm]
    apply le_of_mul_le_mul_left _ wp
    have aux := congrArg (fun z : ℝ => z*(m-1)) (mul_div_cancel₀ (1/2) wp.ne')
    linarith only [aux,mul_nonneg (sub_nonneg.mpr cap) sep,congrArg (fun z : ℝ => z*w) mom]
  linarith [h.delivery turn]

/-- At the joint s, divert one unit of the left block's weight down the
left side. Its original resultant p and both contact intervals are retained. -/
lemma seam (h : Tight m v r K E F t) (turn : m*R = F+1-t)
    (mass : 1 ≤ w) (cap : w ≤ m-1)
    (mom : w*(t-p) = (m+1)*t-F-1/2) (height : t-1 ≤ p)
    (left : k ≤ p) (low : k ≤ r-1+K) (inside : 1/2 ≤ w*(k+1-p)) :
    ∃ s, t-1 ≤ s ∧ k ≤ s ∧ s ≤ p ∧ R-s ≤ 3/4 ∧
      w*(p-s) ≤ (w-1)*(k+1-s) ∧ F+2*s-t+R ≤ 9/20 := by
  let s := max (max (t-1) k) (p-1/2+(1/2)/w)
  have wp : 0 < w := by linarith
  have lower : t-1 ≤ s := (le_max_left _ _).trans (le_max_left _ _)
  have near : k ≤ s := (le_max_right _ _).trans (le_max_left _ _)
  have le : p-1/2+(1/2)/w ≤ s := le_max_right _ _
  have half : (1/2)/w ≤ 1/2 := (div_le_iff₀ wp).mpr (by linarith)
  have eq := mul_div_cancel₀ (1/2) wp.ne'
  have aux : (1/2)/w ≤ k+1-p := (div_le_iff₀ wp).mpr (by linarith)
  have lo : 1/2-(1/2)/w ≤ (w-1)*(k+1-p) := by
    linarith [mul_le_mul_of_nonneg_left aux (sub_nonneg.mpr mass)]
  refine ⟨s,lower,near,max_le (max_le height left) (by linarith),
    by linarith [h.shift turn],by linarith,?_⟩
  have a := h.corner turn low
  have b := h.support_cost turn mass cap mom
  dsimp only [s]
  rcases max_choice (max (t-1) k) (p-1/2+(1/2)/w) with e|e
  · rw [e]
    rcases max_choice (t-1) k with q|q <;> rw [q] <;> linarith [a.1,a.2]
  rwa [e]

end BlockStack.Bracket.Tight

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {t : ℝ}

/-- Gather all the bottom reactions on a horizontal plank ending at t. -/
lemma Floating.gather (h : a.Floating)
    (span : ∀ j, a.level j = 1 → a.pivot j ∈ Set.Icc (t-1) t)
    (i : Fin N) :
    ∃ (d : Layout (1+N)) (q j : Fin (1+N)), d.Floating ∧
      (∀ k, d.level k = 1 ↔ k = q) ∧ d.x j = a.x i ∧ d.x q = t-1/2 ∧
      d.load q = (N:ℝ)+1 ∧ d.torque q = t-1/2 + ∑ l, if a.level l = 1 then a.torque l else 0 := by
  let z := t-1
  let b := column 1 (z+1/2)
  let g := fun (i : Fin N) (_ : Fin 1) => if a.level i = 1 then a.load i else 0
  let p := fun (i : Fin N) (_ : Fin 1) => a.pivot i
  have e : b.Support a 1 g p := by
    constructor
    · decide
    · intro i; simp [b,column]
    · intro i; simp [b,column]
    · intro i j ne
      exact (ne (Subsingleton.elim _ _)).elim
    · intro i j; simp [b,column]
    · intro i j hn
      have ei : i = 0 := Subsingleton.elim _ _
      have ej : j = 0 := Subsingleton.elim _ _
      simp [b,column,ei,ej] at hn
    · intro i he
      simp only [b,column] at he
      omega
    · intro i he
      simp only [b,column] at he
      omega
    · intro i j
      dsimp only [g]
      split
      · exact (h.positive _).le
      exact le_rfl
    · intro i j hn
      have hi : a.level i = 1 := by by_contra ht; simp [g,ht] at hn
      have ej : j = 0 := Subsingleton.elim _ _
      have it := h.interior i
      have ht := span i hi
      refine ⟨hi,by simp [b,column,ej],⟨it.1.le,it.2.le⟩,?_⟩
      simp [p,b,column,ej,Set.mem_Icc]
      constructor <;> linarith [ht.1,ht.2]
    · intro i he; simp [g,he]
    intro i he; simp [g,p,he,h.pivot_mul]
  let q : Fin (1+N) := Fin.castAdd N 0
  let d := b.join a 1 g p
  refine ⟨d,q,Fin.natAdd 1 i,e.floating h,?_,by simp [d,join],?_,?_,?_⟩
  · intro l
    refine Fin.addCases (fun k => ?_) (fun k => ?_) l
    · have ek : k = 0 := Subsingleton.elim _ _
      simp [d,join,q,b,column,ek]
    have n : Fin.natAdd 1 k ≠ q := by
      intro hx
      have hh := congrArg Fin.val hx
      simp [q] at hh
    simp [d,join,n,(h.full k).ne']
  · simp [d,join,q,b,column,z]
    ring
  · have lim : ∀ l, a.level l = 1 → a.torque l ≤ a.load l*t := by
      intro l hl
      rw [← h.pivot_mul]
      exact mul_le_mul_of_nonneg_left (span l hl).2 (h.positive _).le
    have count : (univ.filter fun l => 0 < a.level l) = univ :=
      filter_true_of_mem (fun l _ => h.full l)
    have sum := (h.at_table lim).mass_at 0
    change (∑ l, g l 0) = ((univ.filter fun l => 0 < a.level l).card : ℝ) at sum
    change (b.join a 1 g p).load (Fin.castAdd N 0) = _
    rw [(join_low b a 1 g p 0).1,sum,count]
    simp [b,column,load,add_comm]
  change (b.join a 1 g p).torque (Fin.castAdd N 0) = _
  rw [(join_low b a 1 g p 0).2]
  simp [b,column,torque,g,p,ite_mul,h.pivot_mul,z]
  ring

end BlockStack.Layout

namespace BlockStack.Layout

variable {N M : ℕ} {a : Layout M} {q : Fin M} {t F m : ℝ}

lemma Floating.use_one (h : a.Floating) (hN : 0 < N) (small : M ≤ N) (i : Fin M)
    (sole : ∀ j, a.level j = 1 ↔ j = q)
    (bill : a.torque q ≤ a.load q*(credit N-credit M)) :
    Wins hN (a.x i) := by
  let c := credit N-credit M
  have lim : ∀ j, a.level j = 1 → a.torque j ≤ a.load j*c := by
    intro j hj
    rw [(sole j).mp hj]
    exact bill
  have root : ∃! j, a.level j = 1 := ⟨q,(sole q).mpr rfl,fun j => (sole j).mp⟩
  exact (h.extend hN small root lim i).mono (by dsimp only [c]; linarith)

/-- Put two blocks below the plank and a single base under those two.
One unit is carried at the joint. The joint is as far left as the plank
and the span of the two new resultants allow. -/
lemma Floating.use_three (h : a.Floating) (hN : 0 < N) (small : 3+M ≤ N) (i : Fin M)
    (sole : ∀ j, a.level j = 1 ↔ j = q)
    (amt : a.load q = m+1) (hm : 2 ≤ m)
    (endpt : a.x q = t-1/2) (turn : a.torque q = F)
    (clear : F+1 ≤ (m+1)*t)
    (bill : (m+4)*F ≤ 2*(m+4)-8)
    (lim : F+2*t+(F+1/2)/(m+1) ≤ 5/2) :
    Wins hN (a.x i) := by
  let R := (F+1/2)/(m+1)
  let s := max (t-1) (R-3/4)
  have pm : 0 < m+1 := by linarith
  have eq : (m+1)*R = F+1/2 := mul_div_cancel₀ _ pm.ne'
  have mom : (m+1)*a.pivot q = F := by rw [← amt,h.pivot_mul,turn]
  have low : t-1 ≤ s := le_max_left _ _
  have near : R-3/4 ≤ s := le_max_right _ _
  have bound : s ≤ a.pivot q := by
    apply max_le
    · linarith [(h.interior q).1]
    apply le_of_mul_le_mul_left _ pm
    linarith
  have contact : a.load q*(a.pivot q-s) ≤ m*(a.x q+1/2-s) := by
    rw [amt,endpt]
    linarith
  obtain ⟨d,sh,e,w⟩ := h.solo_pivots sole (by linarith : 0 ≤ m) (zero_le_one' ℝ)
    amt.symm (by linarith : a.x q-1/2 ≤ s) bound contact
  have re : a.east s d = R := by
    rw [e,amt,add_comm 1 m]
    have line : (1/2+(m+1)*(a.pivot q-s))/(m+1) = R-s :=
      (div_eq_iff pm.ne').mpr (by linarith)
    rw [line]
    ring
  have width : a.east s d - a.west s d ≤ 1 := by rw [re,w]; linarith
  have cost : 2*s+(a.east s d-1/2) + (∑ j, if a.level j = 1 then a.torque j else 0)
      ≤ (3+(M:ℝ))*0 := by
    have rb : 3*R+F ≤ 2 := by
      apply le_of_mul_le_mul_left _ pm
      linarith
    change F+2*t+R ≤ 5/2 at lim
    simp only [sole,sum_ite_eq',mem_univ,if_true,re,turn,mul_zero]
    rcases max_choice (t-1) (R-3/4) with e|e <;> dsimp only [s] <;> rw [e] <;> linarith
  exact (sh.price h width hN small i 0 cost).mono (by linarith [credit_mono small])

end BlockStack.Layout

namespace BlockStack

lemma credit_four (m : ℕ) :
    2/((m:ℝ)+4) ≤ credit (m+5)-credit (m+1) := by
  have h := credit_three (m+1)
  rw [credit_succ (m+4)]
  push_cast at h ⊢
  have aux : 2/((m:ℝ)+4) ≤ (3/2)/((m:ℝ)+1+2)+(1/2)/((m:ℝ)+4+1) := by
    have := Nat.cast_nonneg (α := ℝ) m
    field_simp
    linarith
  linarith

namespace Layout

variable {N : ℕ}

noncomputable def fee (a : Layout N) (k : ℕ) (t : ℝ) : ℝ :=
  t - 1/2 + ∑ j, if a.level j = k then a.torque j else 0

def Within (a : Layout N) (k : ℕ) (t : ℝ) : Prop :=
  ∀ j, a.level j = k → a.pivot j ∈ Set.Icc (t-1) t

end Layout

namespace Critical
variable {N : ℕ} {a : Layout N} {i : Fin N} {t v r K E : ℝ} {hN : 0 < N}

/-- A one-block support for an entire upper part of the assembly.
The new pressure test has two terms, one from harmonic extension and
one from splitting the plank's load onto another pair. -/
lemma plank (c : Critical hN a i) (span : a.Within 3 t) :
    ((a.stock 3:ℝ)+1)*(credit N-credit (a.stock 3+1)) < a.fee 3 t ∧
    (2 ≤ (a.stock 3:ℝ) →
      a.fee 3 t+1 ≤ ((a.stock 3:ℝ)+1)*t →
      ((a.stock 3:ℝ)+4)*a.fee 3 t ≤ 2*((a.stock 3:ℝ)+4)-8 →
      5/2 < a.fee 3 t+2*t+(a.fee 3 t+1/2)/((a.stock 3:ℝ)+1)) := by
  let S := univ.filter (fun j => 2 < a.level j)
  let b := a.tail S 2
  have hb : b.Floating := ((c.good.full_slice 2).cut_data c.good).1
  have live : 2 < a.level i := by have := c.tall; omega
  have im : i ∈ S := mem_filter.mpr ⟨mem_univ _,live⟩
  let j := S.equivFin ⟨i,im⟩
  have xj : b.x j = a.x i := by simp [b,Layout.tail,Layout.cut,j]
  have ok : ∀ l, b.level l = 1 → b.pivot l ∈ Set.Icc (t-1) t := by
    intro l hl
    have same := ((c.good.full_slice 2).cut_data c.good).2 l
    change a.level (S.equivFin.symm l).val-2 = 1 at hl
    change b.load l = _ ∧ b.pivot l = a.pivot (S.equivFin.symm l).val at same
    rw [same.2]
    exact span _ (by omega)
  obtain ⟨d,q,l,hd,sole,xi,endpt,amt,mom⟩ := hb.gather ok j
  have sum : (∑ k, if b.level k = 1 then b.torque k else 0) =
      ∑ k, if a.level k = 3 then a.torque k else 0 := c.good.crown_torque 2
  rw [sum] at mom
  change d.torque q = a.fee 3 t at mom
  rw [xj] at xi
  have size : a.stock 3+4 ≤ N := c.good.above_two (c.full i) c.multi c.wide
  change d.load q = (a.stock 3:ℝ)+1 at amt
  have card : S.card = a.stock 3 := rfl
  refine ⟨?_,?_⟩
  · by_contra ht
    apply c.lost
    rw [← xi]
    refine hd.use_one hN (by omega) l sole ?_
    rw [mom,amt,card,add_comm 1]
    exact le_of_not_gt ht
  intro hm clear bill
  by_contra ht
  apply c.lost
  rw [← xi]
  exact hd.use_three hN (by omega) l sole amt hm endpt mom clear bill (le_of_not_gt ht)

/-- If row three fits a plank, any extra block beyond the four needed
under it would already make up the whole fee by harmonic extension. -/
lemma four_only (c : Critical hN a i) (span : a.Within 3 t)
    (bill : ((a.stock 3:ℝ)+4)*a.fee 3 t ≤ 2*((a.stock 3:ℝ)+1)) :
    a.stock 3+4 = N := by
  have size : a.stock 3+4 ≤ N := c.good.above_two
    (i := i) (by have := c.tall; omega) c.multi c.wide
  by_contra ne
  have more : a.stock 3+5 ≤ N := by omega
  have hc := (c.plank span).1
  have pm : 0 < (a.stock 3:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) (a.stock 3)]
  have le : 2/((a.stock 3:ℝ)+4) ≤ credit N - credit (a.stock 3+1) := by
    linarith [credit_four (a.stock 3),credit_mono more]
  have lt := lt_of_le_of_lt (mul_le_mul_of_nonneg_left le pm.le) hc
  rw [← mul_div_assoc,div_lt_iff₀ (by linarith : 0 < (a.stock 3:ℝ)+4)] at lt
  linarith

lemma plank_tight (c : Critical hN a i) (span : a.Within 3 t)
    (bill : Bracket.Account (a.stock 3) v r K E (a.fee 3 t))
    (hr : 0 ≤ r) (middle : t-r ≤ K)
    (clear : a.fee 3 t+1 ≤ ((a.stock 3:ℝ)+1)*t) :
    Bracket.Tight (a.stock 3) v r K E (a.fee 3 t) t := by
  have size := c.four_only span bill.five
  have m : (7:ℝ) ≤ a.stock 3 := by
    exact_mod_cast (show 7 ≤ a.stock 3 by have := c.eleven; omega)
  obtain ⟨cost,other⟩ := c.plank span
  refine ⟨bill,m,hr,middle,?_,other bill.mass clear (bill.eight m)⟩
  have hc := credit_three (a.stock 3+1)
  rw [show a.stock 3+1+3 = N by omega] at hc
  push_cast at hc
  have lt := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hc
    (show 0 ≤ (a.stock 3:ℝ)+1 by linarith)) cost
  rw [← mul_div_assoc,div_lt_iff₀ (by linarith : 0 < (a.stock 3:ℝ)+1+2)] at lt
  linarith

end Critical
end BlockStack

namespace BlockStack.Bracket

variable {m v r b H E F : ℝ}

/-- The bill before deciding which side of the left endpoint the
second pressure occupies. H is the signed moment shortfall of that block. -/
structure Raw (m v r b H E F : ℝ) : Prop where
  mass : 2 ≤ m
  west : 1 ≤ v
  edge : 0 ≤ r
  loss : 0 ≤ E
  credit : 0 ≤ E+H
  fee : 1/2 ≤ v*b+H
  price : v+1/2 ≤ (m+3)*r+E
  bill : F ≤ 2-2*r-b-H-E

namespace Raw

lemma wide (h : Raw m v r b H E F) (low : 0 ≤ H) :
    Account m v r (b+H) E F := by
  refine ⟨h.mass,h.west,h.loss,?_,h.price,by linarith [h.bill]⟩
  linarith [h.fee,mul_le_mul_of_nonneg_right h.west low]

lemma five (h : Raw m v r b H E F) : (m+4)*F ≤ 2*(m+1) := by
  rcases le_total 0 H with low|high
  · exact (h.wide low).five
  have vpos : 0 < v := by linarith [h.west]
  rcases le_total (m+3) (2*v) with large|small
  · have one : F ≤ 1 := by
      apply le_of_mul_le_mul_left _ vpos
      linarith [mul_le_mul_of_nonneg_left h.bill vpos.le,
        mul_le_mul_of_nonneg_right large h.edge,
        mul_le_mul_of_nonneg_right h.west h.credit,h.price,h.fee]
    linarith [h.mass,mul_le_mul_of_nonneg_left one (show 0 ≤ m+4 by linarith [h.mass])]
  let y := H/v
  have eq : v*y = H := mul_div_cancel₀ _ vpos.ne'
  have neg : y ≤ 0 := div_nonpos_of_nonpos_of_nonneg high vpos.le
  have adj : Account m v (r-y/2) (b+y) (E+H) F := by
    refine ⟨h.mass,h.west,h.credit,by linarith [h.fee],?_,by linarith [h.bill]⟩
    linarith [h.price,mul_le_mul_of_nonpos_right small neg]
  exact adj.five

end Raw
end BlockStack.Bracket

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j u v : Fin N}

structure FirstTwo (a : Layout N) (u v : Fin N) : Prop where
  right : a.level u = 2
  next : a.level v = 2
  first : ∀ j, a.level j = 2 → a.x j ≤ a.x u
  sep : a.x v+1 ≤ a.x u
  rest : ∀ j, a.level j = 2 → j ≠ u → j ≠ v → a.x j+1 ≤ a.x v

noncomputable def shortfall (a : Layout N) (u v : Fin N) : ℝ :=
  a.load v*(a.pivot u-1-a.pivot v)

noncomputable def offset (a : Layout N) (u v : Fin N) : ℝ :=
  a.x v+1/2-(a.pivot u-1)

noncomputable def waste (a : Layout N) (u v : Fin N) : ℝ :=
  a.load v+1/2-(1+a.load u+a.load v)*a.pivot u

namespace FirstTwo

lemma ne (s : a.FirstTwo u v) : u ≠ v := by
  intro e
  subst v
  linarith [s.sep]

lemma weight (s : a.FirstTwo u v) (h : a.Good) :
    a.load u + a.load v ≤ (a.stock 3:ℝ)+2 := by
  have point : ∀ j, a.f j u + a.f j v ≤ if a.level j = 3 then a.load j else 0 := by
    intro j
    split
    next hj =>
      rw [← h.wt j (by omega),← sum_pair s.ne (f := a.f j)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => h.nn j i)
    next hj =>
      have van : ∀ k, a.level k = 2 → a.f j k = 0 := by
        intro k hk
        by_contra hn
        have := (h.edge j k hn).2.1
        omega
      rw [van u s.right,van v s.next,add_zero]
  have sum := sum_le_sum (s := univ) (fun j _ => point j)
  rw [sum_add_distrib,h.row_load (by decide : 0 < (3:ℕ))] at sum
  unfold load
  linarith

lemma outer (s : a.FirstTwo u v) (h : a.Good) (hj : a.level j = 2)
    (ju : j ≠ u) (jv : j ≠ v) :
    a.x j+1/2 < a.pivot u-1 ∧ a.torque j - a.x j ≤ 0 := by
  have low : a.x j+1/2 < a.pivot u-1 := by
    linarith [s.sep,s.rest j hj ju jv,(h.pivot_strict u).1]
  refine ⟨low,?_⟩
  rw [torque,add_sub_cancel_left]
  refine sum_nonpos (fun i _ => ?_)
  by_cases hn : a.f i j = 0
  · simp [hn]
  have le := (h.edge i j hn).2.2.2.2
  exact mul_nonpos_of_nonneg_of_nonpos (h.nn _ _) (by linarith [h.pivot_ceiling s.right])

lemma tail (s : a.FirstTwo u v) (h : a.Good) :
    (∑ i, if a.level i = 3 then a.torque i else 0) ≤
      a.torque u - a.x u + (a.torque v - a.x v) := by
  rw [show 3 = 1+2 from rfl,h.sum_torque]
  have point : ∀ j, (if a.level j = 2 then a.torque j-a.x j else 0) ≤
      (if j = u then a.torque u-a.x u else 0)+(if j = v then a.torque v-a.x v else 0) := by
    intro j
    by_cases ju : j = u
    · subst j; simp [s.right,s.ne]
    by_cases jv : j = v
    · subst j; simp [s.next,ju]
    rw [if_neg ju,if_neg jv,add_zero]
    split
    next hj => exact (s.outer h hj ju jv).2
    exact le_rfl
  simpa [sum_add_distrib] using sum_le_sum (s := univ) (fun j _ => point j)

lemma total (s : a.FirstTwo u v) (h : a.Good) :
    a.effective (a.pivot u-1) ≤ 1+a.load u+a.load v := by
  let z := a.pivot u-1
  have point : ∀ j, (if a.level j = 2 then a.capacity j z else 0) ≤
      (if j = u then a.load u else 0)+(if j = v then a.load v else 0) := by
    intro j
    by_cases ju : j = u
    · subst j; simpa [s.right,s.ne] using h.cap_le u z
    by_cases jv : j = v
    · subst j; simpa [s.next,ju] using h.cap_le v z
    rw [if_neg ju,if_neg jv,add_zero]
    split
    next hj => rw [capacity,if_pos (s.outer h hj ju jv).1]
    exact le_rfl
  rw [effective,add_assoc]
  apply add_le_add le_rfl
  simpa [sum_add_distrib] using sum_le_sum (s := univ) (fun j _ => point j)

end FirstTwo
end BlockStack.Layout

namespace BlockStack.Layout.FirstTwo

variable {N : ℕ} {a : Layout N} {i j u v : Fin N} {t : ℝ}

lemma waste_nn (s : a.FirstTwo u v) (h : a.Good) :
    0 ≤ a.waste u v ∧ 0 ≤ a.waste u v + a.shortfall u v := by
  let z := a.pivot u-1
  have hn : z ≤ 0 := (h.pivot_ceiling s.right).le
  obtain ⟨b,hb,hr⟩ := h.base_right (i := u) (by rw [s.right]; decide)
  have hz : z ≤ a.x b-1/2 := by dsimp [z]; linarith [h.pivot_two hr s.right]
  have budget := h.sharp hb hr hz
  have total : (1+a.load u+a.load v)*z ≤ a.effective z*z :=
    mul_le_mul_of_nonpos_right (s.total h) hn
  let f := fun j => if a.level j = 2 then a.load j * max (a.pivot j-z) 0 else 0
  have inc : (∑ j ∈ ({u,v} : Finset _), f j) ≤ a.lever 2 z := by
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_
    intro j _ _
    dsimp only [f]
    split
    · exact mul_nonneg (h.pos _).le (le_max_right _ _)
    exact le_rfl
  rw [sum_pair s.ne] at inc
  have front : f u = a.load u := by
    simp only [f,s.right,if_true,show a.pivot u-z = 1 from by dsimp [z]; ring,
      max_eq_left zero_le_one,mul_one]
  rw [front] at inc
  have back : 0 ≤ f v ∧ a.load v*(a.pivot v-z) ≤ f v := by
    dsimp only [f]
    rw [if_pos s.next]
    exact ⟨mul_nonneg (h.pos v).le (le_max_right _ _),
      mul_le_mul_of_nonneg_left (le_max_left _ _) (h.pos _).le⟩
  have turn : a.waste u v = -((1+a.load u+a.load v)*z + 1/2+a.load u) := by
    dsimp [waste,z]
    ring
  have shift : a.shortfall u v = -(a.load v*(a.pivot v-z)) := by
    dsimp [shortfall,z]
    ring
  rw [turn,shift]
  constructor <;> linarith [back.1,back.2]

lemma raw (s : a.FirstTwo u v) (h : a.Good) (mass : 2 ≤ a.stock 3)
    (right : 0 ≤ a.pivot u) (ht : t ≤ a.x u + 1/2) :
    Bracket.Raw (a.stock 3) (a.load v) (a.pivot u) (a.offset u v)
      (a.shortfall u v) (a.waste u v) (a.fee 3 t) := by
  obtain ⟨loss,credit⟩ := s.waste_nn h
  refine ⟨by exact_mod_cast mass,h.load_one _,right,loss,credit,?_,?_,?_⟩
  · have far := h.highpoint v
    rw [le_sub_comm,div_le_iff₀ (by linarith [h.pos v] : 0 < 2*a.load v)] at far
    unfold offset shortfall
    linarith
  · unfold waste
    linarith [mul_le_mul_of_nonneg_right (s.weight h) right]
  have le := s.tail h
  rw [← h.pivot_mul,← h.pivot_mul] at le
  unfold fee waste offset shortfall
  linarith

end BlockStack.Layout.FirstTwo

namespace BlockStack

variable {N : ℕ} {a : Layout N} {i j u v t p : Fin N} {hN : 0 < N}

namespace Layout

structure ThirdPair (a : Layout N) (t p : Fin N) : Prop where
  row : ∀ j, a.level j = 3 ↔ j = t ∨ j = p
  sep : a.x p+1 ≤ a.x t
  span : a.Within 3 (a.pivot t)

namespace ThirdPair

lemma ne (s : a.ThirdPair t p) : t ≠ p := by
  intro e
  subst p
  linarith [s.sep]

lemma high (s : a.ThirdPair t p) : a.level t = 3 := (s.row t).mpr (Or.inl rfl)
lemma low (s : a.ThirdPair t p) : a.level p = 3 := (s.row p).mpr (Or.inr rfl)

lemma eq (s : a.ThirdPair t p) :
    (univ.filter fun k => a.level k = 3) = {t,p} := by ext j; simp [s.row]

lemma load (s : a.ThirdPair t p) (h : a.Good) :
    a.load t+a.load p = (a.stock 3:ℝ) := by
  have e := h.row_load (by decide : 0 < (3:ℕ))
  rwa [← sum_filter,s.eq,sum_pair s.ne] at e

lemma stock (s : a.ThirdPair t p) (h : a.Good) : 2 ≤ a.stock 3 := by
  have mass : (2:ℝ) ≤ a.stock 3 := by linarith [s.load h,h.load_one t,h.load_one p]
  exact_mod_cast mass

lemma moment (s : a.ThirdPair t p) (h : a.Good) :
    a.fee 3 (a.pivot t) = a.pivot t-1/2 + (a.load t*a.pivot t+a.load p*a.pivot p) := by
  rw [fee,← sum_filter,s.eq,sum_pair s.ne,h.pivot_mul,h.pivot_mul]

lemma gap (s : a.ThirdPair t p) (h : a.Good) :
    a.load p*(a.pivot t-a.pivot p) =
      ((a.stock 3:ℝ)+1)*a.pivot t - a.fee 3 (a.pivot t)-1/2 := by
  rw [s.moment h,← s.load h]
  ring

lemma interior (_s : a.ThirdPair t p) (h : a.Good) :
    1/2 ≤ a.load p*(a.x p-1/2+1-a.pivot p) := by
  have hi := h.highpoint p
  rw [le_sub_comm,div_le_iff₀ (by linarith [h.pos p] : 0 < 2*a.load p)] at hi
  linarith

lemma clear (s : a.ThirdPair t p) (h : a.Good) :
    a.fee 3 (a.pivot t)+1 ≤ ((a.stock 3:ℝ)+1)*a.pivot t := by
  have near : a.x p-1/2+1 ≤ a.pivot t := by linarith [s.sep,(h.pivot_strict t).1]
  linarith [s.gap h,s.interior h,mul_le_mul_of_nonneg_left near (h.pos p).le]

end ThirdPair
end Layout

namespace Critical

lemma third_pair (c : Critical hN a i)
    (narrow : ∀ j k, a.level j = 3 → a.level k = 3 → a.pivot j ≤ a.pivot k+1) :
    ∃ t p, a.ThirdPair t p := by
  obtain ⟨j,k,hj,hk,ne⟩ := c.third_distinct
  let S := univ.filter fun l => a.level l = 3
  have non : S.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  obtain ⟨t,ht,top⟩ := exists_max_image S a.x non
  obtain ⟨p,hp,low⟩ := exists_min_image S a.x non
  have et := (mem_filter.mp ht).2
  have ep := (mem_filter.mp hp).2
  have tmax : ∀ l, a.level l = 3 → a.x l ≤ a.x t :=
    fun l hl => top _ (mem_filter.mpr ⟨mem_univ _,hl⟩)
  have pmin : ∀ l, a.level l = 3 → a.x p ≤ a.x l :=
    fun l hl => low _ (mem_filter.mpr ⟨mem_univ _,hl⟩)
  have neq : p ≠ t := by
    intro e
    subst p
    have d := c.good.sep j k ne (c.full j) (hj.trans hk.symm)
    exact d.not_gt (abs_lt.mpr ⟨by linarith [tmax k hk,pmin j hj],
      by linarith [tmax j hj,pmin k hk]⟩)
  have sep := c.good.sep p t neq (c.full p) (ep.trans et.symm)
  rw [abs_of_nonpos (sub_nonpos.mpr (tmax p ep))] at sep
  refine ⟨t,p,?_,by linarith,?_⟩
  · intro l
    refine ⟨fun hl => or_iff_not_imp_left.mpr fun lt => ?_,by rintro (rfl|rfl) <;> assumption⟩
    by_contra ln
    have d := c.good.sep l t lt (c.full l) (hl.trans et.symm)
    have e := c.good.sep l p ln (c.full l) (hl.trans ep.symm)
    rw [abs_of_nonpos (sub_nonpos.mpr (tmax l hl))] at d
    rw [abs_of_nonneg (sub_nonneg.mpr (pmin l hl))] at e
    linarith [narrow t p et ep,(c.good.pivot_strict t).1,(c.good.pivot_strict p).2]
  intro l hl
  exact ⟨by linarith [narrow t l et hl],
    c.good.peak (c.full t) (fun j hj => tmax j (hj.trans et)) l (hl.trans et.symm)⟩

end Critical
end BlockStack

namespace BlockStack

variable {N : ℕ} {a : Layout N} {i j u v t p : Fin N} {hN : 0 < N}

namespace Layout

structure Frame (a : Layout N) (t p u v : Fin N) : Prop where
  top : a.ThirdPair t p
  lower : a.FirstTwo u v
  row : ∀ j, a.level j = 2 ↔ j = u ∨ j = v
  right : 0 ≤ a.pivot u
  reach : a.pivot t ≤ a.x u + 1/2
  left : a.x p-1/2 ≤ a.x v+1/2
  wide : a.pivot v+1 < a.pivot u

variable (f : a.Frame t p u v)

lemma Frame.loss (f : a.Frame t p u v) (h : a.Good) : 0 ≤ a.shortfall u v :=
  mul_nonneg (h.pos _).le (by linarith [f.wide])

lemma Frame.bill (f : a.Frame t p u v) (h : a.Good) :
    Bracket.Account (a.stock 3) (a.load v) (a.pivot u) (a.offset u v+a.shortfall u v)
      (a.waste u v) (a.fee 3 (a.pivot t)) :=
  (f.lower.raw h (f.top.stock h) f.right f.reach).wide (f.loss h)

end Layout

namespace Critical

/-- Two blocks below the narrow third row are all the force can justify.
A third would bring the stock in the upper part down far enough for the
single plank and its harmonic extension to replace the entire bottom. -/
lemma frame (c : Critical hN a i) (s : a.ThirdPair t p) :
    ∃ u v, a.Frame t p u v := by
  obtain ⟨u,v,hu,hv,hr,vu,more⟩ := c.right_pair
  have pair : a.FirstTwo u v := ⟨hu,hv,hr,vu,more⟩
  have right : 0 ≤ a.pivot u := by
    obtain ⟨j,hj,hp⟩ := c.positive
    exact hp.le.trans (c.good.peak (c.full u) (fun k hk => hr k (hk.trans hu))
      j (hj.trans hu.symm))
  have reach : a.pivot t ≤ a.x u+1/2 := c.good.pivot_next (c.full u)
    (by rw [s.high,hu]) (fun k hk => hr k (hk.trans hu))
  have fee := pair.raw c.good (s.stock c.good) right reach
  have size := c.four_only s.span fee.five
  have count : a.countRow 2 = 2 := by
    have e := Layout.count_stock a 1
    have d := Layout.count_stock a 2
    rw [c.stock_one,show 1+1 = (2:ℕ) from rfl] at e
    rw [show 2+1 = (3:ℕ) from rfl] at d
    have := c.several
    have := c.count
    omega
  have eq : (univ.filter fun k => a.level k = 2) = {u,v} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,hu,hv]
    rw [card_pair pair.ne]
    exact count.le
  have row : ∀ j, a.level j = 2 ↔ j = u ∨ j = v := by
    intro j
    have e : j ∈ (univ.filter fun k => a.level k = 2) ↔ j ∈ ({u,v} : Finset _) := by rw [eq]
    simpa using e
  have left : a.x p-1/2 ≤ a.x v+1/2 := by
    obtain ⟨j,hj,hf⟩ := c.pair_third row
    obtain ⟨_,_,⟨l,_⟩,_,b⟩ := c.good.edge j v hf
    rcases (s.row j).mp hj with rfl|rfl <;> linarith [s.sep]
  exact ⟨u,v,s,pair,row,right,reach,left,(c.two_data row (by linarith)).2.2⟩

end Critical
end BlockStack

namespace BlockStack.Bracket

/-- Two forces c at t and w at p. The block transmitting the second one
has left end k. The lower blocks have adjacent ends d and s, with a
possible gap. Of the w units, g will be taken by the left block at s. -/
structure Shelf (c w t p k d s g R L : ℝ) : Prop where
  right : s ≤ d
  start : k ≤ s
  near : d ≤ p
  height : k+1 ≤ t
  endpt : t ≤ d+1
  positive : 0 ≤ g
  part : g ≤ w
  inside : w*(p-s) ≤ (w-g)*(k+1-s)
  east : (1+c+(w-g))*R = d+1/2+c*t+w*p-g*s
  west : (1+g)*L = (1+g)*s-1/2
  width : R-L ≤ 1

variable {c w t p k d s g R L q : ℝ}

namespace Shelf

lemma contact (a : Shelf c w t p k d s g R L) (hp : p ≤ k+1) :
    ∃ q, p ≤ q ∧ q ≤ k+1 ∧ (w-g)*q+g*s = w*p := by
  rcases a.part.eq_or_lt with e|e
  · have eq := a.inside
    rw [e,sub_self,zero_mul] at eq
    refine ⟨p,le_rfl,hp,?_⟩
    have mul := mul_nonneg (show 0 ≤ w by linarith [a.positive])
      (show 0 ≤ p-s by linarith [a.near,a.right])
    rw [e]
    linarith
  let q := (w*p-g*s)/(w-g)
  have wp := sub_pos.mpr e
  have eq : (w-g)*q = w*p-g*s := mul_div_cancel₀ _ wp.ne'
  refine ⟨q,?_,?_,by linarith⟩
  · apply le_of_mul_le_mul_left _ wp
    linarith [mul_nonneg a.positive (show 0 ≤ p-s by linarith [a.near,a.right])]
  apply le_of_mul_le_mul_left _ wp
  linarith [a.inside]

lemma bounds (a : Shelf c w t p k d s g R L) (hc : 0 ≤ c)
    (pq : p ≤ q) (qt : q ≤ k+1) (balance : (w-g)*q+g*s = w*p) :
    d ≤ R ∧ R ≤ d+1 ∧ s-1 ≤ L ∧ L ≤ s := by
  have wg := sub_nonneg.mpr a.part
  have hg := a.positive
  have ep : 0 < 1+c+(w-g) := by linarith
  have wp : 0 < 1+g := by linarith
  have dn : d ≤ q := a.near.trans pq
  have qn := qt.trans a.height
  have up := a.endpt
  refine ⟨?_,?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ ep
    linarith [a.east,mul_le_mul_of_nonneg_left dn wg,mul_le_mul_of_nonneg_left (dn.trans qn) hc]
  · apply le_of_mul_le_mul_left _ ep
    linarith [a.east,mul_le_mul_of_nonneg_left (qn.trans up) wg,mul_le_mul_of_nonneg_left up hc]
  · apply le_of_mul_le_mul_left _ wp
    linarith [a.west]
  apply le_of_mul_le_mul_left _ wp
  linarith [a.west]

end Shelf
end BlockStack.Bracket

namespace BlockStack.Layout

variable {N : ℕ} (a : Layout N) (t p : Fin N) (d s g R L q : ℝ)

/-- The base and the two blocks above it. Right and left forces are
respectively 1+c+w-g and 1+g. -/
noncomputable def shelf : Layout 3 where
  x i := if i=0 then R-1/2 else if i=1 then d+1/2 else s-1/2
  level i := if i=0 then 1 else 2
  f i j := if j=0 then (if i=0 then 0 else
    if i=1 then 1+a.load t+(a.load p-g) else 1+g) else 0
  p i _ := if i=1 then R else L

noncomputable def distribute (g : ℝ) (i : Fin N) (j : Fin 3) : ℝ :=
  if j = 0 then 0 else if j = 1 then
    (if i = t then a.load t else 0)+(if i = p then a.load p-g else 0)
    else if i = p then g else 0

noncomputable def pickPoint (s q : ℝ) (i : Fin N) (j : Fin 3) : ℝ :=
  if j = 1 then (if i = t then a.pivot t else q) else s

variable {a : Layout N} {t p : Fin N} {d s g R L q : ℝ}

lemma shelf_edge
    (bd : d ≤ R ∧ R ≤ d+1 ∧ s-1 ≤ L ∧ L ≤ s)
    (sep : s ≤ d) (width : R-L ≤ 1) (t p : Fin N) (a : Layout N) (g : ℝ) :
    ∀ i j, (a.shelf t p d s g R L).f i j ≠ 0 →
    (a.shelf t p d s g R L).level i = (a.shelf t p d s g R L).level j+1 ∧
    (a.shelf t p d s g R L).p i j ∈ Set.Icc ((a.shelf t p d s g R L).x i - 1/2)
      ((a.shelf t p d s g R L).x i + 1/2) ∧
    (a.shelf t p d s g R L).p i j ∈ Set.Icc ((a.shelf t p d s g R L).x j - 1/2)
      ((a.shelf t p d s g R L).x j + 1/2) := by
  obtain ⟨_,_,_,_⟩ := bd
  intro i j
  rcases tri j with rfl|rfl|rfl
  · rcases tri i with rfl|rfl|rfl <;>
      simp [shelf,f20,f21,Set.mem_Icc] <;> intro _ <;> repeat' first | constructor | linarith
  · simp [shelf]
  simp [shelf,f20]

lemma shelf_weights (nt : t ≠ p) (g s q : ℝ)
    (balance : (a.load p-g)*q+g*s = a.load p*a.pivot p) :
    (∑ j, a.distribute t p g j 1) = a.load t+(a.load p-g) ∧
    (∑ j, a.distribute t p g j 2) = g ∧
    (∑ j, a.distribute t p g j 1*a.pickPoint t s q j 1) =
      a.load t*a.pivot t+a.load p*a.pivot p-g*s ∧
    (∑ j, a.distribute t p g j 2*a.pickPoint t s q j 2) = g*s := by
  simp [distribute,f20,f21,add_mul,ite_mul,sum_add_distrib]
  simp [pickPoint,nt.symm,f21]
  linarith

end BlockStack.Layout

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {t p : Fin N} {d s g R L q : ℝ}

set_option maxHeartbeats 600000 in
lemma Floating.shelf_support (h : a.Floating) (nt : t ≠ p)
    (row : ∀ j, a.level j = 1 ↔ j = t ∨ j = p)
    (b : Bracket.Shelf (a.load t) (a.load p) (a.pivot t) (a.pivot p)
      (a.x p-1/2) d s g R L)
    (pq : a.pivot p ≤ q) (qt : q ≤ a.x p-1/2+1)
    (balance : (a.load p-g)*q+g*s = a.load p*a.pivot p) :
    (a.shelf t p d s g R L).Support a 2 (a.distribute t p g) (a.pickPoint t s q) := by
  have wc := (h.positive t).le
  have wg := sub_nonneg.mpr b.part
  have hg := b.positive
  have sep := b.right
  have ep : 0 ≤ 1+a.load t+(a.load p-g) := by linarith
  have wp : 0 ≤ 1+g := by linarith
  obtain ⟨rm,lm,rr,ll⟩ := shelf_weights nt g s q balance
  constructor
  · decide
  · intro j; simp only [shelf]; split <;> decide
  · intro j; simp only [shelf]; split <;> decide
  · intro i j
    rcases tri i with rfl|rfl|rfl <;> rcases tri j with rfl|rfl|rfl <;>
      simp [shelf,f20,f21,f20.symm,f21.symm] <;>
      first | exact le_trans (by linarith) (le_abs_self _) |
        exact le_trans (by linarith) (neg_le_abs _)
  · intro i j
    simp only [shelf]
    split_ifs <;> first | exact le_rfl | exact ep | exact wp
  · exact shelf_edge (b.bounds wc pq qt balance) sep b.width t p a g
  · intro i
    rcases tri i with rfl|rfl|rfl <;>
      simp [shelf,sum3,load,f20,f21,rm,lm]; linarith
  · intro i
    rcases tri i with rfl|rfl|rfl <;>
      simp [shelf,sum3,torque,f20,f21,rr,ll] <;> linarith [b.east,b.west]
  · intro i j
    rcases tri j with rfl|rfl|rfl <;> simp only [distribute] <;>
      split_ifs <;> linarith
  · intro i j nz
    have active : i = t ∨ i = p := by
      by_contra ht
      simp [distribute,(not_or.mp ht).1,(not_or.mp ht).2] at nz
    have lev := (row i).mpr active
    have top := b.height
    have near := b.near
    have up := b.endpt
    have left := b.start
    have ip := h.interior p
    have it := h.interior t
    rcases tri j with rfl|rfl|rfl
    · simp [distribute] at nz
    · rcases active with rfl|rfl <;>
        simp [shelf,pickPoint,lev,Set.mem_Icc,nt.symm] <;>
        repeat' first | constructor | linarith [it.1,it.2,ip.1]
    have eq : i = p := by by_contra hn; simp [distribute,f20,f21,hn] at nz
    subst i
    simp [shelf,pickPoint,lev,Set.mem_Icc,f20,f21]
    repeat' first | constructor | linarith
  · intro i hi
    rcases (row i).mp hi with rfl|rfl <;>
      simp [sum3,distribute,nt,nt.symm,f20,f21]
  intro i hi
  have tt := h.pivot_mul t
  have pp := h.pivot_mul p
  rcases (row i).mp hi with rfl|rfl <;>
    simp [sum3,distribute,pickPoint,nt,nt.symm,f20,f21] <;>
    linarith

end BlockStack.Layout

namespace BlockStack

variable {N M : ℕ} {a : Layout M} {t p : Fin M} {d s g R L : ℝ} {hN : 0 < N}

lemma Layout.Floating.shelf_wins (h : a.Floating) (nt : t ≠ p)
    (row : ∀ j, a.level j = 1 ↔ j = t ∨ j = p)
    (mass : a.load t+a.load p = (M:ℝ))
    (b : Bracket.Shelf (a.load t) (a.load p) (a.pivot t) (a.pivot p)
      (a.x p-1/2) d s g R L)
    (small : M+4 = N) (big : 7 ≤ M) (i : Fin M)
    (price : d+s+R-1/2+(a.load t*a.pivot t+a.load p*a.pivot p) ≤ 9/20) :
    Wins hN (a.x i) := by
  obtain ⟨q,pq,qt,bal⟩ := b.contact (by linarith [(h.interior p).2])
  have ok := h.shelf_support nt row b pq qt bal
  have base : ∃! j, (a.shelf t p d s g R L).level j = 1 := by
    refine ⟨0,by simp [Layout.shelf],?_⟩
    intro j hj
    by_contra hn
    simp [Layout.shelf,hn] at hj
  let c := credit N-credit (3+M)
  have pay : (9/20:ℝ) ≤ (3+(M:ℝ))*c := by
    dsimp [c]
    rw [← small]
    exact final_step M big
  have lim : ∀ j, (a.shelf t p d s g R L).level j = 1 →
      (a.shelf t p d s g R L).torque j +
        (∑ l, a.distribute t p g l j*a.pickPoint t s q l j) ≤
      ((a.shelf t p d s g R L).load j + ∑ l, a.distribute t p g l j)*c := by
    intro j hj
    have eq : j = 0 := by by_contra hn; simp [Layout.shelf,hn] at hj
    subst j
    simp [Layout.distribute,Layout.load,Layout.torque,Layout.sum3,Layout.shelf,
      Layout.f20,Layout.f21]
    rw [← one_div]
    have endpts := b.east
    unfold Layout.load at endpts mass price
    linarith [b.west,congrArg (fun y : ℝ => y*c) mass]
  have win := ok.extend h base lim hN (show 3+M ≤ N by omega) i
  exact win.mono (by dsimp only [c]; linarith)

namespace Critical

variable {a : Layout N} {i t p : Fin N}

lemma shelf_test (c : Critical hN a i) (top : a.ThirdPair t p)
    (size : a.stock 3+4 = N)
    (b : Bracket.Shelf (a.load t) (a.load p) (a.pivot t) (a.pivot p)
      (a.x p-1/2) d s g R L) :
    9/20 < d+s+R-1/2+(a.load t*a.pivot t+a.load p*a.pivot p) := by
  by_contra ht
  let S := univ.filter (fun j => 2 < a.level j)
  let u := a.tail S 2
  have im : i ∈ S := mem_filter.mpr ⟨mem_univ _,by have := c.tall; omega⟩
  have tm : t ∈ S := mem_filter.mpr ⟨mem_univ _,by rw [top.high]; decide⟩
  have pm : p ∈ S := mem_filter.mpr ⟨mem_univ _,by rw [top.low]; decide⟩
  let j := S.equivFin ⟨i,im⟩
  let T := S.equivFin ⟨t,tm⟩
  let P := S.equivFin ⟨p,pm⟩
  have eT : (S.equivFin.symm T).val = t := by simp [T]
  have eP : (S.equivFin.symm P).val = p := by simp [P]
  have nt : T ≠ P := fun e => top.ne (by rw [← eT,← eP,e])
  have row : ∀ k, u.level k = 1 ↔ k = T ∨ k = P := by
    intro k
    change a.level (S.equivFin.symm k).val - 2 = 1 ↔ _
    have inj : Function.Injective (fun y => (S.equivFin.symm y).val) :=
      Subtype.val_injective.comp S.equivFin.symm.injective
    refine ⟨fun hk => ?_,?_⟩
    · have choice := (top.row _).mp (show a.level (S.equivFin.symm k).val=3 by omega)
      exact choice.imp (fun e => inj (e.trans eT.symm)) (fun e => inj (e.trans eP.symm))
    rintro (rfl|rfl)
    · rw [eT,top.high]
    rw [eP,top.low]
  have data := (c.good.full_slice 2).cut_data c.good
  have hf : u.Floating := data.1
  have eq : ∀ l, u.load l = a.load (S.equivFin.symm l).val ∧
      u.pivot l = a.pivot (S.equivFin.symm l).val := data.2
  have tt := eq T
  have pp := eq P
  rw [eT] at tt
  rw [eP] at pp
  have xp : u.x P = a.x p := by simp [u,Layout.tail,Layout.cut,eP]
  have xi : u.x j = a.x i := by simp [u,Layout.tail,Layout.cut,j]
  have sm : S.card+4=N := size
  apply c.lost
  rw [← xi]
  refine hf.shelf_wins (d := d) (s := s) (g := g) (R := R) (L := L) nt row
    ?_ ?_ sm (by have := c.eleven; omega) j ?_
  · rw [tt.1,pp.1]
    exact top.load c.good
  · rwa [tt.1,tt.2,pp.1,pp.2,xp]
  rw [tt.1,tt.2,pp.1,pp.2]
  exact le_of_not_gt ht

end Critical
end BlockStack

namespace BlockStack.Critical

variable {N : ℕ} {hN : 0 < N} {a : Layout N} {i t p u v : Fin N}

/-- If both lower blocks must move together, take one unit of the left
load at their joint. The right resultant is independent of that joint. -/
lemma past_joint (c : Critical hN a i) (f : a.Frame t p u v) :
    a.offset u v+a.shortfall u v < a.pivot t-a.pivot u := by
  by_contra ht
  have tight := c.plank_tight f.top.span (f.bill c.good) f.right
    (le_of_not_gt ht) (f.top.clear c.good)
  let m := (a.stock 3:ℝ)
  let R := (a.fee 3 (a.pivot t)+1-a.pivot t)/m
  have hm : 0 < m := by dsimp [m]; linarith [tight.many]
  have turn : m*R = a.fee 3 (a.pivot t)+1-a.pivot t := mul_div_cancel₀ _ hm.ne'
  have mass := f.top.load c.good
  have bound : a.load p ≤ (a.stock 3:ℝ)-1 := by linarith [c.good.load_one t]
  have low : a.x p-1/2 ≤ a.pivot u-1+(a.offset u v+a.shortfall u v) := by
    unfold Layout.offset
    linarith [f.left,f.loss c.good]
  obtain ⟨s,ts,ks,sp,rs,contact,pay⟩ := tight.seam turn (c.good.load_one p) bound
    (f.top.gap c.good) (f.top.span p f.top.low).1 (c.good.pivot_mem p).1 low (f.top.interior c.good)
  have size := c.four_only f.top.span (f.bill c.good).five
  have front : a.x p-1/2+1 ≤ a.pivot t := by
    linarith [f.top.sep,(c.good.pivot_strict t).1]
  have sh : Bracket.Shelf (a.load t) (a.load p) (a.pivot t) (a.pivot p)
      (a.x p-1/2) s s 1 R (s-1/4) := by
    refine ⟨le_rfl,ks,sp,front,by linarith,zero_le_one,c.good.load_one _,contact,?_,
      by ring,by linarith⟩
    rw [show 1+a.load t+(a.load p-1)=m from by dsimp [m]; linarith,
      turn,f.top.moment c.good]
    ring
  linarith [c.shelf_test f.top size sh,f.top.moment c.good]

end BlockStack.Critical

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {t p u v : Fin N} {s : ℝ}

lemma Good.half_share (h : a.Good) (ht : 1 < a.level p)
    (lo : a.x v+1/2 ≤ s) :
    a.load p*(a.pivot p-s) ≤ (a.load p-a.f p v)*(a.x p-1/2+1-s) := by
  let z := a.x p-1/2+1-s
  have point : ∀ j, a.f p j*(a.p p j-s) ≤
      a.f p j*z - if j=v then a.f p v*z else 0 := by
    intro j
    by_cases hj : a.f p j = 0
    · by_cases eq : j=v
      · subst j; simp [hj]
      simp [hj,eq]
    obtain ⟨_,_,⟨_,r⟩,_,w⟩ := h.edge p j hj
    by_cases eq : j=v
    · subst j
      rw [if_pos rfl,sub_self]
      exact mul_nonpos_of_nonneg_of_nonpos (h.nn _ _) (by linarith)
    rw [if_neg eq,sub_zero]
    exact mul_le_mul_of_nonneg_left (by dsimp [z]; linarith) (h.nn _ _)
  have pay := sum_le_sum (s := univ) (fun j _ => point j)
  rw [h.relative ht,sum_sub_distrib,← sum_mul,h.wt p ht,sum_ite_eq',if_pos (mem_univ v)] at pay
  rwa [sub_mul]

namespace Frame

lemma alone (f : a.Frame t p u v) (h : a.Good)
    (above : a.x v+1/2 ≤ a.pivot t-1) :
    a.load v = 1+a.f p v ∧ a.torque v = a.x v + a.f p v*a.p p v := by
  have off : ∀ j, j ≠ p → a.f j v = 0 := by
    intro j hn
    by_contra ht
    obtain ⟨_,e,⟨hit,_⟩,_,b⟩ := h.edge j v ht
    have e3 : a.level j = 3 := by rw [e,f.lower.next]
    have eq := ((f.top.row j).mp e3).resolve_right hn
    rw [eq] at hit b
    linarith [(f.top.span p f.top.low).1,f.top.sep,(h.pivot_strict p).2]
  unfold load torque
  constructor
  · rw [sum_eq_single p (fun j _ => off j) (by simp)]
  rw [sum_eq_single p]
  · intro j _ ne; rw [off j ne,zero_mul]
  simp

lemma moment (f : a.Frame t p u v) (h : a.Good) :
    a.torque u+a.torque v =
      a.x u+a.x v + (a.load t*a.pivot t+a.load p*a.pivot p) := by
  have eq : (univ.filter fun k => a.level k = 2) = {u,v} := by ext j; simp [f.row]
  have sum := h.sum_torque 1
  change (∑ j, if a.level j = 3 then a.torque j else 0) =
    ∑ j, if a.level j = 2 then a.torque j-a.x j else 0 at sum
  rw [← sum_filter,f.top.eq,sum_pair f.top.ne,← sum_filter,eq,sum_pair f.lower.ne] at sum
  rw [h.pivot_mul,h.pivot_mul]
  linarith

lemma credit (f : a.Frame t p u v) (h : a.Good) :
    a.x u + a.x v + a.pivot u - 1/2 +
      (a.load t*a.pivot t+a.load p*a.pivot p) + a.shortfall u v ≤ 0 := by
  have eq : (univ.filter fun k => a.level k = 2) = {u,v} := by ext j; simp [f.row]
  have pay := h.reserve_at f.lower.right f.lower.next le_rfl
  rw [← sum_filter,eq,sum_pair f.lower.ne] at pay
  unfold shortfall
  linarith [f.moment h]

end Frame
end BlockStack.Layout

namespace BlockStack.Critical

variable {N : ℕ} {hN : 0 < N} {a : Layout N} {i t p u v : Fin N}

/-- If the left support moves only by its previously unused moment,
there is room to keep the upper loads and leave a gap between supports. -/
lemma move_apart (c : Critical hN a i) (f : a.Frame t p u v) : False := by
  let d := a.pivot t-1
  let s := a.x v+1/2+a.shortfall u v
  have move : a.x v+1/2 ≤ s := le_add_of_nonneg_right (f.loss c.good)
  have past := c.past_joint f
  unfold Layout.offset at past
  have sd : s ≤ d := by dsimp [s,d]; linarith
  have ht := f.top
  have level : 1 < a.level p := by rw [ht.low]; decide
  obtain ⟨am,tq⟩ := f.alone c.good (move.trans sd)
  have limit := c.good.load_part level v
  have load : 1+a.load t+(a.load p-a.f p v) = a.load u := by
    have size := c.four_only ht.span (f.bill c.good).five
    have cast : (a.stock 3:ℝ)+4=N := by exact_mod_cast size
    linarith [ht.load c.good,c.pair_mass f.row f.lower.ne]
  let R := (d+1/2+a.load t*a.pivot t+a.load p*a.pivot p-a.f p v*s)/a.load u
  let L := s-(1/2)/a.load v
  have er : a.load u*R = d+1/2+a.load t*a.pivot t+a.load p*a.pivot p-a.f p v*s :=
    mul_div_cancel₀ _ (c.good.pos u).ne'
  have el : a.load v*L = a.load v*s-1/2 := by
    dsimp only [L]
    rw [mul_sub,mul_div_cancel₀ _ (c.good.pos v).ne']
  have rb : R ≤ a.pivot u := by
    apply le_of_mul_le_mul_left _ (c.good.pos u)
    rw [c.good.pivot_mul]
    have shift : a.f p v*a.p p v ≤ a.f p v*s := by
      by_cases nz : a.f p v = 0
      · simp [nz]
      exact mul_le_mul_of_nonneg_left ((c.good.edge p v nz).2.2.2.2.trans move) (c.good.nn _ _)
    have sm : d+1/2 ≤ a.x u := by dsimp [d]; linarith [f.reach]
    linarith [f.moment c.good]
  have lb : a.pivot u-1 ≤ L := by
    apply le_of_mul_le_mul_left _ (c.good.pos v)
    have charge := (f.bill c.good).fee
    unfold Layout.offset at charge
    rw [show s = a.x v+1/2+a.shortfall u v from rfl] at el
    linarith
  have sh : Bracket.Shelf (a.load t) (a.load p) (a.pivot t) (a.pivot p)
      (a.x p-1/2) d s (a.f p v) R L := by
    refine ⟨sd,f.left.trans move,(ht.span p ht.low).1,?_,by dsimp [d]; linarith,
      c.good.nn _ _,limit,c.good.half_share level move,?_,?_,by linarith⟩
    · linarith [ht.sep,(c.good.pivot_strict t).1]
    · rwa [load]
    rwa [← am]
  have price := c.shelf_test ht (c.four_only ht.span (f.bill c.good).five) sh
  dsimp only [d,s] at price
  linarith [f.credit c.good,f.reach]

/-- Every smallest counterexample has two third-layer resultants
separated by more than a full block. -/
lemma third_wide (c : Critical hN a i) :
    ∃ t p, a.level t = 3 ∧ a.level p = 3 ∧ a.pivot p + 1 < a.pivot t := by
  by_contra ht
  obtain ⟨t,p,s⟩ := c.third_pair (fun j k hj hk =>
    le_of_not_gt fun e => ht ⟨j,k,hj,hk,e⟩)
  obtain ⟨u,v,f⟩ := c.frame s
  exact c.move_apart f

end BlockStack.Critical

namespace BlockStack

/-- Eliminate the intermediate lever by comparing two affine bounds
on it. The quadratic in the outer weight is bounded by a square. -/
lemma skip_variable {u w v d t : ℝ} (hu : 0 < u) (hw : 1 ≤ w)
    (hv : 3 ≤ v) (hv' : v ≤ 4) (h : w ≤ v)
    (a : v*d ≤ u*t+9/16-w/4) (b : w*d ≤ u*t-1)
    (c : d ≤ 1 - 1/(2*w)) (ht : 1/2 ≤ u*t) :
    1-(u+1/2)/10 + d-t ≤ 5/4-3*v/20 := by
  apply le_of_mul_le_mul_left _ hu
  by_cases neg : d ≤ 0
  · linarith [sq_nonneg (u-3/2),mul_nonpos_of_nonneg_of_nonpos hu.le neg,
      mul_le_mul_of_nonneg_left hv' hu.le]
  have small : d ≤ 7/8 := by
    have le : 1/8 ≤ 1/(2*w) := by
      rw [le_div_iff₀ (by linarith : 0 < 2*w)]
      linarith
    linarith
  by_cases lo : d ≤ 2/5
  · linarith only [b,sq_nonneg (u-5*(d+3/10)),
      mul_nonneg (sub_nonneg.mpr hw) (le_of_not_ge neg),
      mul_le_mul_of_nonneg_left hv' hu.le,
      mul_nonneg (le_of_not_ge neg) (sub_nonneg.mpr lo),lo]
  have quad := sq_nonneg (u-5*(d-3/10+3*v/20))
  by_cases mid : d ≤ 13/20
  · have side : 0 ≤ (4-v)*(9*v/160-d/4) :=
      mul_nonneg (sub_nonneg.mpr hv') (by linarith)
    linarith only [a,quad,side,hw,mid,
      mul_nonneg (sub_nonneg.mpr (le_of_not_ge lo)) (sub_nonneg.mpr mid)]
  have side : -(1/20) ≤ (4-v)*(9*v/160-d/4) := by
    linarith [mul_nonneg (sub_nonneg.mpr hv')
      (show 0 ≤ 9*v/160-d/4+1/20 by linarith)]
  have slope : 9*d/2-3/2 ≤ w := by
    have pos : 0 < w := by linarith
    apply le_of_mul_le_mul_left _ pos
    linarith [sq_nonneg (w-3/2),mul_le_mul_of_nonneg_left c pos.le,
      mul_div_cancel₀ (1:ℝ) (show 2*w ≠ 0 by positivity)]
  linarith only [a,quad,side,slope,small,
    mul_nonneg (sub_nonneg.mpr (le_of_not_ge mid)) (sub_nonneg.mpr small)]

end BlockStack

namespace BlockStack

variable {u w v m a b c U W V K A B C : ℝ}

set_option maxHeartbeats 600000 in
lemma triple_loss (hu : 0 < u) (hw : 0 < w) (hv : 0 < v) (hm : 0 < m)
    (hU : 0 < U) (hW : 0 < W) (hV : 0 < V) (hk : 0 < K)
    (hc : 0 < c) (hb : c < b) (ha : b < a)
    (cost : 2*a-a^2*(m/U) + (2*b-b^2*(U/W)) + (2*c-c^2*(W/V))
       + (2*c-c^2*(V/K)) + (2*(b-c)-(b-c)^2*(W/(1/2)))
       + (2*(a-b)-(a-b)^2*(U/(1/2))) + (1/2)/m ≥ B) :
    B ≤ (u+1/2)/m+(w+1/2)/u+(v+1/2)/w+K/v := by
  have hh : (0:ℝ) < 1/2 := by norm_num
  have e1 := logarithmic hu hm hU hm ((hc.trans hb).trans ha)
  have e2 := logarithmic hw hu hW hU (hc.trans hb)
  have e3 := logarithmic hv hw hV hW hc
  have e4 := logarithmic hk hv hk hV hc
  have e5 := logarithmic hh hw hh hW (sub_pos.mpr hb)
  have e6 := logarithmic hh hu hh hU (sub_pos.mpr ha)
  rw [add_div u,add_div w,add_div v]
  linarith only [cost,e1,e2,e3,e4,e5,e6]

set_option maxHeartbeats 500000 in
lemma double_loss (hw : 0 < w) (hv : 0 < v) (hm : 0 < m)
    (hW : 0 < W) (hV : 0 < V) (hk : 0 < K)
    (hc : 0 < c) (hb : c < b)
    (cost : (2*b-b^2*(m/W)) + (2*c-c^2*(W/V)) + (2*c-c^2*(V/K))
       + (2*(b-c)-(b-c)^2*(W/(1/2))) ≥ B) :
    B ≤ w/m+(v+1/2)/w+K/v := by
  have hh : (0:ℝ) < 1/2 := by norm_num
  have e2 := logarithmic hw hm hW hm (hc.trans hb)
  have e3 := logarithmic hv hw hV hW hc
  have e4 := logarithmic hk hv hk hV hc
  have e5 := logarithmic hh hw hh hW (sub_pos.mpr hb)
  rw [add_div v]
  linarith only [cost,e2,e3,e4,e5]

/-- At most five labels are left in this part of the argument. -/
def FinishFive (v x : ℝ) : Prop :=
  x ≤ 1 - (1/2)/v ∨ x ≤ 77/50 - (3/2)/v ∨ x ≤ 52/25 - (7/2)/v

lemma triple_chain (hu : 0 < u) (hw : 0 < w) (hv : 0 < v) (f : FinishFive v A) :
    3-(u+1/2)/10-(w+1/2)/u-(v+1/2)/w + A ≤ 929/500 := by
  rcases f with f|f|f
  · have l := triple_loss (m := 10) (U := 62/10) (W := 33/10) (V := 13/10)
      (a := 62/100) (b := 54/100) (c := 39/100) (K := 1/2) (B := 11/5) hu hw hv
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  · have l := triple_loss (m := 10) (U := 73/10) (W := 48/10) (V := 27/10)
      (a := 73/100) (b := 66/100) (c := 56/100) (K := 3/2) (B := 27/10) hu hw hv
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have l := triple_loss (m := 10) (U := 85/10) (W := 68/10) (V := 49/10)
    (a := 85/100) (b := 79/100) (c := 72/100) (K := 7/2) (B := 13/4) hu hw hv
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

lemma double_chain (hw : 0 < w) (hv : 0 < v) (lim : w ≤ 6) (f : FinishFive v A) :
    9/4-(227/80+w)/10-(v+1/2)/w + A ≤ 929/500 := by
  rcases f with f|f|f
  · have l := double_loss (m := 10) (W := 45/10) (V := 15/10)
      (b := 45/100) (c := 34/100) (K := 1/2) (B := 6/5) hw hv
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    linarith
  · have l := double_loss (m := 10) (W := 59/10) (V := 30/10)
      (b := 59/100) (c := 50/100) (K := 3/2) (B := 5/3) hw hv
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    linarith
  have l := double_loss (m := 7) (W := 6) (V := 46/10)
    (b := 85/100) (c := 76/100) (K := 7/2) (B := 246/100) hw hv
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  linarith

end BlockStack

namespace BlockStack

variable {N : ℕ} {a : Layout N} {i j b : Fin N} {v A : ℝ}

lemma FinishFive.small (f : FinishFive v A) (hv : 0 < v) (lim : v ≤ 3) : A ≤ 21/20 := by
  rcases f with f|f|f
  · linarith [show 0 < (1/2)/v by positivity]
  · have : 1/2 ≤ (3/2)/v := (le_div_iff₀ hv).mpr (by linarith)
    linarith
  have : 7/6 ≤ (7/2)/v := (le_div_iff₀ hv).mpr (by linarith)
  linarith

lemma FinishFive.slope (f : FinishFive v A) (hv : 3 ≤ v) (lim : v ≤ 4) :
    5/4-3*v/20 + A ≤ 929/500 := by
  have hp : 0 < v := by linarith
  rcases f with f|f|f
  · linarith [show 0 < (1/2)/v by positivity]
  · have : 47/50 ≤ 3*v/20+(3/2)/v := by field_simp; linarith [sq_nonneg (v-47/15)]
    linarith
  have : 59/40 ≤ 3*v/20+(7/2)/v := by
    field_simp
    linarith [sq_nonneg (v-4)]
  linarith

lemma FinishFive.large (f : FinishFive v A) (hv : v ≤ 4) (hp : 0 < v) : A ≤ 121/100 := by
  rcases f with f|f|f
  · linarith [show 0 < (1/2)/v by positivity]
  · have : 3/8 ≤ (3/2)/v := (le_div_iff₀ hp).mpr (by linarith)
    linarith
  have : 7/8 ≤ (7/2)/v := (le_div_iff₀ hp).mpr (by linarith)
  linarith

lemma Layout.Good.tail_five (h : a.Good) (hb : 0 < a.level b) (hi : a.level b < a.level i)
    (hr : ∀ l, a.level l = a.level b → a.x l ≤ a.x b)
    (small : a.stock (a.level b) ≤ 5) :
    FinishFive (a.load b) (a.x i + 1/2 - a.pivot b) := by
  have cut := h.top_weight hb (m := 4) small
  norm_num at cut
  rcases cut with lim|five
  · obtain ⟨j,hj,hjr⟩ := h.row_above hi
    have jp : 0 < a.level j := by omega
    have ji : a.level j ≤ a.level i := by omega
    have sm : a.stock (a.level j) ≤ 3 := by
      rw [hj]
      rcases h.row_cases hb with lone|⟨_,two⟩
      · rw [lone] at lim
        have l : a.stock (a.level b) ≤ 4 := by exact_mod_cast lim
        have := Layout.stock_falls a b
        omega
      omega
    have jl : a.load j ≤ 3 := (h.in_stock jp).trans (by exact_mod_cast sm)
    rcases le_total (a.load b) (a.load j) with le|le
    · left
      have e : (1/2)/a.load b = 1/(2*a.load b) := div_div _ _ _
      rw [e]
      linarith [h.reset_fall hb hj hr le,h.three_of_four jp ji hjr (by omega) jl]
    have step := h.next_bound hb hj hr
    rw [min_eq_left le] at step
    have up := h.four_slope jp ji hjr (by omega)
    have pos := h.pos b
    right
    by_cases sm : 27*a.load b ≤ 100
    · left
      apply le_sub_iff_add_le.mpr
      have d := mul_nonneg (sub_nonneg.mpr (h.load_one j)) (sub_nonneg.mpr sm)
      have e := mul_le_mul_of_nonneg_left up pos.le
      field_simp at step ⊢
      linarith
    right
    have d := mul_nonneg (sub_nonneg.mpr jl) (sub_nonneg.mpr (le_of_not_ge sm))
    have e := mul_le_mul_of_nonneg_left up pos.le
    field_simp at step ⊢
    linarith
  right
  right
  have r := h.five_top hb hi.le hr small five
  rw [five]
  norm_num
  linarith

end BlockStack

namespace BlockStack

variable {N : ℕ} {a : Layout N} {i j b p : Fin N} {k : ℕ} {hN : 0 < N}

namespace Layout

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

/-- When just two blocks carry the row and its pressures are separated
by one unit, measure the positive lever from one unit below the larger
pressure. The second block contributes at most its excess. -/
lemma Good.far_pair (h : a.Good)
    (heq : (univ.filter fun l => a.level l = k+1) = {j,p})
    (gap : a.pivot p + 1 < a.pivot j) (hb : a.level b = k+2) :
    a.load b*(a.pivot b - a.pivot j + 1) ≤
      a.load j - 1/2 - 1/(2*a.load j) + a.load p/4 - 3/16 := by
  have ne : j ≠ p := by intro e; rw [e] at gap; linarith
  let z := a.pivot j-1
  have lever : a.lever (k+2) z ≤ a.incoming j z + a.incoming p z := by
    refine (h.lever_contact k z).trans ?_
    rw [← sum_filter,heq,sum_pair ne]
    exact le_rfl
  have l := h.lever_one hb z
  have west := h.excess p z
  rw [max_eq_right (by dsimp only [z]; linarith : a.pivot p-z ≤ 0),mul_zero] at west
  have east : a.incoming j z = a.load j - 1 + a.pivot j - a.x j := by
    have eq : a.incoming j z = ∑ t, a.f t j * (a.p t j-z) := by
      apply sum_congr rfl
      intro t _
      by_cases ze : a.f t j = 0
      · simp [ze]
      rw [max_eq_left (sub_nonneg.mpr (show z ≤ a.p t j by
        dsimp only [z]; linarith [(h.pivot_mem j).2,(h.edge t j ze).2.2.2.1]))]
    rw [eq,input_relative,← h.pivot_mul]
    dsimp only [z]
    ring
  dsimp only [z] at l west east lever
  linarith [h.highpoint j]

end Layout

lemma Critical.wide_four (c : Critical hN a i) (hj : a.level j = 3)
    (hr : ∀ l, a.level l = a.level j → a.x l ≤ a.x j)
    (hb : a.level b = 4) (m : a.stock 3 ≤ 7) (cap : a.load b = 5) :
    5*(a.pivot b - a.pivot j + 1) ≤ 3*a.load j/4 + 17/16 - 1/(2*a.load j) := by
  obtain ⟨t,p,ht,hp,g⟩ := c.third_wide
  have gap := g.trans_le (c.good.peak (c.full j) hr t (ht.trans hj.symm))
  have ne : j ≠ p := by intro e; rw [e] at gap; linarith
  have mass := c.good.in_stock (c.full b)
  rw [hb,cap] at mass
  have stocks := Layout.count_stock a 3
  rw [show 3+1 = (4:ℕ) from rfl] at stocks
  have m4 : 5 ≤ a.stock 4 := by exact_mod_cast mass
  have eq : (univ.filter fun l => a.level l = 3) = {j,p} := by
    apply (eq_of_subset_of_card_le _ _).symm
    · intro l hl
      rw [mem_insert,mem_singleton] at hl
      rcases hl with rfl|rfl <;> simp [hj,hp]
    rw [card_pair ne]
    change a.countRow 3 ≤ 2
    omega
  have load := c.good.row_load (by decide : 0 < (3:ℕ))
  rw [← sum_filter,eq,sum_pair ne] at load
  have le := c.good.far_pair (k := 2) eq gap hb
  rw [cap] at le
  have sm : (a.stock 3:ℝ) ≤ 7 := by exact_mod_cast m
  linarith

end BlockStack

namespace BlockStack

lemma price_five {u w : ℝ} (hu : 0 < u) (hw : 1 ≤ w) (lim : w ≤ 5) :
    69/100 ≤ u/10+(w+1/2)/u+1/(10*w)-3*w/20 := by
  have pos : 0 < w := by linarith
  have sec : 59/100+7*w/40 ≤ u/10+(w+1/2)/u := by
    field_simp
    linarith [sq_nonneg (u-5*(59/100+7*w/40)),
      mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr lim)]
  have low : 1/10 ≤ w/40+1/(10*w) := by
    field_simp
    linarith [sq_nonneg (w-2)]
  linarith

variable {N : ℕ} {a : Layout N} {i j b l : Fin N} {hN : 0 < N}

namespace Critical

/-- Above the third row a nondecreasing rightmost load forces the
resultant back. Use a second estimate when its new value is large. -/
lemma fall_three (c : Critical hN a i) (hn : (N:ℝ) = 11)
    (hb : a.level b = 2) (hj : a.level j = 3) (hl : a.level l = 4)
    (hr : ∀ t, a.level t = a.level b → a.x t ≤ a.x b)
    (jr : ∀ t, a.level t = a.level j → a.x t ≤ a.x j)
    (m : a.stock 3 ≤ 7) (rise : a.load j ≤ a.load l)
    (v : a.load l ≤ 4 ∨ a.load l = 5) :
    a.pivot l ≤ 19/25 ∧
    (3 ≤ a.load l → a.load l ≤ 4 → a.pivot l ≤ 5/4-3*a.load l/20) ∧
    (a.load l = 5 → a.pivot l ≤ 49/100) := by
  have h := c.good
  have bp := h.pos b
  have jp := h.pos j
  have step := h.reset_fall (c.full j) (by omega : a.level l = a.level j+1) jr rise
  have base := h.multi_pressure hb c.multi
  rw [hn,show (11:ℝ)-1=10 by norm_num] at base
  rcases le_total (a.load j) (a.load b) with down|up
  · have move := h.next_bound (c.full b) (by omega : a.level j = a.level b+1) hr
    rw [min_eq_left down] at move
    refine ⟨?_,?_,?_⟩
    · have l := loss3 (by norm_num : (0:ℝ) < 33/100) bp jp
        (by norm_num : (0:ℝ) < 10) (by norm_num)
      linarith
    · intro lo hi
      let z := a.x b - 1/2
      have a1 := h.lever_reset (k := 2) hj (by omega : a.level l = a.level j+1) jr rise z
      have a2 := h.lever_right (k := 1) hb (fun t ht => hr t (by omega))
      rw [show 2+1 = (3:ℕ) from rfl] at a1
      rw [show 1+2 = (3:ℕ) from rfl] at a2
      have a3 : (a.stock 3 : ℝ) ≤ 7 := by exact_mod_cast m
      have bd := h.rightmost_next (c.full b) hr (by omega : a.level j = a.level b+1)
      rw [Layout.Good.input_relative,← h.pivot_mul] at bd
      have q := h.pivot_next (c.full b) (by omega : a.level j = a.level b+1) hr
      have left := h.left_weight b
      rw [← h.pivot_mul] at left
      have s := skip_variable bp (h.load_one j) lo hi rise (t := a.pivot b - z)
        (d := a.pivot l-z)
        (by dsimp only [z] at *; linarith only [a1,a2,a3])
        (by dsimp only [z]; linarith only [bd,mul_le_mul_of_nonneg_left step jp.le,
          mul_div_cancel₀ (1:ℝ) (show 2*a.load j ≠ 0 by positivity)])
        (by dsimp only [z]; linarith) (by dsimp only [z]; linarith)
      linarith
    intro five
    have e := c.wide_four hj jr hl m five
    have price := price_five bp (h.load_one j) (by linarith)
    rw [show 1/(10*a.load j) = (1/(2*a.load j))/5 from by field_simp; ring] at price
    linarith
  have prev := h.reset_fall (c.full b) (by omega : a.level j = a.level b+1) hr up
  have cost : 2/5 ≤ a.load b/10 + 1/(2*a.load b) := by
    field_simp
    linarith [sq_nonneg (a.load b-2)]
  have last : 1/10 ≤ 1/(2*a.load j) := by
    rw [le_div_iff₀ (by linarith : 0 < 2*a.load j)]
    rcases v with v|v <;> linarith
  refine ⟨by linarith,fun a b => by linarith,fun _ => by linarith⟩

end Critical
end BlockStack

namespace BlockStack

variable {N : ℕ} {a : Layout N} {i j b l : Fin N} {hN : 0 < N}

namespace Critical

lemma fourth_stock (c : Critical hN a i) :
    a.stock 3 + 4 ≤ N ∧ a.stock 4 + 6 ≤ N := by
  have one := Layout.count_stock a 1
  have two := Layout.count_stock a 2
  have three := Layout.count_stock a 3
  rw [c.stock_one] at one
  have := c.count
  have := c.several
  have := c.third_count
  norm_num at one two three
  omega

lemma third_weight (c : Critical hN a i) (hj : a.level j = 3) :
    a.load j+1 ≤ (a.stock 3:ℝ) := by
  obtain ⟨p,q,hp,hq,ne⟩ := c.third_distinct
  obtain ⟨k,hk,nk⟩ : ∃ k, a.level k = 3 ∧ k ≠ j := by
    by_cases h : q = j
    · exact ⟨p,hp,ne.trans_eq h⟩
    exact ⟨q,hq,h⟩
  have sub : ({j,k} : Finset (Fin N)) ⊆ univ.filter (fun t => a.level t = 3) := by
    intro t ht
    rw [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl <;> simp [hj,hk]
  have sum := sum_le_sum_of_subset_of_nonneg (f := a.load) sub
    (fun t _ _ => (c.good.pos t).le)
  rw [sum_pair nk.symm, sum_filter,c.good.row_load (by decide : 0 < (3:ℕ))] at sum
  linarith [c.good.load_one k]

lemma eleven_upper (c : Critical hN a i) (hn : N = 11) :
    a.x i + 1/2 ≤ 929/500 := by
  have h := c.good
  have hi := c.taller
  have size : (N:ℝ) = 11 := by exact_mod_cast hn
  obtain ⟨b,hb,_,hbr,_⟩ := c.front
  obtain ⟨j,hj,hjr⟩ := h.row_above (b := b) (i := i) (by omega)
  obtain ⟨l,hl,hlr⟩ := h.row_above (b := j) (i := i) (by omega)
  have br : ∀ t, a.level t = a.level b → a.x t ≤ a.x b :=
    fun t ht => hbr t (by omega)
  have hj3 : a.level j = 3 := by omega
  have hl4 : a.level l = 4 := by omega
  have m : a.stock 3 ≤ 7 := by have := c.fourth_stock; omega
  have n : a.stock (a.level l) ≤ 5 := by rw [hl4]; have := c.fourth_stock; omega
  have lim : a.load j ≤ 6 := by
    have le : (a.stock 3:ℝ) ≤ 7 := by exact_mod_cast m
    linarith [c.third_weight hj3]
  have last := h.tail_five (c.full l) (by omega : a.level l < a.level i) hlr n
  rcases le_total (a.load l) (a.load j) with fall|rise
  · have step := h.next_bound (c.full j) hl hjr
    rw [min_eq_left fall] at step
    rcases le_total (a.load j) (a.load b) with down|up
    · have move := h.next_bound (c.full b) hj br
      rw [min_eq_left down] at move
      have base := h.multi_pressure hb c.multi
      rw [size,show (11:ℝ)-1=10 by norm_num] at base
      linarith only [base,move,step,triple_chain (h.pos b) (h.pos j) (h.pos l) last]
    have pos := h.pos b
    have bd := h.reset_two hb hj3 br up c.multi
    rw [size,show (11:ℝ)-1=10 by norm_num] at bd
    have cost : 7/5 ≤ a.load b/4 + 4*(1/(2*a.load b)) := by
      field_simp
      linarith [sq_nonneg (a.load b-14/5)]
    have rem : 4*(1/(2*a.load b)) ≤ (10-a.load j)*(1/(2*a.load b)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith only [cost,rem,bd,step,double_chain (h.pos j) (h.pos l) lim last]
  have v := h.top_weight (c.full l) (m := 4) n
  norm_num at v
  obtain ⟨small,mid,high⟩ := c.fall_three size hb hj3 hl4 br hjr m rise v
  rcases v with v|v
  · rcases le_total (a.load l) 3 with tiny|big
    · linarith [last.small (h.pos l) tiny]
    linarith [mid big v,last.slope big v]
  linarith [high v,h.five_top (c.full l) (by omega : a.level l ≤ a.level i) hlr n v]

lemma twelve (c : Critical hN a i) : 12 ≤ N := by
  by_contra hn
  have n : N = 11 := by have := c.eleven; omega
  subst N
  exact c.lost (Grid.eleven_win.mono (by linarith [c.eleven_upper rfl]))

end Critical

/-- Bounded form of the minimal-obstruction principle. -/
theorem through_wins {m : ℕ} (size : ∀ (M : ℕ) (hM : 0 < M) (b : Layout M) (j : Fin M),
    Critical hM b j → m < M) (hN : 0 < N) (hn : N ≤ m) :
    ∀ b : Layout N, b.Good → (∀ j, 0 < b.level j) → ∀ j, Wins hN (b.x j) := by
  have P : ∀ M, M ≤ m → ∀ hM : 0 < M, ∀ b : Layout M, b.Good → (∀ j, 0 < b.level j) →
      ∀ j, Wins hM (b.x j) := by
    intro M
    induction M using Nat.strong_induction_on with
    | h M ih =>
      intro hm hM b hb full j
      obtain ⟨k,_,hr⟩ := exists_max_image univ b.x ⟨j,mem_univ _⟩
      let S := univ.filter fun t => b.x t = b.x k
      obtain ⟨u,hu,low⟩ := exists_min_image S b.level ⟨k,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
      have far : ∀ t, b.x t ≤ b.x u := fun t => by
        rw [(mem_filter.mp hu).2]
        exact hr t (mem_univ _)
      have early : ∀ t, b.level t < b.level u → b.x t < b.x u := by
        intro t ht
        refine lt_of_le_of_ne (far t) ?_
        intro e
        have htk := e.trans (mem_filter.mp hu).2
        exact ht.not_ge (low t (mem_filter.mpr ⟨mem_univ _,htk⟩))
      by_contra fail
      exact hm.not_gt (size M hM b u
        ⟨hb,full,far,early,fun hx => fail (hx.mono (far j)),fun l lt => ih l lt (lt.le.trans hm)⟩)
  exact P N hn hN

theorem through {m : ℕ} (size : ∀ (M : ℕ) (hM : 0 < M) (b : Layout M) (j : Fin M),
    Critical hM b j → m < M) (hN : 0 < N) (hn : N ≤ m) : D N hN = D1 N hN :=
  by_block hN (fun b hb full j _ => through_wins size hN hn b hb full j)

theorem upto_eleven (hN : 0 < N) (hn : N ≤ 11) : D N hN = D1 N hN :=
  through (fun _ _ _ _ c => c.twelve) hN hn

end BlockStack

namespace BlockStack.Charge

variable {m t u w v g r k d C Q h : ℝ}

lemma triangle (hr : 0 ≤ r) (hg : 0 ≤ g) (hs : g+r ≤ 1) :
    r*(1-r-g)*g ≤ 1/27 := by
  have E := mul_nonneg (sq_nonneg (g-(1-r-g))) hr
  have F := mul_nonneg (sq_nonneg (r-1/3)) (show 0 ≤ 4/3-r by linarith)
  linarith

lemma from_left (hr : 0 ≤ r) (hg : 0 ≤ g) (hs : g+r ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    r*(1-r-g)*(t+g) ≤ (1-t)/27 + r*(1-r)*t := by
  have l := mul_le_mul_of_nonneg_right (triangle hr hg hs) (sub_nonneg.mpr ht')
  have e := mul_nonneg (mul_nonneg (mul_nonneg hr hg) (add_nonneg hr hg)) ht
  linarith

/-- Eliminate a gap variable and then a horizontal offset. -/
lemma square_bound (hs : 9/4 ≤ Q) :
    r*(1-r)*Q-3*r/2 ≤ Q/4-1/2 := by
  linarith [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg (r-1/2)),sq_nonneg (3*r-1/2)]

lemma west (hm : 11 ≤ m) (hk : 1/2 ≤ k) (hle : k+5 ≤ m)
    (hu : 0 < u) (lim : u+1 ≤ m) (budget : k+1/2 ≤ u*t) :
    9/4 ≤ u-1-k+(m-u-1)*t := by
  have h : (2*k+15/4)^2 ≤ 4*(m-1)*(k+1/2) := by
    rcases le_total k 6 with e|e
    · linarith [mul_nonneg (sub_nonneg.mpr hm) (by linarith : 0 ≤ k+1/2),
        mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr e)]
    linarith [mul_nonneg (sub_nonneg.mpr hle) (by linarith : 0 ≤ k+1/2)]
  apply le_of_mul_le_mul_left _ hu
  linarith [sq_nonneg (2*u-(2*k+15/4)),
    mul_le_mul_of_nonneg_left budget (show 0 ≤ m-u-1 by linarith)]

lemma circle (hm : 0 < m) (hu : 0 ≤ u) (ht : 0 ≤ t) (hc : 0 ≤ C)
    (eq : m*h = u+m*t+C) :
    u*t+(m-u)*(1-t)/27 + (u+(m-u)*t+C)/4 ≤ m*(h+1/2)^2/5 := by
  let b := (u+m*t)/m
  have eb : m*b=u+m*t := mul_div_cancel₀ _ hm.ne'
  have bh : 0 ≤ b := by unfold b; positivity
  have eb' : m*(h-b)=C := by linarith
  have e : 0 ≤ h-b := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ m*(h-b)) hm
  have lt : 4*(u*t) ≤ m*b^2 := by
    apply le_of_mul_le_mul_left _ hm
    linarith [sq_nonneg (u-m*t),congrArg (fun x : ℝ => x^2) eb]
  have r : 0 ≤ 7/2160*(b-2)^2 + (h-b)*(2*b/5-1/20) + (h-b)^2/5 := by
    rcases le_total (1/8) b with l|l
    · linarith [mul_nonneg e (by linarith : 0 ≤ 2*b/5-1/20),
        sq_nonneg (b-2),sq_nonneg (h-b)]
    linarith [sq_nonneg (h-b-1/8),mul_nonneg e bh,sq_nonneg b]
  linarith [mul_nonneg hm.le r]

lemma jump (hm : 11 ≤ m) (hu : 0 < u) (lim : u+1 ≤ m) (hw : 1 ≤ w)
    (sm : w+5 ≤ m) (ht : 0 ≤ t) (_ht' : t ≤ 1)
    (hc : 0 ≤ C) (eq : m*h = u+m*t+C)
    (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hd : 0 ≤ d) (top : d ≤ 1-1/(2*w)) (moment : w*d ≤ u*t-1)
    (bound : v*d ≤ u*t-1 + r*(1-r)*(u-w-1+(m-u-1)*t+C) - 3*r/2 +
      (m-u-1)*((1-t)/27)) :
    v*d + 7/4 + 1/(8*(1-d)) ≤ m*(h+1/2)^2/5 := by
  have pos : 0 < w := by linarith
  have low : 0 < 1-d := by linarith [show 0 < 1/(2*w) by positivity]
  let k := (1/2)/(1-d)
  have he : k*(1-d)=1/2 := div_mul_cancel₀ _ low.ne'
  have hk : 1/2 ≤ k := by unfold k; rw [le_div_iff₀ low]; linarith
  have le : k ≤ w := by
    rw [le_sub_comm,le_sub_comm] at top
    apply le_of_mul_le_mul_right _ low
    linarith [mul_le_mul_of_nonneg_left top pos.le,
      mul_div_cancel₀ (1:ℝ) (show 2*w ≠ 0 by positivity)]
  have b : k+1/2 ≤ u*t := by linarith [mul_le_mul_of_nonneg_right le hd]
  have s := west hm hk (by linarith : k+5 ≤ m) hu lim b
  have p := square_bound (r := r) (show 9/4 ≤ u-1-k+(m-u-1)*t+C by linarith)
  have e : k/4 = 1/(8*(1-d)) := by
    unfold k
    field_simp
    ring
  have cr := circle (by linarith : 0 < m) hu.le ht hc eq
  linarith only [e,p,cr,bound,ht,mul_nonneg (mul_nonneg hr (sub_nonneg.mpr hr')) ht,
    mul_le_mul_of_nonneg_left le (mul_nonneg hr (sub_nonneg.mpr hr'))]

end BlockStack.Charge

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j u v k : Fin N} {L r g t C m : ℝ}

lemma Good.left_nonneg (h : a.Good) (i j : Fin N) :
    0 ≤ a.f i j*(a.p i j-(a.x j-1/2)) := by
  by_cases hn : a.f i j = 0
  · simp [hn]
  exact mul_nonneg (h.nn i j) (sub_nonneg.mpr (h.edge i j hn).2.2.2.1)

namespace FirstTwo

lemma below (s : a.FirstTwo u v) (h : a.Good) (hk : a.level k = 3)
    (hL : L = a.x u-1/2) :
    a.load k*(a.pivot k-L) ≤ a.f k u*(a.p k u-L) := by
  rw [← h.relative (i := k) (by omega)]
  calc
    _ ≤ ∑ j, if j = u then a.f k u*(a.p k u-L) else 0 := by
      apply sum_le_sum
      intro j _
      by_cases ju : j = u
      · simp [ju]
      rw [if_neg ju]
      by_cases nz : a.f k j = 0
      · simp [nz]
      obtain ⟨_,he,_,_,hp⟩ := h.edge k j nz
      apply mul_nonpos_of_nonneg_of_nonpos (h.nn k j)
      by_cases jv : j = v
      · subst j; linarith [s.sep]
      linarith [s.rest j (by omega) ju jv,s.sep]
    _ = _ := by simp

lemma passthru (s : a.FirstTwo u v) (h : a.Good) (hk : a.level k = 3)
    (hL : L = a.x u-1/2) (lo : L ≤ a.x k-1/2) :
    a.incoming k L + a.x k-L ≤ a.f k u*(a.p k u-L) := by
  have e : a.incoming k L = ∑ i, a.f i k * (a.p i k-L) := by
    apply sum_congr rfl
    intro i _
    by_cases zero : a.f i k = 0
    · simp [zero]
    have ge := lo.trans (h.edge i k zero).2.2.2.1
    rw [max_eq_left (sub_nonneg.mpr ge)]
  rw [e,Good.input_relative,← h.pivot_mul]
  linarith [s.below h hk hL]

lemma outer_force (s : a.FirstTwo u v) (h : a.Good) (hk : a.level k = 3)
    (hL : L = a.x u-1/2) (hi : L < a.x k+1/2) (z : ℝ) :
    a.load k*(a.pivot k-z) = a.f k u*(a.p k u-z)+a.f k v*(a.p k v-z) := by
  rw [← h.relative (i := k) (by omega),← sum_pair s.ne
    (f := fun j => a.f k j * (a.p k j-z))]
  symm
  apply sum_subset (subset_univ _)
  intro j _ nj
  simp only [mem_insert, mem_singleton, not_or] at nj
  by_cases nz : a.f k j = 0
  · simp [nz]
  obtain ⟨_,he,⟨hp,_⟩,_,hq⟩ := h.edge k j nz
  linarith [s.rest j (by omega) nj.1 nj.2,s.sep]

lemma other (s : a.FirstTwo u v) (h : a.Good)
    (hL : L = a.x u-1/2) (hr : r = a.x k+1/2-L)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ht : t = a.pivot u-L)
    (wt : a.load v ≤ m-a.load u-1)
    (hc : 0 ≤ C) (hc' : a.load v*(a.pivot v-(a.pivot u-1)) ≤ C) :
    r*(a.f k v*(a.p k v-(a.x k-1/2))) ≤
      r*(1-r)*((m-a.load u-1)*t+C)+(m-a.load u-1)*((1-t)/27) := by
  have ht0 : 0 ≤ t := by linarith [(h.pivot_strict u).1]
  have ht1 : t ≤ 1 := by linarith [(h.pivot_strict u).2]
  have hm : 0 ≤ m-a.load u-1 := (h.pos v).le.trans wt
  have nn := mul_nonneg hr0 (sub_nonneg.mpr hr1)
  by_cases zero : a.f k v = 0
  · rw [zero,zero_mul,mul_zero]
    exact add_nonneg (mul_nonneg nn (add_nonneg (mul_nonneg hm ht0) hc))
      (mul_nonneg hm (div_nonneg (sub_nonneg.mpr ht1) (by norm_num)))
  let g := L-(a.x v+1/2)
  obtain ⟨_,_,⟨hp,_⟩,hl,hh⟩ := h.edge k v zero
  have hg : 0 ≤ g := by dsimp [g]; linarith [s.sep]
  have hs : g+r ≤ 1 := by dsimp [g]; linarith
  have sec : a.p k v-(a.x k-1/2) ≤ (1-r-g)*(a.p k v-(a.x v-1/2)) := by
    unfold g
    rw [hr]
    linarith [mul_nonneg (show 0 ≤ a.x k-a.x v by dsimp [g] at hg; linarith)
      (sub_nonneg.mpr hh)]
  have sum := single_le_sum (f := fun i => a.f i v*(a.p i v-(a.x v-1/2)))
    (fun i _ => h.left_nonneg i v) (mem_univ k)
  rw [Good.input_relative,← h.pivot_mul] at sum
  have bill : a.f k v*(a.p k v-(a.x v-1/2)) ≤ (m-a.load u-1)*(t+g)+C := by
    have e := mul_le_mul_of_nonneg_right wt (add_nonneg ht0 hg)
    rw [ht] at e
    dsimp [g] at e ⊢
    rw [ht]
    linarith
  have edge := mul_le_mul_of_nonneg_left sec (h.nn k v)
  have pay := mul_le_mul_of_nonneg_left bill (show 0 ≤ 1-r-g by linarith)
  have low : a.f k v*(a.p k v-(a.x k-1/2)) ≤ (1-r-g)*((m-a.load u-1)*(t+g)+C) := by
    linarith only [edge,pay]
  linarith only [mul_le_mul_of_nonneg_left low hr0,
    mul_le_mul_of_nonneg_left (Charge.from_left hr0 hg hs ht0 ht1) hm,
    mul_nonneg (mul_nonneg hr0 hg) hc]

end FirstTwo
end BlockStack.Layout

namespace BlockStack.Layout.FirstTwo

variable {N : ℕ} {a : Layout N} {i j u v k : Fin N} {L r t C m A : ℝ}

lemma middle (s : a.FirstTwo u v) (h : a.Good)
    (hj : a.level j = 3) (hk : a.level k = 3) (hL : L = a.x u-1/2)
    (right : L < a.x j-1/2) (lo : a.x k-1/2 < L) (hi : L < a.x k+1/2)
    (hr : r = a.x k+1/2-L) (ht : t = a.pivot u-L)
    (wt : a.load v ≤ m-a.load u-1) (hc : 0 ≤ C)
    (hc' : a.load v*(a.pivot v-(a.pivot u-1)) ≤ C) :
    a.incoming k L ≤ a.f k u*(a.p k u-L) +
      (r*(1-r)*(a.load u-a.load j-1+(m-a.load u-1)*t+C) - r/2 +
       (m-a.load u-1)*((1-t)/27)) := by
  have ne : j ≠ k := by intro e; rw [e] at right; linarith
  have r0 : 0 ≤ r := by linarith
  have r1 : r ≤ 1 := by linarith
  have fe := (h.higher (b := u) (by rw [s.right]; decide)
    (i := j) (by rw [hj,s.right]) (fun i hi => s.first i (hi.trans s.right))
    (by linarith)).1
  have le : a.f k u ≤ a.load u-a.load j-1 := by
    have e := sum_le_sum_of_subset_of_nonneg (f := fun i => a.f i u)
      (subset_univ ({j,k} : Finset _)) (fun i _ _ => h.nn i u)
    rw [sum_pair ne,fe] at e
    unfold load at *
    linarith
  have other := s.other (k := k) h hL hr r0 r1 ht wt hc hc'
  have inc := h.incoming_mid (j := k) (z := L) ⟨lo.le,hi.le⟩
  rw [s.outer_force h hk hL hi,← hr] at inc
  have east := h.left_nonneg k u
  rw [← hL] at east
  have same : a.p k u - (a.x k - 1/2) = a.p k u-L+(1-r) := by linarith
  rw [same] at inc
  linarith only [inc,other,mul_le_mul_of_nonneg_left le (mul_nonneg r0 (sub_nonneg.mpr r1)),
    mul_nonneg (sub_nonneg.mpr r1) east]

lemma pass_total (s : a.FirstTwo u v) (h : a.Good) (hj : a.level j = 3)
    (hi : a.level i = 4) (hL : L = a.x u-1/2) (ht : t = a.pivot u-L)
    (right : L+r ≤ a.x j-1/2) (hr : 0 ≤ r)
    (outside : ∀ l, a.level l = 3 → a.x l-1/2 < L → L < a.x l+1/2 → l = k)
    (fee : a.incoming k L ≤ a.f k u*(a.p k u-L)+A) (ne : k ≠ j) (hk : a.level k = 3) :
    a.load i*(a.pivot i-L) ≤ a.load u*t-1-r+A := by
  have point : ∀ l, (if a.level l = 3 then a.incoming l L else 0) +
      (if l = j then 1/2+r else 0) ≤ a.f l u*(a.p l u-L)+(if l = k then A else 0) := by
    intro l
    by_cases lj : l = j
    · subst l
      rw [if_pos hj,if_pos rfl,if_neg ne.symm]
      linarith [s.passthru h hj hL (by linarith)]
    rw [if_neg lj]
    by_cases lk : l = k
    · subst l
      rw [if_pos hk,if_pos rfl,add_zero]
      exact fee
    rw [if_neg lk,add_zero,add_zero]
    have nn := h.left_nonneg l u
    rw [← hL] at nn
    split
    next hl =>
      rcases le_or_gt L (a.x l-1/2) with e|e
      · linarith [s.passthru h hl hL e]
      have upper : a.x l+1/2 ≤ L := le_of_not_gt fun g => lk (outside l hl e g)
      rw [h.incoming_left upper]
      exact nn
    exact nn
  have sum := sum_le_sum (s := univ) (fun l _ => point l)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,Good.input_relative,
    ← h.pivot_mul] at sum
  have up : a.lever 4 L ≤ ∑ j, if a.level j = 3 then a.incoming j L else 0 :=
    h.lever_contact 2 L
  rw [ht]
  linarith only [sum,up,h.lever_one hi L,hL]

end BlockStack.Layout.FirstTwo

namespace BlockStack.Layout.FirstTwo

variable {N : ℕ} {a : Layout N} {i j u v k : Fin N} {L r t C m : ℝ}

lemma tally (s : a.FirstTwo u v) (h : a.Good)
    (hj : a.level j = 3) (hi : a.level i = 4) (hL : L = a.x u-1/2)
    (jr : ∀ l, a.level l = a.level j → a.x l ≤ a.x j)
    (rise : a.load j ≤ a.load i) (ht : t = a.pivot u-L)
    (wt : a.load v ≤ m-a.load u-1) (hc : 0 ≤ C)
    (hc' : a.load v*(a.pivot v-(a.pivot u-1)) ≤ C) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ a.load i*(a.pivot i-L) ≤ a.load u*t-1 +
      r*(1-r)*(a.load u-a.load j-1+(m-a.load u-1)*t+C) - 3*r/2 +
      (m-a.load u-1)*((1-t)/27) := by
  have rest : 0 ≤ (m-a.load u-1)*((1-t)/27) := mul_nonneg ((h.pos v).le.trans wt)
    (div_nonneg (by linarith [(h.pivot_strict u).2]) (by norm_num))
  have small : a.load i*(a.pivot i-L) ≤ a.load u*t-1 → ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧
      a.load i*(a.pivot i-L) ≤ a.load u*t-1 +
      r*(1-r)*(a.load u-a.load j-1+(m-a.load u-1)*t+C) - 3*r/2 +
      (m-a.load u-1)*((1-t)/27) := by
    intro le
    exact ⟨0,le_rfl,zero_le_one,by linarith only [rest,le]⟩
  rcases le_or_gt (a.x j-1/2) L with left|right
  · apply small
    have le := h.rightmost_next (by omega : 0 < a.level j) jr
      (by omega : a.level i = a.level j+1)
    rw [Good.input_relative,← h.pivot_mul] at le
    have e := h.lever_right (k := 1) s.right s.first
    have b := h.lever_one hj L
    rw [← hL] at e
    rw [ht]
    change a.lever 3 L + 1/2 ≤ _ at e
    linarith only [le,b,e,mul_le_mul_of_nonneg_right rise (sub_nonneg.mpr left)]
  by_cases cross : ∃ k, a.level k = 3 ∧ a.x k-1/2 < L ∧ L < a.x k+1/2
  · obtain ⟨k,hk,lo,up⟩ := cross
    have ne : k ≠ j := by intro e; rw [e] at lo; linarith
    have side := h.sep _ _ ne (by omega) (by omega)
    rw [abs_of_nonpos (sub_nonpos.mpr (jr k (by omega)))] at side
    let r := a.x k+1/2-L
    have r0 : 0 ≤ r := by dsimp [r]; linarith
    have r1 : r ≤ 1 := by dsimp [r]; linarith
    have fee := s.middle h hj hk hL right lo up (r := r) rfl ht wt hc hc'
    have one : ∀ l, a.level l = 3 → a.x l-1/2 < L → L < a.x l+1/2 → l = k := by
      intro l hl l1 l2
      by_contra nl
      have sep := h.sep _ _ nl (by omega) (by omega)
      rcases le_total (a.x l) (a.x k) with e|e
      · rw [abs_of_nonpos (sub_nonpos.mpr e)] at sep
        linarith
      rw [abs_of_nonneg (sub_nonneg.mpr e)] at sep
      linarith
    have sum := s.pass_total h hj hi hL ht (by dsimp only [r]; linarith) r0 one fee ne hk
    exact ⟨r,r0,r1,by linarith only [sum]⟩
  apply small
  obtain ⟨k,hk,ne⟩ := h.second_in_row (by omega : 0 < a.level j)
    (by omega : a.level i = a.level j+1) rise
  have fee : a.incoming k L ≤ a.f k u*(a.p k u-L)+0 := by
    rcases le_or_gt L (a.x k-1/2) with e|e
    · linarith [s.passthru h (hk.trans hj) hL e]
    have stop : a.x k+1/2 ≤ L := le_of_not_gt fun l => cross ⟨k,hk.trans hj,e,l⟩
    rw [h.incoming_left stop,add_zero,hL]
    exact h.left_nonneg k u
  have sum := s.pass_total h hj hi hL ht (r := 0) (by linarith) le_rfl
    (fun l hl lo up => (cross ⟨l,hl,lo,up⟩).elim) fee ne (hk.trans hj)
  linarith only [sum]

end BlockStack.Layout.FirstTwo

namespace BlockStack.Layout

variable {N : ℕ} {a : Layout N} {i j u v : Fin N} {m L t C : ℝ}

lemma Good.first_two (h : a.Good) (hw : ¬ a.Narrow) : ∃ u v, a.FirstTwo u v := by
  obtain ⟨i,j,hi,hj,ne⟩ : ∃ i j, a.level i = 2 ∧ a.level j = 2 ∧ i ≠ j := by
    by_contra hn
    apply hw
    intro i j hi hj
    have e : i = j := by_contra fun ne => hn ⟨i,j,hi,hj,ne⟩
    rw [e]
    linarith
  let T := univ.filter fun k => a.level k = 2
  obtain ⟨u,hu,top⟩ := exists_max_image T a.x ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hu' := (mem_filter.mp hu).2
  have hr : ∀ l, a.level l = 2 → a.x l ≤ a.x u := fun l hl =>
    top l (mem_filter.mpr ⟨mem_univ _,hl⟩)
  let S := univ.filter fun k => a.level k = 2 ∧ k ≠ u
  have ex : S.Nonempty := by
    by_cases ju : j = u
    · exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi,ne.trans_eq ju⟩⟩
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj,ju⟩⟩
  obtain ⟨v,hv,mx⟩ := exists_max_image S a.x ex
  obtain ⟨hit,vu⟩ := (mem_filter.mp hv).2
  have e := h.sep v u vu (by omega) (hit.trans hu'.symm)
  rw [abs_of_nonpos (sub_nonpos.mpr (hr v hit))] at e
  refine ⟨u,v,hu',hit,hr,by linarith,?_⟩
  intro l hl lu lv
  have le := mx l (mem_filter.mpr ⟨mem_univ _,hl,lu⟩)
  have f := h.sep l v lv (by omega) (hl.trans hit.symm)
  rw [abs_of_nonpos (sub_nonpos.mpr le)] at f
  linarith

namespace FirstTwo

lemma estimate (s : a.FirstTwo u v) (h : a.Good)
    (many : ¬ ∃! k, a.level k = 1) (hm : m = (N:ℝ)-1) :
    (a.stock 3:ℝ)+3 ≤ m ∧ a.load v ≤ m-a.load u-1 ∧
    0 ≤ m*(1-a.pivot u)-a.load u-1/2 ∧
    a.load v*(a.pivot v-(a.pivot u-1)) ≤ m*(1-a.pivot u)-a.load u-1/2 := by
  have stock2 := (h.base_budget s.right many).1
  have upper : (a.stock 3:ℝ)+2 ≤ (a.stock 2:ℝ) := by
    have sz := stock_two (s.next.trans s.right.symm) s.ne.symm
    rw [s.right] at sz
    exact_mod_cast sz
  have wt : a.load v ≤ m-a.load u-1 := by linarith [s.weight h]
  have low := mul_nonneg (show 0 ≤ m-(1+a.load u+a.load v) by linarith)
    (show 0 ≤ 1-a.pivot u by linarith [h.pivot_ceiling s.right])
  obtain ⟨nn,le⟩ := s.waste_nn h
  unfold waste shortfall at *
  refine ⟨by linarith,wt,by linarith,by linarith⟩

lemma rise (s : a.FirstTwo u v) (h : a.Good) (many : ¬ ∃! k, a.level k = 1)
    (hm : m = (N:ℝ)-1) (hm' : 11 ≤ m) (hj : a.level j = 3) (hi : a.level i = 4)
    (jr : ∀ l, a.level l = a.level j → a.x l ≤ a.x j) (up : a.load j ≤ a.load i)
    (hL : L = a.x u-1/2) (ht : t = a.pivot u-L) :
    a.load i+5 ≤ m ∧ a.pivot i-L ≤ 1-1/(2*a.load j) ∧
    a.load j*(a.pivot i-L) ≤ a.load u*t-1 ∧
    (0 ≤ a.pivot i-L →
      a.load i*(a.pivot i-L)+7/4+1/(8*(1-(a.pivot i-L))) ≤
        m*(1-L-1/(2*m)+1/2)^2/5) := by
  obtain ⟨stock,wt,nc,sc⟩ := s.estimate h many hm
  have size := h.reset_stock (by omega : 0 < a.level j)
    (by omega : a.level i = a.level j+1) up
  rw [hi,hj] at size
  have sz : (a.stock 4:ℝ)+2 ≤ (a.stock 3:ℝ) := by exact_mod_cast size
  have inside := h.in_stock (by omega : 0 < a.level i)
  rw [hi] at inside
  have mass : a.load i+5 ≤ m := by linarith
  have rel : a.level j = a.level u+1 := by rw [hj,s.right]
  have hu : 0 < a.level u := by rw [s.right]; decide
  have br : ∀ l, a.level l = a.level u → a.x l ≤ a.x u :=
    fun k hk => s.first k (hk.trans s.right)
  have drop := h.reset_fall (by omega : 0 < a.level j)
    (by omega : a.level i = a.level j+1) jr up
  have top : a.pivot i-L ≤ 1-1/(2*a.load j) := by
    linarith [h.pivot_next hu rel br]
  have w := h.pos j
  have step := h.rightmost_next hu br rel
  rw [Good.input_relative,← h.pivot_mul,← hL] at step
  have moment : a.load j*(a.pivot i-L) ≤ a.load u*t-1 := by
    rw [ht]
    linarith [mul_le_mul_of_nonneg_left drop w.le,
      mul_div_cancel₀ (1:ℝ) (show 2*a.load j ≠ 0 by positivity)]
  refine ⟨mass,top,moment,fun hd => ?_⟩
  obtain ⟨r,r0,r1,edge⟩ := s.tally h hj hi hL jr up ht wt nc sc
  refine Charge.jump hm' (h.pos u) (by linarith [h.pos v]) (h.load_one j)
    (by linarith) (by linarith [(h.pivot_strict u).1] : 0 ≤ t)
    (by linarith [(h.pivot_strict u).2]) nc ?_ r0 r1 hd top moment edge
  rw [ht]
  linarith [mul_div_cancel₀ (1:ℝ) (show 2*m ≠ 0 by linarith)]

end FirstTwo
end BlockStack.Layout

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

namespace BlockStack.Charge

open Real

variable {x y d a r z D k l : ℝ}

noncomputable def arc (a r x : ℝ) : ℝ := x-a*log x+r*log (1-x)

lemma arc_diff (ha : a = z*D) (hr : r = (1-z)*(1-D)) (hx : 0 < x) (hx' : x < 1) :
    HasDerivAt (arc a r) ((x-z)*(D-x)/(x*(1-x))) x := by
  have n : 0 < 1-x := by linarith
  have e := ((hasDerivAt_id' x).const_sub 1).log n.ne'
  unfold arc
  convert! ((hasDerivAt_id' x).sub ((hasDerivAt_log hx.ne').const_mul a)).add
    (e.const_mul r) using 1
  rw [ha,hr]
  field_simp
  ring

lemma arc_up (ha : a = z*D) (hr : r = (1-z)*(1-D))
    (hx : 0 < x) (hy : y < 1) (le : x ≤ y) (l : z ≤ x) (h : y ≤ D) :
    arc a r x ≤ arc a r y := by
  refine increase (g := fun t => (t-z)*(D-t)/(t*(1-t))) le
    (fun t ht => arc_diff ha hr (hx.trans_le ht.1) (ht.2.trans_lt hy)) ?_
  intro t ht
  exact div_nonneg
    (mul_nonneg (sub_nonneg.mpr (l.trans ht.1)) (sub_nonneg.mpr (ht.2.trans h)))
    (mul_nonneg (hx.le.trans ht.1) (sub_nonneg.mpr (ht.2.trans hy.le)))

lemma arc_down (ha : a = z*D) (hr : r = (1-z)*(1-D))
    (hx : 0 < x) (hy : y < 1) (le : x ≤ y) (order : z ≤ D)
    (side : y ≤ z ∨ D ≤ x) : arc a r y ≤ arc a r x := by
  refine neg_le_neg_iff.mp (increase (f := fun t => -arc a r t)
    (g := fun t => -((t-z)*(D-t)/(t*(1-t)))) le (fun t ht =>
      (arc_diff ha hr (hx.trans_le ht.1) (ht.2.trans_lt hy)).neg) ?_)
  intro t ht
  apply neg_nonneg.mpr
  refine div_nonpos_of_nonpos_of_nonneg ?_
    (mul_nonneg (hx.le.trans ht.1) (sub_nonneg.mpr (ht.2.trans hy.le)))
  rcases side with s|s
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ht.2.trans s))
      (sub_nonneg.mpr (ht.2.trans (s.trans order)))
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (order.trans (s.trans ht.1)))
    (sub_nonpos.mpr (s.trans ht.1))

lemma arc_cmp (ha : 0 < a) (hr : 0 < r) (hx : 0 < x) (hx' : x < 1)
    (hy : 0 < y) (hy' : y < 1)
    (check : x-y+a*cap y x+r*cap (1-x) (1-y) ≤ 0) : arc a r x ≤ arc a r y := by
  unfold arc
  linarith only [check,mul_le_mul_of_nonneg_left (log_cap hy hx) ha.le,
    mul_le_mul_of_nonneg_left (log_cap (sub_pos.mpr hx') (sub_pos.mpr hy')) hr.le]

lemma arc_front (ha : a = z*D) (hr : r = (1-z)*(1-D)) (ha' : 0 < a) (hr' : 0 < r)
    (order : z ≤ D) (hk : 0 < k) (hl : l < 1) (top : l ≤ D)
    (check : l-k+a*cap k l+r*cap (1-l) (1-k) ≤ 0) (lo : k ≤ d) (hi : d ≤ l) :
    arc a r d ≤ arc a r k := by
  rcases le_total d z with e|e
  · exact arc_down ha hr hk (hi.trans_lt hl) lo order (Or.inl e)
  exact (arc_up ha hr (hk.trans_le lo) hl hi e top).trans
    (arc_cmp ha' hr' (hk.trans_le (lo.trans hi)) hl hk ((lo.trans hi).trans_lt hl) check)

lemma arc_back (ha : a = z*D) (hr : r = (1-z)*(1-D)) (ha' : 0 < a) (hr' : 0 < r)
    (order : z ≤ D) (hk : 0 < k) (hd : D < 1) (hk' : k ≤ D)
    (check : k-D+a*cap D k+r*cap (1-k) (1-D) ≤ 0) (lo : k ≤ d) (hi : d < 1) :
    arc a r d ≤ arc a r D := by
  rcases le_total d z with e|e
  · exact (arc_down ha hr hk hi lo order (Or.inl e)).trans
      (arc_cmp ha' hr' hk (hk'.trans_lt hd) (hk.trans_le hk') hd check)
  rcases le_total d D with f|f
  · exact arc_up ha hr (hk.trans_le lo) hd f e le_rfl
  exact arc_down ha hr (hk.trans_le hk') hi f order (Or.inr le_rfl)

end BlockStack.Charge

namespace BlockStack.Charge

variable {N : ℕ} {a : Layout N} {i j b l u v : Fin N}
variable {m w t y C : ℝ}

lemma alternatives {u : ℝ} (hu : 0 < u) (hw : 3 ≤ m-w) :
    37/50+4/25*(m-w) ≤ u/4+(m-w)*(1/(2*u)) ∨
    7/4 ≤ u/4+(m-w)*(1/(2*u)) := by
  rcases le_total (m-w) (25/4) with e|e
  · left
    field_simp
    linarith [sq_nonneg (u-2*(37/50+4/25*(m-w))),
      mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr e)]
  right
  field_simp
  linarith [sq_nonneg (u-7/2)]

lemma savings {u : ℝ} (hm : 0 < m) (hu : 0 < u) (ht : 0 ≤ t)
    (hc : 0 ≤ C) (eq : m*y = u+m*t+C) :
    0 < y ∧ 4*(u*t) ≤ m*y^2 := by
  have b : 0 < y := pos_of_mul_pos_right (by linarith [mul_nonneg hm.le ht] : 0 < m*y) hm.le
  have e : u+m*t ≤ m*y := by linarith
  refine ⟨b,?_⟩
  apply le_of_mul_le_mul_left _ hm
  linarith [sq_nonneg (u-m*t),pow_le_pow_left₀ (by positivity) e 2]

inductive Form (m v q x : ℝ) : Prop where
  | chain (u w : ℝ) (hu : 0 < u) (hw : 0 < w)
    (le : x ≤ 5-(u+1/2)/m-(w+1/2)/u-(v+1/2)/w-(q+1/2)/v-1/(2*q))
  | low (w : ℝ) (hw : 0 < w)
    (le : x ≤ 409/100-(871/400)/m-(21/25)*(w/m)-(v+1/2)/w-(q+1/2)/v-1/(2*q))
  | high (w : ℝ) (hw : 0 < w)
    (le : x ≤ 17/4-(51/16)/m-w/m-(v+1/2)/w-(q+1/2)/v-1/(2*q))
  | zero (h : ℝ) (hh : 0 < h) (lim : 2 ≤ m*h^2) (sz : v+5 ≤ m)
    (le : x ≤ 3-h-1/(2*m)-(q+1/2)/v-1/(2*q))
  | small (h : ℝ) (hh : 0 < h) (lim : 4 ≤ m*h^2) (sz : v+5 ≤ m)
    (le : x ≤ 63/20-h-1/(2*m)-(q+1/2)/v-1/(2*q))
  | jump (H d : ℝ) (hH : 0 < H) (hd : 3/20 ≤ d) (hd' : d < 1)
    (lim : v*d+7/4+1/(8*(1-d)) ≤ m*H^2/5)
    (le : x ≤ 7/2+d-H-1/(2*m)-(q+1/2)/v-1/(2*q))

lemma recover (h : a.Good) (s : a.FirstTwo u v) (many : ¬ ∃! k, a.level k = 1)
    (hm : m = (N:ℝ)-1) (hm' : 11 ≤ m) (hj : a.level j = 3) (hl : a.level l = 4)
    (jr : ∀ k, a.level k = a.level j → a.x k ≤ a.x j) (up : a.load j ≤ a.load l)
    (top : a.x i+1/2 ≤ a.pivot l+2-(a.load i+1/2)/a.load l-1/(2*a.load i)) :
    Form m (a.load l) (a.load i) (a.x i+1/2) := by
  let L := a.x u-1/2
  let t := a.pivot u-L
  let y := 1-L-1/(2*m)
  obtain ⟨_,_,nc,_⟩ := s.estimate h many hm
  obtain ⟨size,drop,low,fee⟩ := s.rise h many hm hm' hj hl jr up (L := L) rfl (t := t) rfl
  have ht : 0 ≤ t := by dsimp [t,L]; linarith [(h.pivot_strict u).1]
  obtain ⟨pos,lim⟩ := savings (by linarith : 0 < m) (h.pos u) ht nc
    (y := y) (by dsimp only [t,y]; linarith
      [mul_div_cancel₀ (1:ℝ) (show 2*m ≠ 0 by linarith)])
  rcases le_total (a.pivot l-L) 0 with left|right
  · have le := h.left_weight u
    rw [← h.pivot_mul] at le
    refine Form.zero y pos ?_ size (by dsimp only [y]; linarith)
    dsimp only [t,L] at lim
    linarith only [lim,le]
  rcases le_total (a.pivot l-L) (3/20) with sm|lg
  · exact Form.small y pos (by linarith [mul_nonneg (h.pos j).le right])
      size (by dsimp only [y]; linarith)
  exact Form.jump (y+1/2) (a.pivot l-L) (by positivity) lg
    (by linarith [one_div_pos.mpr (mul_pos (by norm_num : (0:ℝ)<2) (h.pos j))])
    (fee right) (by dsimp only [y]; linarith)

lemma forms (h : a.Good) (many : ¬ ∃! k, a.level k = 1) (wide : ¬ a.Narrow)
    (hm : m = (N:ℝ)-1) (hm' : 11 ≤ m) (hi : a.level i = 5)
    (hl : a.level l = 4) (lr : ∀ k, a.level k = a.level l → a.x k ≤ a.x l)
    (hx : a.x l < a.x i) : Form m (a.load l) (a.load i) (a.x i+1/2) := by
  have top : a.x i+1/2 ≤ a.pivot l+2-(a.load i+1/2)/a.load l-1/(2*a.load i) := by
    linarith [h.lowpoint i,h.step_right (by omega : 0 < a.level l)
      (by omega : a.level i = a.level l+1) lr hx]
  obtain ⟨j,hj,hlj,jr⟩ := h.under (i := l) (by omega)
  obtain ⟨u,v,s⟩ := h.first_two wide
  have hj' : a.level j = 3 := by omega
  rcases le_total (a.load l) (a.load j) with fall|up
  · have step := h.next_bound hj hlj jr
    rw [min_eq_left fall] at step
    have hu : 0 < a.level u := by rw [s.right]; decide
    have ur : ∀ k, a.level k = a.level u → a.x k ≤ a.x u :=
      fun k hk => s.first k (hk.trans s.right)
    rcases le_total (a.load j) (a.load u) with smaller|larger
    · have move := h.next_bound hu (show a.level j = a.level u+1 by rw [hj',s.right]) ur
      rw [min_eq_left smaller] at move
      rw [hm]
      exact Form.chain _ _ (h.pos u) (h.pos j)
        (by linarith only [move,step,top,h.multi_pressure s.right many])
    have lim := h.reset_two s.right hj' ur larger many
    rw [← hm] at lim
    have pos : 0 < m := by linarith
    rcases alternatives (h.pos u) (show 3 ≤ m-a.load j by
      linarith [h.high_load (i := j) (by omega) many wide]) with e|e
    · have price : a.pivot j ≤ 109/100-(871/400)/m-(21/25)*(a.load j/m) := by
        field_simp
        linarith
      exact Form.low _ (h.pos j) (by linarith only [top,step,price])
    have price : a.pivot j ≤ 5/4-(51/16)/m-a.load j/m := by
      field_simp
      linarith
    exact Form.high _ (h.pos j) (by linarith only [top,step,price])
  exact recover h s many hm hm' hj' hl jr up top

end BlockStack.Charge

namespace BlockStack.Charge

open Real

variable {u w v q m U W V Q M p a b c e B X L S R : ℝ}

noncomputable def fee (p x y : ℝ) : ℝ := 2*p-p^2*(y/x)

lemma rate (hu : 0 < u) (hv : 0 < v) (hU : 0 < U) (hV : 0 < V) (hp : 0 < p) :
    fee p U V + p*((log u-log U)-(log v-log V)) ≤ u/v :=
  logarithmic hu hv hU hV hp

lemma adjust (hX : 0 < X) (hM : 0 < M) (hp : 0 < p) :
    p*(log X-log M) ≤ p*cap X M := mul_le_mul_of_nonneg_left (log_cap hX hM) hp.le

set_option maxHeartbeats 650000 in
lemma chain (hu : 0 < u) (hw : 0 < w) (hv : 0 < v) (hq : 0 < q) (hm : 0 < m)
    (hU : 0 < U) (hW : 0 < W) (hV : 0 < V) (hQ : 0 < Q) (hM : 0 < M) (hX : 0 < X)
    (he : 0 < e) (hc : e < c) (hb : c < b) (ha : b < a) (hp : a < p)
    (cost : 5 - fee a U M - fee b W U - fee c V W - fee e Q V - fee e (1/2) Q
      - fee (c-e) (1/2) V - fee (b-c) (1/2) W - fee (a-b) (1/2) U
      - fee (p-a) (1/2) M + p*cap X M ≤ B) :
    5-(u+1/2)/m-(w+1/2)/u-(v+1/2)/w-(q+1/2)/v-1/(2*q) ≤ B+p*(log m-log X) := by
  have hh : (0:ℝ) < 1/2 := by norm_num
  have e1 := rate hu hm hU hM (((he.trans hc).trans hb).trans ha)
  have e2 := rate hw hu hW hU ((he.trans hc).trans hb)
  have e3 := rate hv hw hV hW (he.trans hc)
  have e4 := rate hq hv hQ hV he
  have e5 := rate hh hq hh hQ he
  have e6 := rate hh hv hh hV (sub_pos.mpr hc)
  have e7 := rate hh hw hh hW (sub_pos.mpr hb)
  have e8 := rate hh hu hh hU (sub_pos.mpr ha)
  have e9 := rate hh hm hh hM (sub_pos.mpr hp)
  rw [add_div u,add_div w,add_div v,add_div q,← div_div]
  linarith only [cost,e1,e2,e3,e4,e5,e6,e7,e8,e9,adjust hX hM (by linarith : 0 < p)]

set_option maxHeartbeats 650000 in
lemma reset (hw : 0 < w) (hv : 0 < v) (hq : 0 < q) (hm : 0 < m)
    (hW : 0 < W) (hV : 0 < V) (hQ : 0 < Q) (hM : 0 < M) (hX : 0 < X)
    (hS : 0 < S) (hR : 0 < R)
    (he : 0 < e) (hc : e < c) (hb : c < b) (hp : b < p)
    (cost : L - fee b (S*W) M - fee c V W - fee e Q V - fee e (1/2) Q
      - fee (c-e) (1/2) V - fee (b-c) (1/2) W - fee (p-b) R M + p*cap X M ≤ B) :
    L-R/m-S*(w/m)-(v+1/2)/w-(q+1/2)/v-1/(2*q) ≤ B+p*(log m-log X) := by
  have hh : (0:ℝ) < 1/2 := by norm_num
  have e1 := rate (mul_pos hS hw) hm (mul_pos hS hW) hM ((he.trans hc).trans hb)
  rw [Real.log_mul hS.ne' hw.ne',Real.log_mul hS.ne' hW.ne',mul_div_assoc] at e1
  have e2 := rate hv hw hV hW (he.trans hc)
  have e3 := rate hq hv hQ hV he
  have e4 := rate hh hq hh hQ he
  have e5 := rate hh hv hh hV (sub_pos.mpr hc)
  have e6 := rate hh hw hh hW (sub_pos.mpr hb)
  have e7 := rate hR hm hR hM (sub_pos.mpr hp)
  rw [add_div v,add_div q,← div_div]
  linarith only [cost,e1,e2,e3,e4,e5,e6,e7,adjust hX hM (by linarith : 0 < p)]

end BlockStack.Charge

namespace BlockStack.Charge

open Real

variable {v q m h V Q M H p a r e B X L K D d ρ α : ℝ}

set_option maxHeartbeats 850000 in
lemma short (hv : 0 < v) (hq : 0 < q) (hm : 0 < m) (hh : 0 < h)
    (hK : 0 < K) (sz : v+5 ≤ m) (lim : K ≤ m*h^2)
    (hV : 0 < V) (hQ : 0 < Q) (hM : 0 < M) (hX : 0 < X) (hH : 0 < H)
    (he : 0 < e) (ha : e < a) (hα : a < α) (hρ : 0 < ρ) (hp : ρ+α < p)
    (cost : L - fee (2*ρ) H 1 - fee e Q V - fee (a-e) (1/2) V - fee e (1/2) Q
      - fee (p-(ρ+α)) (1/2) M - fee a (α*V) M - fee (α-a) (α*5) M +
      α+ρ*cap (M*H^2) K+p*cap X M ≤ B) :
    L-h-1/(2*m)-(q+1/2)/v-1/(2*q) ≤ B+p*(log m-log X) := by
  have hh' : (0:ℝ) < 1/2 := by norm_num
  have pa := (he.trans ha).trans hα
  have e1 := rate hh zero_lt_one hH zero_lt_one (mul_pos (by norm_num : (0:ℝ)<2) hρ)
  rw [div_one] at e1
  have e2 := rate hq hv hQ hV he
  have e3 := rate hh' hv hh' hV (sub_pos.mpr ha)
  have e4 := rate hh' hq hh' hQ he
  have e5 := rate hh' hm hh' hM (sub_pos.mpr hp)
  have e6 := rate (mul_pos pa hv) hm (mul_pos pa hV) hM (he.trans ha)
  rw [log_mul pa.ne' hv.ne',log_mul pa.ne' hV.ne'] at e6
  have α5 : 0 < α*5 := by positivity
  have e7 := rate α5 hm α5 hM (sub_pos.mpr hα)
  have total : α*v/m+α*5/m ≤ α := by
    rw [← add_div,div_le_iff₀ hm,← mul_add]
    exact mul_le_mul_of_nonneg_left sz pa.le
  have adj := adjust (show 0 < M*H^2 by positivity) hK hρ
  have slog := mul_le_mul_of_nonneg_left (log_le_log hK lim) hρ.le
  rw [log_mul hM.ne' (by positivity),log_pow,Nat.cast_ofNat] at adj
  rw [log_mul hm.ne' (by positivity),log_pow,Nat.cast_ofNat] at slog
  rw [add_div q,← div_div,← div_div (1:ℝ) 2 q]
  linarith only [e1,e2,e3,e4,e5,e6,e7,total,slog,adj,cost,
    adjust hX hM (by linarith : 0 < p)]

set_option maxHeartbeats 850000 in
lemma columns (hv : 0 < v) (hm : 0 < m) (hh : 0 < h) (hd : 0 < d) (hd' : d < 1)
    (lim : v*d+7/4+1/(8*(1-d)) ≤ m*h^2/5)
    (hV : 0 < V) (hM : 0 < M) (hH : 0 < H) (hD : 0 < D) (hD' : D < 1)
    (ha : 0 < a) (hr : 0 < r) (hρ : a+r < ρ) :
    fee a (5*ρ*(V*D)) (M*H^2) + fee (ρ-(a+r)) (35*ρ/4) (M*H^2) +
      fee r (5*ρ/8) ((1-D)*(M*H^2)) +
      a*(log v-log V)+a*(log d-log D)-r*(log (1-d)-log (1-D)) -
      ρ*((log m-log M)+2*(log h-log H)) ≤ ρ := by
  have pos := (add_pos ha hr).trans hρ
  have μ : 0 < m*h^2 := by positivity
  have ν : 0 < M*H^2 := by positivity
  have n := sub_pos.mpr hd'
  have n' := sub_pos.mpr hD'
  have b : 0 < 5*ρ := by positivity
  have c : 0 < 35*ρ/4 := by positivity
  have f : 0 < 5*ρ/8 := by positivity
  have e1 := rate (mul_pos b (mul_pos hv hd)) μ (mul_pos b (mul_pos hV hD)) ν ha
  have e2 := rate c μ c ν (sub_pos.mpr hρ)
  have e3 := rate f (mul_pos n μ) f (mul_pos n' ν) hr
  rw [log_mul b.ne' (by positivity),log_mul b.ne' (by positivity),
    log_mul hv.ne' hd.ne',log_mul hV.ne' hD.ne'] at e1
  rw [log_mul n.ne' μ.ne',log_mul n'.ne' ν.ne'] at e3
  rw [log_mul hm.ne' (by positivity),log_mul hM.ne' (by positivity),
    log_pow,log_pow,Nat.cast_ofNat] at e1 e2 e3
  have total : 5*ρ*(v*d)/(m*h^2)+(35*ρ/4)/(m*h^2)+(5*ρ/8)/((1-d)*(m*h^2)) ≤ ρ := by
    rw [← div_div (5*ρ/8),← add_div,← add_div,div_le_iff₀ μ]
    have eq : 5*ρ/8/(1-d) = 5*ρ*(1/(8*(1-d))) := by field_simp
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_left lim b.le]
  linarith only [e1,e2,e3,total]

set_option maxHeartbeats 850000 in
lemma long (hv : 0 < v) (hq : 0 < q) (hm : 0 < m) (hh : 0 < h)
    (hd : 0 < d) (hd' : d < 1) (lim : v*d+7/4+1/(8*(1-d)) ≤ m*h^2/5)
    (hV : 0 < V) (hQ : 0 < Q) (hM : 0 < M) (hX : 0 < X) (hH : 0 < H)
    (hD : 0 < D) (hD' : D < 1) (he : 0 < e) (ha : e < a) (hr : 0 < r)
    (hρ : a+r < ρ) (hp : ρ < p) (chk : arc a r d ≤ arc a r D)
    (cost : 7/2+D - fee (2*ρ) H 1 - fee e Q V - fee (a-e) (1/2) V - fee e (1/2) Q
       - fee (p-ρ) (1/2) M - fee a (5*ρ*(V*D)) (M*H^2) - fee (ρ-(a+r)) (35*ρ/4) (M*H^2)
       - fee r (5*ρ/8) ((1-D)*(M*H^2)) + ρ + p*cap X M ≤ B) :
    7/2+d-h-1/(2*m)-(q+1/2)/v-1/(2*q) ≤ B+p*(log m-log X) := by
  have hh' : (0:ℝ) < 1/2 := by norm_num
  have pos := (add_pos (he.trans ha) hr).trans hρ
  have e1 := rate hh zero_lt_one hH zero_lt_one (mul_pos (by norm_num : (0:ℝ)<2) pos)
  rw [div_one] at e1
  have e2 := rate hq hv hQ hV he
  have e3 := rate hh' hv hh' hV (sub_pos.mpr ha)
  have e4 := rate hh' hq hh' hQ he
  have e5 := rate hh' hm hh' hM (sub_pos.mpr hp)
  have total := columns hv hm hh hd hd' lim hV hM hH hD hD' (he.trans ha) hr hρ
  unfold arc at chk
  rw [add_div q,← div_div,← div_div (1:ℝ) 2 q]
  linarith only [e1,e2,e3,e4,e5,total,chk,cost,adjust hX hM (pos.trans hp)]

end BlockStack.Charge

namespace BlockStack.Charge

open Real

variable {m v q x : ℝ}

set_option maxHeartbeats 4500000 in
lemma launch (hm : 0 < m) (hv : 0 < v) (hq : 0 < q) (form : Form m v q x) :
    x ≤ 529/250+(18/25)*(log m-log 15) := by
  cases form with
  | chain u w hu hw le =>
    apply le.trans
    apply chain hu hw hv hq hm (U := 471/50) (W := 5941/1000) (V := 1623/500) (Q := 637/500) (M := 6889/500) (a := 171/250) (b := 631/1000) (c := 273/500) (e := 49/125)
    all_goals norm_num [fee,cap]
  | low w hw le =>
    apply le.trans
    apply reset hw hv hq hm (W := 1623/200) (V := 491/125) (Q := 1401/1000) (M := 3123/250) (b := 273/500) (c := 121/250) (e := 357/1000)
    all_goals norm_num [fee,cap]
  | high w hw le =>
    apply le.trans
    rw [← one_mul (w/m)]
    apply reset hw hv hq hm (W := 437/50) (V := 4111/1000) (Q := 717/500) (M := 8283/500) (b := 66/125) (c := 47/100) (e := 349/1000)
    all_goals norm_num [fee,cap]
  | zero h hh lim sz le =>
    apply le.trans
    refine short hv hq hm hh (by norm_num) sz lim (V := 8319/1000) (Q := 51/25) (M := 13319/1000) (H := 97/250) (e := 49/200) (a := 61/200) (ρ := 97/500) (α := 489/1000) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num [fee,cap]
  | small h hh lim sz le =>
    apply le.trans
    refine short hv hq hm hh (by norm_num) sz lim (V := 9643/1000) (Q := 549/250) (M := 14643/1000) (H := 523/1000) (e := 57/250) (a := 7/25) (ρ := 261/1000) (α := 17/40) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num [fee,cap]
  | jump H d hH hd hd' lim le =>
    apply le.trans
    rcases le_total d (2/5) with lo|hi
    · refine long hv hq hm hH (by linarith) hd' lim (V := 9393/1000) (Q := 2167/1000) (M := 9309/1000) (H := 1333/1000) (D := 3/20) (e := 231/1000) (a := 36/125) (ρ := 333/500) (r := 7/250) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals try norm_num [fee,cap]
      refine arc_front (z := 3/10) (D := 24/25) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hd lo
      all_goals norm_num [cap]
    · refine long hv hq hm hH (by linarith) hd' lim (V := 4823/1000) (Q := 1553/1000) (M := 8571/500) (H := 691/500) (D := 209/250) (e := 161/500) (a := 106381/250000) (ρ := 691/1000) (r := 20131/250000) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals try norm_num [fee,cap]
      refine arc_back (z := 509/1000) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hi hd'
      all_goals norm_num [cap]

set_option maxHeartbeats 4500000 in
lemma later (hm : 0 < m) (hv : 0 < v) (hq : 0 < q) (form : Form m v q x) :
    x ≤ 2531/1000+(1/2)*(log m-log 27) := by
  cases form with
  | chain u w hu hw le =>
    apply le.trans
    apply chain hu hw hv hq hm (U := 24211/1000) (W := 11361/1000) (V := 4831/1000) (Q := 777/500) (M := 49423/1000) (a := 49/100) (b := 469/1000) (c := 17/40) (e := 161/500)
    all_goals norm_num [fee,cap]
  | low w hw le =>
    apply le.trans
    apply reset hw hv hq hm (W := 2873/200) (V := 698/125) (Q := 1671/1000) (M := 3561/125) (b := 53/125) (c := 389/1000) (e := 299/1000)
    all_goals norm_num [fee,cap]
  | high w hw le =>
    apply le.trans
    rw [← one_mul (w/m)]
    apply reset hw hv hq hm (W := 15203/1000) (V := 723/125) (Q := 1701/1000) (M := 18391/500) (b := 413/1000) (c := 19/50) (e := 147/500)
    all_goals norm_num [fee,cap]
  | zero h hh lim sz le =>
    apply le.trans
    refine short hv hq hm hh (by norm_num) sz lim (V := 13733/1000) (Q := 131/50) (M := 18733/1000) (H := 327/1000) (e := 191/1000) (a := 227/1000) (ρ := 163/1000) (α := 31/100) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num [fee,cap]
  | small h hh lim sz le =>
    apply le.trans
    refine short hv hq hm hh (by norm_num) sz lim (V := 8389/500) (Q := 362/125) (M := 10889/500) (H := 429/1000) (e := 173/1000) (a := 101/500) (ρ := 107/500) (α := 263/1000) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num [fee,cap]
  | jump H d hH hd hd' lim le =>
    apply le.trans
    rcases le_total d (3/10) with lo|hi
    · refine long hv hq hm hH (by linarith) hd' lim (V := 6331/500) (Q := 629/250) (M := 10467/500) (H := 119/125) (D := 3/20) (e := 199/1000) (a := 3721/15625) (ρ := 119/250) (r := 567/31250) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals try norm_num [fee,cap]
      refine arc_front (z := 61/250) (D := 122/125) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hd lo
      all_goals norm_num [cap]
    · refine long hv hq hm hH (by linarith) hd' lim (V := 7143/1000) (Q := 189/100) (M := 48937/1000) (H := 49/50) (D := 449/500) (e := 53/200) (a := 167477/500000) (ρ := 49/100) (r := 31977/500000) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals try norm_num [fee,cap]
      refine arc_back (z := 373/1000) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hi hd'
      all_goals norm_num [cap]

end BlockStack.Charge

namespace BlockStack

variable {N : ℕ} {a : Layout N} {i : Fin N} {hN : 0 < N} {x v q : ℝ}

namespace Charge

lemma early (hN : 0 < N) (lo : 12 ≤ N) (hi : N ≤ 25) :
    Wins hN (529/250+(18/25)*cap ((N:ℝ)-1) 15-1/2) := by
  have sm : N = 12 ∨ N = 13 ∨ N = 14 ∨ N = 15 ∨ N = 16 ∨ N = 17 ∨ N = 18 ∨ N = 19 ∨ N = 20 ∨ N = 21 ∨ N = 22 ∨ N = 23 ∨ N = 24 ∨ N = 25 := by omega
  rcases sm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Grid.row12_win.mono (by norm_num [cap])
  · exact Grid.row12_win.succ.mono (by norm_num [cap])
  · exact Grid.row14_win.mono (by norm_num [cap])
  · exact Grid.row14_win.succ.mono (by norm_num [cap])
  · exact Grid.row16_win.mono (by norm_num [cap])
  · exact Grid.row16_win.succ.mono (by norm_num [cap])
  · exact Grid.row18_win.mono (by norm_num [cap])
  · exact Grid.row18_win.succ.mono (by norm_num [cap])
  · exact Grid.row20_win.mono (by norm_num [cap])
  · exact Grid.row20_win.succ.mono (by norm_num [cap])
  · exact Grid.row20_win.succ.succ.mono (by norm_num [cap])
  · exact Grid.row23_win.mono (by norm_num [cap])
  · exact Grid.row23_win.succ.mono (by norm_num [cap])
  · exact Grid.row23_win.succ.succ.mono (by norm_num [cap])

lemma Form.win (hN : 0 < N) (hn : 12 ≤ N)
    (hv : 0 < v) (hq : 0 < q) (h : Form ((N:ℝ)-1) v q (x+1/2)) : Wins hN x := by
  have hm : 0 < (N:ℝ)-1 := by linarith [show (12:ℝ) ≤ N by exact_mod_cast hn]
  rcases le_or_gt N 25 with sm|lg
  · apply (early hN hn sm).mono
    linarith only [launch hm hv hq h,log_cap hm (by norm_num : (0:ℝ)<15)]
  have more : 26 ≤ N := by omega
  have bound := credit_log more
  rw [show ((26:ℕ):ℝ)+1 = 27 by norm_num] at bound
  apply (Grid.row26_win.pad more).mono
  linarith only [later hm hv hq h,bound,Real.log_le_log hm (show (N:ℝ)-1 ≤ (N:ℝ)+1 by linarith)]

end Charge

lemma Layout.Good.low_five (h : a.Good) (hN : 0 < N) (full : ∀ j, 0 < a.level j)
    (hl : a.level i ≤ 5) : Wins hN (a.x i) := by
  by_cases sm : N ≤ 11
  · exact through_wins (fun _ _ _ _ c => c.twelve) hN sm a h full i
  by_cases lo : a.level i ≤ 4
  · exact h.low_four hN (full i) lo
  by_cases hb : ∃! j, a.level j = 1
  · exact h.wins hN hb (full i)
  by_cases hw : a.Narrow
  · exact h.narrow hN hw (full i)
  obtain ⟨l,_,he,lr⟩ := h.under (i := i) (by omega)
  rcases le_or_gt (a.x i) (a.x l) with e|e
  · exact (h.low_four hN (full l) (by omega)).mono e
  have size : (12:ℝ) ≤ N := by exact_mod_cast (show 12 ≤ N by omega)
  exact Charge.Form.win hN (by omega) (h.pos l) (h.pos i)
    (Charge.forms h hb hw rfl (by linarith) (by omega) (by omega) lr e)

lemma Critical.sixth (c : Critical hN a i) : 6 ≤ a.level i := by
  by_contra hn
  exact c.lost (c.good.low_five hN c.full (by omega))

/-- If a block achieving maximum reach is in one of the first five
layers, the same reach or better can be obtained with a single base. -/
theorem five_layers (hN : 0 < N) {s : Stack N} (h : IsBalanced s)
    (ht : ∃ i, s.layer i ≤ 5 ∧ ∀ j, s.x j ≤ s.x i) :
    ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ overhang hN s ≤ overhang hN t := by
  obtain ⟨a,ha,hx,hl⟩ := of_balanced h
  obtain ⟨i,hi,hr⟩ := ht
  obtain ⟨t,hb,hs,hle⟩ := ha.low_five hN (i := i)
    (fun j => by rw [hl]; exact (h.1.1 j).1) (by rw [hl]; exact hi)
  rw [hx] at hle
  refine ⟨t,hb,hs,le_trans ?_ hle⟩
  unfold overhang
  apply Finset.sup'_le
  exact fun j _ => add_le_add (hr j) le_rfl

end BlockStack

open BlockStack

theorem OMA.solution : OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1.H1 := by
  intro N hN smaller s i f p w q B C hv far early nn edge hw hq floor wt mom
  let a : Layout N := ⟨s.x,s.layer,f,p⟩
  have load : ∀ j, a.load j = w j := fun j => (hw j).symm
  have torque : ∀ j, a.torque j = w j * q j := fun j => (hq j).symm
  have nnw : ∀ j, 0 < w j := by
    intro j
    rw [hw j]
    exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg (fun k _ => nn k j))
  have pivot : ∀ j, a.pivot j = q j := by
    intro j
    rw [Layout.pivot,torque,load,mul_div_cancel_left₀ _ (nnw j).ne']
  have good : a.Good := by
    constructor
    · exact fun j k ne _ eq => hv.2 j k ne eq
    · exact nn
    · exact fun j k nz => ⟨(hv.1 k).1,edge j k nz⟩
    · intro j hj
      rw [torque]
      exact mul_nonpos_of_nonneg_of_nonpos (nnw j).le (floor j hj)
    · exact fun j hj => (wt j hj).trans (load j).symm
    · exact fun j hj => (mom j hj).trans (torque j).symm
  have old : Smaller N := by
    intro M small hM b hb live k
    obtain ⟨t,ht,bt,e⟩ := smaller M small hM b.stack (hb.balanced live)
    exact ⟨t,ht,bt,(le_sup' (fun l => b.stack.x l + 1/2) (mem_univ k)).trans e⟩
  by_cases win : Wins hN (a.x i)
  · exact Or.inl win
  have c : Critical hN a i := ⟨good,fun j => (hv.1 j).1,far,early,win,old⟩
  refine Or.inr ⟨c.twelve,c.sixth,c.several,c.count,?_,?_,?_,?_⟩
  · obtain ⟨u,hu,_,_,hr,_⟩ := c.front
    obtain ⟨v,hv',e⟩ := c.spread hu hr
    refine ⟨u,v,hu,hv',?_⟩
    rw [← pivot,← pivot]
    exact e
  · obtain ⟨u,v,hu,hv',e⟩ := c.third_wide
    exact ⟨u,v,hu,hv',by rw [← pivot,← pivot]; exact e⟩
  · intro j hj
    obtain ⟨b,hb,_⟩ := good.base_right (c.full j)
    rw [← load,← pivot]
    exact ⟨good.load_two hb hj,good.multi_pressure hj c.multi⟩
  intro k S inside small live together
  have closed : a.Closed S k := by
    refine ⟨live,fun j b mem nz => (together j b (live b mem) nz).mpr mem,?_⟩
    intro j b mem above nz
    have e : s.layer j = s.layer b + 1 := (edge j b nz).1
    change k+1 < s.layer j at above
    exact (together j b (by omega) nz).mp mem
  obtain ⟨j,hj,he,lt⟩ := c.barrier closed inside small
  exact ⟨j,hj,he,by rw [← pivot]; exact lt⟩
