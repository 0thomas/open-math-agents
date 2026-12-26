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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Sqrt

/-!
# An attainable logarithmic comparison for stacks of unit blocks

Drift.rate is an explicit function of the load. The lemmas Drift.bottom
and Drift.bend control the endpoint and the change across a support.
Drift.all constructs a single-base stack reaching at least this function
of N-1 for every N ≥ 12.

The construction uses integer certificates at fifteen sizes through 131.
The kernel checks contact, separation, force, moment and reach in each
certificate. Harmonic extension suffices between consecutive sizes.
For larger sizes a twelve-block support carrying the old stack supplies
an increment that dominates the change in the logarithmic comparison.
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

variable {x t b : ℝ}

noncomputable def poly (x t : ℝ) : ℝ :=
  (2*x-t)^2/2 + x*(2*x-t)*(2*x+t)/6 + x^4/2+x^2*t^2/12 - t^3*x*(3-3*x+x^2)/40

noncomputable def slope (b t : ℝ) : ℝ :=
  4*b-2*t+2*b^2-t^2/6+2*b^3+b*t^2/6-t^3*(3-6*b+3*b^2)/40

lemma poly_tangent (ht : 0 ≤ t) (hx : 0 ≤ x) (hx1 : x ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    poly b t + slope b t * (x-b) + 2*(x-b)^2 ≤ poly x t := by
  have extra : 0 ≤ (x-b)^2 * (180*b^2 + 120*b*x + 160*b + 10*t^2 + 60*x^2 + 80*x +
      t^3*(9-6*b-3*x)) := by
    have : 0 ≤ 9-6*b-3*x := by linarith
    positivity
  unfold poly slope
  linarith only [extra]

set_option maxHeartbeats 600000 in
lemma poly_val (ht : 0 ≤ t) (hu : t ≤ 1) (eq : b = t/2-t^2/12) :
    t^6/800 ≤ poly b t ∧ 0 ≤ slope b t ∧ slope b t ≤ t^3/10 := by
  subst b
  have h2 : t^2 ≤ t := by nlinarith
  have h3 : t^3 ≤ t^2 := by nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg t)]
  have h4 : t^4 ≤ t^3 := by nlinarith [mul_le_mul_of_nonneg_right hu (pow_nonneg ht 3)]
  have h5 : t^5 ≤ t^4 := by nlinarith [mul_le_mul_of_nonneg_right hu (pow_nonneg ht 4)]
  have a : 0 ≤ 3*t^5-49*t^4+312*t^3-1084*t^2+864*t+144 := by
    rcases le_total t (4/5) with sm|lg
    · nlinarith [pow_nonneg ht 5,pow_nonneg ht 3]
    nlinarith [pow_nonneg ht 5,mul_le_mul_of_nonneg_right lg (sq_nonneg t)]
  have c : 0 ≤ 1584-864*t-180*t^2+88*t^3-9*t^4 := by linarith [pow_nonneg ht 3]
  have d : 1584-864*t-180*t^2+88*t^3-9*t^4 ≤ 1728 := by linarith [pow_nonneg ht 4]
  unfold poly slope
  constructor
  · linarith only [mul_nonneg (pow_nonneg ht 4) a,pow_nonneg ht 6]
  exact ⟨by linarith only [mul_nonneg (pow_nonneg ht 3) c],
    by linarith only [mul_le_mul_of_nonneg_left d (pow_nonneg ht 3)]⟩

lemma poly_pos (ht : 0 ≤ t) (hu : t ≤ 1) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ poly x t := by
  let b := t/2-t^2/12
  obtain ⟨base,lo,hi⟩ := poly_val ht hu (show b = t/2-t^2/12 from rfl)
  have low : 0 ≤ b := by dsimp [b]; nlinarith
  have high : b ≤ 1 := by dsimp [b]; nlinarith
  have sm := mul_le_mul hi hi lo (by positivity)
  linarith only [base,sm,poly_tangent ht hx hx1 low high,sq_nonneg (4*(x-b)+slope b t)]

lemma series (hx : 0 ≤ x) (hu : x < 1) :
    x + x^2/2 + x^3/3 + x^4/4 ≤ -log (1-x) := by
  have inc := Charge.increase (f := fun z => -log (1-z) - (z + z^2/2 + z^3/3 + z^4/4))
    (g := fun z => z^4/(1-z)) hx (by
      intro z hz
      have h := (sub_pos.mpr (hz.2.trans_lt hu))
      have d := hasDerivAt_id' z
      convert! (((d.const_sub 1).log h.ne').neg).sub
        (((d.add ((d.pow 2).div_const 2)).add ((d.pow 3).div_const 3)).add
          ((d.pow 4).div_const 4)) using 1
      field_simp
      ring) (by intro z hz; exact div_nonneg (by positivity) (sub_nonneg.mpr (hz.2.trans hu.le)))
  norm_num at inc
  linarith

end BlockStack.Drift

open Real

namespace BlockStack.Drift

variable {x v w t s : ℝ}

noncomputable def rad (w : ℝ) : ℝ := sqrt (1/w)
noncomputable def corr (t : ℝ) : ℝ := 2*t-5/12*t^2+t^3/40
noncomputable def rate (w : ℝ) : ℝ := log w + corr (rad w) - 219/200

lemma radial (hw : 1 ≤ w) :
    0 < rad w ∧ rad w ≤ 1 ∧ rad w ^ 2 = 1/w ∧ log w = -2*log (rad w) := by
  have hp : 0 < w := by linarith
  have ht : 0 < rad w := by unfold rad; positivity
  have sq : rad w ^ 2 = 1/w := sq_sqrt (by positivity)
  have one : 1/w ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have bd : rad w ≤ 1 := by nlinarith
  have e := congrArg log sq
  rw [Real.log_pow,Real.log_div one_ne_zero hp.ne',log_one] at e
  norm_num at e
  exact ⟨ht,bd,sq,by linarith⟩

lemma bottom (hw : 1 ≤ w) : 1-(1/2)/w ≤ rate w := by
  obtain ⟨ht,hu,sq,lg⟩ := radial hw
  have a := log_ratio ht (by norm_num : (0:ℝ) < 9/10)
  have z := Charge.log_cap (by norm_num : (0:ℝ) < 9/10) zero_lt_one
  norm_num [Charge.cap] at z
  have c : 0 ≤ (rad w-23/25)^2*(rad w+2*(23/25)) := by positivity
  unfold rate corr
  rw [lg,show (1/2)/w = (rad w)^2/2 by rw [sq]; ring]
  linarith only [c,hu,ht,a,z,sq_nonneg (rad w-23/25)]

lemma step_aux (ht : 0 < t) (hu : t ≤ 1) (hs : 0 < s) (h : s ≤ t) :
    1 - ((s/t)^2 + s^2/2) ≤ (-2*log s + corr s) - (-2*log t + corr t) := by
  let z := 1-s/t
  have hz : 0 ≤ z := sub_nonneg.mpr ((div_le_iff₀ ht).mpr (by linarith))
  have hl : z < 1 := sub_lt_self _ (div_pos hs ht)
  have p := poly_pos ht.le hu hz hl.le
  have a := series hz hl
  rw [show 1-z=s/t by dsimp [z]; ring,Real.log_div hs.ne' ht.ne'] at a
  rw [show s/t = 1-z by dsimp [z]; ring]
  have eq : s = (1-z)*t := by dsimp [z]; field_simp; ring
  unfold poly at p
  unfold corr
  rw [eq] at a ⊢
  linarith only [a,p]

lemma step (hv : 1 ≤ v) (le : v ≤ w) :
    1 - (v+1/2)/w ≤ rate w - rate v := by
  have hw := hv.trans le
  have vp : 0 < v := by linarith
  have wp : 0 < w := by linarith
  obtain ⟨ht,hu,sq,lg⟩ := radial hv
  obtain ⟨hs,_,sq',lg'⟩ := radial hw
  have e := step_aux ht hu hs (sqrt_le_sqrt (one_div_le_one_div_of_le vp le))
  rw [div_pow,sq,sq',show 1/w/(1/v)+1/w/2 = (v+1/2)/w by field_simp] at e
  unfold rate
  rw [lg',lg]
  linarith only [e]

lemma corr_mono (ht : 0 ≤ t) (hu : t ≤ s) (hs : s ≤ 1) : corr t ≤ corr s := by
  have eq : corr s-corr t = (s-t)*(2-5/12*(s+t)+(s^2+s*t+t^2)/40) := by unfold corr; ring
  apply sub_nonneg.mp
  rw [eq]
  exact mul_nonneg (sub_nonneg.mpr hu) (by nlinarith)

end BlockStack.Drift

open Real

namespace BlockStack.Drift

variable {x v w t s : ℝ} {M N : ℕ}

/-- The correction can lose at most half the increase in the logarithm. -/
lemma earlier (hv : 4 ≤ v) (le : v ≤ w) :
    rate v + (1/2)*(log (w+2)-log (v+2)) ≤ rate w := by
  have vp : 0 < v := by linarith
  have wp : 0 < w := by linarith
  obtain ⟨ht,_,sq,lg⟩ := radial (show 1 ≤ v by linarith)
  obtain ⟨hs,_,_,lg'⟩ := radial (show 1 ≤ w by linarith)
  have st : rad w ≤ rad v := sqrt_le_sqrt (one_div_le_one_div_of_le vp le)
  have half : rad v ≤ 1/2 := by
    have e : 1/v ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hv
    nlinarith
  have a : 2*(rad v-rad w) ≤ log (rad v)-log (rad w) := by
    have e := log_ratio hs ht
    have p : 0 ≤ log (rad v)-log (rad w) := sub_nonneg.mpr (log_le_log hs st)
    have t : rad w ≥ (log (rad w) - log (rad v) + 1)*rad v :=
      (le_div_iff₀ ht).mp (by linarith)
    linarith only [t,mul_le_mul_of_nonneg_right half p]
  have z : corr (rad v)-corr (rad w) ≤ 2*(rad v-rad w) := by
    have non : 0 ≤ (rad v-rad w)*((rad v+rad w)*5/12 -
        ((rad v)^2+rad v*rad w+(rad w)^2)/40) :=
      mul_nonneg (sub_nonneg.mpr st) (by nlinarith)
    unfold corr
    linarith only [non]
  have cmp : (w+2)/(v+2) ≤ w/v := by field_simp; linarith
  have t := log_le_log (show 0 < (w+2)/(v+2) by positivity) cmp
  rw [Real.log_div (by positivity) (by positivity),Real.log_div wp.ne' vp.ne'] at t
  unfold rate
  linarith only [z,a,t,lg,lg']

lemma long_step (hv : 214 ≤ v) :
    rate (v+12) ≤ rate v + (97/8)/(v+13) := by
  have vp : 0 < v := by linarith
  obtain ⟨ht,_,sq,_⟩ := radial (show 1 ≤ v by linarith)
  obtain ⟨hs,_,sq',_⟩ := radial (show 1 ≤ v+12 by linarith)
  have st : rad (v+12) ≤ rad v := sqrt_le_sqrt (one_div_le_one_div_of_le vp (by linarith))
  have small : rad v ≤ 1/14 := by
    have e : 1/v ≤ 1/196 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    nlinarith
  have pay : 13*(1/v-1/(v+12)) ≤ corr (rad v)-corr (rad (v+12)) := by
    let s := rad (v+12)
    have e : 0 ≤ (rad v - s) * (2-(13+5/12)*(rad v+s) + ((rad v)^2+rad v*s+s^2)/40) :=
      mul_nonneg (sub_nonneg.mpr st) (by dsimp only [s]; nlinarith)
    dsimp only [s] at e
    unfold corr
    linarith only [e,sq,sq']
  have gap : (v+12)/v-1-13*(1/v-1/(v+12)) ≤ (97/8)/(v+13) := by
    field_simp
    nlinarith
  unfold rate
  linarith only [gap,pay,log_ratio (by linarith : 0 < v+12) vp]

lemma grow {hM : 0 < M} (hm : 215 ≤ M) (h : Wins hM (rate ((M:ℝ)-1)-1/2)) :
    Wins (by omega : 0 < M+12) (rate (((M+12:ℕ):ℝ)-1)-1/2) := by
  apply (Board.stand12_win h hm).mono
  have e := long_step (v := (M:ℝ)-1) (by linarith [show (215:ℝ) ≤ M by exact_mod_cast hm])
  rw [show (M:ℝ)-1+13 = M+12 by ring, show (M:ℝ)-1+12 = M+12-1 by ring] at e
  push_cast
  linarith

end BlockStack.Drift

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

/-- Check only the last integer in an interval. Earlier integers benefit
from the half-logarithmic bound for the gain of a vertical column. -/
lemma span (h : Wins hM (x-1/2)) (lo : M ≤ N) (hi : N ≤ K) (hm : 5 ≤ M)
    (p : ℕ) (ht : 0 ≤ t) (ht' : t ≤ 1) (hs : 1 ≤ ((K:ℝ)-1)*t^2)
    (price : p*(1733/2500) + Charge.cap ((K:ℝ)-1) (2^p) + corr t - 219/200 +
      (1/2)*Charge.cap ((M:ℝ)+1) ((K:ℝ)+1) ≤ x) :
    Wins (hM.trans_le lo) (rate ((N:ℝ)-1)-1/2) := by
  apply (h.pad lo).mono
  have cast : (N:ℝ) ≤ K := by exact_mod_cast hi
  have low : (5:ℝ) ≤ N := by exact_mod_cast hm.trans lo
  have nk : 0 < (K:ℝ)-1 := by linarith
  have bd := earlier (by linarith : 4 ≤ (N:ℝ)-1)
    (by linarith : (N:ℝ)-1 ≤ (K:ℝ)-1)
  rw [show (K:ℝ)-1+2 = K+1 by ring, show (N:ℝ)-1+2 = N+1 by ring] at bd
  have cmp : rad ((K:ℝ)-1) ≤ t :=
    (sqrt_le_left ht).mpr ((div_le_iff₀ nk).mpr (by linarith))
  have z : corr (rad ((K:ℝ)-1)) ≤ corr t := corr_mono (sqrt_nonneg _) cmp ht'
  have ac := Charge.log_cap (by positivity : 0 < (M:ℝ)+1) (by positivity : 0 < (K:ℝ)+1)
  have val : rate ((K:ℝ)-1) + (1/2)*(log ((M:ℝ)+1)-log ((K:ℝ)+1)) ≤ x := by
    unfold rate
    linarith only [ac,z,price,log_power p nk]
  linarith only [val,bd,credit_log lo]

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

def arch28 : Grid where
  n := 28
  half := 122704219763745984000
  mass := 8
  edge := 1472450637164951808000
  x i := match i with
    | 0 => 1396856073203358300000
    | 1 => 1448156142483116508000
    | 2 => 1176617730037660380000
    | 3 => 1504094830904824236000
    | 4 => 1205429024793953898000
    | 5 => 1567269280684178604000
    | 6 => 1258686391377332268000
    | 7 => 1639854875474000172000
    | 8 => 1321860841156686636000
    | 9 => 1730549298777638508000
    | 10 => 1455141669171927444000
    | 11 => 1838529012169734973920
    | 12 => 1490311495559794524000
    | 13 => 1223367031840407252000
    | 14 => 1985774075886230154720
    | 15 => 1593120572642243005920
    | 16 => 1347712133114751037920
    | 17 => 1748135535228393955860
    | 18 => 1451011885471564393440
    | 19 => 1707234128640478627860
    | 20 => 1430561182177606729440
    | 21 => 1645882018758605635860
    | 22 => 1400473579231113667860
    | 23 => 1523177798994859651860
    | 24 => 1277769359467367683860
    | 25 => 1368816770966104781160
    | 26 => 1307464661084231789160
    | 27 => 1184760441320485805160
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
    | 26 => 14
    | 27 => 15
    | _ => 0
  f i j := match i,j with
    | 1,0 => 177
    | 3,1 => 136
    | 5,3 => 101
    | 7,5 => 71
    | 9,7 => 46
    | 11,9 => 25
    | 14,11 => 10
    | 2,0 => 39
    | 4,1 => 33
    | 4,2 => 31
    | 6,3 => 27
    | 6,4 => 56
    | 8,5 => 22
    | 8,6 => 75
    | 10,7 => 17
    | 10,8 => 89
    | 12,9 => 13
    | 12,10 => 26
    | 15,11 => 7
    | 15,12 => 31
    | 17,14 => 2
    | 17,15 => 30
    | 13,10 => 72
    | 16,13 => 64
    | 18,16 => 56
    | 20,18 => 48
    | 22,20 => 40
    | 24,22 => 32
    | 25,24 => 24
    | 26,25 => 16
    | 27,26 => 8
    | 19,17 => 24
    | 21,19 => 16
    | 23,21 => 8
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 1519560292967104284000
    | 3,1 => 1570860362246862492000
    | 5,3 => 1626799050668570220000
    | 7,5 => 1689973500447924588000
    | 9,7 => 1762559095237746156000
    | 11,9 => 1853253518541384492000
    | 14,11 => 1961233231933480957920
    | 2,0 => 1274151853439612316000
    | 4,1 => 1325451922719370524000
    | 4,2 => 1299321949801406364000
    | 6,3 => 1381390611141078252000
    | 6,4 => 1328133244557699882000
    | 8,5 => 1444565060920432620000
    | 8,6 => 1354713560866955307360
    | 10,7 => 1517150655710254188000
    | 10,8 => 1379877097483344636000
    | 12,9 => 1607845079013892524000
    | 12,10 => 1577845888935673428000
    | 15,11 => 1715824792405988989920
    | 15,12 => 1613015715323540508000
    | 17,14 => 1863069856122484170720
    | 17,15 => 1642309871357791154336
    | 13,10 => 1332437449408181460000
    | 16,13 => 1346071251604153236000
    | 18,16 => 1345836839959782121440
    | 20,18 => 1328307665707818409440
    | 22,20 => 1307856962413860745440
    | 24,22 => 1284702808209547514835
    | 25,24 => 1287013957790274125160
    | 26,25 => 1246112551202358797160
    | 27,26 => 1184760441320485805160
    | 19,17 => 1625431315464647971860
    | 21,19 => 1584529908876732643860
    | 23,21 => 1523177798994859651860
    | _,_ => 0

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma arch28_valid : arch28.test = true := by decide +kernel

lemma arch28_win : Wins (by decide : 0 < 28) (2591/1000 - 1/2) := by
  apply (win arch28_valid (by decide) ⟨14,by decide⟩).mono
  change 2591/1000 - 1/2 ≤ (1985774075886230154720:ℝ) / (2 * (122704219763745984000:ℕ)) - (1472450637164951808000:ℝ) / (2 * (122704219763745984000:ℕ))
  norm_num

def arch30 : Grid where
  n := 30
  half := 114247425600
  mass := 3
  edge := 1370969107200
  x i := match i with
    | 0 => 1334156047840
    | 1 => 1414917159040
    | 2 => 1186422307840
    | 3 => 1506949807440
    | 4 => 1278454956240
    | 5 => 1049960105040
    | 6 => 1614273146640
    | 7 => 1385778295440
    | 8 => 1157283444240
    | 9 => 1535380525840
    | 10 => 1234977463720
    | 11 => 1625575861840
    | 12 => 1396565534770
    | 13 => 1155303757384
    | 14 => 1728398544880
    | 15 => 1499903693680
    | 16 => 1271408842480
    | 17 => 1033960737586
    | 18 => 1871207826880
    | 19 => 1626484648180
    | 20 => 1397989796980
    | 21 => 1169494945780
    | 22 => 941000094580
    | 23 => 1730345944180
    | 24 => 1501851092980
    | 25 => 1273356241780
    | 26 => 1044861390580
    | 27 => 1616098518580
    | 28 => 1387603667380
    | 29 => 1159108816180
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
    | 17 => 7
    | 18 => 8
    | 19 => 8
    | 20 => 8
    | 21 => 8
    | 22 => 8
    | 23 => 9
    | 24 => 9
    | 25 => 9
    | 26 => 9
    | 27 => 10
    | 28 => 10
    | 29 => 10
    | _ => 0
  f i j := match i,j with
    | 1,0 => 58
    | 2,0 => 29
    | 3,1 => 36
    | 4,1 => 19
    | 4,2 => 17
    | 5,2 => 9
    | 6,3 => 20
    | 7,3 => 13
    | 7,4 => 20
    | 8,4 => 13
    | 8,5 => 6
    | 9,6 => 17
    | 9,7 => 16
    | 10,7 => 14
    | 10,8 => 16
    | 11,9 => 19
    | 12,9 => 11
    | 12,10 => 9
    | 13,10 => 18
    | 14,11 => 10
    | 15,11 => 6
    | 15,12 => 8
    | 16,12 => 9
    | 16,13 => 6
    | 17,13 => 9
    | 18,14 => 4
    | 19,14 => 3
    | 19,15 => 6
    | 20,15 => 5
    | 20,16 => 5
    | 21,16 => 7
    | 21,17 => 3
    | 22,17 => 3
    | 23,18 => 1
    | 23,19 => 3
    | 24,19 => 3
    | 24,20 => 3
    | 25,20 => 4
    | 25,21 => 3
    | 26,21 => 4
    | 27,23 => 1
    | 27,24 => 2
    | 28,24 => 1
    | 28,25 => 2
    | 29,25 => 2
    | 29,26 => 1
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 1448403473440
    | 2,0 => 1219908622240
    | 3,1 => 1529164584640
    | 4,1 => 1300669733440
    | 4,2 => 1300669733440
    | 5,2 => 1078521961440
    | 6,3 => 1621197233040
    | 7,3 => 1392702381840
    | 7,4 => 1392702381840
    | 8,4 => 1164207530640
    | 8,5 => 1092802889640
    | 9,6 => 1622419130640
    | 9,7 => 1500025721040
    | 10,7 => 1271530869840
    | 10,8 => 1138729056465
    | 11,9 => 1649627951440
    | 12,9 => 1421133100240
    | 12,10 => 1349224889320
    | 13,10 => 1120730038120
    | 14,11 => 1739823287440
    | 15,11 => 1511328436240
    | 15,12 => 1505616064960
    | 16,12 => 1282318109170
    | 16,13 => 1222953737992
    | 17,13 => 1041056331784
    | 18,14 => 1842645970480
    | 19,14 => 1614151119280
    | 19,15 => 1614151119280
    | 20,15 => 1385656268080
    | 20,16 => 1385656268080
    | 21,16 => 1162296791806
    | 21,17 => 1148208163186
    | 22,17 => 941000094580
    | 23,18 => 1756960401280
    | 23,19 => 1683391983280
    | 24,19 => 1532576726380
    | 24,20 => 1509207934780
    | 25,20 => 1283742371380
    | 25,21 => 1283742371380
    | 26,21 => 1055247520180
    | 27,23 => 1616098518580
    | 27,24 => 1616098518580
    | 28,24 => 1387603667380
    | 28,25 => 1387603667380
    | 29,25 => 1195460269780
    | 29,26 => 1086405908980
    | _,_ => 0

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma arch30_valid : arch30.test = true := by decide +kernel

lemma arch30_win : Wins (by decide : 0 < 30) (2689/1000 - 1/2) := by
  apply (win arch30_valid (by decide) ⟨18,by decide⟩).mono
  change 2689/1000 - 1/2 ≤ (1871207826880:ℝ) / (2 * (114247425600:ℕ)) - (1370969107200:ℝ) / (2 * (114247425600:ℕ))
  norm_num

def arch35 : Grid where
  n := 35
  half := 25112786437939200
  mass := 3
  edge := 301353437255270400
  x i := match i with
    | 0 => 289394967522918400
    | 1 => 303603517744384000
    | 2 => 242067023851417600
    | 3 => 321135085635020800
    | 4 => 267768557471641600
    | 5 => 340159923845580800
    | 6 => 289934350969702400
    | 7 => 222251632052876800
    | 8 => 363750723226675200
    | 9 => 313525150350796800
    | 10 => 241180417581004800
    | 11 => 345035038637036800
    | 12 => 275416890616553920
    | 13 => 364860922666988800
    | 14 => 309656282799659120
    | 15 => 252487824738435520
    | 16 => 387462430461134080
    | 17 => 337236857585255680
    | 18 => 282674837350211540
    | 19 => 232449264474333140
    | 20 => 418853413508558080
    | 21 => 362349644023194880
    | 22 => 312124071147316480
    | 23 => 256584386778328024
    | 24 => 206358813902449624
    | 25 => 395310176222990080
    | 26 => 345084603347111680
    | 27 => 287720866829378216
    | 28 => 237495293953499816
    | 29 => 347999992110418336
    | 30 => 297774419234539936
    | 31 => 247548846358661536
    | 32 => 316855074229382104
    | 33 => 266629501353503704
    | 34 => 266629501353503704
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
    | 18 => 8
    | 19 => 8
    | 20 => 9
    | 21 => 9
    | 22 => 9
    | 23 => 9
    | 24 => 9
    | 25 => 10
    | 26 => 10
    | 27 => 10
    | 28 => 10
    | 29 => 11
    | 30 => 11
    | 31 => 11
    | 32 => 12
    | 33 => 12
    | 34 => 13
    | _ => 0
  f i j := match i,j with
    | 1,0 => 76
    | 2,0 => 26
    | 3,1 => 53
    | 4,1 => 20
    | 4,2 => 23
    | 5,3 => 33
    | 6,3 => 17
    | 6,4 => 24
    | 7,4 => 16
    | 8,5 => 19
    | 9,5 => 11
    | 9,6 => 22
    | 10,6 => 16
    | 10,7 => 13
    | 11,8 => 16
    | 11,9 => 16
    | 12,9 => 14
    | 12,10 => 26
    | 13,11 => 19
    | 14,11 => 10
    | 14,12 => 14
    | 15,12 => 23
    | 16,13 => 10
    | 17,13 => 6
    | 17,14 => 10
    | 18,14 => 11
    | 18,15 => 9
    | 19,15 => 11
    | 20,16 => 4
    | 21,16 => 3
    | 21,17 => 6
    | 22,17 => 7
    | 22,18 => 8
    | 23,18 => 9
    | 23,19 => 4
    | 24,19 => 4
    | 25,20 => 1
    | 25,21 => 3
    | 26,21 => 3
    | 26,22 => 6
    | 27,22 => 6
    | 27,23 => 6
    | 28,23 => 4
    | 28,24 => 1
    | 29,25 => 1
    | 29,26 => 3
    | 30,26 => 3
    | 30,27 => 6
    | 31,27 => 3
    | 31,28 => 2
    | 32,29 => 1
    | 32,30 => 3
    | 33,30 => 3
    | 33,31 => 2
    | 34,32 => 1
    | 34,33 => 2
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 314507753960857600
    | 2,0 => 264282181084979200
    | 3,1 => 328716304182323200
    | 4,1 => 278490731306444800
    | 4,2 => 267179810289356800
    | 5,3 => 346247872072960000
    | 6,3 => 296022299197081600
    | 6,4 => 292881343909580800
    | 7,4 => 242655771033702400
    | 8,5 => 365272710283520000
    | 9,5 => 315047137407641600
    | 9,6 => 315047137407641600
    | 10,6 => 266293204018944000
    | 10,7 => 247364418490816000
    | 11,8 => 365558082856678400
    | 11,9 => 338637936788736000
    | 12,9 => 288412363912857600
    | 12,10 => 259726440459257600
    | 13,11 => 370147825074976000
    | 14,11 => 319922252199097600
    | 14,12 => 300529677054493120
    | 15,12 => 250304104178614720
    | 16,13 => 389973709104928000
    | 17,13 => 339748136229049600
    | 17,14 => 334769069237598320
    | 18,14 => 284543496361719920
    | 18,15 => 277600611176374720
    | 19,15 => 227375038300496320
    | 20,16 => 412575216899073280
    | 21,16 => 362349644023194880
    | 21,17 => 362349644023194880
    | 22,17 => 314338724693620640
    | 22,18 => 307787623788150740
    | 23,18 => 257562050912272340
    | 23,19 => 238307396458680601
    | 24,19 => 212637010511934424
    | 25,20 => 393740627070618880
    | 25,21 => 387462430461134080
    | 26,21 => 337236857585255680
    | 26,22 => 330024746705294784
    | 27,22 => 291025228247805376
    | 27,23 => 262608080391439016
    | 28,23 => 231471600340388824
    | 28,24 => 231471600340388824
    | 29,25 => 370197389785050880
    | 29,26 => 332229930739561088
    | 30,26 => 319971816909172480
    | 30,27 => 278468835028835776
    | 31,27 => 262608080391439016
    | 31,28 => 222436059920722336
    | 32,29 => 322887205672479136
    | 32,30 => 306473434935703360
    | 33,30 => 272661632796600736
    | 33,31 => 245024910969888556
    | 34,32 => 291742287791442904
    | 34,33 => 254073108134534104
    | _,_ => 0

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma arch35_valid : arch35.test = true := by decide +kernel

lemma arch35_win : Wins (by decide : 0 < 35) (2839/1000 - 1/2) := by
  apply (win arch35_valid (by decide) ⟨20,by decide⟩).mono
  change 2839/1000 - 1/2 ≤ (418853413508558080:ℝ) / (2 * (25112786437939200:ℕ)) - (301353437255270400:ℝ) / (2 * (25112786437939200:ℕ))
  norm_num

def arch42 : Grid where
  n := 42
  half := 3138234456987902374502400
  mass := 3
  edge := 37658813483854828494028800
  x i := match i with
    | 0 => 36239135991407920276992000
    | 1 => 38296423024322211833610240
    | 2 => 31579333312850125842124800
    | 3 => 40583610848906615259095040
    | 4 => 34221069119760401673400320
    | 5 => 26647822023297707825049600
    | 6 => 43481907549372998189113344
    | 7 => 37205438635397193440108544
    | 8 => 28136763416739876502855680
    | 9 => 41466534807222284482584576
    | 10 => 33691762561211878795296768
    | 11 => 44204724585347338146521088
    | 12 => 37928255671371533397516288
    | 13 => 27791881782074622331232256
    | 14 => 42803544201336515222765568
    | 15 => 34068350696050427080237056
    | 16 => 45776002639760136127448064
    | 17 => 39499533725784331378443264
    | 18 => 28219538385531335778803712
    | 19 => 44248689100148925481154208
    | 20 => 34133574383747841114178560
    | 21 => 46726242618823585250498208
    | 22 => 37972220186173120732149408
    | 23 => 31541119832323052196111360
    | 24 => 49550653630112697387550368
    | 25 => 42406509459137040949593582
    | 26 => 36130040545161236200588782
    | 27 => 29853571631185431451583982
    | 28 => 53473446701347575355678368
    | 29 => 44619367089064408008537582
    | 30 => 38342898175088603259532782
    | 31 => 32066429261112798510527982
    | 32 => 25789960347136993761523182
    | 33 => 48119705521858606810867182
    | 34 => 41843236607882802061862382
    | 35 => 34058001128047428863577582
    | 36 => 27781532214071624114572782
    | 37 => 45766029679117680029990382
    | 38 => 39489560765141875280985582
    | 39 => 33213091851166070531980782
    | 40 => 39489560765141875280985582
    | 41 => 33213091851166070531980782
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
    | 16 => 8
    | 17 => 8
    | 18 => 8
    | 19 => 9
    | 20 => 9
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
    | 31 => 12
    | 32 => 12
    | 33 => 13
    | 34 => 13
    | 35 => 13
    | 36 => 13
    | 37 => 14
    | 38 => 14
    | 39 => 14
    | 40 => 15
    | 41 => 15
    | _ => 0
  f i j := match i,j with
    | 1,0 => 90
    | 2,0 => 33
    | 3,1 => 59
    | 4,1 => 28
    | 4,2 => 23
    | 5,2 => 7
    | 6,3 => 36
    | 7,3 => 20
    | 7,4 => 30
    | 8,4 => 18
    | 8,5 => 4
    | 9,6 => 33
    | 9,7 => 25
    | 10,7 => 22
    | 10,8 => 19
    | 11,9 => 35
    | 12,9 => 20
    | 12,10 => 13
    | 13,10 => 25
    | 14,11 => 32
    | 14,12 => 14
    | 15,12 => 16
    | 15,13 => 22
    | 16,14 => 27
    | 17,14 => 16
    | 17,15 => 8
    | 18,15 => 27
    | 19,16 => 24
    | 19,17 => 8
    | 20,17 => 13
    | 20,18 => 24
    | 21,19 => 19
    | 22,19 => 10
    | 22,20 => 11
    | 23,20 => 23
    | 24,21 => 10
    | 25,21 => 6
    | 25,22 => 9
    | 26,22 => 9
    | 26,23 => 8
    | 27,23 => 12
    | 28,24 => 4
    | 29,24 => 3
    | 29,25 => 6
    | 30,25 => 6
    | 30,26 => 6
    | 31,26 => 8
    | 31,27 => 4
    | 32,27 => 5
    | 33,28 => 1
    | 33,29 => 3
    | 34,29 => 3
    | 34,30 => 5
    | 35,30 => 4
    | 35,31 => 5
    | 36,31 => 4
    | 36,32 => 2
    | 37,33 => 1
    | 37,34 => 3
    | 38,34 => 2
    | 38,35 => 4
    | 39,35 => 2
    | 39,36 => 3
    | 40,37 => 1
    | 40,38 => 2
    | 41,38 => 1
    | 41,39 => 2
    | _,_ => 0
  p i j := match i,j with
    | 1,0 => 39377370448395822651494400
    | 2,0 => 33100901534420017902489600
    | 3,1 => 41434657481310114208112640
    | 4,1 => 35158188567334309459107840
    | 4,2 => 34717567769838028216627200
    | 5,2 => 28441098855862223467622400
    | 6,3 => 43721845305894517633597440
    | 7,3 => 37445376391918712884592640
    | 7,4 => 37359303576748304047902720
    | 8,4 => 31082834662772499298897920
    | 8,5 => 29786056480285610199552000
    | 9,6 => 43743657829214655764914176
    | 9,7 => 40343673092385095814610944
    | 10,7 => 34067204178409291065606144
    | 10,8 => 31274997873727778877358080
    | 11,9 => 44604769264210186857086976
    | 12,9 => 38328300350234382108082176
    | 12,10 => 36829997018199781169799168
    | 13,10 => 30553528104223976420794368
    | 14,11 => 44642273452853578923702528
    | 14,12 => 41066490128359435772018688
    | 15,12 => 34790021214383631023013888
    | 15,13 => 30930116239062524705734656
    | 16,14 => 45941778658324417597267968
    | 17,14 => 39665309744348612848263168
    | 17,15 => 37206585153038329454739456
    | 18,15 => 31009080125076137889472512
    | 19,16 => 45962500660644952780995456
    | 19,17 => 42637768182772233752945664
    | 20,17 => 36361299268796429003940864
    | 20,18 => 31357772842519238153306112
    | 21,19 => 47386923557136827855656608
    | 22,19 => 41110454643161023106651808
    | 22,20 => 37271808840735743488680960
    | 23,20 => 30995339926759938739676160
    | 24,21 => 49864477075811487625000608
    | 25,21 => 43588008161835682875995808
    | 25,22 => 41096862416423295691856282
    | 26,22 => 37478446819263820668761542
    | 26,23 => 34679354289310954570613760
    | 27,23 => 28402885375335149821608960
    | 28,24 => 52688888087100599762052768
    | 29,24 => 46412419173124795013047968
    | 29,25 => 44761772054752967363892258
    | 30,25 => 39268275002149138575091182
    | 30,26 => 39268275002149138575091182
    | 31,26 => 33842635504935435316431315
    | 31,27 => 29011909740201182486983716
    | 32,27 => 27045254129932154711324142
    | 33,28 => 50335212244359672981175968
    | 33,29 => 46335125128695617295930120
    | 34,29 => 44981471064870704436364782
    | 34,30 => 41481132632076505634035182
    | 35,30 => 37196235585035331238079982
    | 35,31 => 34975331200090046480739822
    | 36,31 => 28928194804124896136025582
    | 36,32 => 28928194804124896136025582
    | 37,33 => 44981471064870704436364782
    | 37,34 => 44981471064870704436364782
    | 38,34 => 40937976668367060992294382
    | 38,35 => 37196235585035331238079982
    | 39,35 => 36351326308153972906483182
    | 39,36 => 30074857394178168157478382
    | 40,37 => 42627795222129777655487982
    | 40,38 => 37920443536647924093734382
    | 41,38 => 36351326308153972906483182
    | 41,39 => 31643974622672119344729582
    | _,_ => 0

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma arch42_valid : arch42.test = true := by decide +kernel

lemma arch42_win : Wins (by decide : 0 < 42) (3019/1000 - 1/2) := by
  apply (win arch42_valid (by decide) ⟨28,by decide⟩).mono
  change 3019/1000 - 1/2 ≤ (53473446701347575355678368:ℝ) / (2 * (3138234456987902374502400:ℕ)) - (37658813483854828494028800:ℝ) / (2 * (3138234456987902374502400:ℕ))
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

namespace BlockStack.Drift

variable {N : ℕ}

set_option maxHeartbeats 3000000 in
lemma finite (hN : 0 < N) (hn : 12 ≤ N) (hi : N ≤ 226) :
    Wins hN (rate ((N:ℝ)-1)-1/2) := by
  by_cases k12 : N ≤ 13
  · exact span Grid.row12_win (by omega) k12 (by decide) 3 (t := 2887/10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [corr,Charge.cap])
  by_cases k14 : N ≤ 15
  · exact span Grid.row14_win (by omega) k14 (by decide) 4 (t := 2673/10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [corr,Charge.cap])
  by_cases k16 : N ≤ 17
  · exact span Grid.row16_win (by omega) k16 (by decide) 4 (t := 2500/10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [corr,Charge.cap])
  by_cases k18 : N ≤ 19
  · exact span Grid.row18_win (by omega) k18 (by decide) 4 (t := 2358/10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [corr,Charge.cap])
  by_cases k20 : N ≤ 21
  · exact span Grid.row20_win (by omega) k20 (by decide) 4 (t := 2237/10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [corr,Charge.cap])
  by_cases k22 : N ≤ 23
  · exact span Grid.arch22_win (by omega) k22 (by decide) 4 (t := 2133/10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [corr,Charge.cap])
  by_cases k24 : N ≤ 25
  · exact span Grid.arch24_win (by omega) k24 (by decide) 4 (t := 2042/10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [corr,Charge.cap])
  by_cases k26 : N ≤ 27
  · exact span Grid.row26_win (by omega) k26 (by decide) 5 (t := 1962/10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [corr,Charge.cap])
  by_cases k28 : N ≤ 29
  · exact span Grid.arch28_win (by omega) k28 (by decide) 5 (t := 1890/10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [corr,Charge.cap])
  by_cases k30 : N ≤ 34
  · exact span Grid.arch30_win (by omega) k30 (by decide) 5 (t := 1741/10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [corr,Charge.cap])
  by_cases k35 : N ≤ 41
  · exact span Grid.arch35_win (by omega) k35 (by decide) 5 (t := 1582/10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [corr,Charge.cap])
  by_cases k42 : N ≤ 52
  · exact span Grid.arch42_win (by omega) k42 (by decide) 6 (t := 1401/10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [corr,Charge.cap])
  by_cases k53 : N ≤ 69
  · exact span Grid.arch53_win (by omega) k53 (by decide) 6 (t := 1213/10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [corr,Charge.cap])
  by_cases k70 : N ≤ 130
  · exact span Grid.arch70_win (by omega) k70 (by decide) 7 (t := 881/10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [corr,Charge.cap])
  exact span Grid.arch131_win (by omega) hi (by decide) 8 (t := 667/10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [corr,Charge.cap])

lemma all (hN : 0 < N) (hn : 12 ≤ N) : Wins hN (rate ((N:ℝ)-1)-1/2) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases sm : N ≤ 226
    · exact finite hN hn sm
    obtain ⟨m,rfl⟩ : ∃ m, N = m+12 := ⟨N-12,by omega⟩
    exact grow (by omega : 215 ≤ m) (ih m (by omega) (by omega) (by omega))

end BlockStack.Drift

open Real

namespace BlockStack

variable {N : ℕ} {a : Layout N} {i j b : Fin N} {u v : ℝ}

lemma Drift.bend (hu : 1 ≤ u) (hv : 1 ≤ v) (le : v ≤ u+1/2) :
    1 - (min v u + 1/2)/u ≤ rate u - rate v := by
  rcases le_total v u with d|d
  · rw [min_eq_left d]
    exact step hv d
  rw [min_eq_right d]
  have up : 0 < u := by linarith
  have cmp : rad v ≤ rad u := sqrt_le_sqrt (one_div_le_one_div_of_le up d)
  have c := corr_mono (radial hv).1.le cmp (radial hu).2.1
  have b : v/u ≤ (u+1/2)/u := div_le_div_of_nonneg_right le up.le
  unfold rate
  linarith only [c,b,log_ratio (by linarith : 0 < v) up]

end BlockStack

open BlockStack

theorem OMA.solution : OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1.H2 := by
  refine ⟨Drift.rate,fun _ h => Drift.bottom h,fun _ _ h k l => Drift.bend h k l,?_⟩
  intro N hN hn
  obtain ⟨t,ht,base,reach⟩ := Drift.all hN hn
  rw [sub_add_cancel] at reach
  exact ⟨t,ht,base,reach⟩
