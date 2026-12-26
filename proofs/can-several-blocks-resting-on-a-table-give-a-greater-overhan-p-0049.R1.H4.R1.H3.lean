import OMAReductions.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H4_R1
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Push
import Mathlib.Tactic.Choose
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Continuity
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Compatible vertical motions and comparison by parabolic stacks

The finite theorem of alternatives is used twice. It proves that the
parabolic brick stacks are balanced and gives a witness for failure
of rebalancing above a unit interval. The table cost of that operation
is controlled by connecting the original and new forces. Exponential
test functions bound the height and the sum over block centres.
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

namespace BlockStack.Dual
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

set_option maxHeartbeats 1500000 in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/proofs/Arxiv.2610.08796.exists_isPolyTime_bayesNash.R2.H3.R1.H2.lean#L79-L299 (via LTS Wiki)
theorem fourier_motzkin :
    ∀ (n : ℕ) {m : ℕ} (a : Fin m → Fin n → K) (b : Fin m → K),
      (∃ x : Fin n → K, ∀ i : Fin m, ∑ j : Fin n, a i j * x j ≤ b i) ∨
      (∃ w : Fin m → K,
        (∀ i, 0 ≤ w i) ∧
        (∀ j : Fin n, ∑ i : Fin m, w i * a i j = 0) ∧
        ∑ i : Fin m, w i * b i < 0)
  | 0, m, a, b => by
    by_cases h : ∀ i : Fin m, 0 ≤ b i
    · left
      refine ⟨Fin.elim0, fun i => ?_⟩
      simpa using h i
    · right
      push Not at h
      obtain ⟨i₀, hi₀⟩ := h
      refine ⟨Pi.single i₀ (1 : K), ?_, fun j => Fin.elim0 j, ?_⟩
      · intro i
        by_cases hi : i = i₀
        · subst hi; simp
        · simp [Pi.single_eq_of_ne hi]
      · rw [Finset.sum_eq_single i₀]
        · simp [hi₀]
        · intro i _ hi; simp [Pi.single_eq_of_ne hi]
        · intro habs; exact absurd (Finset.mem_univ _) habs
  | n + 1, m, a, b => by
    classical
    let Z : Finset (Fin m) := Finset.univ.filter fun i => a i 0 = 0
    let P : Finset (Fin m) := Finset.univ.filter fun i => 0 < a i 0
    let N : Finset (Fin m) := Finset.univ.filter fun i => a i 0 < 0
    let Idx := {i : Fin m // i ∈ Z} ⊕ ({i : Fin m // i ∈ P} × {k : Fin m // k ∈ N})
    let e := Fintype.equivFin Idx
    let a' : Fin (Fintype.card Idx) → Fin n → K := fun r j =>
      match e.symm r with
      | Sum.inl i => a i.1 j.succ
      | Sum.inr (i, k) => (-a k.1 0) * a i.1 j.succ + a i.1 0 * a k.1 j.succ
    let b' : Fin (Fintype.card Idx) → K := fun r =>
      match e.symm r with
      | Sum.inl i => b i.1
      | Sum.inr (i, k) => (-a k.1 0) * b i.1 + a i.1 0 * b k.1
    rcases fourier_motzkin n a' b' with ⟨y, hy⟩ | ⟨w', hw'_nn, hw'_eq, hw'_lt⟩
    · left
      have hZ : ∀ i ∈ Z, ∑ j : Fin n, a i j.succ * y j ≤ b i := by
        intro i hi
        have := hy (e (Sum.inl ⟨i, hi⟩))
        simpa [a', b'] using this
      have hPN' : ∀ i ∈ P, ∀ k ∈ N,
          (b k - ∑ j : Fin n, a k j.succ * y j) / a k 0 ≤
          (b i - ∑ j : Fin n, a i j.succ * y j) / a i 0 := by
        intro i hi k hk
        have hi0 : 0 < a i 0 := (Finset.mem_filter.mp hi).2
        have hk0 : a k 0 < 0 := (Finset.mem_filter.mp hk).2
        have hkneg : 0 < -a k 0 := neg_pos.mpr hk0
        have hcomb := hy (e (Sum.inr (⟨i, hi⟩, ⟨k, hk⟩)))
        simp only [a', b', Equiv.symm_apply_apply] at hcomb
        have hrew :
            ∑ j : Fin n, ((-a k 0) * a i j.succ + a i 0 * a k j.succ) * y j =
            (-a k 0) * (∑ j : Fin n, a i j.succ * y j) +
            a i 0 * (∑ j : Fin n, a k j.succ * y j) := by
          simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        rw [hrew] at hcomb
        have hmul : 0 < a i 0 * (-a k 0) := mul_pos hi0 hkneg
        have hdiff : 0 ≤ (b i - ∑ j : Fin n, a i j.succ * y j) / a i 0 -
            (b k - ∑ j : Fin n, a k j.succ * y j) / a k 0 := by
          have hcalc : (a i 0 * (-a k 0)) *
              ((b i - ∑ j : Fin n, a i j.succ * y j) / a i 0 -
               (b k - ∑ j : Fin n, a k j.succ * y j) / a k 0) =
              (-a k 0) * (b i - ∑ j : Fin n, a i j.succ * y j) +
              a i 0 * (b k - ∑ j : Fin n, a k j.succ * y j) := by
            field_simp [ne_of_gt hi0, ne_of_lt hk0]
            ring
          have hrhs : 0 ≤ (-a k 0) * (b i - ∑ j : Fin n, a i j.succ * y j) +
              a i 0 * (b k - ∑ j : Fin n, a k j.succ * y j) := by linarith
          nlinarith
        linarith
      let U : Fin m → K := fun i => (b i - ∑ j : Fin n, a i j.succ * y j) / a i 0
      let x0 : K :=
        if hP : P.Nonempty then P.inf' hP U
        else if hN : N.Nonempty then N.sup' hN U
        else 0
      have hx0_P : ∀ i ∈ P, x0 ≤ U i := by
        intro i hi
        have hP : P.Nonempty := ⟨i, hi⟩
        simp only [x0, dif_pos hP]
        exact Finset.inf'_le U hi
      have hx0_N : ∀ k ∈ N, U k ≤ x0 := by
        intro k hk
        by_cases hP : P.Nonempty
        · simp only [x0, dif_pos hP]
          exact Finset.le_inf' hP U (fun i hi => hPN' i hi k hk)
        · have hN : N.Nonempty := ⟨k, hk⟩
          simp only [x0, dif_neg hP, dif_pos hN]
          exact Finset.le_sup' U hk
      refine ⟨Fin.cons x0 y, fun i => ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rcases lt_trichotomy (a i 0) 0 with hlt | heq | hgt
      · have hiN : i ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        have hle := hx0_N i hiN
        have hneg : 0 < -a i 0 := neg_pos.mpr hlt
        have hcalc : (-a i 0) * U i = -(b i - ∑ j : Fin n, a i j.succ * y j) := by
          simp only [U]
          field_simp [ne_of_lt hlt]
        have : (-a i 0) * U i ≤ (-a i 0) * x0 := mul_le_mul_of_nonneg_left hle (le_of_lt hneg)
        linarith
      · have hiZ : i ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
        rw [heq, zero_mul, zero_add]
        exact hZ i hiZ
      · have hiP : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
        have hle := hx0_P i hiP
        have hcalc : a i 0 * U i = b i - ∑ j : Fin n, a i j.succ * y j := by
          simp only [U]
          field_simp [ne_of_gt hgt]
        have : a i 0 * x0 ≤ a i 0 * U i := mul_le_mul_of_nonneg_left hle (le_of_lt hgt)
        linarith
    · right
      let wZ : {i : Fin m // i ∈ Z} → K := fun i => w' (e (Sum.inl i))
      let wPN : {i : Fin m // i ∈ P} → {k : Fin m // k ∈ N} → K :=
        fun i k => w' (e (Sum.inr (i, k)))
      let w : Fin m → K := fun r =>
        if hZ : r ∈ Z then wZ ⟨r, hZ⟩
        else if hP : r ∈ P then ∑ k : {k : Fin m // k ∈ N}, wPN ⟨r, hP⟩ k * (-a k.1 0)
        else if hN : r ∈ N then ∑ i : {i : Fin m // i ∈ P}, wPN i ⟨r, hN⟩ * a i.1 0
        else 0
      have hw_nn : ∀ r, 0 ≤ w r := by
        intro r
        dsimp only [w]
        split_ifs with hZ hP hN
        · exact hw'_nn _
        · exact Finset.sum_nonneg fun k _ => mul_nonneg (hw'_nn _)
            (le_of_lt (neg_pos.mpr (Finset.mem_filter.mp k.2).2))
        · exact Finset.sum_nonneg fun i _ => mul_nonneg (hw'_nn _)
            (le_of_lt (Finset.mem_filter.mp i.2).2)
        · exact le_rfl
      have hsum_split : ∀ f : Fin m → K,
          ∑ r : Fin m, w r * f r =
          (∑ i : {i : Fin m // i ∈ Z}, wZ i * f i.1) +
          ∑ i : {i : Fin m // i ∈ P}, ∑ k : {k : Fin m // k ∈ N},
            wPN i k * ((-a k.1 0) * f i.1 + a i.1 0 * f k.1) := by
        intro f
        have hpart : (Finset.univ : Finset (Fin m)) = Z ∪ (P ∪ N) := by
          ext r
          simp only [Finset.mem_univ, Finset.mem_union, Z, P, N, Finset.mem_filter, true_and,
            true_iff]
          rcases lt_trichotomy (a r 0) 0 with h | h | h
          · exact Or.inr (Or.inr h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        have hdisjPN : Disjoint P N := by
          rw [Finset.disjoint_left]
          intro r hrP hrN
          have h1 := (Finset.mem_filter.mp hrP).2
          have h2 := (Finset.mem_filter.mp hrN).2
          linarith
        have hdisjZ : Disjoint Z (P ∪ N) := by
          rw [Finset.disjoint_left]
          intro r hrZ hrPN
          have h0 := (Finset.mem_filter.mp hrZ).2
          rcases Finset.mem_union.mp hrPN with hrP | hrN
          · linarith [(Finset.mem_filter.mp hrP).2]
          · linarith [(Finset.mem_filter.mp hrN).2]
        rw [hpart, Finset.sum_union hdisjZ, Finset.sum_union hdisjPN]
        have h1 : ∑ r ∈ Z, w r * f r = ∑ i : {i : Fin m // i ∈ Z}, wZ i * f i.1 := by
          rw [← Finset.sum_coe_sort Z]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [w, dif_pos i.2]
        have h2 : ∑ r ∈ P, w r * f r =
            ∑ i : {i : Fin m // i ∈ P}, ∑ k : {k : Fin m // k ∈ N},
              wPN i k * ((-a k.1 0) * f i.1) := by
          rw [← Finset.sum_coe_sort P]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hniZ : i.1 ∉ Z := fun h => by
            linarith [(Finset.mem_filter.mp h).2, (Finset.mem_filter.mp i.2).2]
          simp only [w, dif_neg hniZ, dif_pos i.2, Finset.sum_mul, mul_assoc]
        have h3 : ∑ r ∈ N, w r * f r =
            ∑ i : {i : Fin m // i ∈ P}, ∑ k : {k : Fin m // k ∈ N},
              wPN i k * (a i.1 0 * f k.1) := by
          rw [← Finset.sum_coe_sort N, Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hnkZ : k.1 ∉ Z := fun h => by
            linarith [(Finset.mem_filter.mp h).2, (Finset.mem_filter.mp k.2).2]
          have hnkP : k.1 ∉ P := fun h => by
            linarith [(Finset.mem_filter.mp h).2, (Finset.mem_filter.mp k.2).2]
          simp only [w, dif_neg hnkZ, dif_neg hnkP, dif_pos k.2, Finset.sum_mul, mul_assoc]
        rw [h1, h2, h3]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      have hsum_e : ∀ (gZ : {i : Fin m // i ∈ Z} → K)
          (gPN : {i : Fin m // i ∈ P} × {k : Fin m // k ∈ N} → K),
          (∑ i : {i : Fin m // i ∈ Z}, wZ i * gZ i) +
          (∑ i : {i : Fin m // i ∈ P}, ∑ k : {k : Fin m // k ∈ N}, wPN i k * gPN (i, k)) =
          ∑ r : Fin (Fintype.card Idx), w' r *
            (match e.symm r with | Sum.inl i => gZ i | Sum.inr p => gPN p) := by
        intro gZ gPN
        rw [← e.sum_comp]
        dsimp only [Idx]
        simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
        rfl
      refine ⟨w, hw_nn, ?_, ?_⟩
      · intro j
        refine Fin.cases ?_ ?_ j
        · rw [hsum_split (fun r => a r 0)]
          have hZ0 : ∑ i : {i : Fin m // i ∈ Z}, wZ i * a i.1 0 = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [(Finset.mem_filter.mp i.2).2, mul_zero]
          have hPN0 : ∑ i : {i : Fin m // i ∈ P}, ∑ k : {k : Fin m // k ∈ N},
              wPN i k * ((-a k.1 0) * a i.1 0 + a i.1 0 * a k.1 0) = 0 :=
            Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => by ring
          rw [hZ0, hPN0, add_zero]
        · intro j'
          rw [hsum_split (fun r => a r j'.succ)]
          rw [hsum_e (fun i => a i.1 j'.succ)
            (fun p => (-a p.2.1 0) * a p.1.1 j'.succ + a p.1.1 0 * a p.2.1 j'.succ)]
          convert hw'_eq j' using 1
          refine Finset.sum_congr rfl fun r _ => by cases h : e.symm r <;> simp [a', h]
      · rw [hsum_split b]
        rw [hsum_e (fun i => b i.1) (fun p => (-a p.2.1 0) * b p.1.1 + a p.1.1 0 * b p.2.1)]
        convert hw'_lt using 1
        refine Finset.sum_congr rfl fun r _ => by cases h : e.symm r <;> simp [b', h]

end BlockStack.Dual

namespace BlockStack.Dual

variable {I J : Type}

def LinearShift (f : (J → ℝ) → ℝ) : Prop :=
  ∀ x y r, f (fun j => x j + r*y j) = f x + r*(f y - f 0)

noncomputable def axis [DecidableEq J] (j : J) : J → ℝ := fun k => if k = j then 1 else 0

lemma LinearShift.coordinates [DecidableEq J] [Fintype J] {f : (J → ℝ) → ℝ}
    (h : LinearShift f) (x : J → ℝ) :
    f x = f 0 + ∑ j, (f (axis j) - f 0) * x j := by
  suffices ∀ s : Finset J,
      f (fun j => if j ∈ s then x j else 0) = f 0 + ∑ j ∈ s, (f (axis j)-f 0)*x j by
    simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | @insert j s hj ih =>
    let z := fun k => if k ∈ s then x k else 0
    have e : (fun k => if k ∈ insert j s then x k else 0) =
        fun k => z k + x j * axis j k := by
      funext k
      by_cases eq : k = j
      · subst k; simp [z,axis,hj]
      simp [z,axis,eq]
    rw [e,h z (axis j) (x j),sum_insert hj]
    change f z = _ at ih
    rw [ih]
    ring

lemma alternative [Fintype I] [Fintype J] (f : I → (J → ℝ) → ℝ)
    (lin : ∀ i, LinearShift (f i))
    (ok : ∀ u : I → ℝ, (∀ i, 0 ≤ u i) → ∃ x, ∑ i, u i * f i x ≤ 0) :
    ∃ x, ∀ i, f i x ≤ 0 := by
  classical
  let e := Fintype.equivFin I
  let d := Fintype.equivFin J
  let A := fun i j => f i (axis j) - f i 0
  let a := fun i j => A (e.symm i) (d.symm j)
  let b := fun i => -f (e.symm i) 0
  have coord (i : I) (x : J → ℝ) :
      f i x = f i 0 + ∑ j, a (e i) j * x (d.symm j) := by
    rw [(lin i).coordinates x]
    simp only [a,e.symm_apply_apply,A]
    exact congrArg (f i 0 + ·) (d.symm.sum_comp (fun j => (f i (axis j) - f i 0) * x j)).symm
  rcases fourier_motzkin _ a b with ⟨z,hz⟩|⟨w,nn,zero,lt⟩
  · refine ⟨fun j => z (d j),fun i => ?_⟩
    rw [coord]
    have g := hz (e i)
    simp only [b,e.symm_apply_apply] at g
    simp only [d.apply_symm_apply]
    linarith
  obtain ⟨x,hx⟩ := ok (fun i => w (e i)) (fun i => nn _)
  have ex (i) : f (e.symm i) x = -b i + ∑ j, a i j * x (d.symm j) := by
    rw [coord]
    simp only [b,neg_neg,e.apply_symm_apply]
  have z : ∑ i, w i * (∑ j, a i j * x (d.symm j)) = 0 := by
    simp only [mul_sum,← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul,zero,zero_mul,sum_const_zero]
  have eq := e.symm.sum_comp (fun i => w (e i) * f i x)
  simp only [e.apply_symm_apply,ex,mul_add,mul_neg,sum_add_distrib,sum_neg_distrib,z,add_zero] at eq
  linarith

end BlockStack.Dual

namespace BlockStack.Dual

variable {I J A B : Type}

namespace LinearShift

variable {f g : (J → ℝ) → ℝ}
lemma point (j : J) : LinearShift (fun x => x j) := by
  intro x y r; simp

lemma const (c : ℝ) : LinearShift (J := J) (fun _ => c) := by
  intro x y r; simp

lemma minus (hf : LinearShift f) : LinearShift (fun x => -f x) := by
  intro x y r
  simp only [hf x y r]
  ring

lemma sub (hf : LinearShift f) (hg : LinearShift g) :
    LinearShift (fun x => f x - g x) := by
  intro x y r
  simp only [hf x y r,hg x y r]
  ring

lemma plus (hf : LinearShift f) (hg : LinearShift g) :
    LinearShift (fun x => f x + g x) := by
  intro x y r
  simp only [hf x y r,hg x y r]
  ring

lemma times (hf : LinearShift f) (c : ℝ) : LinearShift (fun x => c * f x) := by
  intro x y r
  simp only [hf x y r]
  ring

lemma total [Fintype I] {F : I → (J → ℝ) → ℝ} (h : ∀ i, LinearShift (F i)) :
    LinearShift (fun x => ∑ i, F i x) := by
  intro x y r
  simp only [fun i => h i x y r, sum_add_distrib, mul_sum, ← sum_sub_distrib]

end LinearShift

/-- A finite system of affine inequalities with a family of upper bounds
for its nonnegative linear combinations. The bounds are also nonpositive
at every feasible point. -/
structure Tests (P : (J → ℝ) → Prop) (ok : A → Prop) (V : A → (J → ℝ) → ℝ) : Prop where
  rows : ∃ (I : Type) (_ : Fintype I) (f : I → (J → ℝ) → ℝ),
    (∀ i, LinearShift (f i)) ∧ (∀ x, P x ↔ ∀ i, f i x ≤ 0) ∧
    ∀ u : I → ℝ, (∀ i, 0 ≤ u i) → ∃ a, ok a ∧ ∀ x, ∑ i, u i * f i x ≤ V a x
  sound : ∀ a, ok a → ∀ x, P x → V a x ≤ 0

namespace Tests

variable {P Q : (J → ℝ) → Prop} {ok : A → Prop} {also : B → Prop}
    {V : A → (J → ℝ) → ℝ} {W : B → (J → ℝ) → ℝ}

theorem feasible [Fintype J] (h : Tests P ok V) :
    (∃ x, P x) ↔ ∀ a, ok a → ∃ x, V a x ≤ 0 := by
  constructor
  · rintro ⟨x,hx⟩ a ha
    exact ⟨x,h.sound a ha x hx⟩
  intro all
  obtain ⟨I,fi,f,lin,eq,ub⟩ := h.rows
  have combo : ∀ u : I → ℝ, (∀ i, 0 ≤ u i) → ∃ x, ∑ i, u i * f i x ≤ 0 := by
    intro u hu
    obtain ⟨a,ha,le⟩ := ub u hu
    obtain ⟨x,hx⟩ := all a ha
    exact ⟨x,(le x).trans hx⟩
  obtain ⟨x,hx⟩ := alternative f lin combo
  exact ⟨x,(eq x).mpr hx⟩

lemma pair (h : Tests P ok V) (k : Tests Q also W) :
    Tests (fun x => P x ∧ Q x) (fun d : A × B => ok d.1 ∧ also d.2)
      (fun d x => V d.1 x + W d.2 x) := by
  constructor
  · obtain ⟨I,fi,f,lf,pf,cf⟩ := h.rows
    obtain ⟨L,fl,g,lg,pg,cg⟩ := k.rows
    refine ⟨I ⊕ L, inferInstance, Sum.elim f g, ?_, ?_, ?_⟩
    · rintro (i|i)
      · exact lf i
      exact lg i
    · intro x
      simp only [pf,pg,Sum.forall,Sum.elim_inl,Sum.elim_inr]
    intro u nn
    obtain ⟨a,ha,va⟩ := cf (fun i => u (.inl i)) (fun i => nn _)
    obtain ⟨b,hb,vb⟩ := cg (fun j => u (.inr j)) (fun j => nn _)
    refine ⟨(a,b),⟨ha,hb⟩,fun x => ?_⟩
    rw [Fintype.sum_sum_type]
    exact add_le_add (va x) (vb x)
  exact fun d hd x hx => add_nonpos (h.sound d.1 hd.1 x hx.1) (k.sound d.2 hd.2 x hx.2)

lemma family [Fintype I] {p : I → (J → ℝ) → Prop} {o : I → A → Prop}
    {v : I → A → (J → ℝ) → ℝ} (h : ∀ i, Tests (p i) (o i) (v i)) :
    Tests (fun x => ∀ i, p i x) (fun a : I → A => ∀ i, o i (a i))
      (fun a x => ∑ i, v i (a i) x) := by
  constructor
  · choose L fl f lin eq ub using fun i => (h i).rows
    let _ : ∀ i, Fintype (L i) := fl
    refine ⟨Σ i, L i,inferInstance,fun t => f t.1 t.2,fun t => lin _ _,?_,?_⟩
    · intro x; simp only [eq,Sigma.forall]
    intro u nn
    choose a ha le using fun i => ub i (fun j => u ⟨i,j⟩) (fun j => nn _)
    refine ⟨a,ha,fun x => ?_⟩
    rw [Fintype.sum_sigma]
    exact sum_le_sum (fun i _ => le i x)
  exact fun a ha x hx => sum_nonpos (fun i _ => (h i).sound _ (ha i) _ (hx i))

end Tests
end BlockStack.Dual

namespace BlockStack.Dual.Tests

variable {J : Type} {f : (J → ℝ) → ℝ}

lemma le_zero (hf : LinearShift f) :
    Tests (fun x => f x ≤ 0) (fun u : ℝ => 0 ≤ u) (fun u x => u*f x) := by
  constructor
  · refine ⟨Unit,inferInstance,fun _ => f,fun _ => hf,?_,?_⟩
    · simp
    intro w hw
    exact ⟨w (),hw (),fun x => by simp⟩
  exact fun _ h _ g => mul_nonpos_of_nonneg_of_nonpos h g

lemma equal_zero (hf : LinearShift f) :
    Tests (fun x => f x = 0) (fun _ : ℝ => True) (fun u x => u*f x) := by
  constructor
  · obtain ⟨I,fi,g,lin,eq,bd⟩ := ((le_zero hf).pair (le_zero hf.minus)).rows
    refine ⟨I,fi,g,lin,fun x => ?_,fun w hw => ?_⟩
    · rw [← eq]
      constructor
      · intro e; rw [e]; norm_num
      rintro ⟨le,ge⟩; linarith
    obtain ⟨d,_,le⟩ := bd w hw
    refine ⟨d.1-d.2,trivial,fun x => (le x).trans ?_⟩
    exact le_of_eq (by ring)
  intro w _ x hx
  rw [hx,mul_zero]

lemma box (hf : LinearShift f) :
    Tests (fun x => |f x| ≤ 1/2) (fun _ : ℝ => True)
      (fun u x => u*f x - |u|/2) := by
  constructor
  · obtain ⟨I,fi,g,lin,eq,bd⟩ :=
      ((le_zero (hf.sub (.const (1/2)))).pair (le_zero (hf.minus.sub (.const (1/2))))).rows
    refine ⟨I,fi,g,lin,fun x => ?_,fun w hw => ?_⟩
    · rw [← eq,abs_le]
      constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
    obtain ⟨d,⟨a,b⟩,le⟩ := bd w hw
    refine ⟨d.1-d.2,trivial,fun x => (le x).trans ?_⟩
    have e : |d.1-d.2| ≤ d.1+d.2 := abs_le.mpr ⟨by linarith,by linarith⟩
    linarith
  intro u _ x hx
  have e := mul_le_mul_of_nonneg_left hx (abs_nonneg u)
  rw [← abs_mul] at e
  linarith [le_abs_self (u*f x)]

lemma on_eq (hf : LinearShift f) (p : Prop) :
    Tests (fun x => p → f x = 0) (fun u : ℝ => ¬p → u = 0) (fun u x => u*f x) := by
  by_cases hp : p
  · simpa only [hp,true_implies,not_true_eq_false,false_implies] using equal_zero hf
  constructor
  · refine ⟨Unit,inferInstance,fun _ _ => 0,fun _ => LinearShift.const 0,?_,?_⟩
    · simp [hp]
    exact fun _ _ => ⟨0,fun _ => rfl,fun _ => by simp⟩
  exact fun _ h _ _ => by rw [h hp,zero_mul]

lemma on_le (hf : LinearShift f) (p : Prop) :
    Tests (fun x => p → f x ≤ 0) (fun u : ℝ => 0 ≤ u ∧ (¬p → u = 0)) (fun u x => u*f x) := by
  by_cases hp : p
  · simpa only [hp,true_implies,not_true_eq_false,false_implies,and_true] using le_zero hf
  constructor
  · refine ⟨Unit,inferInstance,fun _ _ => 0,fun _ => LinearShift.const 0,?_,?_⟩
    · simp [hp]
    exact fun _ _ => ⟨0,⟨le_rfl,fun _ => rfl⟩,fun _ => by simp⟩
  exact fun _ h _ _ => by rw [h.2 hp,zero_mul]

end BlockStack.Dual.Tests

namespace BlockStack.Dual

abbrev VectorN (n : ℕ) := Fin n → ℝ
abbrev EdgeVals (n : ℕ) := Fin n → Fin n → ℝ

/-- Layers, left-to-right order, internal force magnitudes and table
loads. This data specifies no horizontal positions or contact points. -/
structure Pattern (n : ℕ) where
  level : Fin n → ℕ
  left : Fin n → Fin n → Prop
  f : EdgeVals n
  foot : VectorN n

variable {N : ℕ}

/-- The coordinates comprise one centre, one table offset and two
independent signed contact offsets per ordered pair of blocks. -/
abbrev Axis (n : ℕ) := Fin n ⊕ Fin n ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n)
abbrev Place (n : ℕ) := Axis n → ℝ

def center (z : Place N) (i : Fin N) := z (.inl i)
def base (z : Place N) (i : Fin N) := z (.inr (.inl i))
def up (z : Place N) (i j : Fin N) := z (.inr (.inr (.inl (i,j))))
def down (z : Place N) (i j : Fin N) := z (.inr (.inr (.inr (i,j))))

def chart (x b : VectorN N) (u d : EdgeVals N) : Place N :=
  Sum.elim x (Sum.elim b (Sum.elim (Function.uncurry u) (Function.uncurry d)))

def Bounded (z : Place N) : Prop :=
  (∀ i, |base z i| ≤ 1/2) ∧ (∀ i j, |up z i j| ≤ 1/2) ∧ (∀ i j, |down z i j| ≤ 1/2)

namespace Pattern

variable (a : Pattern N)

structure Valid (a : Pattern N) : Prop where
  level : ∀ i, 1 ≤ a.level i ∧ a.level i ≤ N
  order : ∀ i j, i ≠ j → a.level i = a.level j → a.left i j ∨ a.left j i
  layer : ∀ i j, a.left i j → a.level i = a.level j
  nn : ∀ i j, 0 ≤ a.f i j
  table_nn : ∀ i, 0 ≤ a.foot i
  below : ∀ i j, a.f i j ≠ 0 → a.level i = a.level j + 1
  bottom : ∀ i, a.foot i ≠ 0 → a.level i = 1
  balance : ∀ i, a.foot i + ∑ j, a.f i j = 1 + ∑ j, a.f j i

noncomputable def torque (z : Place N) (i : Fin N) : ℝ :=
  (∑ j, a.f j i * down z j i) - (∑ j, a.f i j * up z i j) - a.foot i * base z i

def Fits (t : Fin N) (d : ℝ) (z : Place N) : Prop :=
  d-center z t ≤ 0 ∧
  (∀ i j, a.left i j → center z i - center z j + 1 ≤ 0) ∧
  (∀ i, a.foot i ≠ 0 → center z i + base z i ≤ 0) ∧
  (∀ i j, a.f i j ≠ 0 → center z i - center z j + up z i j - down z i j = 0) ∧
  (∀ i, a.torque z i = 0)

def Admissible (c : ℝ) (h : EdgeVals N) (k : VectorN N) (g : EdgeVals N) : Prop :=
  0 ≤ c ∧
  (∀ i j, 0 ≤ h i j ∧ (¬a.left i j → h i j = 0)) ∧
  (∀ i, 0 ≤ k i ∧ (¬a.foot i ≠ 0 → k i = 0)) ∧
  (∀ i j, ¬a.f i j ≠ 0 → g i j = 0)

noncomputable def value (t : Fin N) (d c : ℝ) (h : EdgeVals N) (k : VectorN N)
    (g : EdgeVals N) (l : VectorN N) (z : Place N) : ℝ :=
  c*(d-center z t) +
  ((∑ i, ∑ j, h i j * (center z i - center z j + 1)) +
  ((∑ i, k i * (center z i + base z i)) +
  ((∑ i, ∑ j, g i j * (center z i - center z j + up z i j - down z i j)) +
  ∑ i, l i * a.torque z i)))

end Pattern
end BlockStack.Dual

namespace BlockStack.Dual

variable {N : ℕ}

lemma center_shift (i : Fin N) : LinearShift (fun z => center z i) :=
  LinearShift.point _
lemma base_shift (i : Fin N) : LinearShift (fun z => base z i) :=
  LinearShift.point _
lemma up_shift (i j : Fin N) : LinearShift (fun z => up z i j) :=
  LinearShift.point _
lemma down_shift (i j : Fin N) : LinearShift (fun z => down z i j) :=
  LinearShift.point _

abbrev Cage (n : ℕ) := VectorN n × EdgeVals n × EdgeVals n
abbrev Data (n : ℕ) := ℝ × EdgeVals n × VectorN n × EdgeVals n × VectorN n

noncomputable def fee (d : Cage N) (z : Place N) : ℝ :=
  (∑ i, (d.1 i * base z i - |d.1 i|/2)) +
  ((∑ i, ∑ j, (d.2.1 i j * up z i j - |d.2.1 i j|/2)) +
  ∑ i, ∑ j, (d.2.2 i j * down z i j - |d.2.2 i j|/2))

lemma bounds_test : Tests (Bounded (N := N)) (fun _ : Cage N =>
    (∀ _ : Fin N, True) ∧ (∀ _ _ : Fin N, True) ∧ ∀ _ _ : Fin N, True) fee := by
  exact (Tests.family fun i => Tests.box (base_shift i)).pair
    ((Tests.family fun i => Tests.family fun j => Tests.box (up_shift i j)).pair
     (Tests.family fun i => Tests.family fun j => Tests.box (down_shift i j)))

namespace Pattern

variable (a : Pattern N) (t : Fin N) (d : ℝ)

lemma torque_shift (i : Fin N) : LinearShift (fun z => a.torque z i) := by
  exact ((LinearShift.total fun j => (down_shift j i).times (a.f j i)).sub
    (LinearShift.total fun j => (up_shift i j).times (a.f i j))).sub
    ((base_shift i).times (a.foot i))

def allowed (e : Data N) : Prop :=
  0 ≤ e.1 ∧
  (∀ i j, 0 ≤ e.2.1 i j ∧ (¬a.left i j → e.2.1 i j = 0)) ∧
  (∀ i, 0 ≤ e.2.2.1 i ∧ (¬a.foot i ≠ 0 → e.2.2.1 i = 0)) ∧
  (∀ i j, ¬a.f i j ≠ 0 → e.2.2.2.1 i j = 0) ∧ (∀ _ : Fin N, True)

lemma system : Tests (a.Fits t d) a.allowed
    (fun e => a.value t d e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) := by
  have reach := Tests.le_zero ((LinearShift.const d).sub (center_shift t))
  have side := Tests.family fun i => Tests.family fun j =>
    Tests.on_le (((center_shift i).sub (center_shift j)).plus (.const 1)) (a.left i j)
  have table := Tests.family fun i =>
    Tests.on_le ((center_shift i).plus (base_shift i)) (a.foot i ≠ 0)
  have shared := Tests.family fun i => Tests.family fun j =>
    Tests.on_eq ((((center_shift i).sub (center_shift j)).plus (up_shift i j)).sub
      (down_shift i j)) (a.f i j ≠ 0)
  have bal := Tests.family fun i => Tests.equal_zero (a.torque_shift i)
  exact reach.pair (side.pair (table.pair (shared.pair bal)))

theorem bounded_alternative :
    (∃ z, a.Fits t d z ∧ Bounded z) ↔
      ∀ c h k g l, a.Admissible c h k g → ∃ z, Bounded z ∧ a.value t d c h k g l z ≤ 0 := by
  constructor
  · rintro ⟨z,hz,hb⟩ c h k g l ⟨co,ho,ko,go⟩
    exact ⟨z,hb,(a.system t d).sound (c,h,k,g,l) ⟨co,ho,ko,go,fun _ => trivial⟩ z hz⟩
  intro all
  apply (((a.system t d).pair bounds_test).feasible).mpr
  rintro ⟨⟨c,h,k,g,l⟩,b⟩ ⟨⟨co,ho,ko,go,_⟩,hbox⟩
  obtain ⟨z,hz,ok⟩ := all c h k g l ⟨co,ho,ko,go⟩
  exact ⟨z,add_nonpos ok (bounds_test.sound b hbox z hz)⟩

end Pattern
end BlockStack.Dual

namespace BlockStack.Dual

variable {N : ℕ}

noncomputable def excessFlow (e : EdgeVals N) (i : Fin N) : ℝ :=
  (∑ j, e i j) - ∑ j, e j i

noncomputable def imbalance (t : Fin N) (c : ℝ) (h : EdgeVals N) (k : VectorN N)
    (g : EdgeVals N) (i : Fin N) : ℝ :=
  k i + excessFlow h i + excessFlow g i - if i = t then c else 0

lemma shift_flow (e : EdgeVals N) (x : VectorN N) :
    (∑ i, excessFlow e i * x i) = ∑ i, ∑ j, e i j * (x i - x j) := by
  simp only [excessFlow,sub_mul,sum_mul,mul_sub,sum_sub_distrib]
  congr 1
  exact sum_comm

lemma value_flow (t : Fin N) (c : ℝ) (h : EdgeVals N) (k : VectorN N)
    (g : EdgeVals N) (x : VectorN N) :
    (∑ i, imbalance t c h k g i * x i) =
      (∑ i, k i * x i) + (∑ i, ∑ j, h i j * (x i-x j)) +
        (∑ i, ∑ j, g i j * (x i-x j)) - c*x t := by
  simp only [imbalance,sub_mul,add_mul,sum_add_distrib,sum_sub_distrib,shift_flow]
  simp [ite_mul]

namespace Pattern

variable (a : Pattern N)

/-- A signed comparison flow. The horizontal and table entries
are nonnegative. Flow on a vertical contact may travel either way. -/
def Flow (t : Fin N) (c : ℝ) (h : EdgeVals N) (k : VectorN N) (g : EdgeVals N) : Prop :=
  a.Admissible c h k g ∧ ∀ i, imbalance t c h k g i = 0

noncomputable def work (h : EdgeVals N) (k : VectorN N) (g : EdgeVals N) (l : VectorN N) : ℝ :=
  (∑ i, |k i - l i * a.foot i|/2) +
  (∑ i, ∑ j, (|g i j - l i*a.f i j|/2 + |l j*a.f i j - g i j|/2)) -
  ∑ i, ∑ j, h i j

noncomputable def coupling (k : VectorN N) (g : EdgeVals N)
    (l : VectorN N) (z : Place N) : ℝ :=
  (∑ i, (k i-l i*a.foot i) * base z i) +
  ∑ i, ∑ j, ((g i j-l i*a.f i j)*up z i j + (l j*a.f i j-g i j)*down z i j)

lemma sum_torque (l : VectorN N) (z : Place N) :
    (∑ i, l i * a.torque z i) =
      (∑ i, ∑ j, l j*a.f i j*down z i j) - (∑ i, ∑ j, l i*a.f i j*up z i j) -
      ∑ i, l i*a.foot i*base z i := by
  simp only [torque,mul_sub,sum_sub_distrib,mul_sum,← mul_assoc]
  rw [sum_comm (f := fun i j => l i * a.f j i * down z j i)]

lemma expansion (t : Fin N) (d c : ℝ) (h : EdgeVals N) (k : VectorN N)
    (g : EdgeVals N) (l : VectorN N) (z : Place N) :
    a.value t d c h k g l z = c*d + (∑ i, ∑ j, h i j) +
      (∑ i, imbalance t c h k g i * center z i) + a.coupling k g l z := by
  rw [value_flow,value,a.sum_torque,coupling]
  simp only [mul_add,mul_one,mul_sub,sub_mul,sum_sub_distrib,sum_add_distrib]
  ring

end Pattern
end BlockStack.Dual

namespace BlockStack.Dual

noncomputable def extremum (t : ℝ) : ℝ := if 0 ≤ t then -1/2 else 1/2

lemma extremum_fit (t : ℝ) : |extremum t| ≤ 1/2 := by
  unfold extremum
  split <;> norm_num

lemma extremum_value (t : ℝ) : t*extremum t = -(|t|/2) := by
  unfold extremum
  split
  next h => rw [abs_of_nonneg h]; ring
  next h => rw [abs_of_neg (not_le.mp h)]; ring

lemma extremum_le (t u : ℝ) (hu : |u| ≤ 1/2) : -(|t|/2) ≤ t*u := by
  have e := mul_le_mul_of_nonneg_left hu (abs_nonneg t)
  rw [← abs_mul] at e
  linarith [neg_le_abs (t*u)]

namespace Pattern

variable {N : ℕ} (a : Pattern N) (t : Fin N) (d c : ℝ) (h : EdgeVals N)
    (k : VectorN N) (g : EdgeVals N) (l : VectorN N)

noncomputable def pick (x : VectorN N) : Place N :=
  chart x (fun i => extremum (k i-l i*a.foot i))
    (fun i j => extremum (g i j - l i*a.f i j))
    (fun i j => extremum (l j*a.f i j - g i j))

lemma pick_bounded (x : VectorN N) : Bounded (a.pick k g l x) :=
  ⟨fun _ => extremum_fit _,fun _ _ => extremum_fit _,fun _ _ => extremum_fit _⟩

lemma coupling_min (x : VectorN N) :
    a.coupling k g l (a.pick k g l x) = -a.work h k g l - (∑ i, ∑ j, h i j) := by
  simp only [coupling,pick,chart,up,down,base,Sum.elim_inl,Sum.elim_inr,Function.uncurry,
    extremum_value,work,sum_add_distrib,sum_neg_distrib]
  ring

lemma coupling_bound {z : Place N} (hz : Bounded z) :
    -a.work h k g l - (∑ i, ∑ j, h i j) ≤ a.coupling k g l z := by
  have one := sum_le_sum (s := univ)
    (fun i _ => extremum_le (k i - l i*a.foot i) _ (hz.1 i))
  have two := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) fun j _ =>
    add_le_add (extremum_le (g i j - l i*a.f i j) _ (hz.2.1 i j))
      (extremum_le (l j*a.f i j - g i j) _ (hz.2.2 i j)))
  unfold work coupling
  simp only [sum_add_distrib,sum_neg_distrib] at *
  linarith only [one,two]

lemma price_at (x : VectorN N) :
    a.value t d c h k g l (a.pick k g l x) =
      c*d - a.work h k g l + ∑ i, imbalance t c h k g i * x i := by
  rw [expansion,a.coupling_min h]
  change c*d + (∑ i, ∑ j, h i j) + (∑ i, imbalance t c h k g i * x i) + _ = _
  ring

end Pattern
end BlockStack.Dual

namespace BlockStack.Dual

variable {N : ℕ}

lemma nonzero_direction {v : VectorN N} {i : Fin N}
    (hi : v i ≠ 0) (r : ℝ) : ∃ x : VectorN N, ∑ j, v j*x j = r := by
  refine ⟨fun j => if j = i then r/v i else 0,?_⟩
  rw [sum_eq_single i]
  · simp [mul_div_cancel₀ _ hi]
  · intro j _ ne; simp [ne]
  simp

namespace Pattern

variable {a : Pattern N} {t : Fin N} {d c : ℝ} {h : EdgeVals N}
    {k : VectorN N} {g : EdgeVals N} {l : VectorN N}

def Covers (a : Pattern N) (t : Fin N) (d : ℝ) : Prop :=
  ∀ c h k g, a.Flow t c h k g → ∀ l, c*d ≤ a.work h k g l

lemma lower_from_flow (flow : a.Flow t c h k g) {z : Place N} (hz : Bounded z) :
    c*d - a.work h k g l ≤ a.value t d c h k g l z := by
  rw [expansion]
  simp only [flow.2,zero_mul,sum_const_zero,add_zero]
  linarith only [a.coupling_bound h k g l hz]

/-- A fixed choice of magnitudes and order has a realization reaching
the specified centre if and only if every comparison flow pays for it.
No realization is assumed in the reverse implication. -/
theorem reaches_iff :
    (∃ z, a.Fits t d z ∧ Bounded z) ↔ a.Covers t d := by
  rw [a.bounded_alternative]
  constructor
  · intro all c h k g flow l
    obtain ⟨z,hz,ok⟩ := all c h k g l flow.1
    exact sub_nonpos.mp ((lower_from_flow flow hz).trans ok)
  intro pay c h k g l ok
  by_cases matchFlow : ∀ i, imbalance t c h k g i = 0
  · refine ⟨_,a.pick_bounded k g l 0,?_⟩
    rw [price_at]
    simp only [matchFlow,zero_mul,sum_const_zero,add_zero]
    exact sub_nonpos.mpr (pay c h k g ⟨ok,matchFlow⟩ l)
  push Not at matchFlow
  obtain ⟨i,hi⟩ := matchFlow
  obtain ⟨x,hx⟩ := nonzero_direction hi (a.work h k g l-c*d)
  refine ⟨_,a.pick_bounded k g l x,?_⟩
  rw [price_at,hx]
  linarith

end Pattern
end BlockStack.Dual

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
admit a linear upper bound on the remaining reach, at any height. -/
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

open Finset BlockStack.Dual
namespace BlockStack.Kinematics

variable {N : ℕ} {a : Layout N} {i j : Fin N}

abbrev Motion (N : ℕ) := (Fin N ⊕ Fin N) → ℝ

def offset (v : Motion N) (i : Fin N) : ℝ := v (.inl i)
def slope (v : Motion N) (i : Fin N) : ℝ := v (.inr i)
def speed (v : Motion N) (i : Fin N) (x : ℝ) : ℝ := offset v i + x * slope v i
def gap (v : Motion N) (i j : Fin N) (x : ℝ) : ℝ := speed v i x - speed v j x

def contact (a : Layout N) (i j : Fin N) (p : ℝ) : Prop :=
  a.level i = a.level j + 1 ∧ p ∈ Set.Icc (a.x i-1/2) (a.x i+1/2) ∧
  p ∈ Set.Icc (a.x j-1/2) (a.x j+1/2)

def valid (a : Layout N) (i j : Fin N) (d : ℝ × ℝ) : Prop :=
  0 ≤ d.1 ∧ (d.1 ≠ 0 → contact a i j d.2)

def compatible (a : Layout N) (v : Motion N) : Prop :=
  ∀ i j x, contact a i j x → gap v i j x ≤ 0

lemma shift_speed (i : Fin N) (x : ℝ) : LinearShift (fun v => speed v i x) :=
  (LinearShift.point _).plus ((LinearShift.point _).times x)

lemma shift_gap (i j : Fin N) (x : ℝ) : LinearShift (fun v => gap v i j x) :=
  (shift_speed _ _).sub (shift_speed _ _)

lemma gap_interval (v : Motion N) {x l r : ℝ} (low : l ≤ x) (hi : x ≤ r)
    (left : gap v i j l ≤ 0) (right : gap v i j r ≤ 0) : gap v i j x ≤ 0 := by
  by_cases same : l = r
  · rw [le_antisymm hi (same ▸ low : r ≤ x)]
    exact right
  have pos := sub_pos.mpr ((low.trans hi).lt_of_ne same)
  apply le_of_mul_le_mul_left _ pos
  rw [mul_zero]
  have e : (r-l) * gap v i j x = (r-x) * gap v i j l + (x-l) * gap v i j r := by
    unfold gap speed; ring
  rw [e]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hi) left)
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr low) right)

lemma gap_weighted {l r u w : ℝ} (left : contact a i j l) (right : contact a i j r)
    (hu : 0 ≤ u) (hw : 0 ≤ w) :
    ∃ d, valid a i j d ∧ ∀ v, u * gap v i j l + w * gap v i j r = d.1 * gap v i j d.2 := by
  have nn := add_nonneg hu hw
  by_cases zero : u+w = 0
  · refine ⟨(0,0),⟨le_rfl,fun hn => (hn rfl).elim⟩,fun v => ?_⟩
    simp [show u = 0 by linarith,show w = 0 by linarith]
  have pos := nn.lt_of_ne (Ne.symm zero)
  let p := (u*l+w*r)/(u+w)
  have pay : (u+w)*p = u*l+w*r := mul_div_cancel₀ _ zero
  have inside {x y : ℝ} (a : l ∈ Set.Icc x y) (b : r ∈ Set.Icc x y) : p ∈ Set.Icc x y := by
    constructor
    · apply (le_div_iff₀ pos).mpr
      rw [mul_comm,add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left a.1 hu) (mul_le_mul_of_nonneg_left b.1 hw)
    apply (div_le_iff₀ pos).mpr
    rw [mul_comm y,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left a.2 hu) (mul_le_mul_of_nonneg_left b.2 hw)
  refine ⟨(u+w,p),⟨nn,fun _ => ⟨left.1,inside left.2.1 right.2.1,inside left.2.2 right.2.2⟩⟩,
    fun v => ?_⟩
  change _ = (u+w)*gap v i j p
  simp only [gap,speed,mul_sub,mul_add,← mul_assoc,pay]
  ring

lemma pair_tests (a : Layout N) (i j : Fin N) :
    Tests (fun v => ∀ x, contact a i j x → gap v i j x ≤ 0) (valid a i j)
      (fun d v => d.1 * gap v i j d.2) := by
  let l := max (a.x i-1/2) (a.x j-1/2)
  let r := min (a.x i+1/2) (a.x j+1/2)
  let P := a.level i = a.level j+1 ∧ l ≤ r
  have bounds : ∀ x, contact a i j x ↔ P ∧ l ≤ x ∧ x ≤ r := by
    intro x
    simp only [contact,Set.mem_Icc,P,l,r,max_le_iff,le_min_iff]
    constructor
    · rintro ⟨h,⟨a,b⟩,c,d⟩
      exact ⟨⟨h,⟨a.trans b,c.trans b⟩,a.trans d,c.trans d⟩,⟨a,c⟩,b,d⟩
    rintro ⟨⟨h,_⟩,⟨a,c⟩,b,d⟩
    exact ⟨h,⟨a,b⟩,c,d⟩
  have left (h : P) := (bounds l).mpr ⟨h,le_rfl,h.2⟩
  have right (h : P) := (bounds r).mpr ⟨h,h.2,le_rfl⟩
  have t := (Tests.on_le (shift_gap i j l) P).pair (Tests.on_le (shift_gap i j r) P)
  constructor
  · obtain ⟨I,fi,f,lin,eq,ub⟩ := t.rows
    refine ⟨I,fi,f,lin,fun v => ?_,fun u hu => ?_⟩
    · rw [← eq]
      constructor
      · exact fun g => ⟨fun h => g l (left h),fun h => g r (right h)⟩
      rintro ⟨hl,hr⟩ x hx
      obtain ⟨h,hx,hy⟩ := (bounds x).mp hx
      exact gap_interval v hx hy (hl h) (hr h)
    obtain ⟨⟨s,w⟩,⟨hs,hw⟩,le⟩ := ub u hu
    by_cases h : P
    · obtain ⟨d,hd,ed⟩ := gap_weighted (left h) (right h) hs.1 hw.1
      exact ⟨d,hd,fun v => (le v).trans_eq (ed v)⟩
    refine ⟨(0,0),⟨le_rfl,fun hn => (hn rfl).elim⟩,fun v => (le v).trans ?_⟩
    simp [show s = 0 from hs.2 h,show w = 0 from hw.2 h]
  intro d hd v hv
  by_cases z : d.1 = 0
  · rw [z,zero_mul]
  exact mul_nonpos_of_nonneg_of_nonpos hd.1 (hv _ (hd.2 z))

end BlockStack.Kinematics

open Finset BlockStack.Dual
namespace BlockStack.Kinematics

variable {N : ℕ} {a b : Layout N} {i j : Fin N}

noncomputable def rise (a : Layout N) (v : Motion N) : ℝ :=
  ∑ i, speed v i (a.x i)

def agrees (a : Layout N) (u v : Motion N) : Prop :=
  (∀ i, a.level i = 1 → offset v i = offset u i) ∧
  (∀ i, a.level i = 1 → slope v i = slope u i)

def target (a : Layout N) (u : Motion N) (r : ℝ) (v : Motion N) : Prop :=
  r ≤ rise a v ∧ compatible a v ∧ agrees a u v

def reactions (a : Layout N) (f p : EdgeVals N) : Prop :=
  ∀ i j, valid a i j (f i j,p i j)

def grounded (a : Layout N) (e : VectorN N) : Prop :=
  ∀ i, a.level i ≠ 1 → e i = 0

noncomputable def cost (u : Motion N) (e m : VectorN N) : ℝ :=
  (∑ i, e i * offset u i) + ∑ i, m i * slope u i

noncomputable def action (a : Layout N) (u : Motion N) (r c : ℝ) (f p : EdgeVals N)
    (e m : VectorN N) (v : Motion N) : ℝ :=
  c*(r-rise a v) + ((∑ i, ∑ j, f i j * gap v i j (p i j)) +
    ((∑ i, e i * (offset v i-offset u i)) + ∑ i, m i * (slope v i-slope u i)))

lemma test_iff (a : Layout N) (u : Motion N) (r : ℝ) :
    (∃ v, target a u r v) ↔
      ∀ c f p e m, 0 ≤ c → reactions a f p → grounded a e → grounded a m →
        ∃ v, action a u r c f p e m v ≤ 0 := by
  have high := Tests.le_zero ((LinearShift.const (J := Fin N ⊕ Fin N) r).sub
    (LinearShift.total fun i => shift_speed i (a.x i)))
  have edges := Tests.family fun i => Tests.family fun j => pair_tests a i j
  have zc := Tests.family fun i => Tests.on_eq
    ((LinearShift.point (J := Fin N ⊕ Fin N) (.inl i)).sub (.const (offset u i))) (a.level i = 1)
  have zs := Tests.family fun i => Tests.on_eq
    ((LinearShift.point (J := Fin N ⊕ Fin N) (.inr i)).sub (.const (slope u i))) (a.level i = 1)
  have main := (high.pair (edges.pair (zc.pair zs))).feasible
  simp only [sub_nonpos,sub_eq_zero] at main
  constructor
  · rintro hv c f p e m hc hf he hm
    exact main.mp hv (c,(fun i j => (f i j,p i j)),e,m) ⟨hc,hf,he,hm⟩
  intro test
  apply main.mpr
  rintro ⟨c,D,e,m⟩ ⟨hc,hD,he,hm⟩
  exact test c (fun i j => (D i j).1) (fun i j => (D i j).2) e m hc hD he hm

def moments (f p : EdgeVals N) : EdgeVals N := fun i j => f i j * p i j

noncomputable def forceGap (c : ℝ) (f : EdgeVals N) (e : VectorN N) (i : Fin N) : ℝ :=
  excessFlow f i + e i - c
noncomputable def torqueGap (a : Layout N) (c : ℝ) (f p : EdgeVals N) (m : VectorN N)
    (i : Fin N) : ℝ :=
  excessFlow (moments f p) i + m i - c*a.x i

lemma gap_total (f p : EdgeVals N) (v : Motion N) :
    (∑ i, ∑ j, f i j * gap v i j (p i j)) =
      (∑ i, excessFlow f i * offset v i) +
      (∑ i, excessFlow (moments f p) i * slope v i) := by
  rw [shift_flow,shift_flow,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold moments gap speed
  ring

lemma action_eq (a : Layout N) (u : Motion N) (r c : ℝ) (f p : EdgeVals N)
    (e m : VectorN N) (v : Motion N) :
    action a u r c f p e m v = c*r-cost u e m +
      (∑ i, forceGap c f e i * offset v i) +
      ∑ i, torqueGap a c f p m i * slope v i := by
  rw [action,gap_total]
  simp only [cost,forceGap,torqueGap,rise,speed,mul_sub,mul_add,add_mul,sub_mul,
    sum_add_distrib,sum_sub_distrib,mul_sum,← mul_assoc]
  ring

def equilibrated (a : Layout N) (c : ℝ) (f p : EdgeVals N) (e m : VectorN N) : Prop :=
  (∀ i, forceGap c f e i = 0) ∧ ∀ i, torqueGap a c f p m i = 0

theorem scalar_iff (a : Layout N) (u : Motion N) (r : ℝ) :
    (∃ v, target a u r v) ↔
      ∀ c f p e m, 0 ≤ c → reactions a f p → grounded a e → grounded a m →
        equilibrated a c f p e m → c*r ≤ cost u e m := by
  rw [test_iff]
  constructor
  · intro test c f p e m hc hf he hm bal
    obtain ⟨v,hv⟩ := test c f p e m hc hf he hm
    rw [action_eq] at hv
    simpa only [bal.1,bal.2,zero_mul,sum_const_zero,add_zero,sub_nonpos] using hv
  intro h c f p e m hc hf he hm
  by_cases z : ∀ i, forceGap c f e i = 0
  · by_cases s : ∀ i, torqueGap a c f p m i = 0
    · refine ⟨0,?_⟩
      rw [action_eq]
      simpa only [z,s,zero_mul,sum_const_zero,add_zero,sub_nonpos] using h c f p e m hc hf he hm ⟨z,s⟩
    push Not at s
    obtain ⟨i,hi⟩ := s
    obtain ⟨w,hw⟩ := nonzero_direction hi (cost u e m-c*r)
    refine ⟨Sum.elim (fun _ => 0) w,?_⟩
    rw [action_eq]
    change _ + (∑ j, forceGap c f e j * 0) + (∑ j, torqueGap a c f p m j * w j) ≤ _
    rw [hw]
    simp only [mul_zero,sum_const_zero]
    linarith
  push Not at z
  obtain ⟨i,hi⟩ := z
  obtain ⟨w,hw⟩ := nonzero_direction hi (cost u e m-c*r)
  refine ⟨Sum.elim w (fun _ => 0),?_⟩
  rw [action_eq]
  change _ + (∑ j, forceGap c f e j * w j) + (∑ j, torqueGap a c f p m j * 0) ≤ _
  rw [hw]
  simp only [mul_zero,sum_const_zero]
  linarith

end BlockStack.Kinematics

open Finset BlockStack.Dual
namespace BlockStack.Kinematics

variable {N : ℕ} {a b : Layout N} {i j : Fin N}
variable {c r : ℝ} {f p : EdgeVals N} {e m : VectorN N} {u v : Motion N}

lemma reactions.none_below (h : reactions a f p) (full : ∀ i, 0 < a.level i)
    (hi : a.level i = 1) (j : Fin N) : f i j = 0 := by
  by_contra hn
  have eq := ((h i j).2 hn).1
  have := full j
  omega

lemma equilibrated.reaction (bal : equilibrated a c f p e m)
    (h : reactions a f p) (full : ∀ i, 0 < a.level i) (hi : a.level i = 1) :
    e i = c + ∑ j, f j i ∧ m i = c*a.x i + ∑ j, f j i * p j i := by
  have y := bal.1 i
  have z := bal.2 i
  simp only [forceGap,torqueGap,excessFlow,moments,h.none_below full hi,zero_mul,sum_const_zero]
    at y z
  constructor <;> linarith

lemma zero_scale (full : ∀ i, 0 < a.level i)
    (h : reactions a f p) (he : grounded a e) (hm : grounded a m)
    (bal : equilibrated a 0 f p e m) : (∀ i, e i = 0) ∧ ∀ i, m i = 0 := by
  have nn (i j : Fin N) : 0 ≤ f i j := (h i j).1
  have ne (i : Fin N) : 0 ≤ e i := by
    by_cases hi : a.level i = 1
    · rw [(bal.reaction h full hi).1,zero_add]
      exact sum_nonneg fun j _ => nn _ _
    rw [he i hi]
  have sum : ∑ i, e i = 0 := by
    have eq : (∑ i, forceGap 0 f e i) = ∑ _i : Fin N, (0:ℝ) :=
      sum_congr rfl fun i _ => bal.1 i
    simp only [forceGap,excessFlow,sub_zero,sum_add_distrib,sum_sub_distrib,
      sum_const_zero] at eq
    rw [sum_comm (f := f),sub_self,zero_add] at eq
    exact eq
  have zero (i : Fin N) := (sum_eq_zero_iff_of_nonneg (fun j _ => ne j)).mp sum i (mem_univ i)
  refine ⟨zero,fun i => ?_⟩
  by_cases hi : a.level i = 1
  · obtain ⟨x,y⟩ := bal.reaction h full hi
    rw [zero,zero_add] at x
    have z (j : Fin N) : f j i = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun k _ => nn k i)).mp x.symm j (mem_univ j)
    simpa only [zero_mul,z,sum_const_zero,add_zero] using y
  exact hm i hi

noncomputable def rescale (a : Layout N) (c : ℝ) (f p : EdgeVals N) : Layout N :=
  ⟨a.x,a.level,fun i j => f i j/c,p⟩

lemma div_total (g : VectorN N) (d : ℝ) : (∑ i, g i) / d = ∑ i, g i / d := by
  simp only [div_eq_mul_inv,sum_mul]

lemma rescale_ok (full : ∀ i, 0 < a.level i)
    (sep : ∀ i j, i ≠ j → a.level i = a.level j → 1 ≤ |a.x i-a.x j|)
    (pos : 0 < c) (h : reactions a f p) (he : grounded a e) (hm : grounded a m)
    (bal : equilibrated a c f p e m) : (rescale a c f p).Floating := by
  refine ⟨full,sep,fun i j => div_nonneg (h i j).1 pos.le,?_,?_,?_⟩
  · intro i j hn
    exact (h i j).2 (left_ne_zero_of_mul (show f i j * c⁻¹ ≠ 0 from by
      simpa only [rescale,div_eq_mul_inv] using hn))
  · intro i hi
    have q := bal.1 i
    rw [forceGap,excessFlow,he i hi.ne'] at q
    change (∑ j, f i j / c) = 1 + ∑ j, f j i / c
    rw [← div_total,← div_total,show (∑ j, f i j) = c + ∑ j, f j i by linarith,
      add_div,div_self pos.ne']
  intro i hi
  have q := bal.2 i
  rw [torqueGap,excessFlow,hm i hi.ne'] at q
  simp only [moments] at q
  change (∑ j, f i j / c * p i j) = a.x i + ∑ j, f j i / c * p j i
  simp only [div_mul_eq_mul_div,← div_total]
  rw [show (∑ j, f i j * p i j) = c*a.x i + ∑ j, f j i * p j i by linarith,
    add_div,mul_comm c,mul_div_cancel_right₀ _ pos.ne']

noncomputable def weight (a : Layout N) (i : Fin N) : ℝ :=
  if a.level i = 1 then a.load i else 0
noncomputable def moment (a : Layout N) (i : Fin N) : ℝ :=
  if a.level i = 1 then a.torque i else 0
noncomputable def payment (a : Layout N) (v : Motion N) : ℝ := cost v (weight a) (moment a)

lemma cost_scale (full : ∀ i, 0 < a.level i)
    (pos : 0 < c) (h : reactions a f p) (he : grounded a e) (hm : grounded a m)
    (bal : equilibrated a c f p e m) (u : Motion N) :
    cost u e m = c * payment (rescale a c f p) u := by
  have dis (i : Fin N) : e i = c*weight (rescale a c f p) i ∧
      m i = c*moment (rescale a c f p) i := by
    by_cases hi : a.level i = 1
    · obtain ⟨x,y⟩ := bal.reaction h full hi
      simp only [weight,moment,rescale,hi,if_true,Layout.load,Layout.torque,div_mul_eq_mul_div,
        ← div_total,mul_add,mul_one,mul_div_cancel₀ _ pos.ne',x,y,and_self]
    simp [weight,moment,rescale,hi,he i hi,hm i hi]
  simp only [payment,cost,mul_add,mul_sum,← mul_assoc,fun i => (dis i).1,fun i => (dis i).2]

end BlockStack.Kinematics

open Finset BlockStack.Dual
namespace BlockStack.Kinematics

variable {N : ℕ} {a b : Layout N} {i j : Fin N}
variable {c r : ℝ} {f p : EdgeVals N} {e m : VectorN N} {u v : Motion N}

lemma floating_bal (h : a.Floating) :
    equilibrated a 1 a.f a.p (weight a) (moment a) := by
  constructor
  · intro i
    by_cases hi : a.level i = 1
    · simp only [forceGap,excessFlow,weight,hi,if_true,h.lower hi,sum_const_zero,Layout.load]
      ring
    have := h.full i
    rw [forceGap,excessFlow,h.wt _ (by omega),weight,if_neg hi,Layout.load]
    ring
  intro i
  by_cases hi : a.level i = 1
  · simp only [torqueGap,excessFlow,moments,moment,hi,if_true,h.lower hi,zero_mul,
      sum_const_zero,Layout.torque]
    ring
  have := h.full i
  simp only [torqueGap,excessFlow,moments,h.mom i (by omega),moment,if_neg hi,Layout.torque]
  ring

/-- Exact virtual work identity for an arbitrary motion. -/
theorem work (h : a.Floating) (v : Motion N) :
    rise a v = payment a v + ∑ i, ∑ j, a.f i j * gap v i j (a.p i j) := by
  have e := action_eq a v 0 1 a.f a.p (weight a) (moment a) v
  have bal := floating_bal h
  simp only [action,bal.1,bal.2,one_mul,sub_self,mul_zero,zero_mul,sum_const_zero,add_zero] at e
  unfold payment
  linarith only [e]

lemma term_nonpos (h : a.Floating) (hv : compatible a v) (i j : Fin N) :
    a.f i j * gap v i j (a.p i j) ≤ 0 := by
  by_cases z : a.f i j = 0
  · rw [z,zero_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (h.nn i j) (hv i j _ (h.edge i j z))

lemma work_le (h : a.Floating) (hv : compatible a v) : rise a v ≤ payment a v := by
  rw [work h]
  exact add_le_of_nonpos_right (sum_nonpos fun i _ =>
    sum_nonpos fun j _ => term_nonpos h hv i j)

theorem locked (h : a.Floating) (hv : compatible a v) (eq : payment a v ≤ rise a v)
    (hf : a.f i j ≠ 0) : speed v i (a.p i j) = speed v j (a.p i j) := by
  have nn (i j : Fin N) := term_nonpos h hv i j
  have sn (i : Fin N) : (∑ j, a.f i j * gap v i j (a.p i j)) ≤ 0 :=
    sum_nonpos fun j _ => nn i j
  have e : (∑ i, ∑ j, a.f i j * gap v i j (a.p i j)) = 0 := by
    linarith only [work h v,le_antisymm (work_le h hv) eq]
  have z := (sum_eq_zero_iff_of_nonpos (fun k _ => sn k)).mp e i (mem_univ i)
  have fz := (sum_eq_zero_iff_of_nonpos (fun k _ => nn i k)).mp z j (mem_univ j)
  exact sub_eq_zero.mp ((mul_eq_zero.mp fz).resolve_left hf)

lemma agrees.payment_eq (h : agrees a u v) : payment a v = payment a u := by
  unfold payment cost
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    by_cases hi : a.level i = 1
    · rw [h.1 i hi]
    simp [weight,hi]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : a.level i = 1
  · rw [h.2 i hi]
  simp [moment,hi]

/-- At fixed centres, a lower bound for all possible equilibrium
responses to the prescribed base velocities is attained or exceeded
by an admissible virtual motion, and conversely. No assumption of the
existence of a force assignment is required. -/
theorem virtual_work (full : ∀ i, 0 < a.level i)
    (sep : ∀ i j, i ≠ j → a.level i = a.level j → 1 ≤ |a.x i-a.x j|)
    (u : Motion N) (r : ℝ) :
    (∃ v, target a u r v) ↔
      ∀ b : Layout N, b.x = a.x → b.level = a.level → b.Floating → r ≤ payment b u := by
  constructor
  · rintro ⟨v,hv,comp,base⟩ b x y hb
    have high : r ≤ rise b v := by simpa only [rise,x] using hv
    have fit : compatible b v := by simpa only [compatible,contact,x,y] using comp
    have same : agrees b u v := by simpa only [agrees,y] using base
    exact (high.trans (work_le hb fit)).trans_eq same.payment_eq
  intro good
  apply (scalar_iff _ _ _).mpr
  intro c f p e m hc hf he hm bal
  rcases hc.eq_or_lt with z|pos
  · subst c
    obtain ⟨x,y⟩ := zero_scale full hf he hm bal
    simp [cost,x,y]
  rw [cost_scale full pos hf he hm bal]
  exact mul_le_mul_of_nonneg_left (good _ rfl rfl (rescale_ok full sep pos hf he hm bal)) pos.le

/-- Static feasibility with the bottom blocks held in place is
equivalent to absence of a positive total rise. -/
theorem floating_iff (full : ∀ i, 0 < a.level i)
    (sep : ∀ i j, i ≠ j → a.level i = a.level j → 1 ≤ |a.x i-a.x j|) :
    (∃ b : Layout N, b.x = a.x ∧ b.level = a.level ∧ b.Floating) ↔
      ∀ v, compatible a v → agrees a 0 v → rise a v ≤ 0 := by
  have pay (b : Layout N) : payment b 0 = 0 := by simp [payment,cost,slope,offset]
  constructor
  · rintro ⟨b,x,y,hb⟩ v comp same
    have lv := (virtual_work full sep 0 (rise a v)).mp ⟨v,le_rfl,comp,same⟩ b x y hb
    exact lv.trans_eq (pay b)
  intro no
  by_contra ht
  have ub : ∀ b : Layout N, b.x = a.x → b.level = a.level → b.Floating → 1 ≤ payment b 0 :=
    fun b x y hb => (ht ⟨b,x,y,hb⟩).elim
  obtain ⟨v,high,hv,base⟩ := (virtual_work full sep _ _).mpr ub
  exact one_pos.not_ge (high.trans (no v hv base))

end BlockStack.Kinematics

namespace BlockStack.Dual

variable {J A : Type}

/-- Certificate of a homogeneous consequence. A positive scale is
allowed so that no separate closure axiom on the witnesses is needed. -/
theorem Tests.consequence [Fintype J] {P : (J → ℝ) → Prop} {ok : A → Prop}
    {V : A → (J → ℝ) → ℝ} (h : Tests P ok V) (z : P 0)
    (lin : ∀ a, ok a → LinearShift (V a)) {f : (J → ℝ) → ℝ} (lf : LinearShift f)
    (zero : f 0 = 0) (bound : ∀ x, P x → f x ≤ 0) :
    ∃ c a, 0 < c ∧ ok a ∧ ∀ x, c*f x = V a x - V a 0 := by
  have t := (Tests.le_zero ((LinearShift.const 1).sub lf)).pair h
  have no : ¬∃ x, 1-f x ≤ 0 ∧ P x := by
    rintro ⟨x,hx,hp⟩
    linarith only [hx,bound x hp]
  rw [t.feasible] at no
  push Not at no
  obtain ⟨⟨c,a⟩,⟨_,ha⟩,strict⟩ := no
  have e (x : J → ℝ) : 0 < c*(1-f x) + V a x := strict x
  have pos : 0 < c := by
    have le := e 0
    rw [zero,sub_zero,mul_one] at le
    linarith only [le,h.sound a ha 0 z]
  refine ⟨c,a,pos,ha,fun x => ?_⟩
  let d := c*f x-(V a x-V a 0)
  by_contra hn
  have ne : d ≠ 0 := sub_ne_zero.mpr hn
  let r := (c + V a 0) / d
  have ex := e (fun j => (0 : J → ℝ) j + r*x j)
  rw [lf,(lin a ha),zero] at ex
  have pay : r*d = c+V a 0 := div_mul_cancel₀ _ ne
  unfold d at pay
  linarith only [pay,ex]

end BlockStack.Dual

open Finset BlockStack.Dual
namespace BlockStack.Kinematics

variable {N : ℕ} {a b : Layout N} {i j : Fin N}

def pinned (a : Layout N) (l r : VectorN N) (v : Motion N) : Prop :=
  (∀ i, a.level i = 1 → speed v i (l i) ≤ 0) ∧
  (∀ i, a.level i = 1 → speed v i (r i) ≤ 0)

def still (a : Layout N) (l r : VectorN N) : Prop :=
  ∀ v, compatible a v → pinned a l r v → rise a v ≤ 0

def paid (a : Layout N) (e : VectorN N) : Prop :=
  ∀ i, 0 ≤ e i ∧ (a.level i ≠ 1 → e i = 0)

abbrev Combination (N : ℕ) :=
  (Fin N → Fin N → ℝ × ℝ) × VectorN N × VectorN N

def conforms (a : Layout N) (d : Combination N) : Prop :=
  (∀ i j, valid a i j (d.1 i j)) ∧ paid a d.2.1 ∧ paid a d.2.2

noncomputable def virtual (l r : VectorN N) (d : Combination N) (v : Motion N) : ℝ :=
  (∑ i, ∑ j, (d.1 i j).1 * gap v i j (d.1 i j).2) +
    ((∑ i, d.2.1 i * speed v i (l i)) + ∑ i, d.2.2 i * speed v i (r i))

lemma force_tests (a : Layout N) (l r : VectorN N) :
    Tests (fun v => compatible a v ∧ pinned a l r v) (conforms a) (virtual l r) := by
  have edges := Tests.family fun i => Tests.family fun j => pair_tests a i j
  have low := Tests.family fun i => Tests.on_le (shift_speed i (l i)) (a.level i = 1)
  have high := Tests.family fun i => Tests.on_le (shift_speed i (r i)) (a.level i = 1)
  exact edges.pair (low.pair high)

lemma still.identity {l r : VectorN N} (s : still a l r) :
    ∃ c d, 0 < c ∧ conforms a d ∧ ∀ v, c*rise a v = virtual l r d v := by
  have lin (d : Combination N) (_ : conforms a d) : LinearShift (virtual l r d) :=
    (LinearShift.total fun i => LinearShift.total fun j =>
      (shift_gap _ _ _).times (d.1 i j).1).plus
      ((LinearShift.total fun i => (shift_speed _ _).times (d.2.1 i)).plus
        (LinearShift.total fun i => (shift_speed _ _).times (d.2.2 i)))
  have zero : compatible a 0 ∧ pinned a l r 0 := by
    simp [compatible,pinned,gap,speed,offset,slope]
  have lr : LinearShift (rise a) := LinearShift.total fun i => shift_speed i (a.x i)
  have z : rise a 0 = 0 := by simp [rise,speed,offset,slope]
  obtain ⟨c,d,hc,hd,eq⟩ := (force_tests a l r).consequence zero lin lr z
    (fun v hv => s v hv.1 hv.2)
  have v0 : virtual l r d 0 = 0 := by simp [virtual,gap,speed,offset,slope]
  exact ⟨c,d,hc,hd,fun v => by rw [eq,v0,sub_zero]⟩

end BlockStack.Kinematics

open Finset BlockStack.Dual
namespace BlockStack.Kinematics

variable {N : ℕ} {a b : Layout N} {i j : Fin N}
variable {c r : ℝ} {f p : EdgeVals N} {e m : VectorN N} {u v : Motion N}

lemma check_balance (hf : ∀ v, action a 0 0 c f p e m v = 0) :
    equilibrated a c f p e m := by
  have E (w z : VectorN N) : (∑ i, forceGap c f e i * w i) +
      (∑ i, torqueGap a c f p m i * z i) = 0 := by
    have H := hf (Sum.elim w z)
    rw [action_eq] at H
    simpa [offset,slope,cost] using H
  constructor
  · intro j
    simpa using E (fun i => if i = j then 1 else 0) 0
  intro j
  simpa using E 0 (fun i => if i = j then 1 else 0)

def forceOf (d : Combination N) : EdgeVals N := fun i j => (d.1 i j).1
def siteOf (d : Combination N) : EdgeVals N := fun i j => (d.1 i j).2
def massOf (d : Combination N) : VectorN N := fun i => d.2.1 i + d.2.2 i
def torqueOf (l r : VectorN N) (d : Combination N) : VectorN N :=
  fun i => d.2.1 i * l i + d.2.2 i * r i

variable {l : VectorN N} {t : VectorN N} {d : Combination N}

lemma identity_balance (eq : ∀ v, c*rise a v = virtual l t d v) :
    equilibrated a c (forceOf d) (siteOf d) (massOf d) (torqueOf l t d) := by
  apply check_balance
  intro v
  have h : (∑ i, massOf d i * offset v i) + (∑ i, torqueOf l t d i * slope v i) =
      (∑ i, d.2.1 i * speed v i (l i)) + ∑ i, d.2.2 i * speed v i (t i) := by
    simp only [massOf,torqueOf,speed,sum_add_distrib,add_mul,mul_add,← mul_assoc]
    ring
  have z (i : Fin N) : offset 0 i = 0 ∧ slope 0 i = 0 := ⟨rfl,rfl⟩
  simp only [action,fun i => (z i).1,fun i => (z i).2,sub_zero,zero_sub,mul_neg,
    h,eq,virtual,forceOf,siteOf]
  ring

lemma conforms.weight (h : conforms a d) : grounded a (massOf d) := by
  intro i hi
  simp [massOf,(h.2.1 i).2 hi,(h.2.2 i).2 hi]

lemma conforms.moment (h : conforms a d) (l t : VectorN N) : grounded a (torqueOf l t d) := by
  intro i hi
  simp [torqueOf,(h.2.1 i).2 hi,(h.2.2 i).2 hi]

lemma scaled_pivot (pos : 0 < c) (full : ∀ i, 0 < a.level i) (h : reactions a f p)
    (bal : equilibrated a c f p e m) (live : a.level i = 1)
    (b : Layout N) (eq : b = rescale a c f p) (hb : b.Floating) :
    0 < e i ∧ e i * b.pivot i = m i := by
  subst b
  obtain ⟨w,z⟩ := bal.reaction h full live
  have mass : e i = c*(rescale a c f p).load i := by
    simp only [rescale,Layout.load,← div_total,mul_add,mul_one,mul_div_cancel₀ _ pos.ne',w]
  have torque : m i = c*(rescale a c f p).torque i := by
    simp only [rescale,Layout.torque,div_mul_eq_mul_div,← div_total,
      mul_add,mul_div_cancel₀ _ pos.ne',z]
  rw [mass,torque,mul_assoc,hb.pivot_mul]
  exact ⟨mul_pos pos (hb.positive _),rfl⟩

theorem still.realize (s : still a l t) (full : ∀ i, 0 < a.level i)
    (sep : ∀ i j, i ≠ j → a.level i = a.level j → 1 ≤ |a.x i-a.x j|)
    (ord : ∀ i, a.level i = 1 → l i ≤ t i) :
    ∃ b : Layout N, b.x = a.x ∧ b.level = a.level ∧ b.Floating ∧
      ∀ i, b.level i = 1 → b.pivot i ∈ Set.Icc (l i) (t i) := by
  obtain ⟨c,D,pos,hd,eq⟩ := s.identity
  have bal := identity_balance eq
  have hf : reactions a (forceOf D) (siteOf D) := hd.1
  have hb := rescale_ok full sep pos hf hd.weight (hd.moment l t) bal
  refine ⟨rescale a c (forceOf D) (siteOf D),rfl,rfl,hb,?_⟩
  intro i hi
  obtain ⟨m,e⟩ := scaled_pivot pos full hf bal hi _ rfl hb
  have ord' := ord i hi
  constructor
  · apply le_of_mul_le_mul_left _ m
    rw [e,massOf,torqueOf,add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ord' (hd.2.2 i).1)
  apply le_of_mul_le_mul_left _ m
  rw [e,massOf,torqueOf,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ord' (hd.2.1 i).1) le_rfl

end BlockStack.Kinematics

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

open Finset BlockStack.Dual
namespace BlockStack.Kinematics

variable {N : ℕ} {a b : Layout N} {i j : Fin N}

variable {v : Motion N} {l t : VectorN N}

lemma speed_nonpos {x L R : ℝ} (low : speed v i L ≤ 0) (high : speed v i R ≤ 0)
    (between : x ∈ Set.Icc L R) : speed v i x ≤ 0 := by
  rcases le_total (slope v i) 0 with k|k
  · exact (add_le_add le_rfl (mul_le_mul_of_nonpos_right between.1 k)).trans low
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right between.2 k)).trans high

lemma payment_formula (h : a.Floating) (v : Motion N) :
    payment a v = ∑ i, weight a i * speed v i (a.pivot i) := by
  rw [payment,cost,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : a.level i = 1
  · simp only [weight,moment,if_pos hi,speed,mul_add,← mul_assoc,h.pivot_mul]
  simp [weight,moment,hi]

lemma supported (h : a.Floating) (bound : ∀ i, a.level i = 1 → a.pivot i ∈ Set.Icc (l i) (t i)) :
    still a l t := by
  intro v hv hv0
  refine (work_le h hv).trans ?_
  rw [payment_formula h]
  apply sum_nonpos
  intro i _
  by_cases hi : a.level i = 1
  · rw [weight,if_pos hi]
    exact mul_nonpos_of_nonneg_of_nonpos (h.positive _).le
      (speed_nonpos (hv0.1 _ hi) (hv0.2 _ hi) (bound _ hi))
  simp [weight,hi]

theorem supported_iff (full : ∀ i, 0 < a.level i)
    (sep : ∀ i j, i ≠ j → a.level i = a.level j → 1 ≤ |a.x i-a.x j|)
    (ord : ∀ i, a.level i = 1 → l i ≤ t i) :
    still a l t ↔ ∃ b : Layout N, b.x = a.x ∧ b.level = a.level ∧ b.Floating ∧
      ∀ i, b.level i = 1 → b.pivot i ∈ Set.Icc (l i) (t i) := by
  refine ⟨fun s => s.realize full sep ord,?_⟩
  rintro ⟨b,x,y,h,s⟩
  simpa only [still,rise,compatible,contact,pinned,x,y] using supported h s

/-- Equilibrium on the table is equivalent to a condition on motions
computed directly from the positions and levels. -/
theorem balanced_iff (full : ∀ i, 0 < a.level i)
    (sep : ∀ i j, i ≠ j → a.level i = a.level j → 1 ≤ |a.x i-a.x j|) :
    (∃ b : Layout N, b.x = a.x ∧ b.level = a.level ∧ b.Good) ↔
      (∀ i, a.level i = 1 → a.x i-1/2 ≤ 0) ∧
      still a (fun i => a.x i-1/2) (fun i => min (a.x i+1/2) 0) := by
  constructor
  · rintro ⟨b,x,y,h⟩
    have le (i : Fin N) (hi : b.level i = 1) : b.pivot i ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (h.floor i hi) (h.pos _).le
    have bound (i : Fin N) (hi : b.level i = 1) :
        b.pivot i ∈ Set.Icc (b.x i-1/2) (min (b.x i+1/2) 0) :=
      ⟨(h.pivot_mem _).1,le_min (h.pivot_mem _).2 (le _ hi)⟩
    constructor
    · rw [← x,← y]
      exact fun i hi => (h.pivot_mem i).1.trans (le _ hi)
    have s := supported (h.floating (by rw [y]; exact full)) bound
    simpa only [still,rise,compatible,contact,pinned,x,y] using s
  rintro ⟨le,s⟩
  obtain ⟨b,x,y,h,fit⟩ := s.realize full sep (fun i hi => le_min (by linarith) (le i hi))
  refine ⟨b,x,y,fun i j ne _ => h.sep i j ne,h.nn,
    fun i j nz => ⟨h.full j,h.edge i j nz⟩,?_,h.wt,h.mom⟩
  intro i hi
  rw [← h.pivot_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (h.positive i).le ((fit _ hi).2.trans (min_le_right _ _))

lemma total_moment (h : a.Floating) :
    (∑ i, if a.level i = 1 then a.torque i else 0) = ∑ i, a.x i := by
  let v : Motion N := Sum.elim (fun _ => 0) (fun _ => 1)
  have e := work h v
  simpa [payment,cost,moment,v,rise,gap,speed,offset,slope] using e.symm

/-- Decision rule for building a single base under fixed upper
geometry. The load test uses only the sum of the abscissae. -/
theorem one_base {K : ℕ} (hK : 0 < K) (small : 1+N ≤ K)
    (full : ∀ i, 0 < a.level i)
    (sep : ∀ i j, i ≠ j → a.level i = a.level j → 1 ≤ |a.x i-a.x j|)
    (i : Fin N) (z : ℝ) (cost : z+1/2 + ∑ j, a.x j ≤ 0)
    (s : still a (fun _ => z) (fun _ => z+1)) : Wins hK (a.x i) := by
  obtain ⟨b,x,_,h,fit⟩ := s.realize full sep (fun _ _ => le_add_of_nonneg_right one_pos.le)
  rw [← x]
  apply h.single hK small i fit
  rwa [total_moment h,x]

end BlockStack.Kinematics

namespace BlockStack.Quarter

/-- A convex quadratic that starts at U H and becomes nonpositive
can be made nonpositive without decreasing the east load by more
than H + U / 4. A negative load decrease is also allowed. -/
lemma select {U H A : ℝ} (pos : 0 < U) (low : 0 ≤ H) (q : ℝ → ℝ)
    (value : ∀ t, q t = (1-t)*(U*H) + t*q 1 - t*(1-t)*A^2) (endpt : q 1 ≤ 0) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, q t ≤ 0 ∧ t*A ≤ H+U/4 := by
  by_cases done : A ≤ H+U/4
  · exact ⟨1,⟨zero_le_one,le_rfl⟩,endpt,by simpa using done⟩
  let L := H+U/4
  have large : L < A := lt_of_not_ge done
  have hL : 0 < L := by dsimp [L]; linarith
  have ha := hL.trans large
  let t := L/A
  have ht : 0 < t := div_pos hL ha
  have sm : t < 1 := (div_lt_one ha).mpr large
  have step : t*A = L := div_mul_cancel₀ _ ha.ne'
  refine ⟨t,⟨ht.le,sm.le⟩,?_,step.le⟩
  have bd : U*H ≤ t*A^2 := by
    rw [sq,← mul_assoc,step]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left large.le hL.le)
    unfold L
    linarith only [sq_nonneg (H-U/4)]
  rw [value t]
  linarith only [mul_le_mul_of_nonneg_left bd (sub_nonneg.mpr sm.le),
    mul_nonpos_of_nonneg_of_nonpos ht.le endpt]

def excess (U V P Q : ℝ) : ℝ := V*P-U*Q-U*V

lemma curve {U V X Y P Q M L : ℝ} (mass : U+V=X+Y) (mom : P+Q=M+L) (t : ℝ) :
    excess (U+t*(X-U)) (V+t*(Y-V)) (P+t*(M-P)) (Q+t*(L-Q)) =
    (1-t)*excess U V P Q + t*excess X Y M L - t*(1-t)*(U-X)^2 := by
  rw [show Y = U+V-X by linarith only [mass],show L = P+Q-M by linarith only [mom]]
  unfold excess
  ring

lemma motion {U V X Y R T P Q : ℝ} (pos : 0 < U) (west : 0 < V)
    (mass : U+V=X+Y) (mom : U*R+V*T=X*P+Y*Q)
    (span : P-Q ≤ 1) (budget : U-X ≤ V*(R-1-T)+U/4) (yn : 0 ≤ Y) : P ≤ R+1/4 := by
  apply le_of_mul_le_mul_left _ (add_pos pos west)
  have bound : (U+V)*P ≤ X*P+Y*Q+Y := by
    rw [mass,add_mul]
    linarith only [mul_le_mul_of_nonneg_left span yn]
  rw [← mom] at bound
  linarith only [budget,bound,mass,west]

end BlockStack.Quarter

open Finset BlockStack.Dual
namespace BlockStack.Kinematics

variable {N : ℕ} {a b : Layout N} {i j : Fin N}
variable {K : ℕ} {u w : Fin N} {s : ℝ} {v : Motion N}

noncomputable def blend (a b : Layout N) (s : ℝ) : Layout N where
  x := a.x
  level := a.level
  f i j := (1-s) * a.f i j + s * b.f i j
  p i j := ((1-s) * a.f i j * a.p i j + s * b.f i j * b.p i j) /
    ((1-s) * a.f i j + s * b.f i j)

structure Alternate (a b : Layout N) : Prop where
  old : a.Floating
  fresh : b.Floating
  same : b.x = a.x
  row : b.level = a.level

namespace Alternate

variable (h : Alternate a b) (hs : s ∈ Set.Icc (0:ℝ) 1)

include h hs

lemma geometry (i j : Fin N) :
    let d := blend a b s
    0 ≤ d.f i j ∧
    d.f i j * d.p i j = (1-s)*(a.f i j*a.p i j) + s*(b.f i j*b.p i j) ∧
    (d.f i j ≠ 0 → contact a i j (d.p i j)) := by
  let m := (1-s)*a.f i j
  let n := s*b.f i j
  have x : 0 ≤ m := mul_nonneg (sub_nonneg.mpr hs.2) (h.old.nn _ _)
  have y : 0 ≤ n := mul_nonneg hs.1 (h.fresh.nn _ _)
  have A (nz : m ≠ 0) : contact a i j (a.p i j) :=
    h.old.edge _ _ (right_ne_zero_of_mul nz)
  have B (nz : n ≠ 0) : contact a i j (b.p i j) := by
    simpa only [contact,h.row,h.same] using h.fresh.edge i j (right_ne_zero_of_mul nz)
  simp only [blend,← mul_assoc]
  refine ⟨add_nonneg x y,?_,?_⟩
  · by_cases eq : m+n=0
    · have h1 : m = 0 := by linarith
      have h2 : n = 0 := by linarith
      change (m+n)*((m*_+n*_)/(m+n)) = m*_+n*_
      simp [h1,h2]
    exact mul_div_cancel₀ _ eq
  intro nz
  have eq : a.level i = a.level j+1 := by
    by_cases z : m = 0
    · exact (B (by intro nf; apply nz; change m+n=0; rw [z,nf,add_zero])).1
    exact (A z).1
  exact ⟨eq,Layout.blend_mem x y nz (fun z => (A z).2.1) (fun z => (B z).2.1),
    Layout.blend_mem x y nz (fun z => (A z).2.2) (fun z => (B z).2.2)⟩

lemma loads (i : Fin N) :
    (blend a b s).load i = a.load i + s*(b.load i-a.load i) ∧
    (blend a b s).torque i = a.torque i + s*(b.torque i-a.torque i) := by
  have e (j : Fin N) := (h.geometry hs j i).2.1
  constructor
  · simp only [Layout.load,blend,sum_add_distrib,← mul_sum]
    ring
  simp only [Layout.torque,e,sum_add_distrib,← mul_sum,h.same]
  change a.x i + _ = _
  ring

lemma floating : (blend a b s).Floating := by
  refine ⟨h.old.full,h.old.sep,fun i j => (h.geometry hs i j).1,
    fun i j => (h.geometry hs i j).2.2,?_,?_⟩
  · intro i hi
    have old : 1 < a.level i := hi
    have fresh : 1 < b.level i := by rwa [h.row]
    rw [(h.loads hs i).1]
    simp only [blend,sum_add_distrib,← mul_sum,h.old.wt i old,h.fresh.wt i fresh]
    ring
  intro i hi
  have old : 1 < a.level i := hi
  have fresh : 1 < b.level i := by rwa [h.row]
  have e (j : Fin N) := (h.geometry hs i j).2.1
  rw [(h.loads hs i).2]
  simp only [e,sum_add_distrib,← mul_sum,h.old.mom i old,h.fresh.mom i fresh]
  ring

lemma fixed (eq : b.pivot i = a.pivot i) : (blend a b s).pivot i = a.pivot i := by
  have ea := h.old.pivot_mul i
  have eb := h.fresh.pivot_mul i
  rw [eq] at eb
  apply mul_left_cancel₀ ((h.floating hs).positive i).ne'
  rw [(h.floating hs).pivot_mul,(h.loads hs i).1,(h.loads hs i).2,← ea,← eb]
  ring

end Alternate
end BlockStack.Kinematics

open Finset BlockStack.Dual
namespace BlockStack.Kinematics

variable {N : ℕ} {a b : Layout N} {i j : Fin N}
variable {K : ℕ} {u w : Fin N} {s : ℝ} {v : Motion N}

/-- All bottom resultants of a floating assembly can be supported
on a single interval of length one. -/
def compactRow (a : Layout N) : Prop :=
  ∀ i j, a.level i = 1 → a.level j = 1 → a.pivot i ≤ a.pivot j+1

lemma floor_mass (h : a.Floating) : ∑ j, weight a j = (N:ℝ) := by
  let v : Motion N := Sum.elim (fun _ => 1) (fun _ => 0)
  simpa [v,payment,cost,gap,speed,offset,slope,rise] using (work h v).symm

lemma row_sums (h : a.Floating) (ne : u ≠ w)
    (row : ∀ j, a.level j = 1 ↔ j = u ∨ j = w) :
    a.load u + a.load w = N ∧ a.torque u + a.torque w = ∑ j, a.x j := by
  have E : (univ.filter fun j => a.level j = 1) = {u,w} := by
    ext j; simp [row]
  have F := floor_mass h
  have M := total_moment h
  simp only [weight,← sum_filter,E,sum_pair ne] at F M
  exact ⟨F,M⟩

lemma spread (h : a.Floating) (s : compactRow a)
    (hi : a.level i = 1) (hj : a.level j = 1) : a.x i < a.x j+2 := by
  linarith only [(h.interior i).1,(h.interior j).2,s _ _ hi hj]

lemma sep_order (h : a.Floating) (hi : a.level i=1) (hj : a.level j=1) (ne : i ≠ j) :
    a.x i + 1 ≤ a.x j ∨ a.x j + 1 ≤ a.x i := by
  rcases le_abs.mp (h.sep _ _ ne (hi.trans hj.symm)) with l|r
  · right; linarith
  left; linarith

lemma compact_two (h : a.Floating) (s : compactRow a)
    (hu : a.level u=1) (hw : a.level w=1) (le : a.x w + 1 ≤ a.x u) :
    ∀ j, a.level j = 1 ↔ j = u ∨ j = w := by
  intro j
  refine ⟨?_,fun e => by rcases e with rfl|rfl <;> assumption⟩
  intro hj
  by_contra ht
  obtain ⟨nu,nw⟩ := not_or.mp ht
  have l := spread h s hu hj
  have r := spread h s hj hw
  have m := spread h s hu hw
  rcases sep_order h hj hu nu with x|x <;> rcases sep_order h hj hw nw with y|y <;> linarith

def defect (a : Layout N) (u w : Fin N) :=
  Quarter.excess (a.load u) (a.load w) (a.torque u) (a.torque w)

lemma defect_eq (h : a.Floating) (u w : Fin N) :
    defect a u w = a.load u*(a.load w*(a.pivot u-1-a.pivot w)) := by
  rw [defect,Quarter.excess,← h.pivot_mul,← h.pivot_mul]; ring

lemma defect_iff (h : a.Floating) (u w : Fin N) :
    defect a u w ≤ 0 ↔ a.pivot u ≤ a.pivot w+1 := by
  rw [defect_eq h,← mul_assoc]
  have pos := mul_pos (h.positive u) (h.positive w)
  constructor
  · intro nonpos
    have le := le_of_mul_le_mul_left (nonpos.trans_eq (mul_zero _).symm) pos
    linarith
  exact fun le => mul_nonpos_of_nonneg_of_nonpos pos.le (by linarith)

lemma change_defect (d : Alternate a b) (ne : u ≠ w)
    (row : ∀ j, a.level j = 1 ↔ j = u ∨ j = w)
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    defect (blend a b s) u w =
      (1-s) * defect a u w + s * defect b u w - s*(1-s)*(a.load u-b.load u)^2 := by
  obtain ⟨m,e⟩ := row_sums d.old ne row
  obtain ⟨n,f⟩ := row_sums d.fresh ne (by rwa [d.row])
  rw [d.same] at f
  rw [defect,(d.loads hs u).1,(d.loads hs w).1,(d.loads hs u).2,(d.loads hs w).2]
  exact Quarter.curve (m.trans n.symm) (e.trans f.symm) s

end BlockStack.Kinematics

open Finset BlockStack.Dual
namespace BlockStack.Kinematics

variable {N : ℕ} {a b : Layout N} {i j : Fin N}
variable {K : ℕ} {u w : Fin N} {s : ℝ} {v : Motion N}

theorem reduce_span (d : Alternate a b) (ne : u ≠ w)
    (row : ∀ j, a.level j = 1 ↔ j = u ∨ j = w)
    (wide : a.pivot w+1 < a.pivot u) (narrow : b.pivot u ≤ b.pivot w+1) :
    ∃ c : Layout N, Alternate a c ∧ c.pivot u ≤ c.pivot w+1 ∧ c.pivot u ≤ a.pivot u+1/4 := by
  let H := a.load w * (a.pivot u-1-a.pivot w)
  let A := a.load u-b.load u
  let q (t : ℝ) := (1-t)*(a.load u*H) + t*defect b u w - t*(1-t)*A^2
  have q1 : q 1 = defect b u w := by simp [q]
  have low : 0 ≤ H := mul_nonneg (d.old.positive w).le (by linarith only [wide])
  have endpt : q 1 ≤ 0 := by rw [q1]; exact (defect_iff d.fresh _ _).mpr narrow
  obtain ⟨t,ht,ht0,budget⟩ :=
    Quarter.select (A := A) (d.old.positive u) low q (fun t => by rw [q1]) endpt
  let c := blend a b t
  have hc : c.Floating := d.floating ht
  have e : defect c u w = q t := by
    rw [change_defect d ne row ht,defect_eq d.old]
  have span := (defect_iff hc u w).mp (e.trans_le ht0)
  refine ⟨c,⟨d.old,hc,rfl,rfl⟩,span,?_⟩
  obtain ⟨ma,ta⟩ := row_sums d.old ne row
  obtain ⟨mc,tc⟩ := row_sums hc ne row
  have eq : a.torque u+a.torque w = c.torque u+c.torque w := ta.trans tc.symm
  rw [← d.old.pivot_mul,← d.old.pivot_mul,← hc.pivot_mul,← hc.pivot_mul] at eq
  have step : a.load u-c.load u = t*A := by
    dsimp only [c,A]
    rw [(d.loads ht u).1]
    ring
  exact Quarter.motion (d.old.positive u) (d.old.positive w) (ma.trans mc.symm) eq
    (by linarith only [span]) (step.trans_le budget) (hc.positive _).le

/-- If the placement admits any balancing on one support, its forces
can be chosen so that the rightmost pressure advances by at most
one quarter of a block. All positions are fixed. -/
theorem one_quarter (d : Alternate a b) (narrow : compactRow b) (r : ℝ)
    (bound : ∀ j, a.level j = 1 → a.pivot j ≤ r) :
    ∃ c : Layout N, Alternate a c ∧ compactRow c ∧
      ∀ j, c.level j = 1 → c.pivot j ≤ r+1/4 := by
  by_cases easy : compactRow a
  · exact ⟨a,⟨d.old,d.old,rfl,rfl⟩,easy,
      fun j hj => (bound j hj).trans (le_add_of_nonneg_right (by norm_num))⟩
  unfold compactRow at easy
  push Not at easy
  obtain ⟨u,w,hu,hw,wide⟩ := easy
  have ne : u ≠ w := fun e => by rw [e] at wide; linarith
  have apart : a.x w + 1 ≤ a.x u := by
    rcases sep_order d.old hu hw ne with e|e
    · linarith only [wide,e,(d.old.interior u).2,(d.old.interior w).1]
    exact e
  have bu : b.level u = 1 := by rwa [d.row]
  have bw : b.level w = 1 := by rwa [d.row]
  have row := compact_two d.fresh narrow bu bw (by rwa [d.same])
  rw [d.row] at row
  obtain ⟨c,f,span,le⟩ := reduce_span d ne row wide (narrow u w bu bw)
  have old := bound _ hu
  have low : c.pivot w < c.pivot u := by
    rw [← f.same] at apart
    linarith only [apart,(f.fresh.interior u).1,(f.fresh.interior w).2]
  rw [← f.row] at row
  refine ⟨c,f,?_,?_⟩
  · intro j k hj hk
    rcases (row j).mp hj with rfl|rfl <;> rcases (row k).mp hk with rfl|rfl <;> linarith
  intro j hj
  rcases (row j).mp hj with rfl|rfl <;> linarith

end BlockStack.Kinematics

open Finset BlockStack.Dual
namespace BlockStack.Kinematics

variable {N : ℕ} {a b : Layout N} {i j : Fin N}
variable {K : ℕ} {u w : Fin N} {s : ℝ} {v : Motion N}

lemma floating_offset (h : a.Floating) (d : ℝ) : (a.move d).Floating := by
  constructor
  · exact h.full
  · intro j k ne e
    simpa [Layout.move] using h.sep j k ne e
  · exact h.nn
  · intro j k hn
    obtain ⟨he,⟨li,ri⟩,lj,rj⟩ := h.edge j k hn
    refine ⟨he,?_⟩
    simp only [Layout.move, Set.mem_Icc]
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · exact h.wt
  · intro j hj
    rw [Layout.move_torque]
    simp only [Layout.move, mul_add, sum_add_distrib, ← sum_mul, h.wt j hj,h.mom j hj]

lemma translated (h : a.Floating) (d : ℝ) (i : Fin N) :
    (a.move d).pivot i = a.pivot i + d := by
  apply mul_left_cancel₀ (h.positive i).ne'
  change (a.move d).load i * _ = _
  rw [(floating_offset h d).pivot_mul,Layout.move_torque,mul_add,h.pivot_mul]

lemma place (h : a.Floating) (small : compactRow a)
    (hu : a.level u = 1) (top : ∀ j, a.level j = 1 → a.pivot j ≤ a.pivot u)
    (budget : a.pivot u-1/2+∑ j, a.x j ≤ 1/4) (i : Fin N) :
    Wins (by omega : 0 < 1+N+1) (a.x i) := by
  let t : ℝ := (1/2)/(((1+N:ℕ):ℝ)+1)
  have pay : (N+1:ℝ)*t ≥ 1/4 := by
    have nonneg : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
    unfold t
    push_cast
    field_simp
    linarith
  have fit (j : Fin N) (hj : (a.move (-t)).level j = 1) :
      (a.move (-t)).pivot j ∈ Set.Icc (a.pivot u-1-t) (a.pivot u-1-t+1) := by
    rw [translated h]
    constructor <;> linarith only [small u j hu hj,top j hj]
  have budget' : a.pivot u - 1 - t + 1/2 +
      (∑ j, if (a.move (-t)).level j = 1 then (a.move (-t)).torque j else 0) ≤ 0 := by
    rw [total_moment (floating_offset h _)]
    simp only [Layout.move,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith only [pay,budget]
  have g := (floating_offset h (-t)).single (by omega : 0 < 1+N) le_rfl i fit budget'
  apply g.succ.mono
  change a.x i ≤ a.x i + -t + t
  linarith

theorem alternate_win (d : Alternate a b) (small : compactRow b) (r : ℝ)
    (limit : ∀ j, a.level j = 1 → a.pivot j ≤ r)
    (budget : r - 1/2 + ∑ j, a.x j ≤ 0)
    (live : ∃ j, a.level j = 1) (i : Fin N) (hK : 0 < K) (size : 2+N ≤ K) :
    Wins hK (a.x i) := by
  obtain ⟨c,e,span,le⟩ := one_quarter d small r limit
  obtain ⟨j,hj⟩ := live
  have same : c.level j = 1 := by rwa [e.row]
  let S := univ.filter fun k => c.level k = 1
  obtain ⟨u,hu,high⟩ := exists_max_image S c.pivot ⟨j,mem_filter.mpr ⟨mem_univ _,same⟩⟩
  have base := (mem_filter.mp hu).2
  have bill : c.pivot u - 1/2 + ∑ j, c.x j ≤ 1/4 := by
    rw [e.same]
    linarith only [budget,le u base]
  have w := place e.fresh span base (fun k hk =>
    high _ (mem_filter.mpr ⟨mem_univ _,hk⟩)) bill i
  have sm : 1+N+1 ≤ K := by omega
  apply (w.pad sm).mono
  rw [e.same]
  exact le_add_of_nonneg_right (sub_nonneg.mpr (credit_mono sm))

end BlockStack.Kinematics

namespace BlockStack

open Kinematics

variable {N : ℕ} {a : Layout N} {i : Fin N} {hN : 0 < N}

/-- The fixed upper geometry admits a single supporting interval
somewhere on the line. There is no constraint on the position of this
interval relative to the table. -/
def Layout.Portable (a : Layout N) : Prop :=
  ∃ b : Layout (a.stock 2), b.x = (a.crown 1).x ∧ b.level = (a.crown 1).level ∧
    b.Floating ∧ compactRow b

/-- If the placement above the first layer can balance on one unit
support anywhere, the overhang can be matched on one table block.
The pressure points and magnitudes at all levels may be reassigned. -/
theorem Layout.Good.rebalance (h : a.Good) (n : 0 < N) (hi : 0 < a.level i)
    (test : a.Portable) : Wins n (a.x i) := by
  by_cases first : a.level i = 1
  · exact column_reach n (h.base_bound first)
  have above : 1 < a.level i := by omega
  by_cases sole : ∃! k, a.level k = 1
  · exact h.wins n sole hi
  obtain ⟨k,hk,right⟩ := h.base_right hi
  have more : ∃ l, a.level l = 1 ∧ l ≠ k := by
    by_contra nf
    exact sole ⟨k,hk,fun l hl => by_contra fun ne => nf ⟨l,hl,ne⟩⟩
  obtain ⟨l,hl,ne⟩ := more
  have size := Layout.stock_two (hl.trans hk.symm) ne
  have all : a.stock 1 ≤ N := by
    simpa [Layout.stock] using card_filter_le (s := (univ : Finset (Fin N))) (fun j => 1 ≤ a.level j)
  rw [hk,show (1:ℕ)+1=2 from rfl] at size
  have small : 2 + a.stock 2 ≤ N := by omega
  let S := univ.filter fun j => 1 < a.level j
  let f : Fin S.card → Fin N := fun t => (S.equivFin.symm t).val
  have old : (a.crown 1).Floating := ((h.full_slice 1).cut_data h).1
  have lev (j : Fin S.card) : (a.crown 1).level j = 1 ↔ a.level (f j) = 2 := by
    change a.level (f j)-1=1 ↔ _
    omega
  have limit (j : Fin S.card) (hj : (a.crown 1).level j = 1) :
      (a.crown 1).pivot j ≤ a.x k+1/2 :=
    (((h.full_slice 1).cut_data h).2 j).2.trans_le (h.pivot_two right ((lev j).mp hj))
  have budget : a.x k+1/2-1/2 + ∑ j, (a.crown 1).x j ≤ 0 := by
    rw [add_sub_cancel_right,← total_moment old,h.crown_torque]
    exact h.joint hk right
  obtain ⟨j,hj⟩ := h.level_range i 1 above
  let j' := S.equivFin ⟨j,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
  let u := S.equivFin ⟨i,mem_filter.mpr ⟨mem_univ _,above⟩⟩
  have live : (a.crown 1).level j' = 1 := (lev _).mpr (by simpa [f,j'] using hj)
  have far : (a.crown 1).x u = a.x i := by simp [Layout.crown,Layout.tail,Layout.cut,u,S]
  obtain ⟨b,x,y,hb,short⟩ := test
  have d : Alternate (a.crown 1) b := ⟨old,hb,x,y⟩
  rw [← far]
  exact alternate_win d short _ limit budget ⟨j',live⟩ u n small

/-- A motion depends on geometry alone. -/
theorem Layout.Good.portable_iff (h : a.Good) :
    a.Portable ↔ ∃ z, still (a.crown 1) (fun _ => z) (fun _ => z+1) := by
  have old : (a.crown 1).Floating := ((h.full_slice 1).cut_data h).1
  have test (z : ℝ) := supported_iff (a := a.crown 1)
    (l := fun _ => z) (t := fun _ => z+1) old.full old.sep (fun _ _ => le_add_of_nonneg_right one_pos.le)
  constructor
  · rintro ⟨b,x,y,hb,short⟩
    by_cases nonempty : ∃ j, b.level j = 1
    · obtain ⟨j,hj⟩ := nonempty
      let S := univ.filter fun k => b.level k=1
      obtain ⟨u,hu,low⟩ := exists_min_image S b.pivot ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
      refine ⟨b.pivot u,(test _).mpr ⟨b,x,y,hb,?_⟩⟩
      exact fun k hk => ⟨low k (mem_filter.mpr ⟨mem_univ _,hk⟩),short k u hk (mem_filter.mp hu).2⟩
    exact ⟨0,(test _).mpr ⟨b,x,y,hb,fun k hk => (nonempty ⟨k,hk⟩).elim⟩⟩
  rintro ⟨z,s⟩
  obtain ⟨b,x,y,hb,fit⟩ := (test z).mp s
  exact ⟨b,x,y,hb,fun i j hi hj => (fit i hi).2.trans (add_le_add (fit j hj).1 le_rfl)⟩

theorem Critical.forced_wide (c : Critical hN a i) :
    ∀ b : Layout (a.stock 2), b.x = (a.crown 1).x → b.level = (a.crown 1).level →
      b.Floating → ∃ j k, b.level j = 1 ∧ b.level k = 1 ∧ b.pivot k+1 < b.pivot j := by
  intro b x y hb
  by_contra ht
  exact c.lost (c.good.rebalance hN (c.full i)
    ⟨b,x,y,hb,fun j k hj hk => le_of_not_gt fun lt => ht ⟨j,k,hj,hk,lt⟩⟩)

theorem Critical.rising (c : Critical hN a i) (z : ℝ) :
    ∃ v, compatible (a.crown 1) v ∧
      pinned (a.crown 1) (fun _ => z) (fun _ => z+1) v ∧ 0 < rise (a.crown 1) v := by
  by_contra ht
  apply c.lost
  apply c.good.rebalance hN (c.full i)
  apply c.good.portable_iff.mpr
  exact ⟨z,fun v comp matchBase => le_of_not_gt (fun e => ht ⟨v,comp,matchBase,e⟩)⟩

end BlockStack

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

namespace BlockStack.Diffusion
open Real

variable {N : ℕ} {a : Layout N} {i j : Fin N} {L R x z b : ℝ}

lemma tangent (x z b : ℝ) :
    (1+b*(x-z))*exp (b*z) ≤ exp (b*x) := by
  have e : 1+b*(x-z) ≤ exp (b*(x-z)) := by
    simpa only [add_comm] using add_one_le_exp (b*(x-z))
  apply (mul_le_mul_of_nonneg_right e (exp_pos _).le).trans
  rw [← exp_add]
  exact le_of_eq (by ring_nf)

noncomputable def chord (x L b : ℝ) :=
  (x-L)*exp (b*(L+1)) + (1-(x-L))*exp (b*L)

lemma chord_ge (h : x ∈ Set.Icc L (L+1)) (b : ℝ) :
    exp (b*x) ≤ chord x L b := by
  have p := mul_le_mul_of_nonneg_left (tangent (L+1) x b) (sub_nonneg.mpr h.1)
  have q := mul_le_mul_of_nonneg_left (tangent L x b) (by linarith [h.2] : 0 ≤ 1-(x-L))
  unfold chord
  linarith only [p,q]

lemma chord_le (h : x ∈ Set.Icc L (L+1)) (b : ℝ) :
    chord x L b ≤ exp (b*x + b^2/8) := by
  have t := hoeffding_bernoulli (sub_nonneg.mpr h.1) (by linarith [h.2] : x-L ≤ 1) b
  rw [exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left t (exp_pos _).le)
  rw [mul_add,mul_left_comm _ (x-L),mul_left_comm _ (1-(x-L)),← exp_add,← exp_add]
  unfold chord
  exact le_of_eq (by ring_nf)

lemma chord_sum (h : a.Good) (i : Fin N) (L b : ℝ) :
    chord (a.x i) L b + ∑ j, a.f j i * chord (a.p j i) L b =
      a.load i * chord (a.pivot i) L b := by
  have lin (x : ℝ) : chord x L b = x * (exp (b*(L+1))-exp (b*L)) +
      ((1+L)*exp (b*L)-L*exp (b*(L+1))) := by unfold chord; ring
  simp_rw [lin]
  simp only [mul_add,← mul_assoc,sum_add_distrib,← sum_mul]
  rw [h.pivot_mul]
  unfold Layout.torque Layout.load
  ring

end BlockStack.Diffusion

namespace BlockStack.Diffusion
open Real

variable {N : ℕ} {a : Layout N} {i j : Fin N} {L R x z b : ℝ}

lemma spread (h : a.Good) (i : Fin N) (b : ℝ) :
    exp (b*a.x i) + (∑ j, a.f j i * exp (b*a.p j i)) ≤
      a.load i * exp (b*a.pivot i + b^2/8) := by
  let L := a.x i-1/2
  have step : L+1 = a.x i+1/2 := by unfold L; ring
  have fit : a.pivot i ∈ Set.Icc L (L+1) := by rw [step]; exact h.pivot_mem i
  apply le_trans _ (mul_le_mul_of_nonneg_left (chord_le fit b) (h.pos _).le)
  rw [← chord_sum h]
  apply add_le_add (chord_ge ⟨by unfold L; linarith, by unfold L; linarith⟩ b)
  apply sum_le_sum
  intro j _
  by_cases e : a.f j i = 0
  · simp [e]
  apply mul_le_mul_of_nonneg_left _ (h.nn _ _)
  exact chord_ge (by rw [step]; exact (h.edge j i e).2.2.2) b

lemma gather (h : a.Good) (hi : 1 < a.level i) (b : ℝ) :
    a.load i * exp (b*a.pivot i) ≤ ∑ j, a.f i j * exp (b*a.p i j) := by
  have le : (∑ j, a.f i j * ((1+b*(a.p i j-a.pivot i))*exp (b*a.pivot i))) ≤
      ∑ j, a.f i j * exp (b*a.p i j) :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (tangent _ _ _) (h.nn i j)
  refine le_trans (le_of_eq ?_) le
  have w := h.relative hi (a.pivot i)
  rw [sub_self,mul_zero] at w
  simp only [← mul_assoc,← sum_mul]
  congr 1
  simp only [mul_add,mul_one,sum_add_distrib,h.wt i hi,mul_comm b (_ - _),← mul_assoc,← sum_mul]
  rw [w,zero_mul,add_zero]

noncomputable def decay (b : ℝ) (y : ℕ) := exp (-((y:ℝ)*b^2/8))

lemma shift (n : ℕ) (b x : ℝ) :
    decay b (n+1)*exp (b*x+b^2/8) = decay b n * exp (b*x) := by
  unfold decay
  rw [← exp_add,← exp_add]
  push_cast
  ring_nf

end BlockStack.Diffusion

namespace BlockStack.Diffusion
open Real

variable {N : ℕ} {a : Layout N} {i j : Fin N} {L R x z b : ℝ}

noncomputable def edgeTerm (a : Layout N) (b : ℝ) (i j : Fin N) :=
  decay b (a.level j) * (a.f i j * exp (b*a.p i j))

lemma edge_norm (h : a.Good) (i : Fin N) (b : ℝ) :
    (∑ j, edgeTerm a b i j) =
      decay b (a.level i-1) * (∑ j, a.f i j * exp (b*a.p i j)) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  unfold edgeTerm
  by_cases z : a.f i j = 0
  · simp [z]
  rw [(h.edge _ _ z).2.1,Nat.add_sub_cancel]

lemma push (h : a.Good) (hi : 0 < a.level i) (hb : 0 ≤ b) :
    decay b (a.level i-1) * (a.load i*exp (b*a.pivot i)) ≤
      (if a.level i = 1 then a.load i else 0) + ∑ j, edgeTerm a b i j := by
  split
  next base =>
    have e : a.pivot i ≤ 0 := div_nonpos_of_nonpos_of_nonneg (h.floor i base) (h.pos _).le
    have le : exp (b*a.pivot i) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hb e)
    have nn : 0 ≤ ∑ j, edgeTerm a b i j := by
      exact sum_nonneg fun j _ => mul_nonneg (exp_pos _).le (mul_nonneg (h.nn i j) (exp_pos _).le)
    rw [base,Nat.sub_self,decay,Nat.cast_zero,zero_mul,zero_div,neg_zero,exp_zero,one_mul]
    exact (mul_le_of_le_one_right (h.pos _).le le).trans (le_add_of_nonneg_right nn)
  next up =>
    rw [zero_add,edge_norm h]
    exact mul_le_mul_of_nonneg_left (gather h (by omega) b) (exp_pos _).le

lemma contract (h : a.Good) (hi : 0 < a.level i) (hb : 0 ≤ b) :
    exp (b*a.x i-(a.level i:ℝ)*b^2/8) + ∑ j, edgeTerm a b j i ≤
      (if a.level i = 1 then a.load i else 0) + ∑ j, edgeTerm a b i j := by
  apply le_trans _ (push h hi hb)
  have sw : decay b (a.level i)*exp (b*a.pivot i+b^2/8) =
      decay b (a.level i-1)*exp (b*a.pivot i) := by
    simpa only [Nat.sub_add_cancel hi] using shift (a.level i-1) b (a.pivot i)
  unfold edgeTerm
  rw [← mul_sum,sub_eq_add_neg,add_comm (b*a.x i),exp_add]
  change decay b (a.level i) * exp (b*a.x i) + _ ≤ _
  rw [← mul_add]
  apply (mul_le_mul_of_nonneg_left (spread h i b) (show 0 ≤ decay b (a.level i) from (exp_pos _).le)).trans
  rw [mul_left_comm _ (a.load i),sw,mul_left_comm]

/-- Every block contributes an exponential charge based on its location
and height. The total is paid by the table load. -/
theorem sum (h : a.Good) (full : ∀ i, 0 < a.level i) (hb : 0 ≤ b) :
    (∑ i, exp (b*a.x i-(a.level i:ℝ)*b^2/8)) ≤ N := by
  have t := sum_le_sum (s:=univ) (fun i _ => contract h (full i) hb)
  rw [sum_add_distrib,sum_add_distrib,sum_comm (f:=fun i j => edgeTerm a b j i)] at t
  exact (le_of_add_le_add_right t).trans h.total_bound

end BlockStack.Diffusion

namespace BlockStack.Parabolic

variable {N y i n k : ℕ} {a : Layout N} {v : ℕ → ℝ → ℝ}

/-- A row of size n+1 has centre coordinates i−n/2 for i=0,...,n. -/
noncomputable def mid (n i : ℕ) := (i:ℝ) - (n:ℝ)/2

noncomputable def row (v : ℕ → ℝ → ℝ) (y n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), v y (mid n i)

noncomputable def ends (v : ℕ → ℝ → ℝ) (y n : ℕ) : ℝ :=
  v y (mid n 0) + v y (mid n n)

noncomputable def rim (v : ℕ → ℝ → ℝ) (y n : ℕ) : ℝ :=
  2*row v y n - ends v y n

lemma mid_in (n i : ℕ) : mid (n+2) (i+1) = mid n i := by
  unfold mid
  push_cast
  ring

lemma mid_pair (n i : ℕ) : mid (n+1) i = mid n i-1/2 ∧
    mid (n+1) (i+1) = mid n i+1/2 := by
  unfold mid
  push_cast
  constructor <;> ring

lemma rim_sum (v : ℕ → ℝ → ℝ) (y n : ℕ) :
    rim v y n = ∑ i ∈ range n, (v y (mid n i) + v y (mid n (i+1))) := by
  rw [sum_add_distrib]
  have e : row v y n = (∑ i ∈ range n, v y (mid n i)) + v y (mid n n) :=
    sum_range_succ _ _
  have f : row v y n = (∑ i ∈ range n, v y (mid n (i+1))) + v y (mid n 0) :=
    sum_range_succ' _ _
  unfold rim ends
  linarith

lemma row_in (v : ℕ → ℝ → ℝ) (y n : ℕ) :
    row v y (n+2) = row v y n + ends v y (n+2) := by
  unfold row ends
  rw [sum_range_succ _ (n+2),sum_range_succ' _ (n+1)]
  simp only [mid_in]
  ring

lemma rim_two (v : ℕ → ℝ → ℝ) (y : ℕ) : rim v y 1 = row v y 1 := by
  simp [rim_sum,row,sum_range_succ]

end BlockStack.Parabolic

namespace BlockStack.Parabolic

variable {N y i n k : ℕ} {a : Layout N} {v : ℕ → ℝ → ℝ}
variable {s : ℕ → ℝ → Prop}

def contains (s : ℕ → ℝ → Prop) (y n : ℕ) : Prop :=
  ∀ i ≤ n, s y (mid n i)

structure Rules (s : ℕ → ℝ → Prop) (v : ℕ → ℝ → ℝ) : Prop where
  split : ∀ (y : ℕ) (x : ℝ), s y x → s (y+1) (x-1/2) → s (y+1) (x+1/2) →
    v (y+1) (x-1/2) + v (y+1) (x+1/2) ≤ 2*v y x
  pass : ∀ (y : ℕ) (x z : ℝ), s y x → s (y+1) z → s (y+2) x →
    z-1/2 ≤ x → x ≤ z+1/2 → v (y+2) x ≤ v y x

lemma contains.inside (h : contains s y (n+2)) : contains s y n := by
  intro i hi
  simpa only [mid_in] using h (i+1) (by omega)

lemma Rules.expand (h : Rules s v) (a : contains s y n) (b : contains s (y+1) (n+1)) :
    rim v (y+1) (n+1) ≤ 2*row v y n := by
  rw [rim_sum,row,mul_sum]
  apply sum_le_sum
  intro j hj
  have lj := mem_range.mp hj
  obtain ⟨e,f⟩ := mid_pair n j
  rw [e,f]
  exact h.split _ _ (a _ (by omega)) (e ▸ b j (by omega)) (f ▸ b (j+1) (by omega))

lemma Rules.contract (h : Rules s v) (a : contains s y (n+2)) (b : contains s (y+1) (n+1)) :
    rim v (y+1) (n+1) ≤ 2*(row v y (n+2)-ends v y (n+2)) := by
  rw [row_in,add_sub_cancel_right]
  exact h.expand a.inside b

lemma Rules.across (h : Rules s v) (a : contains s y (n+1)) (b : contains s (y+1) n)
    (c : contains s (y+2) (n+1)) (i : ℕ) (hi : i ≤ n+1) :
    v (y+2) (mid (n+1) i) ≤ v y (mid (n+1) i) := by
  rcases i with _|i
  · apply h.pass _ _ _ (a 0 (by omega)) (b 0 (by omega)) (c 0 (by omega))
    · exact (mid_pair n 0).1.ge
    linarith [(mid_pair n 0).1]
  apply h.pass _ _ _ (a _ hi) (b i (by omega)) (c _ hi)
  · linarith [(mid_pair n i).2]
  exact (mid_pair n i).2.le

lemma Rules.round (h : Rules s v) (a : contains s y (n+1)) (b : contains s (y+1) n)
    (c : contains s (y+2) (n+1)) : row v (y+2) (n+1) ≤ row v y (n+1) ∧
    ends v (y+2) (n+1) ≤ ends v y (n+1) := by
  have e := h.across a b c
  constructor
  · exact sum_le_sum fun i hi => e i (Nat.le_of_lt_succ (mem_range.mp hi))
  exact add_le_add (e _ (by omega)) (e _ le_rfl)

end BlockStack.Parabolic

namespace BlockStack.Parabolic

variable {N y i n k : ℕ} {a : Layout N} {v : ℕ → ℝ → ℝ}
variable {s : ℕ → ℝ → Prop}

/-- Paterson–Zwick's (n+2)-slab, with its lowest blocks at index y. -/
structure Band (s : ℕ → ℝ → Prop) (y n : ℕ) : Prop where
  wide : ∀ i ≤ n, contains s (y+2*i) (n+1)
  slim : ∀ i < n, contains s (y+2*i+1) n

noncomputable def work (v : ℕ → ℝ → ℝ) (y n : ℕ) : ℝ :=
  (∑ i ∈ range (n+1), row v (y+2*i) (n+1)) +
  (∑ i ∈ range n, row v (y+2*i+1) n)

namespace Band

lemma base (a : Band s y n) : contains s y (n+1) := by simpa using a.wide 0 (Nat.zero_le _)

lemma inner (a : Band s y (n+1)) : Band s (y+1) n := by
  constructor
  · intro j hj
    rw [show y+1+2*j=y+2*j+1 by omega]
    exact a.slim j (by omega)
  intro j hj
  rw [show y+1+2*j+1=y+2*(j+1) by omega]
  exact (a.wide (j+1) (by omega)).inside

lemma straight (a : Band s y n) (h : Rules s v) (i : ℕ) (hi : i ≤ n) :
    row v (y+2*i) (n+1) ≤ row v y (n+1) ∧
      ends v (y+2*i) (n+1) ≤ ends v y (n+1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e : y+2*(i+1) = y+2*i+2 := by omega
    rw [e]
    have up := a.wide (i+1) hi
    rw [e] at up
    have le := h.round (a.wide i (by omega)) (a.slim i (by omega)) up
    exact ⟨le.1.trans (ih (by omega)).1,le.2.trans (ih (by omega)).2⟩

lemma separate (v : ℕ → ℝ → ℝ) (y n : ℕ) :
    work v y (n+1) = row v y (n+2) + row v (y+2*(n+1)) (n+2) +
      work v (y+1) n + ∑ j ∈ range n, ends v (y+2*(j+1)) (n+2) := by
  have shift : (∑ i ∈ range n, row v (y+2*(i+1)) (n+2)) =
      (∑ i ∈ range n, row v (y+1+2*i+1) n) +
      (∑ i ∈ range n, ends v (y+2*(i+1)) (n+2)) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [row_in,show y+2*(i+1)=y+1+2*i+1 by omega]
  have same : (∑ i ∈ range (n+1), row v (y+2*i+1) (n+1)) =
      ∑ i ∈ range (n+1), row v (y+1+2*i) (n+1) := by
    apply sum_congr rfl
    intro i _
    rw [show y+2*i+1=y+1+2*i by omega]
  unfold work
  rw [sum_range_succ _ (n+1),sum_range_succ' _ n,shift,same]
  simp only [mul_zero,add_zero]
  ring

lemma bound (a : Band s y (n+1)) (h : Rules s v) :
    work v y (n+1) ≤ row v y (n+2) + row v (y+2*(n+1)) (n+2) +
      work v (y+1) n + n*ends v y (n+2) := by
  rw [separate]
  apply add_le_add le_rfl
  have u := sum_le_sum (s:=range n) (f:=fun i => ends v (y+2*(i+1)) (n+2))
    (g:=fun _ => ends v y (n+2))
    (fun i hi => (a.straight h (i+1) (by have := mem_range.mp hi; omega)).2)
  simpa using u

end Band
end BlockStack.Parabolic

namespace BlockStack.Parabolic

variable {N y i n k : ℕ} {a : Layout N} {v : ℕ → ℝ → ℝ}
variable {s : ℕ → ℝ → Prop}

namespace Band

lemma account {A T B E I O P W D f m : ℝ}
    (fp : 0 ≤ f) (mp : 0 ≤ m)
    (wide : T ≤ A) (ends : E ≤ B)
    (upper : 2*T-E ≤ 2*O) (lower : P ≤ 2*(A-B))
    (inside : I + 2*(m*f)*O ≤ ((m+1)*f+m)*P)
    (whole : W ≤ A+T+I+(m-1)*B)
    (eq : D = 2*A-B) :
    W + 2*((m+1)*f)*T ≤ ((m+2)*f+(m+1))*D := by
  rw [eq]
  linarith only [whole,inside,
    mul_le_mul_of_nonneg_left upper (show 0 ≤ m*f by positivity),
    mul_le_mul_of_nonneg_left lower (show 0 ≤ (m+1)*f+m by positivity),
    mul_le_mul_of_nonneg_left wide (show 0 ≤ 2*f+1 by positivity),
    mul_le_mul_of_nonneg_left ends (show 0 ≤ m*f by positivity)]

/-- A proof by virtual work of the slab inequality in Paterson and Zwick,
Overhang, Lemma 4.2 (arXiv:0710.2357). The coefficients here need only
bound aggregate speeds. No distribution of individual edge forces is used. -/
theorem slab (a : Band s y n) (h : Rules s v) (g : ℝ) (hg : 0 ≤ g) :
    work v y n + 2*g*row v (y+2*n) (n+1) ≤
      (((n:ℝ)+2)*g/(n+1)+(n+1))*rim v y (n+1) := by
  induction n generalizing y g with
  | zero =>
    simp [work,rim_two]
    linarith
  | succ n ih =>
    let f := g/((n:ℝ)+2)
    have fp : 0 ≤ f := by unfold f; positivity
    have e : ((n:ℝ)+1+1)*f = g := by unfold f; rw [show (n:ℝ)+1+1=n+2 by ring]; field_simp
    have inner := ih a.inner (((n:ℝ)+1)*f) (by positivity)
    rw [show y+1+2*n=y+2*n+1 by omega,
      show ((n:ℝ)+2)*(((n:ℝ)+1)*f)/(n+1) = ((n:ℝ)+1+1)*f by field_simp; ring] at inner
    have u := h.expand (a.slim n (by omega))
      (show contains s (y+2*n+1+1) (n+2) by
        rw [show y+2*n+1+1=y+2*(n+1) by omega]
        exact a.wide _ le_rfl)
    rw [show y+2*n+1+1=y+2*(n+1) by omega,rim] at u
    have l := h.contract a.base a.inner.base
    have ⟨le,ed⟩ := a.straight h _ le_rfl
    have act := account fp (show 0 ≤ (n:ℝ)+1 by positivity) le ed u l inner (W := work v y (n+1))
      (by simpa only [add_sub_cancel_right] using a.bound h)
      (show rim v y (n+2)=2*row v y (n+2)-ends v y (n+2) from rfl)
    rw [e] at act
    push_cast
    rw [show ((n:ℝ)+1+2)*g/(n+1+1)=((n:ℝ)+1+2)*f by unfold f; field_simp; ring]
    exact act

end Band
end BlockStack.Parabolic

namespace BlockStack.Parabolic

variable {N y i n k : ℕ} {a : Layout N} {v : ℕ → ℝ → ℝ}
variable {s : ℕ → ℝ → Prop}
variable {w : ℕ → ℕ} {d : ℕ}

/-- The index of a row is one less than the number of blocks in it.
The table supports index 0. The final row has number d² and width d+1. -/
structure Shape (w : ℕ → ℕ) (d : ℕ) : Prop where
  start : w 0 = 0
  wide : ∀ n < d, ∀ j ≤ n, w (n^2+1+2*j) = n+1
  slim : ∀ n < d, ∀ j < n, w (n^2+1+2*j+1) = n

lemma next_square (n : ℕ) : (n+1)^2 = n^2+1+2*n := by ring

lemma Shape.top (a : Shape w d) : w (d^2) = d := by
  cases d with
  | zero => exact a.start
  | succ n => rw [next_square]; exact a.wide n (by omega) n le_rfl

lemma Shape.previous (a : Shape w (d+1)) : Shape w d :=
  ⟨a.start,fun n h => a.wide n (by omega),fun n h => a.slim n (by omega)⟩

theorem design (d : ℕ) : ∃ w, Shape w d := by
  induction d with
  | zero => exact ⟨fun _ => 0,rfl,fun _ e => by omega,fun _ e => by omega⟩
  | succ d ih =>
    obtain ⟨w,h⟩ := ih
    refine ⟨fun y => if y ≤ d^2 then w y else d+(y-d^2)%2,?_,?_,?_⟩
    · simpa using h.start
    · intro n hn j hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hn) with lt|rfl
      · have lim := Nat.pow_le_pow_left (show n+1 ≤ d by omega) 2
        rw [next_square] at lim
        rw [if_pos (by omega),h.wide _ lt _ hj]
      rw [if_neg (by omega)]
      omega
    · intro n hn j hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hn) with lt|rfl
      · have lim := Nat.pow_le_pow_left (show n+1 ≤ d by omega) 2
        rw [next_square] at lim
        rw [if_pos (by omega),h.slim _ lt _ hj]
      rw [if_neg (by omega)]
      omega

lemma slab_add {R : Type} [AddCommMonoid R] (f : ℕ → R) (y n : ℕ) :
    (∑ j ∈ range (y+2*n+1), f j) = (∑ j ∈ range y, f j) +
      ((∑ i ∈ range (n+1), f (y+2*i)) + ∑ i ∈ range n, f (y+2*i+1)) := by
  induction n with
  | zero => simp [sum_range_succ]
  | succ n ih =>
    rw [show y+2*(n+1)+1=(y+2*n+1)+1+1 by omega,
      sum_range_succ _ (y+2*n+1+1),sum_range_succ _ (y+2*n+1),ih,
      sum_range_succ (fun i => f (y+2*i)) (n+1),
      sum_range_succ (fun i => f (y+2*i+1)) n,
      show y+2*(n+1)=y+2*n+1+1 by omega]
    ac_rfl

lemma pyramid_add {R : Type} [AddCommMonoid R] (f : ℕ → R) (d : ℕ) :
    (∑ j ∈ range ((d+1)^2+1), f j) = (∑ j ∈ range (d^2+1), f j) +
      ((∑ i ∈ range (d+1), f (d^2+1+2*i)) + ∑ i ∈ range d, f (d^2+1+2*i+1)) := by
  rw [next_square]
  exact slab_add _ _ _

end BlockStack.Parabolic

namespace BlockStack.Parabolic

variable {N y i n k : ℕ} {a : Layout N} {v : ℕ → ℝ → ℝ}
variable {s : ℕ → ℝ → Prop}
variable {w : ℕ → ℕ} {d : ℕ}

def count (w : ℕ → ℕ) (d : ℕ) := ∑ y ∈ range (d^2+1), (w y+1)

lemma Shape.count_formula (a : Shape w d) :
    3*count w d = 3 + d*(d+1)*(2*d+1) := by
  induction d with
  | zero => simp [count,a.start]
  | succ d ih =>
    specialize ih a.previous
    have e : count w (d+1) = count w d + ((d+1)*(d+2)+d*(d+1)) := by
      unfold count
      rw [pyramid_add]
      have one : (∑ i ∈ range (d+1), (w (d^2+1+2*i)+1)) = (d+1)*(d+2) := by
        apply Eq.trans (b := ∑ _ ∈ range (d+1), (d+2)) (sum_congr rfl ?_) (by simp)
        exact fun i hi => congrArg (· + 1) (a.wide d (by omega) i (Nat.le_of_lt_succ (mem_range.mp hi)))
      have two : (∑ i ∈ range d, (w (d^2+1+2*i+1)+1)) = d*(d+1) := by
        apply Eq.trans (b := ∑ _ ∈ range d, (d+1)) (sum_congr rfl ?_) (by simp)
        exact fun i hi => congrArg (· + 1) (a.slim d (by omega) i (mem_range.mp hi))
      rw [one,two]
    rw [e,mul_add,ih]
    ring

def filled (s : ℕ → ℝ → Prop) (w : ℕ → ℕ) (d : ℕ) : Prop :=
  ∀ y ≤ d^2, contains s y (w y)

lemma filled.previous (u : filled s w (d+1)) : filled s w d := by
  intro y hy
  exact u y (hy.trans (Nat.pow_le_pow_left (by omega) _))

lemma Shape.band (a : Shape w (d+1)) (u : filled s w (d+1)) : Band s (d^2+1) d := by
  constructor
  · intro j hj
    rw [← a.wide d (by omega) j hj]
    exact u _ (by rw [next_square]; omega)
  intro j hj
  have row := u (d^2+1+2*j+1) (by rw [next_square]; omega)
  rw [a.slim d (by omega) j hj] at row
  exact row

noncomputable def rise (w : ℕ → ℕ) (v : ℕ → ℝ → ℝ) (d : ℕ) :=
  ∑ y ∈ range (d^2+1), row v y (w y)

lemma Shape.rise_add (a : Shape w (d+1)) (v : ℕ → ℝ → ℝ) :
    rise w v (d+1) = rise w v d + work v (d^2+1) d := by
  unfold rise work
  rw [pyramid_add]
  apply congrArg (_ + ·)
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro i hi
    rw [a.wide d (by omega) i (Nat.le_of_lt_succ (mem_range.mp hi))]
  apply sum_congr rfl
  intro i hi
  rw [a.slim d (by omega) i (mem_range.mp hi)]

theorem Shape.support (a : Shape w d) (u : filled s w d)
    (h : Rules s v) (pin : v 0 0 ≤ 0) (g : ℝ) (hg : 0 ≤ g) :
    rise w v d + 2*g*row v (d^2) d ≤ 0 := by
  induction d generalizing g with
  | zero =>
    simp [rise,row,a.start,mid]
    exact add_nonpos pin (mul_nonpos_of_nonneg_of_nonpos (by positivity) pin)
  | succ d ih =>
    let f := ((d:ℝ)+2)*g/(d+1)+(d+1)
    have fp : 0 ≤ f := by unfold f; positivity
    have lower := ih a.previous u.previous f fp
    have slab := a.band u
    have cap : contains s (d^2) d := by
      simpa only [a.previous.top] using u.previous (d^2) le_rfl
    have upper := slab.slab h g hg
    have transfer := mul_le_mul_of_nonneg_left (h.expand cap slab.base) fp
    change work v (d^2+1) d + 2*g*row v (d^2+1+2*d) (d+1) ≤ f*rim v (d^2+1) (d+1) at upper
    rw [a.rise_add,next_square]
    linarith only [lower,upper,transfer]

end BlockStack.Parabolic

namespace BlockStack.Parabolic

variable {N y i n k : ℕ} {a : Layout N} {v : ℕ → ℝ → ℝ}
variable {s : ℕ → ℝ → Prop}
variable {w : ℕ → ℕ} {d : ℕ}

abbrev Tile (w : ℕ → ℕ) (d : ℕ) := Σ j : Fin (d^2+1), Fin (w j.val+1)

lemma tiles (w : ℕ → ℕ) (d : ℕ) : Fintype.card (Tile w d) = count w d := by
  simp only [Tile,Fintype.card_sigma,Fintype.card_fin,count]
  exact Fin.sum_univ_eq_sum_range (fun j => w j + 1) (d^2+1)

noncomputable def abscissa (i : Tile w d) := mid (w i.1.val) i.2.val

noncomputable def place (e : Fin N ≃ Tile w d) : Layout N where
  x i := abscissa (e i)
  level i := (e i).1.val+1
  f _ _ := 0
  p _ _ := 0

def sites (a : Layout N) (y : ℕ) (x : ℝ) : Prop :=
  ∃ i, a.level i = y+1 ∧ a.x i = x

variable (e : Fin N ≃ Tile w d)

lemma place.full (i : Fin N) : 0 < (place e).level i := Nat.succ_pos _

lemma place.filled : filled (sites (place e)) w d := by
  intro j hj l hl
  let i : Tile w d := ⟨⟨j,by omega⟩,⟨l,by dsimp; omega⟩⟩
  refine ⟨e.symm i,?_,?_⟩
  · change (e (e.symm i)).1.val+1=j+1
    rw [e.apply_symm_apply]
  change abscissa (e (e.symm i)) = _
  rw [e.apply_symm_apply]
  rfl

lemma place.sep (i j : Fin N) (ne : i ≠ j) (same : (place e).level i = (place e).level j) :
    1 ≤ |(place e).x i-(place e).x j| := by
  have neq : e i ≠ e j := fun eq => ne (e.injective eq)
  change (e i).1.val+1=(e j).1.val+1 at same
  change 1 ≤ |abscissa (e i) - abscissa (e j)|
  generalize e i = I, e j = J at neq same ⊢
  obtain ⟨b,r⟩ := I
  obtain ⟨c,s⟩ := J
  have eq : b = c := Fin.ext (Nat.succ.inj same)
  subst c
  have no : r.val ≠ s.val := fun h => neq (by rw [Fin.ext h])
  unfold abscissa mid
  dsimp only
  apply le_abs.mpr
  rcases lt_or_gt_of_ne no with a|a
  · right
    have q : (r.val:ℝ)+1 ≤ s.val := by exact_mod_cast a
    linarith
  left
  have q : (s.val:ℝ)+1 ≤ r.val := by exact_mod_cast a
  linarith

lemma place.base (shape : Shape w d) (i : Fin N) (hi : (place e).level i=1) :
    (place e).x i = 0 := by
  have u : (e i).1.val = 0 := Nat.succ.inj hi
  have wi : w (e i).1.val = 0 := by rw [u,shape.start]
  have z : (e i).2.val = 0 := by have := (e i).2.isLt; omega
  change mid (w (e i).1.val) (e i).2.val = 0
  simp [wi,z,mid]

lemma place.reach (shape : Shape w d) :
    ∃ i, (place e).x i = (d:ℝ)/2 := by
  obtain ⟨i,_,h⟩ := place.filled e (d^2) le_rfl (w (d^2)) le_rfl
  refine ⟨i,?_⟩
  rw [h,shape.top,mid]
  ring

end BlockStack.Parabolic

namespace BlockStack.Parabolic

variable {N y i n k : ℕ} {a : Layout N} {v : ℕ → ℝ → ℝ}
variable {s : ℕ → ℝ → Prop}
variable {w : ℕ → ℕ} {d : ℕ}

open Kinematics
variable {q : Motion N}

def records (a : Layout N) (q : Motion N) (v : ℕ → ℝ → ℝ) : Prop :=
  ∀ i y, a.level i = y+1 → v y (a.x i) = speed q i (a.x i)

lemma place.records (e : Fin N ≃ Tile w d) (q : Motion N) :
    ∃ v, records (place e) q v := by
  classical
  let a := place e
  refine ⟨fun y x => if h : sites a y x then speed q h.choose x else 0,?_⟩
  intro i y hi
  have p : sites a y (a.x i) := ⟨i,hi,rfl⟩
  change (if h : sites a y (a.x i) then speed q h.choose (a.x i) else 0) = _
  rw [dif_pos p]
  have same : p.choose = i := by
    by_contra ne
    have le : 1 ≤ |a.x p.choose-a.x i| :=
      place.sep e _ _ ne (p.choose_spec.1.trans hi.symm)
    rw [p.choose_spec.2,sub_self,abs_zero] at le
    linarith
  rw [same]

lemma records.at_site (h : records a q v) {x : ℝ} (p : sites a y x) :
    ∃ i, a.level i = y+1 ∧ a.x i = x ∧ v y x = speed q i x := by
  obtain ⟨i,l,rfl⟩ := p
  exact ⟨i,l,rfl,h i y l⟩

lemma records.rules (h : records a q v) (hv : compatible a q) : Rules (sites a) v := by
  have compare (i j : Fin N) (e : a.level i = a.level j+1) (p : ℝ)
      (lo : a.x i-1/2 ≤ p) (hi : p ≤ a.x i+1/2)
      (l : a.x j-1/2 ≤ p) (r : p ≤ a.x j+1/2) :
      speed q i p ≤ speed q j p :=
    sub_nonpos.mp (hv i j p ⟨e,⟨lo,hi⟩,l,r⟩)
  constructor
  · intro j x base left right
    obtain ⟨b,hb,eb,vb⟩ := h.at_site base
    obtain ⟨l,hl,el,vl⟩ := h.at_site left
    obtain ⟨r,hr,er,vr⟩ := h.at_site right
    have u := compare l b (by omega) (x-1/2) (by linarith) (by linarith) (by linarith) (by linarith)
    have z := compare r b (by omega) (x+1/2) (by linarith) (by linarith) (by linarith) (by linarith)
    rw [vl,vr,vb]
    apply (add_le_add u z).trans
    unfold speed
    exact le_of_eq (by ring)
  intro j x z base mid top l r
  obtain ⟨b,hb,eb,vb⟩ := h.at_site base
  obtain ⟨m,hm,em,_⟩ := h.at_site mid
  obtain ⟨t,ht,et,vt⟩ := h.at_site top
  rw [vb,vt]
  exact (compare t m (by omega) x (by linarith) (by linarith) (by linarith) (by linarith)).trans
    (compare m b (by omega) x (by linarith) (by linarith) (by linarith) (by linarith))

end BlockStack.Parabolic

namespace BlockStack.Parabolic

variable {N y i n k : ℕ} {a : Layout N} {v : ℕ → ℝ → ℝ}
variable {s : ℕ → ℝ → Prop}
variable {w : ℕ → ℕ} {d : ℕ}

open Kinematics
variable {q : Motion N}
variable (e : Fin N ≃ Tile w d)

lemma place.sum (h : Parabolic.records (place e) q v) : Kinematics.rise (place e) q = rise w v d := by
  let f (z : Tile w d) := v z.1.val (abscissa z)
  have f_eq (i : Fin N) : speed q i ((place e).x i) = f (e i) :=
    (h i (e i).1.val rfl).symm
  unfold Kinematics.rise
  simp_rw [f_eq]
  rw [Equiv.sum_comp e f,Fintype.sum_sigma]
  unfold rise
  rw [← Fin.sum_univ_eq_sum_range (fun j => row v j (w j))]
  apply sum_congr rfl
  intro j _
  exact Fin.sum_univ_eq_sum_range (fun i => v j.val (mid (w j.val) i)) _

lemma place.one (p : Shape w d) : ∃! i, (place e).level i=1 := by
  obtain ⟨i,hi,_⟩ := place.filled e 0 (Nat.zero_le _) 0 (Nat.zero_le _)
  refine ⟨i,hi,?_⟩
  intro j hj
  by_contra ne
  have u := place.sep e _ _ ne (hj.trans hi.symm)
  rw [place.base e p j hj,place.base e p i hi,sub_self,abs_zero] at u
  linarith

theorem place.balanced (p : Shape w d) :
    ∃ b : Layout N, b.x = (place e).x ∧ b.level = (place e).level ∧ b.Good := by
  apply (balanced_iff (place.full e) (place.sep e)).mpr
  constructor
  · intro j hj
    rw [place.base e p j hj]
    norm_num
  intro q h pin
  obtain ⟨v,hv⟩ := place.records e q
  have atZero : v 0 0 ≤ 0 := by
    obtain ⟨j,hj,_⟩ := place.one e p
    have low : speed q j (min ((place e).x j+1/2) 0) ≤ 0 := pin.2 j hj
    have site := hv j 0 hj
    rw [place.base e p j hj] at low site
    rw [site]
    simpa [min_eq_right (by norm_num : (0:ℝ) ≤ 0+1/2)] using low
  rw [place.sum e hv]
  simpa only [zero_mul,mul_zero,add_zero] using
    p.support (place.filled e) (hv.rules h) atZero 0 le_rfl

include e in
theorem place.win (p : Shape w d) (hN : 0 < N) : Wins hN ((d:ℝ)/2) := by
  obtain ⟨b,x,l,h⟩ := place.balanced e p
  obtain ⟨j,eq⟩ := place.reach e p
  have base : ∃! j, b.level j=1 := by rw [l]; exact place.one e p
  rw [← eq,← x]
  exact h.wins hN base (by rw [l]; exact place.full e j)

end BlockStack.Parabolic

namespace BlockStack

variable {N d : ℕ}

namespace Parabolic

def size (d : ℕ) := (3 + d*(d+1)*(2*d+1))/3

lemma size_eq (d : ℕ) : 3 * size d = 3 + d*(d+1)*(2*d+1) := by
  obtain ⟨w,h⟩ := design d
  unfold size
  have := h.count_formula
  omega

lemma positive (d : ℕ) : 0 < size d := by
  have := size_eq d
  omega

lemma win (d : ℕ) : Wins (positive d) ((d:ℝ)/2) := by
  obtain ⟨w,h⟩ := design d
  have eq : Fintype.card (Tile w d) = size d := by
    rw [tiles]
    have := h.count_formula
    have := size_eq d
    omega
  exact place.win (Fintype.equivFinOfCardEq eq).symm h (positive d)

theorem padded (hN : 0 < N) (le : size d ≤ N) :
    Wins hN ((d:ℝ)/2 + (credit N-credit (size d))) :=
  (win d).pad le

end Parabolic

/-- A single base suffices to attain at least half the top width of any
parabolic stack whose block count fits the budget. The construction is
that of Paterson and Zwick, Overhang, Section 4 (arXiv:0710.2357). -/
theorem parabolic (hN : 0 < N) (fits : 3 + d*(d+1)*(2*d+1) ≤ 3*N) :
    Wins hN ((d:ℝ)/2) := by
  have enough : Parabolic.size d ≤ N := by rw [← Parabolic.size_eq] at fits; omega
  exact (Parabolic.padded hN enough).mono
    (le_add_of_nonneg_right (sub_nonneg.mpr (credit_mono enough)))

theorem parabolic_reach (hN : 0 < N) (fits : 3 + d*(d+1)*(2*d+1) ≤ 3*N) :
    ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ ((d:ℝ)+1)/2 ≤ overhang hN t := by
  obtain ⟨t,h,b,e⟩ := parabolic hN fits
  exact ⟨t,h,b,by linarith⟩

end BlockStack

open Finset Real

namespace BlockStack

variable {N d : ℕ} {a : Layout N} {i : Fin N}

theorem Layout.Good.charge (h : a.Good) (full : ∀ i, 0 < a.level i) {b : ℝ} (hb : 0 ≤ b)
    (i : Fin N) : b*a.x i-(a.level i:ℝ)*b^2/8 ≤ log N := by
  have up : exp (b*a.x i-(a.level i:ℝ)*b^2/8) ≤ N :=
    (single_le_sum (f:=fun j => exp (b*a.x j-(a.level j:ℝ)*b^2/8))
      (fun j _ => (exp_pos _).le) (mem_univ i)).trans (Diffusion.sum h full hb)
  simpa only [log_exp] using log_le_log (exp_pos _) up

theorem Layout.Good.diffusion_height (h : a.Good) (full : ∀ i, 0 < a.level i)
    (hx : 0 ≤ a.x i) : 2*a.x i^2 ≤ (a.level i:ℝ)*log N := by
  have y : 0 < (a.level i:ℝ) := by exact_mod_cast full i
  have b := h.charge full (show 0 ≤ 4*a.x i/(a.level i:ℝ) by positivity) i
  have e : (4*a.x i/(a.level i:ℝ))*a.x i -
      (a.level i:ℝ)*(4*a.x i/(a.level i:ℝ))^2/8 = 2*a.x i^2/(a.level i:ℝ) := by
    field_simp
    ring
  rw [e] at b
  exact (div_le_iff₀ y).mp b |>.trans_eq (mul_comm _ _)

theorem Layout.Good.low_pyramid (h : a.Good) (full : ∀ i, 0 < a.level i) (hN : 0 < N)
    (fits : 3 + d*(d+1)*(2*d+1) ≤ 3*N)
    (height : 2*(a.level i:ℝ)*log N ≤ (d:ℝ)^2) :
    Wins hN (a.x i) := by
  apply (parabolic hN fits).mono
  by_contra! high
  have nonneg : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
  have hx : 0 ≤ a.x i := by linarith
  have up := h.diffusion_height full hx
  nlinarith only [up,height,mul_pos (by linarith : 0 < 2*a.x i-d) (by linarith : 0 < 2*a.x i+d)]

theorem charge_bound {s : Stack N} (h : IsBalanced s) {b : ℝ} (hb : 0 ≤ b) :
    (∑ i, exp (b*s.x i-(s.layer i:ℝ)*b^2/8)) ≤ N := by
  obtain ⟨a,ha,x,l⟩ := of_balanced h
  have full : ∀ i, 0 < a.level i := by rw [l]; exact fun i => (h.1.1 i).1
  simpa only [x,l] using Diffusion.sum ha full hb

/-- A comparison for all stacks up to an explicit height that grows
with N. The bound is needed only for a block attaining the maximum. -/
theorem parabolic_height (hN : 0 < N) {s : Stack N} (h : IsBalanced s)
    (far : ∀ j, s.x j ≤ s.x i)
    (fits : 3 + d*(d+1)*(2*d+1) ≤ 3*N)
    (height : 2*(s.layer i:ℝ)*log N ≤ (d:ℝ)^2) :
    ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ overhang hN s ≤ overhang hN t := by
  obtain ⟨a,ha,x,l⟩ := of_balanced h
  have full : ∀ i, 0 < a.level i := by rw [l]; exact fun i => (h.1.1 i).1
  rw [← l] at height
  obtain ⟨t,ht,bt,b⟩ := ha.low_pyramid full hN fits height
  rw [x] at b
  refine ⟨t,ht,bt,le_trans ?_ b⟩
  unfold overhang
  apply Finset.sup'_le
  exact fun j _ => add_le_add (far j) le_rfl

end BlockStack

namespace BlockStack

open Kinematics

variable {N : ℕ} {a : Layout N} {i : Fin N}

theorem Layout.Good.rock (h : a.Good) (fail : ¬ a.Portable) (z : ℝ) :
    let U := univ.filter (fun j => 1 < a.level j)
    ∃ c v : U → ℝ,
      (∀ j k : U, a.level j.1 = a.level k.1 + 1 →
        ∀ x ∈ Set.Icc (a.x j.1-1/2) (a.x j.1+1/2),
        x ∈ Set.Icc (a.x k.1-1/2) (a.x k.1+1/2) →
          c j+x*v j ≤ c k+x*v k) ∧
      (∀ j : U, a.level j.1 = 2 → c j+z*v j ≤ 0 ∧ c j+(z+1)*v j ≤ 0) ∧
      0 < ∑ j : U, (c j+a.x j.1*v j) := by
  let U := univ.filter (fun j => 1 < a.level j)
  let f := U.equivFin
  have bad : ¬ still (a.crown 1) (fun _ => z) (fun _ => z+1) :=
    fun e => fail (h.portable_iff.mpr ⟨z,e⟩)
  unfold still at bad
  push Not at bad
  obtain ⟨w,ok,pin,rise'⟩ := bad
  have X (j : U) : (a.crown 1).x (f j) = a.x j.1 := by
    simp [Layout.crown,Layout.tail,Layout.cut,f,U]
  have Y (j : U) : (a.crown 1).level (f j) = a.level j.1 - 1 := by
    simp [Layout.crown,Layout.tail,Layout.cut,f,U]
  refine ⟨fun j => offset w (f j),fun j => slope w (f j),?_,?_,?_⟩
  · intro j k e x l r
    have low : 1 < a.level k.1 := (mem_filter.mp k.property).2
    have ct : contact (a.crown 1) (f j) (f k) x := by
      unfold contact
      rw [X,X,Y,Y]
      exact ⟨by omega,l,r⟩
    exact sub_nonpos.mp (ok _ _ _ ct)
  · intro j hj
    have t : (a.crown 1).level (f j) = 1 := by rw [Y,hj]
    exact ⟨pin.1 _ t,pin.2 _ t⟩
  · apply lt_of_lt_of_eq rise'
    unfold rise
    symm
    apply Fintype.sum_equiv f
    intro j
    rw [X]
    rfl

end BlockStack

namespace BlockStack

/-- A fixed geometry that defeats all single-base competitors must admit
an upward motion for every position of the supporting unit interval. -/
theorem geometry_clause (N : ℕ) (hN : 0 < N) (s : Stack N) (i : Fin N) (hs : IsBalanced s) :
    let U := univ.filter (fun j => 1 < s.layer j)
    let C (n : ℕ) := ∑ k ∈ range n, (1/2:ℝ)/((k:ℝ)+1)
    (∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ s.x i + 1/2 ≤ overhang hN t) ∨
    ((∀ d m : ℕ, 3+d*(d+1)*(2*d+1) = 3*m → m ≤ N → (d:ℝ)/2 + (C N-C m) < s.x i) ∧
     2*(s.x i)^2 ≤ (s.layer i:ℝ)*Real.log N ∧
     (∀ b : ℝ, 0 ≤ b → (∑ j, Real.exp (b*s.x j-(s.layer j:ℝ)*b^2/8)) ≤ N) ∧
     ∀ z : ℝ, ∃ c v : U → ℝ,
      (∀ j k : U, s.layer j.1 = s.layer k.1 + 1 →
        ∀ x ∈ Set.Icc (s.x j.1-1/2) (s.x j.1+1/2),
        x ∈ Set.Icc (s.x k.1-1/2) (s.x k.1+1/2) →
          c j+x*v j ≤ c k+x*v k) ∧
      (∀ j : U, s.layer j.1 = 2 → c j+z*v j ≤ 0 ∧ c j+(z+1)*v j ≤ 0) ∧
      0 < ∑ j : U, (c j+s.x j.1*v j)) := by
  obtain ⟨a,h,x,l⟩ := of_balanced hs
  have full : ∀ j, 0 < a.level j := by rw [l]; exact fun j => (hs.1.1 j).1
  by_cases win : Wins hN (s.x i)
  · exact Or.inl win
  have high (d m : ℕ) (e : 3+d*(d+1)*(2*d+1) = 3*m) (le : m ≤ N) :
      (d:ℝ)/2 + (credit N-credit m) < s.x i := by
    have eq : Parabolic.size d = m := by rw [← Parabolic.size_eq] at e; omega
    subst m
    exact lt_of_not_ge (fun low => win ((Parabolic.padded hN le).mono low))
  have p := high 0 1 (by decide) hN
  have hx : 0 ≤ a.x i := by rw [x]; push_cast at p; linarith [credit_mono hN]
  have height := h.diffusion_height full hx
  rw [x,l] at height
  refine Or.inr ⟨high,height,fun _ hb => charge_bound hs hb,?_⟩
  have fail : ¬ a.Portable := by rw [← x] at win; exact fun t => win (h.rebalance hN (full i) t)
  have rock := h.rock fail
  rw [x,l] at rock
  exact rock

end BlockStack

theorem OMA.solution : OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H4_R1.H3 := by
  exact BlockStack.geometry_clause
