import OMAStatements.S_mo_154342
import Mathlib

open OMA.S_mo_154342

def sqB154 : Fin 6 → Fin 6 → Fin 6 := fun x y =>
  ![![1, 0, 5, 4, 2, 3], ![0, 5, 1, 3, 4, 2], ![4, 1, 3, 2, 5, 0], ![5, 2, 0, 1, 3, 4],
    ![2, 3, 4, 5, 0, 1], ![3, 4, 2, 0, 1, 5]] x y

def sqC154 : Fin 6 → Fin 6 → Fin 6 := fun x y =>
  ![![5, 2, 1, 3, 4, 0], ![1, 3, 0, 5, 2, 4], ![3, 1, 4, 2, 0, 5], ![2, 4, 5, 0, 3, 1],
    ![0, 5, 2, 4, 1, 3], ![4, 0, 3, 1, 5, 2]] x y

def sqA154 : Fin 6 → Fin 6 → Fin 6 := fun x y => sqB154 (sqC154 y y) x

def modelQ154 : ℕ → Op (Fin 6) := fun i => if i = 0 then sqA154 else if i = 1 then sqB154 else sqC154

theorem latA154 : Latin sqA154 := by unfold Latin; decide +kernel
theorem latB154 : Latin sqB154 := by unfold Latin; decide +kernel
theorem latC154 : Latin sqC154 := by unfold Latin; decide +kernel

/-- Two rows differ by an involution of the columns. -/
def RowInv154 {S : Type} (q : Op S) : Prop :=
  ∃ x x', x ≠ x' ∧ ∀ y y', q x y = q x' y' → q x y' = q x' y

theorem rowInv_of_iso154 {S : Type} (q r : Op S) (h : Isotopic q r) (hq : RowInv154 q) :
    RowInv154 r := by
  obtain ⟨a, b, c, h⟩ := h
  obtain ⟨x, x', hne, hx⟩ := hq
  refine ⟨a x, a x', fun e => hne (a.injective e), fun y y' hy => ?_⟩
  have h1 := h x (b.symm y)
  have h2 := h x' (b.symm y')
  have h3 := h x (b.symm y')
  have h4 := h x' (b.symm y)
  simp only [Equiv.apply_symm_apply] at h1 h2 h3 h4
  exact h3.symm.trans ((congrArg c (hx _ _ (c.injective (h1.trans (hy.trans h2.symm))))).trans h4)

theorem rowInvA154 : RowInv154 sqA154 := ⟨1, 3, by decide, by decide +kernel⟩

theorem not_rowInvB154 : ¬ RowInv154 sqB154 := by unfold RowInv154; decide +kernel

theorem iso_of_groupIso154 {S : Type} (q : ℕ → Op S) (hS : Nonempty S) (hL : ∀ i, Latin (q i))
    (heq : ∀ x y, q 0 x y = q 1 (q 2 y y) x) (hG : GroupIsotope (q 1)) :
    Isotopic (q 0) (q 1) := by
  obtain ⟨g, a, b, c, h⟩ := hG
  obtain ⟨x0⟩ := hS
  letI := g
  obtain ⟨e0, he0⟩ : ∃ e : S ≃ S, ∀ y, e y = q 0 x0 y :=
    ⟨Equiv.ofBijective _ ((hL 0).1 x0), fun _ => rfl⟩
  obtain ⟨e1, he1⟩ : ∃ e : S ≃ S, ∀ u, e u = q 1 u x0 :=
    ⟨Equiv.ofBijective _ ((hL 1).2 x0), fun _ => rfl⟩
  have hd : ∀ y, q 2 y y = e1.symm (e0 y) := by
    intro y
    rw [Equiv.eq_symm_apply, he1, he0]
    exact (heq x0 y).symm
  refine ⟨(b.trans (Equiv.inv S)).trans a.symm,
    (((e0.trans e1.symm).trans a).trans (Equiv.inv S)).trans b.symm,
    (c.trans (Equiv.inv S)).trans c.symm, fun x y => ?_⟩
  have key : c (q 0 x y) = g.mul (a (q 2 y y)) (b x) := by rw [heq]; exact h _ _
  apply c.injective
  rw [h]
  simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.apply_symm_apply, key, ← hd]
  exact mul_inv_rev _ _

theorem OMA.solution : type_of% @OMA.S_mo_154342.main := by
  refine ⟨[Constraint.eqn (Term.app 0 (Term.var 0) (Term.var 1))
      (Term.app 1 (Term.app 2 (Term.var 1) (Term.var 1)) (Term.var 0)),
    Constraint.neIso 0 1], ?_, ⟨Fin 6, modelQ154, ?_⟩, ?_⟩
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · refine And.intro ?_ (And.intro ?_ ?_)
      · decide
      · decide
      · decide
    · exact And.intro (by decide) trivial
  · refine And.intro ⟨0⟩ (And.intro ?_ ?_)
    · intro i
      unfold modelQ154
      split_ifs
      exacts [latA154, latB154, latC154]
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · intro v
        rfl
      · intro hiso
        exact not_rowInvB154 (rowInv_of_iso154 _ _ hiso rowInvA154)
  · intro S q hM
    obtain ⟨hS, hL, hC⟩ := hM
    refine ⟨Constraint.neIso 0 1, by simp, 1, by simp [Constraint.ops], fun hG => ?_⟩
    have h1 : ∀ v : ℕ → S, q 0 (v 0) (v 1) = q 1 (q 2 (v 1) (v 1)) (v 0) :=
      hC (Constraint.eqn (Term.app 0 (Term.var 0) (Term.var 1))
        (Term.app 1 (Term.app 2 (Term.var 1) (Term.var 1)) (Term.var 0))) (by simp)
    have h2 : ¬ Isotopic (q 0) (q 1) := hC (Constraint.neIso 0 1) (by simp)
    exact h2 (iso_of_groupIso154 q hS hL (fun x y => by
      have := h1 (fun i => if i = 0 then x else y)
      simpa using this) hG)
