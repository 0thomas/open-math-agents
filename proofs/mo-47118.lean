import OMAStatements.S_mo_47118
import Mathlib

/-- The trivial bundle of groups Z/2 over the real line. -/
def OMA.exG : OMA.S_mo_47118.TopGroupoid ℝ (ℝ × Bool) where
  src p := p.1
  tgt p := p.1
  ident x := (x, false)
  comp g f := (g.1, xor g.2 f.2)
  inv f := f
  src_ident _ := rfl
  tgt_ident _ := rfl
  src_comp _ _ h := h
  tgt_comp _ _ _ := rfl
  ident_comp f := Prod.ext rfl (by simp)
  comp_ident f := Prod.ext rfl (by simp)
  assoc h g f _ _ := Prod.ext rfl (by simp)
  src_inv _ := rfl
  tgt_inv _ := rfl
  inv_comp f := Prod.ext rfl (by simp)
  comp_inv f := Prod.ext rfl (by simp)
  continuous_src := continuous_fst
  continuous_tgt := continuous_fst
  continuous_ident := by fun_prop
  continuous_inv := continuous_id
  continuousOn_comp := by
    apply Continuous.continuousOn
    refine Continuous.prodMk (by fun_prop) ?_
    exact (continuous_of_discreteTopology (f := fun q : Bool × Bool => xor q.1 q.2)).comp
      (by fun_prop : Continuous fun p : (ℝ × Bool) × (ℝ × Bool) => (p.1.2, p.2.2))

/-- Trivial isotropy away from the origin, full isotropy at the origin. -/
def OMA.exN : OMA.S_mo_47118.TDNormalSubgroupoid OMA.exG where
  carrier := {p | p.2 = false ∨ p.1 = 0}
  ident_mem _ := Or.inl rfl
  comp_mem m n hm hn h := by
    rcases hm with hm | hm
    · rcases hn with hn | hn
      · left
        show xor m.2 n.2 = false
        rw [hm, hn]
        rfl
      · right
        show m.1 = 0
        exact Eq.trans h hn
    · right
      exact hm
  inv_mem _ hn := hn
  totallyDisconnected _ _ := rfl
  normal g n hn h := by
    rcases hn with hn | hn
    · left
      show xor (xor g.2 n.2) g.2 = false
      rw [hn]
      simp
    · right
      show g.1 = 0
      exact Eq.trans h.symm hn

theorem OMA.exInv (a b : ℝ × Bool)
    (h : OMA.S_mo_47118.cosetRel OMA.exG OMA.exN a b) :
    (a.2 = true ∧ a.1 ≠ 0) = (b.2 = true ∧ b.1 ≠ 0) := by
  obtain ⟨n, hn, htn, rfl⟩ := h
  apply propext
  show (a.2 = true ∧ a.1 ≠ 0) ↔ (xor a.2 n.2 = true ∧ a.1 ≠ 0)
  rcases hn with hn | hn
  · rw [hn]
    simp
  · have h0 : a.1 = 0 := Eq.trans htn.symm hn
    simp [h0]

theorem OMA.solution : type_of% @OMA.S_mo_47118.main := by
  refine ⟨ℝ, ℝ × Bool, inferInstance, inferInstance, OMA.exG, OMA.exN, ?_⟩
  intro hopen
  have hU : IsOpen {p : ℝ × Bool | p.2 = false} :=
    (isOpen_discrete ({false} : Set Bool)).preimage continuous_snd
  have h1 := hopen _ hU
  have h2 := h1.preimage continuous_quot_mk
  have h3 := h2.preimage (by fun_prop : Continuous fun x : ℝ => (x, true))
  have h4 : (fun x : ℝ => (x, true)) ⁻¹'
      (Quot.mk (OMA.S_mo_47118.cosetRel OMA.exG OMA.exN) ⁻¹'
        (Quot.mk (OMA.S_mo_47118.cosetRel OMA.exG OMA.exN) ''
          {p : ℝ × Bool | p.2 = false})) = {0} := by
    ext x
    constructor
    · rintro ⟨u, hu, hq⟩
      change x = 0
      by_contra hx
      have key : (u.2 = true ∧ u.1 ≠ 0) = (true = true ∧ x ≠ 0) :=
        congrArg (Quot.lift (fun p : ℝ × Bool => (p.2 = true ∧ p.1 ≠ 0)) OMA.exInv) hq
      have hu' : u.2 = true ∧ u.1 ≠ 0 := key.mpr ⟨rfl, hx⟩
      have hu2 : u.2 = false := hu
      exact Bool.false_ne_true (hu2.symm.trans hu'.1)
    · intro hx
      have hx0 : x = 0 := hx
      subst hx0
      exact ⟨(0, false), rfl, Quot.sound ⟨(0, true), Or.inr rfl, rfl, rfl⟩⟩
  rw [h4] at h3
  exact not_isOpen_singleton (0 : ℝ) h3
