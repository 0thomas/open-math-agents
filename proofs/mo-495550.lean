import OMAStatements.S_mo_495550

open OMA.S_mo_495550
open Ordinal

namespace OMA.P_mo_495550

def oneTrace : Trace where
  count k := 1 - k
  before _ := False
  effective := (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id).to_comp
  decidableOrder := by
    letI : DecidablePred (fun _ : Code × Code => False) := fun _ => isFalse id
    exact (Computable.const false).computablePred

theorem args_nil {a : O} (s : Term oneTrace a) : s.args = [] := by
  apply List.eq_nil_of_length_eq_zero
  have h := s.symbol.isLt
  change s.symbol.val < 1 - s.args.length at h
  omega

theorem one_subsingleton (a : O) : Subsingleton (Term oneTrace a) := by
  constructor
  intro s t
  have hs := args_nil s
  have ht := args_nil t
  obtain ⟨xs, hx, bx, i⟩ := s
  obtain ⟨ys, hy, bys, j⟩ := t
  change xs = [] at hs
  change ys = [] at ht
  subst xs
  subst ys
  have hij : i = j := @Subsingleton.elim (Fin 1) inferInstance i j
  cases hij
  rfl

def oneDilator : Dilator where
  toTrace := oneTrace
  wo a := by
    letI := one_subsingleton a
    change IsWellOrder (Term oneTrace a) emptyRelation
    infer_instance
  mono _ _ _ _ _ h := h

theorem common_accum {R : Op} {a : O} (ha : a ∈ common R) : accum adm a := by
  let s : Expr oneDilator := ⟨[], by simp, by simp, ⟨0, by decide⟩⟩
  have hf : fits s omega0 := by simp [fits, s]
  have h := (show a ∈ S oneDilator R from ha oneDilator).2 s hf
  unfold stages at h
  rw [WellFounded.fix_eq] at h
  exact h.2.1 (by rintro ⟨t, ht⟩; exact ht)

end OMA.P_mo_495550

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495550.main) := by
  intro h
  obtain ⟨a, ha, hc⟩ := h.2.2 1 (by decide)
  have hoa : omega0 < a := ha.1.1
  obtain ⟨b, hba, hob, hb⟩ := (OMA.P_mo_495550.common_accum hc.1).2 omega0 hoa
  change b = omega0 ∨ (omega0 < b ∧ reflects 2 Set.univ b) at hb
  rcases hb with he | hb
  · exact (ne_of_gt hob) he
  · exact (not_le_of_gt hba) (ha.2 hb)
