import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R3

/-!
For each k, the group structures on Fin (2 ^ k) represent every isomorphism
class of groups of order 2 ^ k. There are only finitely many such structures.
-/

open CategoryTheory

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R3.H1 := by
  intro k
  let n := 2 ^ k
  -- A group structure on a fixed finite carrier is determined by its multiplication table.
  let table : Group (Fin n) → Fin n → Fin n → Fin n := fun g => g.mul
  have : Finite (Group (Fin n)) :=
    Finite.of_injective table (fun _ _ h => Group.ext h)
  let model : Group (Fin n) → FiniteGrp.{0} := fun g => @FiniteGrp.of (Fin n) g _
  have hfin := Set.finite_range (fun g => Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (model g))
  apply hfin.subset
  rintro _ ⟨G, hG, rfl⟩
  -- Transport the group law along a numbering of the elements of G.
  let e : Fin n ≃ G := (Finite.equivFinOfCardEq (α := G) hG).symm
  refine ⟨e.group, Quotient.sound ?_⟩
  exact ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp) (X := model e.group) (Y := G)
    (MulEquiv.toGrpIso (X := (model e.group).toGrp) (Y := G.toGrp) e.mulEquiv)⟩
