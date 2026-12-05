import OMAStatements.S_mo_124261
import Mathlib

open OMA.S_mo_124261

namespace OMA

lemma factor_one {n r : ℕ} (R : Fin r → Word n) (p : Factor n r) :
    PresentedGroup.mk (rels R) (factor R p) = 1 := by
  have h : PresentedGroup.mk (rels R) (FreeGroup.mk (R p.2.1)) = 1 :=
    PresentedGroup.one_of_mem ⟨p.2.1, rfl⟩
  unfold factor
  rw [map_mul, map_mul, map_inv]
  split_ifs
  · rw [h, mul_one, mul_inv_cancel]
  · rw [map_inv, h, inv_one, mul_one, mul_inv_cancel]

lemma cert_one {n r : ℕ} (R : Fin r → Word n) (cert : List (Factor n r)) :
    PresentedGroup.mk (rels R) (cert.map (factor R)).prod = 1 := by
  induction cert with
  | nil => simp
  | cons p l ih => simp [List.prod_cons, map_mul, factor_one, ih]

lemma inv_cert {n r : ℕ} (R : Fin r → Word n) (cert : List (Factor n r)) :
    ∃ c' : List (Factor n r), ((cert.map (factor R)).prod)⁻¹ = (c'.map (factor R)).prod := by
  induction cert with
  | nil => exact ⟨[], by simp⟩
  | cons p l ih =>
    obtain ⟨c', hc⟩ := ih
    obtain ⟨w, j, b⟩ := p
    refine ⟨c' ++ [(w, j, !b)], ?_⟩
    simp only [List.map_cons, List.prod_cons, mul_inv_rev, hc, List.map_append, List.prod_append,
      List.map_nil, List.prod_nil, mul_one]
    congr 1
    cases b <;> simp [factor, mul_assoc]

lemma mem_cert {n r : ℕ} (R : Fin r → Word n) (g : FreeGroup (Fin n))
    (hg : g ∈ Subgroup.closure (Group.conjugatesOfSet (rels R))) :
    ∃ cert : List (Factor n r), g = (cert.map (factor R)).prod := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rw [Group.mem_conjugatesOfSet_iff] at hx
    obtain ⟨a, ⟨j, rfl⟩, hc⟩ := hx
    rw [isConj_iff] at hc
    obtain ⟨c, rfl⟩ := hc
    obtain ⟨w, rfl⟩ : ∃ w : Word n, FreeGroup.mk w = c := Quot.exists_rep c
    exact ⟨[(w, j, true)], by simp [factor]⟩
  | one => exact ⟨[], by simp⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨c1, rfl⟩ := ihx
    obtain ⟨c2, rfl⟩ := ihy
    exact ⟨c1 ++ c2, by simp⟩
  | inv x hx ih =>
    obtain ⟨c1, rfl⟩ := ih
    exact inv_cert R c1

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_124261.main := by
  intro n r R forward φ hφ i
  have hcomp : ∀ g : FreeGroup (Fin n), φ (PresentedGroup.mk (rels R) g) =
      PresentedGroup.mk (rels R) (FreeGroup.lift (fun j => FreeGroup.mk (forward j)) g) := by
    intro g
    have h : (φ.toMonoidHom.comp (PresentedGroup.mk (rels R))) =
        (PresentedGroup.mk (rels R)).comp
          (FreeGroup.lift (fun j => FreeGroup.mk (forward j))) := by
      ext j
      change φ (PresentedGroup.mk (rels R) (FreeGroup.of j)) = PresentedGroup.mk (rels R)
        (FreeGroup.lift (fun j => FreeGroup.mk (forward j)) (FreeGroup.of j))
      rw [FreeGroup.lift_apply_of]
      exact hφ j
    exact DFunLike.congr_fun h g
  constructor
  · obtain ⟨g, hg⟩ := PresentedGroup.mk_surjective (rels R) (φ.symm (PresentedGroup.of i))
    obtain ⟨w, rfl⟩ : ∃ w : Word n, FreeGroup.mk w = g := Quot.exists_rep g
    have hmem : FreeGroup.lift (fun j => FreeGroup.mk (forward j)) (FreeGroup.mk w) *
        (FreeGroup.of i)⁻¹ ∈ Subgroup.normalClosure (rels R) := by
      rw [← PresentedGroup.mk_eq_one_iff, map_mul, map_inv, ← hcomp, hg, MulEquiv.apply_symm_apply]
      exact mul_inv_cancel _
    obtain ⟨cert, hc⟩ := OMA.mem_cert R _ hmem
    refine ⟨Encodable.encode (w, cert), ?_⟩
    unfold candidate
    rw [Encodable.encodek]
    dsimp only
    rw [if_pos hc]
    rfl
  · intro k w h
    unfold candidate at h
    split at h
    · simp at h
    · rename_i w' cert heq
      split at h
      · rename_i hc
        have hw : w' = w := by simpa using h
        subst hw
        have h1 := congrArg (PresentedGroup.mk (rels R)) hc
        rw [OMA.cert_one, map_mul, map_inv, ← hcomp, mul_inv_eq_one] at h1
        rw [MulEquiv.eq_symm_apply]
        exact h1
      · simp at h
