import OMAStatements.S_mo_239190
import Mathlib

open OMA.S_mo_239190 OMA.S_mo_239190.GroupoidData

theorem OMA.solution : type_of% @OMA.S_mo_239190.main := by
  refine ⟨?_, ?_⟩
  · letI t : TopologicalSpace ℤˣ := ⊥
    haveI hd : DiscreteTopology ℤˣ := ⟨rfl⟩
    refine ⟨ℤˣ, ℤˣ, ℤˣ, t, t, inferInstance, Monoid.toOppositeMulAction,
      Monoid.toOppositeMulAction, ⟨id, id, id, fun a _ => a, id⟩, ⟨⟨1, -1, by decide⟩⟩,
      ?_, inferInstance, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
    · unfold IsEtaleGroupoid IsGroupoid
      refine ⟨⟨fun _ => rfl, fun _ => rfl, fun a b h => ⟨rfl, h⟩, fun _ _ _ _ _ => rfl,
        fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl⟩,
        continuous_id, continuous_id, continuous_id, Topology.IsEmbedding.id,
        continuous_fst.continuousOn, Topology.IsOpenEmbedding.id.isLocalHomeomorph⟩
    · intro a _
      rfl
    · intro g x h
      have h' : x * g = x := h
      simpa using h'
    · intro g
      refine ⟨continuous_of_discreteTopology, continuous_of_discreteTopology, fun _ => rfl,
        fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
    · rintro ⟨a, g⟩ h
      have h' : a = a * g := h
      have hg : g = 1 := by simpa using h'.symm
      subst hg
      rfl
    · intro F _ _ x hx
      apply subset_closure
      refine ⟨hx, ?_⟩
      rintro ⟨a, g⟩ h1 h2
      have h1' : a = x := h1
      have h2' : a * g = x := h2
      subst h1'
      have hg : g = 1 := by simpa using h2'
      subst hg
      rfl
  · intro X A G _ _ _ _ _ 𝒢 _ _ hP _ _
    constructor
    · intro hSP g hg γ hγ
      have h := hSP (γ, g) hγ
      exact hg (congrArg Prod.snd h)
    · rintro h ⟨γ, g⟩ hp
      by_cases hg : g = 1
      · subst hg
        have hp' : 𝒢.r γ = MulOpposite.op (1 : G) • 𝒢.s γ := hp
        rw [MulOpposite.op_one, one_smul] at hp'
        have h3 := hP γ hp'
        show (γ, (1 : G)) = (𝒢.unit (𝒢.r γ), 1)
        rw [← h3]
      · exact absurd hp (h g hg γ)
