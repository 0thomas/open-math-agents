import OMAStatements.S_mo_389030
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_389030.main := by
  refine ⟨?_, ?_⟩
  · intro X Y _ _ n m φ ψ hφ hψ f hf
    constructor
    · rintro ⟨F, hF, h⟩
      refine ⟨F, ?_, ?_, ?_⟩
      · intro x t ht
        rw [← (h x t ht).2]
        exact (ψ (F x)).map_source (h x t ht).1
      · intro x
        exact (h x x (hφ x)).2
      · intro x y t hx hy
        rw [← (h x t hx).2, ← (h y t hy).2, (ψ (F x)).left_inv (h x t hx).1,
          (ψ (F y)).left_inv (h y t hy).1]
    · rintro ⟨c, h1, h2, h3⟩
      have hEq : ∀ x t, t ∈ (φ x).source → c t = (ψ (c x)).symm (f x (φ x t)) := by
        intro x t ht
        rw [h3 x t t ht (hφ t), ← h2 t, (ψ (c t)).left_inv (hψ (c t))]
      refine ⟨c, ?_, ?_⟩
      · refine continuous_iff_continuousAt.2 (fun x => ?_)
        have hc : ContinuousOn (fun t => (ψ (c x)).symm (f x (φ x t))) (φ x).source :=
          (ψ (c x)).continuousOn_symm.comp ((hf x).comp (φ x).continuousOn (φ x).mapsTo)
            (fun t ht => h1 x t ht)
        exact (hc.congr (fun t ht => hEq x t ht)).continuousAt
          ((φ x).open_source.mem_nhds (hφ x))
      · intro x t ht
        rw [hEq x t ht]
        exact ⟨(ψ (c x)).map_target (h1 x t ht), (ψ (c x)).right_inv (h1 x t ht)⟩
  · refine ⟨fun x _ => x, fun x => contDiff_const, ?_⟩
    rintro ⟨F, hF⟩
    have h01 : (0 : Fin 1 → ℝ) = 1 := (hF 0 0).symm.trans (hF 1 0)
    have h := congrFun h01 0
    simp at h
