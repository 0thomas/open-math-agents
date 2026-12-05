import OMAStatements.S_mo_379594
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_379594.main := by
  classical
  refine ⟨ℝ, {S | Sᶜ.OrdConnected}, ?_, ?_, ?_⟩
  · intro S hS
    show (⋃₀ S)ᶜ.OrdConnected
    rw [Set.compl_sUnion]
    refine Set.ordConnected_sInter ?_
    rintro _ ⟨s, hs, rfl⟩
    exact hS hs
  · obtain ⟨cov, hcov⟩ : ∃ cov : ℝ × ℝ → Set (Set ℝ), ∀ p, cov p =
        {S | ∃ ε > 0, S = (Set.Ioo ((p.1 + p.2) / 2) ((p.1 + p.2) / 2 + ε))ᶜ} := ⟨_, fun _ => rfl⟩
    have hex : ∀ (p : ℝ × ℝ) (W : Set (Set ℝ)), p.1 < p.2 → W ⊆ cov p → W.Finite →
        ∃ q : ℝ × ℝ, q.1 < q.2 ∧ p.1 ≤ q.1 ∧ q.2 ≤ p.2 ∧
          ∀ S ∈ W, ∀ x ∈ Set.Icc q.1 q.2, x ∉ S := by
      intro p W hlt hW hfin
      obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (p.1 + p.2) / 2 := ⟨_, rfl⟩
      have hmem : (⋂ S ∈ W, Sᶜ) ∈ nhdsWithin m (Set.Ioi m) := by
        refine (Filter.biInter_mem hfin).2 fun S hS => ?_
        have hS' := hW hS
        rw [hcov] at hS'
        obtain ⟨ε, hε, rfl⟩ := hS'
        rw [compl_compl, ← hm]
        exact Ioo_mem_nhdsGT (by linarith)
      obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hmem
      have hu' : m < u := hu
      obtain ⟨v, hv⟩ : ∃ v : ℝ, v = min u p.2 := ⟨_, rfl⟩
      have hmv : m < v := by rw [hv]; exact lt_min hu' (by linarith)
      have hvu : v ≤ u := by rw [hv]; exact min_le_left _ _
      have hvp : v ≤ p.2 := by rw [hv]; exact min_le_right _ _
      refine ⟨((2 * m + v) / 3, (m + 2 * v) / 3), ?_, ?_, ?_, ?_⟩
      · show (2 * m + v) / 3 < (m + 2 * v) / 3
        linarith
      · show p.1 ≤ (2 * m + v) / 3
        linarith
      · show (m + 2 * v) / 3 ≤ p.2
        linarith
      · intro S hS x hx
        have hx1 : (2 * m + v) / 3 ≤ x := hx.1
        have hx2 : x ≤ (m + 2 * v) / 3 := hx.2
        have hxI : x ∈ Set.Ioo m u := ⟨by linarith, by linarith⟩
        have h3 := hsub hxI
        simp only [Set.mem_iInter] at h3
        exact h3 S hS
    have hstepex : ∀ (p : ℝ × ℝ) (W : Set (Set ℝ)), ∃ q : ℝ × ℝ,
        p.1 < p.2 → W ⊆ cov p → W.Finite →
        (q.1 < q.2 ∧ p.1 ≤ q.1 ∧ q.2 ≤ p.2 ∧ ∀ S ∈ W, ∀ x ∈ Set.Icc q.1 q.2, x ∉ S) := by
      intro p W
      by_cases h : p.1 < p.2 ∧ W ⊆ cov p ∧ W.Finite
      · obtain ⟨q, hq⟩ := hex p W h.1 h.2.1 h.2.2
        exact ⟨q, fun _ _ _ => hq⟩
      · exact ⟨p, fun a b c => absurd ⟨a, b, c⟩ h⟩
    choose step hstep using hstepex
    obtain ⟨st, hst0, hst1⟩ : ∃ st : List (Set (Set ℝ)) → ℝ × ℝ, st [] = (0, 1) ∧
        ∀ l W, st (l ++ [W]) = step (st l) W :=
      ⟨fun l => l.foldl step (0, 1), rfl, fun l W => by simp [List.foldl_append]⟩
    refine ⟨fun l => cov (st l), ?_, ?_⟩
    · intro l
      obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ((st l).1 + (st l).2) / 2 := ⟨_, rfl⟩
      constructor
      · intro S hS
        have hS2 : S ∈ cov (st l) := hS
        rw [hcov] at hS2
        obtain ⟨ε, hε, rfl⟩ := hS2
        show ((Set.Ioo _ _)ᶜ)ᶜ.OrdConnected
        rw [compl_compl]
        exact Set.ordConnected_Ioo
      · rw [Set.eq_univ_iff_forall]
        intro x
        show x ∈ ⋃₀ cov (st l)
        rw [hcov, ← hm]
        by_cases hx : x ≤ m
        · exact ⟨(Set.Ioo m (m + 1))ᶜ, ⟨1, one_pos, rfl⟩, fun h => absurd h.1 (not_lt.2 hx)⟩
        · rw [not_le] at hx
          refine ⟨(Set.Ioo m (m + (x - m)))ᶜ, ⟨x - m, sub_pos.2 hx, rfl⟩, fun h => ?_⟩
          have := h.2
          linarith
    · intro V hV
      obtain ⟨p, hp⟩ : ∃ p : ℕ → ℝ × ℝ, ∀ n, p n = st ((List.range n).map V) := ⟨_, fun _ => rfl⟩
      have hp0 : p 0 = (0, 1) := by rw [hp]; simpa using hst0
      have hps : ∀ n, p (n + 1) = step (p n) (V n) := by
        intro n
        rw [hp, hp, List.range_succ, List.map_append, List.map_singleton, hst1]
      have hVn : ∀ n, V n ⊆ cov (p n) ∧ (V n).Finite := by
        intro n
        rw [hp]
        exact hV n
      have hlt : ∀ n, (p n).1 < (p n).2 := by
        intro n
        induction n with
        | zero => rw [hp0]; norm_num
        | succ k ih =>
          rw [hps]
          exact (hstep (p k) (V k) ih (hVn k).1 (hVn k).2).1
      have hspec : ∀ n, (p n).1 ≤ (p (n + 1)).1 ∧ (p (n + 1)).2 ≤ (p n).2 ∧
          ∀ S ∈ V n, ∀ x ∈ Set.Icc (p (n + 1)).1 (p (n + 1)).2, x ∉ S := by
        intro n
        rw [hps]
        exact (hstep (p n) (V n) (hlt n) (hVn n).1 (hVn n).2).2
      obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        (fun n => Set.Icc (p n).1 (p n).2)
        (fun n => Set.Icc_subset_Icc (hspec n).1 (hspec n).2.1)
        (fun n => Set.nonempty_Icc.2 (hlt n).le) isCompact_Icc (fun n => isClosed_Icc)
      intro hcover
      have hxu : x ∈ ⋃₀ ⋃ n, V n := by rw [hcover]; trivial
      obtain ⟨S, hS, hxS⟩ := hxu
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hS
      exact (hspec n).2.2 S hn x (Set.mem_iInter.1 hx (n + 1)) hxS
  · intro U hU
    obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
    have hS : ∀ n, ∃ S ∈ U (n + 1), ((q n : ℚ) : ℝ) ∈ S := by
      intro n
      have : ((q n : ℚ) : ℝ) ∈ ⋃₀ U (n + 1) := by rw [(hU (n + 1)).2]; trivial
      exact this
    choose S hSU hSq using hS
    have hsub : ∀ x y : ℝ, x < y → (∀ n, x ∉ S n) → (∀ n, y ∉ S n) → False := by
      intro x y hlt hx hy
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
      obtain ⟨n, rfl⟩ := hq r
      have hc : (S n)ᶜ.OrdConnected := (hU (n + 1)).1 (hSU n)
      exact hc.out (hx n) (hy n) ⟨hr1.le, hr2.le⟩ (hSq n)
    obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ x, (∀ n, x ∉ S n) → x = c := by
      by_cases h : ∃ c : ℝ, ∀ n, c ∉ S n
      · obtain ⟨c, hc⟩ := h
        refine ⟨c, fun x hx => ?_⟩
        rcases lt_trichotomy x c with h1 | h1 | h1
        · exact (hsub x c h1 hx hc).elim
        · exact h1
        · exact (hsub c x h1 hc hx).elim
      · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ h⟩
    obtain ⟨S', hS'U, hcS'⟩ : ∃ S' ∈ U 0, c ∈ S' := by
      have : c ∈ ⋃₀ U 0 := by rw [(hU 0).2]; trivial
      exact this
    obtain ⟨V, hV0, hV1⟩ : ∃ V : ℕ → Set (Set ℝ), V 0 = {S'} ∧ ∀ n, V (n + 1) = {S n} :=
      ⟨fun n => Nat.casesOn n {S'} (fun m => {S m}), rfl, fun _ => rfl⟩
    refine ⟨V, ?_, ?_⟩
    · intro n
      cases n with
      | zero =>
        rw [hV0]
        exact ⟨Set.singleton_subset_iff.2 hS'U, Set.finite_singleton _⟩
      | succ k =>
        rw [hV1]
        exact ⟨Set.singleton_subset_iff.2 (hSU k), Set.finite_singleton _⟩
    · rw [Set.eq_univ_iff_forall]
      intro x
      by_cases hx : ∀ n, x ∉ S n
      · rw [hc x hx]
        exact ⟨S', Set.mem_iUnion.2 ⟨0, by rw [hV0]; rfl⟩, hcS'⟩
      · simp only [not_forall, not_not] at hx
        obtain ⟨n, hn⟩ := hx
        exact ⟨S n, Set.mem_iUnion.2 ⟨n + 1, by rw [hV1]; rfl⟩, hn⟩
