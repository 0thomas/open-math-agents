import FormalConjectures.ErdosProblems.«818»

/-!
Solymosi's geometric sum-product bound (Adv. Math. 2009):
use positive horizontal coordinates in P and all vertical coordinates in A.
On one dyadic scale charge each squared line count (except the final one)
to twice the product with the next line count.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/207e1eb6174a4c7633d7edc0d12cc6368f8322f0/proofs/Erdos818.erdos_818.variants.solymosi.lean
open Finset
open scoped Pointwise

theorem OMA.solution : type_of% @Erdos818.erdos_818.variants.solymosi := by
  intro K hK
  refine ⟨(81 * K ^ 2)⁻¹, by positivity, fun A hA hAK => ?_⟩
  wlog hAP : #A ≤ 3 * #{x ∈ A | 0 < x} generalizing A
  · have h2 : #(-A + -A) = #(A + A) := by rw [← neg_add, card_neg]
    simpa [neg_mul_neg] using this (-A) (by simpa) (by simpa [h2]) <| by
      let P := {x ∈ A | 0 < x}
      let M := {x ∈ A | x < 0}
      have le : A ⊆ insert 0 (P ∪ M) := by intro x hx; simp [P, M, hx]; omega
      have := (card_le_card le).trans (card_insert_le _ _)
      have := card_union_le P M
      rw [card_neg, show {x ∈ -A | 0 < x} = -M by ext; simp [M], card_neg]
      change ¬ #A ≤ 3 * #P at hAP
      omega
  set P := {x ∈ A | 0 < x}
  have hA2 : (2 : ℝ) ≤ #A := by exact_mod_cast hA
  have hlog : (Nat.log 2 #A : ℝ) + 1 ≤ 3 * Real.log #A := by
    have h := Real.log_le_log (by positivity)
      (show (2 : ℝ) ^ Nat.log 2 #A ≤ #A by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
    rw [Real.log_pow] at h
    nlinarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) hA2]
  -- This rectangular energy estimate leaves both factors of #A intact.
  suffices hcore : #P ^ 2 * #A ^ 2 ≤ #(A * A) * ((Nat.log 2 #A + 1) * (3 * #(A + A) ^ 2)) by
    rw [div_le_iff₀ (Real.log_pos (by linarith)), inv_mul_eq_div, div_le_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (#A : ℝ) ^ 2)
    calc (#A : ℝ) ^ 2 * (#A : ℝ) ^ 2 ≤
          9 * (#(A * A) * ((Nat.log 2 #A + 1) * (3 * #(A + A) ^ 2))) := by
            norm_cast
            nlinarith only [hcore, Nat.mul_le_mul_right (#A ^ 2) (Nat.pow_le_pow_left hAP 2)]
      _ ≤ 9 * (#(A * A) * (3 * Real.log #A * (3 * (K * #A) ^ 2))) := by gcongr
      _ = _ := by ring
  have hPA : P ⊆ A := filter_subset _ _
  have hP {x} (hx : x ∈ P) : (0 : ℚ) < x := Int.cast_pos.2 (mem_filter.1 hx).2
  refine (le_card_mul_mul_mulEnergy P A).trans (Nat.mul_le_mul (by gcongr) ?_)
  let L (l : ℚ) := {p ∈ P ×ˢ A | (p.2 : ℚ) / p.1 = l}
  let S := (P ×ˢ A).image fun p => (p.2 : ℚ) / p.1
  have hL {l p} (hp : p ∈ L l) : p.1 ∈ P ∧ p.2 ∈ A ∧ (p.2 : ℚ) = l * p.1 := by
    simp only [L, mem_filter, mem_product] at hp
    exact ⟨hp.1.1, hp.1.2, (hp.2 ▸ div_mul_cancel₀ _ (hP hp.1.1).ne').symm⟩
  have huniq {l p q} (hp : p ∈ L l) (hq : q ∈ L l) (h : p.1 = q.1) : p = q :=
    Prod.ext h <| Int.cast_injective <| by rw [(hL hp).2.2, (hL hq).2.2, h]
  have hcard (l : ℚ) : #(L l) ≤ #A :=
    card_le_card_of_injOn Prod.fst (fun _ hp => hPA (hL hp).1) fun _ hp _ hq => huniq hp hq
  -- A multiplicative collision a*c = b*d corresponds to the common slope d/a = c/b.
  refine ((card_le_card_of_injOn (t := S.biUnion fun l => L l ×ˢ L l)
    (fun x => ((x.1.1, x.2.2), (x.1.2, x.2.1))) (fun ⟨⟨a, b⟩, c, d⟩ hx => by
      simp [L, S] at hx ⊢
      rcases hx with ⟨⟨⟨ha, hb⟩, hc, hd⟩, h⟩
      exact ⟨⟨ha, hd⟩, ⟨hb, hc⟩, ⟨a, d, ⟨ha, hd⟩, rfl⟩,
        (div_eq_div_iff (hP hb).ne' (hP ha).ne').2 (by simpa [mul_comm] using congrArg (Int.cast (R := ℚ)) h)⟩)
    (by rintro ⟨⟨_, _⟩, _, _⟩ _ ⟨⟨_, _⟩, _, _⟩ _ h; cases h; rfl)).trans card_biUnion_le).trans ?_
  simp only [card_product, ← sq]
  rw [← sum_fiberwise_of_maps_to (g := fun l => Nat.log 2 #(L l))
    (t := range (Nat.log 2 #A + 1))
    fun l _ => mem_range.2 (Nat.lt_succ_of_le (Nat.log_mono_right (hcard l)))]
  refine (sum_le_sum (g := fun _ => 3 * #(A + A) ^ 2) fun k _ => ?_).trans (by simp)
  set D := {l ∈ S | Nat.log 2 #(L l) = k}
  cases hD : #D with
  | zero => simp [card_eq_zero.1 hD]
  | succ m =>
    let e := D.orderEmbOfFin hD
    have hst (i : Fin m) := e.strictMono i.castSucc_lt_succ
    -- Adjacent open cones are disjoint, and the two lines in each are independent.
    have hcone : ∑ i : Fin m, #(L (e i.castSucc)) * #(L (e i.succ)) ≤ #(A + A) ^ 2 := by
      let f : (i : Fin m) × L (e i.castSucc) × L (e i.succ) → (A + A) × (A + A) :=
        fun ⟨_, ⟨p, hp⟩, ⟨q, hq⟩⟩ =>
          (⟨p.1 + q.1, add_mem_add (hPA (hL hp).1) (hPA (hL hq).1)⟩,
            ⟨p.2 + q.2, add_mem_add (hL hp).2.1 (hL hq).2.1⟩)
      simpa [sq] using Fintype.card_le_of_injective f
        fun ⟨i, ⟨p1, h1p⟩, ⟨q1, h1q⟩⟩ ⟨j, ⟨p2, h2p⟩, ⟨q2, h2q⟩⟩ heq => by
          simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at heq
          have hx : (p1.1 : ℚ) + q1.1 = p2.1 + q2.1 := by exact_mod_cast heq.1
          have hy : (p1.2 : ℚ) + q1.2 = p2.2 + q2.2 := by exact_mod_cast heq.2
          have ⟨hp1, _, e1⟩ := hL h1p; have ⟨hq1, _, f1⟩ := hL h1q
          have ⟨hp2, _, e2⟩ := hL h2p; have ⟨hq2, _, f2⟩ := hL h2q
          have hij : i = j := by
            by_contra h
            rcases lt_or_gt_of_ne h with h | h <;>
              nlinarith only [hx, hy, e1, f1, e2, f2, hP hp1, hP hq1, hP hp2, hP hq2, hst i, hst j,
                e.monotone (Fin.succ_le_castSucc_iff.2 h),
                congrArg (e i.succ * ·) hx, congrArg (e j.succ * ·) hx]
          subst hij
          have hp := huniq h1p h2p (Int.cast_injective (α := ℚ) <| by
            nlinarith only [hy, e1, f1, e2, f2, hst i, congrArg (e i.succ * ·) hx])
          have hq := huniq h1q h2q (by cases hp; omega)
          cases hp; cases hq; rfl
    -- The last line contributes at most |A|². Every other line is
    -- smaller than twice its successor because the logarithms agree.
    rw [← map_orderEmbOfFin_univ D hD, sum_map, Fin.sum_univ_castSucc]
    rw [show 3 = 2 + 1 by rfl, add_mul, one_mul]
    refine Nat.add_le_add (le_trans ?_ (Nat.mul_le_mul_left 2 hcone))
      (Nat.pow_le_pow_left ((hcard _).trans (card_le_card_add_left (card_pos.1 (by omega)))) 2)
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    obtain ⟨hs, hk⟩ := mem_filter.1 (orderEmbOfFin_mem D hD i.succ)
    rw [sq, mul_left_comm]
    apply Nat.mul_le_mul_left
    by_contra! h
    have := Nat.log_mono_right (b := 2) h.le
    erw [mul_comm, Nat.log_mul_base one_lt_two, hk,
      (mem_filter.1 (orderEmbOfFin_mem D hD i.castSucc)).2] at this
    · omega
    · exact (card_pos.2 (filter_nonempty_iff.2 (mem_image.1 hs))).ne'
