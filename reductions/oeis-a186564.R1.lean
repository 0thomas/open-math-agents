import OMAStatements.S_oeis_a186564

namespace OMA.R_oeis_a186564_R1
open OMA.S_oeis_a186564 PowerSeries

def H1 : Prop :=
  let Row := Fin 7 → Fin 3
  let Strip := Row × Row × Row
  let ways (k : ℕ) (s : Strip) : ℤ :=
    ∑ v : Fin k → Row, if Good (n := k+1)
      (Fin.cons s.1 (Fin.cons s.2.1 (Fin.cons s.2.2 v))) then 1 else 0
  ways 13 - (2 : ℕ) • ways 12 + ways 11 - (2 : ℕ) • ways 10 +
    (4 : ℕ) • ways 9 - (2 : ℕ) • ways 8 - (2 : ℕ) • ways 7 + (2 : ℕ) • ways 6 = 0

def H2 : Prop := ∀ n : ℕ, 0 < n → n < 14 →
  a n = ([0,12122,2617,4807,11557,21007,23389,27391,33445,44263,68269,104335,154693,256359] : List ℕ)[n]!

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a186564.main := by
  intro h₁ h₂
  let Row := Fin 7 → Fin 3
  let Strip := Row × Row × Row

  let pack {k : ℕ} (s : Strip) (v : Fin k → Row) : Fin (k + 3) → Row :=
    Fin.cons s.1 (Fin.cons s.2.1 (Fin.cons s.2.2 v))

  let advance (s : Strip) (r : Row) : Strip := (s.2.1, s.2.2, r)

  let headBlock (s : Strip) (j : ℕ) := blk (n := 1) (pack s Fin.elim0) 0 j

  let compatible (s t : Strip) : Prop :=
    (∀ j : Fin 4, headBlock s j * headBlock s (j.val + 1) =
      headBlock s (j.val + 1) * headBlock s j) ∧
    (∀ j : Fin 5, headBlock s j * headBlock t j = headBlock t j * headBlock s j)

  letI decCompatible (s t : Strip) : Decidable (compatible s t) := by
    unfold compatible
    infer_instance

  have shift_block {n : ℕ} (v : Fin (n+3) → Row) (i j : ℕ) :
      blk (n := n+1) v (i+1) j = blk (n := n) (Fin.tail v) i j := by
    ext r c
    simp only [blk, Matrix.of_apply, ent]
    by_cases h : i + r.val < n+2 ∧ j + c.val < 7
    · have h' : i+1+r.val < n+1+2 ∧ j + c.val < 7 := by omega
      rw [dif_pos h', dif_pos h]
      congr 3
      apply Fin.ext
      simp
      omega
    · have h' : ¬ (i+1+r.val < n+1+2 ∧ j+c.val < 7) := by omega
      rw [dif_neg h', dif_neg h]

  have head_block {k : ℕ} (s : Strip) (v : Fin k → Row) (j : ℕ) :
      blk (n := k+1) (pack s v) 0 j = headBlock s j := by
    ext r c
    fin_cases r <;> by_cases h : j + c.val < 7 <;>
      simp [headBlock, blk, ent, pack, h] <;> try rfl

  have tail_pack {k : ℕ} (s : Strip) (r : Row) (v : Fin k → Row) :
      Fin.tail (pack s (Fin.cons r v)) = pack (advance s r) v := by
    simp [pack, advance]

  have good_step {k : ℕ} (s : Strip) (r : Row) (v : Fin k → Row) :
      Good (n := k+2) (pack s (Fin.cons r v)) ↔
        compatible s (advance s r) ∧ Good (n := k+1) (pack (advance s r) v) := by
    unfold Good compatible
    conv_lhs =>
      lhs
      rw [Fin.forall_fin_succ]
    conv_lhs =>
      rhs
      change ∀ i : Fin (k+1), _
      rw [Fin.forall_fin_succ]
    simp only [Fin.val_zero, Fin.val_succ, shift_block, tail_pack, head_block]
    tauto

  let ways (k : ℕ) (s : Strip) : ℤ :=
    ∑ v : Fin k → Row, if Good (n := k+1) (pack s v) then 1 else 0

  have sum_cons {k : ℕ} (f : (Fin (k+1) → Row) → ℤ) :
      ∑ v, f v = ∑ r : Row, ∑ w : Fin k → Row, f (Fin.cons r w) := by
    calc
      _ = ∑ p : Row × (Fin k → Row), f (Fin.cons p.1 p.2) :=
        ((Fin.consEquiv (fun _ : Fin (k+1) => Row)).sum_comp f).symm
      _ = _ := Fintype.sum_prod_type _

  have ways_succ (k : ℕ) (s : Strip) :
      ways (k+1) s = ∑ r : Row, if compatible s (advance s r) then ways k (advance s r) else 0 := by
    unfold ways
    rw [sum_cons]
    apply Finset.sum_congr rfl
    intro r _
    by_cases h : compatible s (advance s r) <;> simp [good_step, h]

  have total (k : ℕ) : (a (k+1) : ℤ) = ∑ s : Strip, ways k s := by
    have hc {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
        (((Finset.univ.filter p).card : ℕ) : ℤ) = ∑ x, if p x then (1 : ℤ) else 0 := by
      simp
    unfold a
    rw [hc, sum_cons]
    simp_rw [sum_cons (k := k+1), sum_cons (k := k)]
    simp only [Strip, Fintype.sum_prod_type, ways, pack]

  let transfer : (Strip → ℤ) →ₗ[ℤ] (Strip → ℤ) := {
    toFun f s := ∑ r : Row, if compatible s (advance s r) then f (advance s r) else 0
    map_add' f g := by
      funext s
      change (∑ r : Row, if compatible s (advance s r) then f (advance s r) + g (advance s r) else 0) = _ + _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _
      split <;> simp_all
    map_smul' c f := by
      funext s
      change (∑ r : Row, if compatible s (advance s r) then c * f (advance s r) else 0) = c * _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      split <;> simp_all }

  have transfer_ways (k : ℕ) : transfer (ways k) = ways (k+1) :=
    funext fun s => (ways_succ k s).symm

  let defect (k : ℕ) : Strip → ℤ :=
    ways (k+7) - (2 : ℕ) • ways (k+6) + ways (k+5) - (2 : ℕ) • ways (k+4) +
    (4 : ℕ) • ways (k+3) - (2 : ℕ) • ways (k+2) - (2 : ℕ) • ways (k+1) + (2 : ℕ) • ways k

  have defect_step (k : ℕ) : transfer (defect k) = defect (k+1) := by
    simp only [defect, map_add, map_sub, map_nsmul, transfer_ways]



  have recurrence (hc : defect 6 = 0) (n : ℕ) (hn : 14 ≤ n) :
      (a n : ℤ) = 2 * a (n-1) - a (n-2) + 2 * a (n-3) - 4 * a (n-4) +
        2 * a (n-5) + 2 * a (n-6) - 2 * a (n-7) := by
    have allZero (k : ℕ) : defect (6+k) = 0 := by
      induction k with
      | zero => exact hc
      | succ k ih =>
        change defect ((6+k)+1) = 0
        rw [← defect_step, ih, map_zero]
    set k := n-8 with hk
    have z : defect k = 0 := by
      have e : k = 6+(n-14) := by omega
      rw [e, allZero]
    have h : ∑ s : Strip, defect k s = 0 := by simp [z]
    have scaled (m c : ℕ) : (∑ s : Strip, (c • ways m) s) = (c : ℤ) * a (m+1) := by
      change (∑ s : Strip, c • ways m s) = _
      simp only [nsmul_eq_mul, ← Finset.mul_sum, ← total]
    simp only [defect, Pi.add_apply, Pi.sub_apply, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, scaled, ← total] at h
    have e0 : n = k+8 := by omega
    rw [e0]
    simp +arith at h ⊢
    linarith
  change defect 6 = 0 at h₁
  refine ⟨recurrence h₁, ?_⟩
  let F := PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)
  change F * _ = _
  have den : F * ((1-X)*(1-X-2*X^3+2*X^4-2*X^6)) = F - (2 : ℕ) • (F * X^1) + (F * X^2) - (2 : ℕ) • (F * X^3) + (4 : ℕ) • (F * X^4) - (2 : ℕ) • (F * X^5) - (2 : ℕ) • (F * X^6) + (2 : ℕ) • (F * X^7) := by
    simp only [nsmul_eq_mul]
    ring
  have num : (X : PowerSeries ℚ) * (12122-21627*X+11695*X^2-19684*X^3+45954*X^4-30458*X^5-31744*X^6+15662*X^7+14520*X^8-3552*X^9-10944*X^10+16928*X^12) = (12122 : ℕ) • (X^1) - (21627 : ℕ) • (X^2) + (11695 : ℕ) • (X^3) - (19684 : ℕ) • (X^4) + (45954 : ℕ) • (X^5) - (30458 : ℕ) • (X^6) - (31744 : ℕ) • (X^7) + (15662 : ℕ) • (X^8) + (14520 : ℕ) • (X^9) - (3552 : ℕ) • (X^10) - (10944 : ℕ) • (X^11) + (16928 : ℕ) • (X^13) := by
    simp only [nsmul_eq_mul]
    ring
  rw [den, num]
  apply PowerSeries.ext
  intro n
  simp only [map_add, map_sub, map_nsmul]
  simp only [coeff_mul_X_pow', coeff_X_pow, F, coeff_mk]
  simp only [nsmul_eq_mul]
  by_cases hn : 14 ≤ n
  · simp (disch := omega) only [if_pos, if_neg, mul_zero, add_zero, sub_zero]
    have hq : (a n : ℚ) = 2*a (n-1) - a (n-2) + 2*a (n-3) - 4*a (n-4) + 2*a (n-5) + 2*a (n-6) - 2*a (n-7) := by
      exact_mod_cast recurrence h₁ n hn
    norm_num
    linarith only [hq]
  · unfold H2 at h₂
    interval_cases n <;> norm_num [h₂]

end OMA.R_oeis_a186564_R1
