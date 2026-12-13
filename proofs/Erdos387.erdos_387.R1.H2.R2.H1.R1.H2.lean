import OMAReductions.R_Erdos387_erdos_387_R1_H2_R2_H1_R1

/-! CRT counting for falling factorials on an interval. -/
open Finset
open scoped Classical

private lemma single_count (X M a : ℕ) (hm : 0 < M) :
    |(((Ioc X (2*X)).filter fun n => n ≡ a [MOD M]).card : ℝ) - (X : ℝ)/M| ≤ 1 := by
  let b := M - a % M
  let r := fun n : ℕ => (n + b) % M
  have ha : a + b ≡ 0 [MOD M] := by
    have e : a ≡ a % M [MOD M] := by simp [Nat.ModEq]
    apply (e.add_right b).trans
    rw [show a % M + b = M by unfold b; have := Nat.mod_lt a hm; omega]
    simp [Nat.ModEq]
  have step (n : ℕ) : r (n+1) + (if n+1 ≡ a [MOD M] then M else 0) = r n + 1 := by
    have h : r (n+1) = 0 ↔ n+1 ≡ a [MOD M] := by
      change (n+1+b) % M = 0 ↔ _
      constructor
      · intro e
        have z : n+1+b ≡ 0 [MOD M] := by simpa [Nat.ModEq] using e
        exact Nat.ModEq.add_right_cancel' b (z.trans ha.symm)
      · intro e
        simpa [Nat.ModEq] using ((e.add_right b).trans ha)
    have eq : r (n+1) = (r n + 1) % M := by
      unfold r
      rw [Nat.mod_add_mod, Nat.add_right_comm]
    have lt : r n < M := Nat.mod_lt _ hm
    by_cases he : r n + 1 = M
    · rw [he, Nat.mod_self] at eq
      rw [if_pos (h.mp eq), eq, zero_add, he]
    · rw [Nat.mod_eq_of_lt (by omega : r n + 1 < M)] at eq
      rw [if_neg (mt h.mpr (by omega)), eq, add_zero]
  have count (Y : ℕ) (hy : X ≤ Y) :
      ((Ioc X Y).filter fun n => n ≡ a [MOD M]).card * M + r Y + X = r X + Y := by
    induction Y, hy using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have e : Ioc X (n+1) = insert (n+1) (Ioc X n) := by
        ext i
        simp only [mem_Ioc, mem_insert]
        omega
      rw [e, filter_insert]
      have s := step n
      split <;> rename_i hc
      · rw [if_pos hc] at s
        rw [card_insert_of_notMem (by simp), Nat.add_mul, one_mul]
        omega
      · rw [if_neg hc] at s
        omega
  have eq := count (2*X) (by omega)
  have er := congrArg (Nat.cast : ℕ → ℝ) eq
  push_cast at er
  have lo (n : ℕ) : (r n : ℝ) < M := Nat.cast_lt.mpr (Nat.mod_lt _ hm)
  have pos : (0 : ℝ) < M := by positivity
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, div_le_iff₀ pos]
    linarith [lo (2*X), Nat.cast_nonneg (α := ℝ) (r X)]
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ pos]
    linarith [lo X, Nat.cast_nonneg (α := ℝ) (r (2*X))]

private lemma residues {n k p : ℕ} (hn : k ≤ n) (hp : Nat.Prime p) (hk : k < p) :
    p ∣ n.descFactorial k ↔ n % p ∈ range k := by
  rw [Nat.descFactorial_eq_prod_range, hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨i, hi, h⟩
    have lt := mem_range.mp hi
    have e : i ≡ n [MOD p] := (Nat.modEq_iff_dvd' (by omega)).mpr h
    rw [← show i % p = n % p from e, Nat.mod_eq_of_lt (lt.trans hk)]
    exact hi
  · intro h
    refine ⟨n % p, h, (Nat.modEq_iff_dvd' (Nat.mod_le _ _)).mp ?_⟩
    simp [Nat.ModEq]

theorem OMA.solution : OMA.R_Erdos387_erdos_387_R1_H2_R2_H1_R1.H2 := by
  intro k t X M a _ _ hx hm cop d hd
  let P := (Ioo k t).filter Nat.Prime
  let A := fun n : ℕ => P.filter fun p => p ∣ n.descFactorial k
  let S := fun (m b : ℕ) (s : Finset ℕ) =>
    ((Ioc X (2*X)).filter fun n => n ≡ b [MOD m]).filter fun n => s ⊆ A n
  suffices aux : ∀ (s : Finset ℕ), s ⊆ P → ∀ m b : ℕ, 0 < m →
      (∀ q ∈ s, ¬ q ∣ m) →
      |((S m b s).card : ℝ) - (X : ℝ)/m * (∏ q ∈ s, (k : ℝ)/q)| ≤
        ((∏ q ∈ s, q : ℕ) : ℝ) from
    aux d hd M a hm (fun q hq => cop q (hd hq))
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ m b h _
    simpa [S] using single_count X m b h
  | @insert p s hps ih =>
    intro hs m b hmc hc
    have hpP := hs (mem_insert_self p s)
    have hp := (mem_filter.mp hpP).2
    have hk := (mem_Ioo.mp (mem_filter.mp hpP).1).1
    have sub : s ⊆ P := (subset_insert _ _).trans hs
    have co := (hp.coprime_iff_not_dvd.mpr (hc p (mem_insert_self _ _))).symm
    let c := fun i => (Nat.chineseRemainder co b i).val
    have good : ∀ q ∈ s, ¬ q ∣ m*p := by
      intro q hq hdiv
      have hq' := (mem_filter.mp (sub hq)).2
      rcases hq'.dvd_mul.mp hdiv with h | h
      · exact hc q (mem_insert_of_mem hq) h
      · exact hps ((Nat.prime_dvd_prime_iff_eq hq' hp).mp h ▸ hq)
    have splitCount : (S m b (insert p s)).card =
        ∑ i ∈ range k, (S (m*p) (c i) s).card := by
      have e : S m b (insert p s) = (S m b s).filter fun n => n % p ∈ range k := by
        ext n
        simp only [S, mem_filter, insert_subset_iff, A]
        by_cases hn : n ∈ Ioc X (2*X)
        · rw [residues (hx.trans (mem_Ioc.mp hn).1.le) hp hk]
          tauto
        · tauto
      rw [e, ← sum_card_fiberwise_eq_card_filter (S m b s) (range k) (fun n => n % p)]
      refine sum_congr rfl fun i hi => congrArg Finset.card ?_
      ext n
      have crt : n ≡ c i [MOD m*p] ↔ n ≡ b [MOD m] ∧ n % p = i := by
        have hi' := (mem_range.mp hi).trans hk
        constructor
        · intro hn
          obtain ⟨h₁,h₂⟩ := (Nat.modEq_and_modEq_iff_modEq_mul co).mpr hn
          have h₃ : n ≡ i [MOD p] := h₂.trans (Nat.chineseRemainder co b i).property.2
          exact ⟨h₁.trans (Nat.chineseRemainder co b i).property.1,
            Eq.trans h₃ (Nat.mod_eq_of_lt hi')⟩
        · rintro ⟨h₁,h₂⟩
          exact Nat.chineseRemainder_modEq_unique co h₁ (show n ≡ i [MOD p] by
            rw [Nat.ModEq, Nat.mod_eq_of_lt hi', h₂])
      simp only [S, mem_filter, crt]
      tauto
    let y := (X : ℝ)/(↑(m*p : ℕ)) * (∏ q ∈ s, (k : ℝ)/q)
    have ey : (X : ℝ)/m * (∏ q ∈ insert p s, (k : ℝ)/q) = ∑ _i ∈ range k, y := by
      rw [prod_insert hps, sum_const, card_range, nsmul_eq_mul]
      unfold y
      push_cast
      simp only [div_eq_mul_inv, mul_inv_rev]; ring
    rw [splitCount, Nat.cast_sum, ey, ← sum_sub_distrib, prod_insert hps, Nat.cast_mul]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range k, ((∏ q ∈ s, q : ℕ) : ℝ) :=
        sum_le_sum fun i _ => ih sub (m*p) (c i) (Nat.mul_pos hmc hp.pos) good
      _ ≤ _ := by
        rw [sum_const, card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk.le) (by positivity)
