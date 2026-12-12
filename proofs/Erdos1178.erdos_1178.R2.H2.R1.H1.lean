import OMAReductions.R_Erdos1178_erdos_1178_R2_H2_R1

/-! A finite Bernoulli sampling and alteration argument. -/

open Finset Filter Hypergraph

namespace Alteration1178

variable {α : Type} [Fintype α] [DecidableEq α]

private def pick (x : α → Bool) := univ.filter fun i => x i = true

private def wt (p : ℝ) (x : α → Bool) :=
  ∏ i, if x i then p else 1 - p

private lemma moment (p : ℝ) (s : Finset α) :
    (∑ x : α → Bool, wt p x * (if s ⊆ pick x then 1 else 0)) = p ^ s.card := by
  let f := fun (i : α) (b : Bool) =>
    (if b then p else 1 - p) * (if i ∈ s then (if b then (1 : ℝ) else 0) else 1)
  have h : ∀ i, (∑ b, f i b) = if i ∈ s then p else 1 := by
    intro i
    by_cases hi : i ∈ s <;> simp [f, hi]
  calc
    _ = ∑ x : α → Bool, ∏ i, f i (x i) := by
      apply sum_congr rfl
      intro x _
      unfold f wt
      rw [prod_mul_distrib, ← prod_filter, filter_mem_eq_inter, univ_inter]
      by_cases hs : s ⊆ pick x
      · rw [if_pos hs, prod_eq_one (fun i hi => if_pos (show x i = true from
          (mem_filter.mp (hs hi)).2))]
      · obtain ⟨i, hi, hn⟩ := not_subset.mp hs
        rw [if_neg hs, prod_eq_zero hi (if_neg (by simpa [pick] using hn))]
    _ = _ := by
      rw [← Fintype.prod_sum]
      simp_rw [h]
      rw [← prod_filter, filter_mem_eq_inter, univ_inter, prod_const]

private lemma count (p : ℝ) (B : Finset (Finset α)) (k : ℕ)
    (hk : ∀ s ∈ B, s.card = k) :
    (∑ x : α → Bool, wt p x * ((B.filter fun s => s ⊆ pick x).card : ℝ)) =
      B.card * p ^ k := by
  simp_rw [← sum_boole, mul_sum]
  rw [sum_comm]
  simp_rw [moment]
  rw [sum_congr rfl (fun s hs => congrArg (p ^ ·) (hk s hs))]
  simp

private lemma alter (E : Finset α) (B : Finset (Finset α)) (k : ℕ)
    (hk : 0 < k) (hb : ∀ s ∈ B, s.card = k) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∃ F ⊆ E, (E.card : ℝ) * p - k * (B.card * p ^ k) ≤ F.card ∧
      ∀ s ∈ B, ¬ s ⊆ F := by
  have total : (∑ x : α → Bool, wt p x) = 1 := by
    simpa using moment p (∅ : Finset α)
  have edges : (∑ x : α → Bool, wt p x * ((E.filter fun i => i ∈ pick x).card : ℝ)) =
      E.card * p := by
    simp_rw [← sum_boole, mul_sum]
    rw [sum_comm]
    have h (i : α) : (∑ x : α → Bool, wt p x * (if i ∈ pick x then 1 else 0)) = p := by
      simpa using moment p {i}
    simp_rw [h]
    simp
  let D := fun x : α → Bool => B.filter fun s => s ⊆ pick x
  let A := fun x : α → Bool => E.filter fun i => i ∈ pick x
  let m : ℝ := E.card * p - k * (B.card * p ^ k)
  have ex : ∃ x, m ≤ (A x).card - (k : ℝ) * (D x).card := by
    by_contra! hn
    have lt : (∑ x, wt p x * ((A x).card - (k : ℝ) * (D x).card)) <
        ∑ x : α → Bool, wt p x * m := by
      have hw (x : α → Bool) : 0 ≤ wt p x := prod_nonneg fun i _ => by
        split <;> linarith
      obtain ⟨x, _, hx⟩ := exists_ne_zero_of_sum_ne_zero (total ▸
        (one_ne_zero : (1 : ℝ) ≠ 0) : (∑ x : α → Bool, wt p x) ≠ 0)
      exact sum_lt_sum (fun y _ => mul_le_mul_of_nonneg_left (hn y).le (hw y))
        ⟨x, mem_univ _, mul_lt_mul_of_pos_left (hn x) ((hw x).lt_of_ne hx.symm)⟩
    simp_rw [mul_sub, mul_left_comm (wt p _) (k : ℝ)] at lt
    rw [sum_sub_distrib, edges, ← mul_sum, count p B k hb, ← sum_mul, total, one_mul] at lt
    exact lt_irrefl m lt
  obtain ⟨x, hx⟩ := ex
  let U := (D x).biUnion id
  have hu : U.card ≤ (D x).card * k := by
    apply card_biUnion_le.trans
    rw [sum_congr (s₁ := D x) (f := fun s => (id s).card) rfl (fun s hs => hb s (mem_filter.mp hs).1)]
    simp
  refine ⟨A x \ U, (sdiff_subset).trans (filter_subset _ _), hx.trans ?_, ?_⟩
  · rw [mul_comm, sub_le_iff_le_add]
    exact_mod_cast (show (A x).card ≤ (A x \ U).card + (D x).card * k by
      have h := le_card_sdiff U (A x)
      omega)
  · intro s hs hsub
    obtain ⟨i, hi⟩ := card_pos.mp (hk.trans_eq (hb s hs).symm)
    exact (mem_sdiff.mp (hsub hi)).2 (mem_biUnion.mpr
      ⟨s, mem_filter.mpr ⟨hs, fun j hj => (mem_filter.mp (mem_sdiff.mp (hsub hj)).1).2⟩, hi⟩)

private lemma lower (n r : ℕ) (hn : 2*r ≤ n) :
    (1 / (2^r * (r.factorial : ℝ))) * (n : ℝ)^r ≤ n.choose r := by
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), mul_comm (n.choose r : ℝ),
    mul_assoc]
  exact_mod_cast (calc
    n^r ≤ (2 * (n+1-r))^r := Nat.pow_le_pow_left (by omega) _
    _ ≤ 2^r * (r.factorial * n.choose r) := by
      rw [mul_pow, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _))

end Alteration1178

open Alteration1178

theorem OMA.solution : OMA.R_Erdos1178_erdos_1178_R2_H2_R1.H1 := by
  classical
  intro r k hr hk
  let d := (r-2)*k+2
  let a : ℝ := 1 / (2^r * (r.factorial : ℝ))
  let C : ℕ := (2^d)^k
  let M : ℝ := k * (C : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have hm : 0 < M := by unfold M C; positivity
  let t := min 1 (a / (2*M))
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t ≤ 1 := min_le_left _ _
  have small : M * t^k < a*t := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*M)).mp
      (show t ≤ a / (2*M) from min_le_right _ _)
    have h' : t^k ≤ t^2 := pow_le_pow_of_le_one ht.le ht1 (by omega)
    nlinarith [mul_le_mul_of_nonneg_left h' hm.le, mul_le_mul_of_nonneg_right h ht.le,
      mul_pos ha ht]
  refine ⟨(a*t - M*t^k)/2, by linarith, frequently_atTop.mpr ?_⟩
  intro N
  let n := N + d + 2*r
  have hn : 2*r ≤ n := by unfold n; omega
  have hd : d ≤ n := by unfold n; omega
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  let V := (univ : Finset (Fin n))
  let E := V.powersetCard r
  let B := (V.powersetCard d).biUnion fun S => S.powerset.powersetCard k
  have hb : ∀ s ∈ B, s.card = k := by
    intro s hs
    obtain ⟨S, _, h⟩ := mem_biUnion.mp hs
    exact (mem_powersetCard.mp h).2
  have bc : B.card ≤ n^d * C := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _S ∈ V.powersetCard d, C := by
        apply sum_le_sum
        intro S hS
        rw [card_powersetCard, card_powerset, (mem_powersetCard.mp hS).2]
        exact Nat.choose_le_pow _ _
      _ ≤ _ := by
        simp only [sum_const, smul_eq_mul, card_powersetCard, V, card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)
  let p := t / (n : ℝ)^(r-2)
  have np : 0 < (n : ℝ) := by linarith
  have hp : 0 < p := by unfold p; positivity
  have hp1 : p ≤ 1 := div_le_one_of_le₀ (ht1.trans (one_le_pow₀ hn1)) (by positivity)
  obtain ⟨F, hF, hsize, hfree⟩ := alter E B k (by omega) hb p hp.le hp1
  refine ⟨n, by unfold n; omega, F, fun e he => (mem_powersetCard.mp (hF he)).2, ?_, ?_⟩
  · have ec : a * (n : ℝ)^r ≤ E.card := by
      simpa [E,V,a] using lower n r hn
    have good : a*t*(n : ℝ)^2 ≤ E.card * p := by
      apply le_trans _ (mul_le_mul_of_nonneg_right ec hp.le)
      unfold p
      conv_rhs => lhs; rhs; rw [show r = r-2+2 by omega, pow_add]
      field_simp
      <;> simp [mul_comm, mul_left_comm, mul_assoc]
    have bad : (k : ℝ) * (B.card * p^k) ≤ M*t^k*(n : ℝ)^2 := by
      have bc' : (B.card : ℝ) ≤ (n : ℝ)^d * C := by exact_mod_cast bc
      apply le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right bc' (pow_nonneg hp.le k)) (Nat.cast_nonneg k))
      unfold M p d
      rw [pow_add, pow_mul, div_pow]
      field_simp
      <;> simp [mul_comm, mul_left_comm, mul_assoc]
    apply lt_of_lt_of_le _ hsize
    nlinarith [mul_pos (sub_pos.mpr small) (pow_pos np 2)]
  · rintro v hv ⟨S, hS, hcount⟩
    obtain ⟨T, hst, htV, hT⟩ := exists_subsuperset_card_eq
      (subset_univ S) (hS.trans_le hv) (by simpa [V] using hd : d ≤ V.card)
    obtain ⟨s, hs, hsk⟩ := exists_subset_card_eq hcount
    apply hfree s _ (hs.trans (filter_subset _ _))
    refine mem_biUnion.mpr ⟨T, mem_powersetCard.mpr ⟨htV, hT⟩,
      mem_powersetCard.mpr ⟨?_, hsk⟩⟩
    exact fun i hi => mem_powerset.mpr ((mem_filter.mp (hs hi)).2.trans hst)
