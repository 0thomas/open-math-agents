import OMAReductions.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R3_H2_R1

/-! Averaging the small prime contributions over disjoint blocks. -/

open Finset Filter

private def primesTo (n : ℕ) := (range (n+1)).filter Nat.Prime

private lemma primePos {n p : ℕ} (hp : p ∈ primesTo n) : 0 < p :=
  (mem_filter.mp hp).2.pos

private def weight (n x : ℕ) := ∏ p ∈ (primesTo n).filter (fun p => p ∣ x), p

private lemma weightPos (n x : ℕ) : 0 < weight n x :=
  prod_pos fun _ hp => primePos (mem_filter.mp hp).1

private lemma swapWeight (n : ℕ) (s : Finset ℕ) :
    (∏ x ∈ s, weight n x) =
      ∏ p ∈ primesTo n, p ^ (s.filter (fun x => p ∣ x)).card := by
  simp only [weight, prod_filter]
  rw [Finset.prod_comm]
  apply prod_congr rfl
  intro p _
  rw [← prod_filter (fun x => p ∣ x) (fun _ => p), prod_const]

private lemma countShift (m n p : ℕ) (hp : 0 < p) :
    ((Ioc m (m+n)).filter (fun x => p ∣ x)).card ≤ n / p + 1 := by
  have h := Nat.Ioc_filter_dvd_card_eq_div (m+n) p
  rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le m) (Nat.le_add_right m n),
    filter_union, card_union_of_disjoint, Nat.Ioc_filter_dvd_card_eq_div,
    Nat.add_div hp] at h
  · split at h <;> omega
  · exact Disjoint.mono (filter_subset _ _) (filter_subset _ _)
      (Ioc_disjoint_Ioc_of_le le_rfl)

private lemma totalWeight (m n : ℕ) (hn : 4 ≤ n) :
    (∏ x ∈ Ioc m (m+n), weight n x) ≤ n^(2*n) := by
  have hzero : (∏ x ∈ Ioc 0 n, weight n x) ≤ n^n := by
    calc
      _ ≤ ∏ _x ∈ Ioc 0 n, n := by
        apply prod_le_prod (fun _ _ => Nat.zero_le _)
        intro x hx
        obtain ⟨hx0,hxn⟩ := mem_Ioc.mp hx
        apply le_trans _ hxn
        apply Nat.le_of_dvd hx0
        refine dvd_trans (prod_dvd_prod_of_subset _ _ _ ?_) (Nat.prod_primeFactors_dvd x)
        intro p hp
        obtain ⟨hp',hd⟩ := mem_filter.mp hp
        exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp').2,hd,hx0.ne'⟩
      _ = _ := by simp
  rw [swapWeight] at hzero ⊢
  simp only [Nat.Ioc_filter_dvd_card_eq_div] at hzero
  calc
    _ ≤ ∏ p ∈ primesTo n, (p^(n/p) * p) := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hp
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (primePos hp) (countShift m n p (primePos hp))
    _ ≤ n^n * n^n := by
      rw [prod_mul_distrib]
      exact Nat.mul_le_mul hzero ((primorial_le_four_pow n).trans (Nat.pow_le_pow_left hn n))
    _ = _ := by rw [two_mul, pow_add]

private def blockWeight (m n i : ℕ) :=
  ∏ x ∈ Ioc (m+12*i) (m+12*i+12), weight n x

private lemma blocks (m n t : ℕ) :
    (∏ i ∈ range t, blockWeight m n i) = ∏ x ∈ Ioc m (m+12*t), weight n x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [prod_range_succ, ih, blockWeight, Nat.mul_succ, ← add_assoc]
    exact prod_Ioc_consecutive _ (by omega) (by omega)

theorem OMA.solution : OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R3_H2_R1.H1 := by
  intro k
  filter_upwards [eventually_ge_atTop (156*(k+1))] with n hn
  intro m
  let s := range (n/12)
  let good := fun i => blockWeight m n i ≤ n^26
  have hpos (i : ℕ) : 1 ≤ blockWeight m n i :=
    prod_pos fun x _ => weightPos n x
  have hbad : 26 * (s.filter fun i => ¬ good i).card ≤ 2*n := by
    apply (Nat.pow_le_pow_iff_right (show 1 < n by omega)).mp
    rw [pow_mul, ← prod_const]
    calc
      _ ≤ ∏ i ∈ s.filter (fun i => ¬ good i), blockWeight m n i := by
        apply prod_le_prod (fun _ _ => Nat.zero_le _)
        intro i hi
        exact (lt_of_not_ge (mem_filter.mp hi).2).le
      _ ≤ ∏ i ∈ s, blockWeight m n i :=
        prod_le_prod_of_subset_of_one_le (filter_subset _ _) (fun _ _ => Nat.zero_le _)
          (fun i _ _ => hpos i)
      _ ≤ ∏ x ∈ Ioc m (m+n), weight n x := by
        unfold s
        rw [blocks]
        apply prod_le_prod_of_subset_of_one_le _ (fun _ _ => Nat.zero_le _)
          (fun x _ _ => weightPos n x)
        intro x hx
        simp only [mem_Ioc] at hx ⊢
        omega
      _ ≤ _ := totalWeight m n (by omega)
  have hcount : k ≤ (s.filter good).card := by
    have h := card_filter_add_card_filter_not (s := s) good
    have hs : s.card = n/12 := card_range _
    omega
  obtain ⟨A,hA,hk⟩ := exists_subset_card_eq hcount
  refine ⟨A,hk,?_⟩
  intro i hi
  obtain ⟨his,hg⟩ := mem_filter.mp (hA hi)
  have := mem_range.mp his
  refine ⟨by omega, le_trans ?_ hg⟩
  unfold blockWeight
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro x _
  unfold weight
  apply prod_le_prod_of_subset_of_one_le _ (fun _ _ => Nat.zero_le _)
    (fun p hp _ => primePos (mem_filter.mp hp).1)
  intro p hp
  obtain ⟨hf,hle⟩ := mem_filter.mp hp
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hf).1
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle),hpr⟩,hd⟩
