import OMAReductions.R_Erdos387_erdos_387_R1_H2_R2_H4_R1
/-! Bounding rough tuples by removing a prime factor. -/
open Finset Real Filter
open scoped Classical

private def rough (t n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → t ≤ p

private lemma mass (t d : ℕ) (ht : 1 ≤ log t) (ht' : 2 ≤ t)
    (S : Finset ℕ) (hs : ∀ n ∈ S, n ∈ Icc 1 (t ^ d) ∧ rough t n) :
    (∑ n ∈ S, (n : ℝ)⁻¹) ≤ (d : ℝ) + 2 := by
  let T := Icc 1 (t - 1)
  let f := fun z : ℕ × ℕ => z.2 * z.1
  have cop : ∀ n ∈ S, ∀ m ∈ T, Nat.Coprime n m := by
    intro n hn m hm
    obtain ⟨hm1,hm2⟩ := mem_Icc.mp hm
    exact Nat.coprime_of_dvd fun p hp hpn hpm =>
      (Nat.not_lt_of_ge ((hs n hn).2 p hp hpn)) (lt_of_le_of_lt
        (Nat.le_of_dvd hm1 hpm) (by omega))
  have inj : Set.InjOn f ↑(S ×ˢ T) := by
    rintro ⟨a,b⟩ hab ⟨c,e⟩ hce (h : b * a = e * c)
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hc,he⟩ := mem_product.mp hce
    have eq := Nat.dvd_antisymm
      ((cop a ha e he).dvd_of_dvd_mul_left (h ▸ (dvd_mul_left a b) : a ∣ e * c))
      ((cop c hc b hb).dvd_of_dvd_mul_left (h.symm ▸ (dvd_mul_left c e) : c ∣ b * a))
    subst c
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_right (mem_Icc.mp (hs a ha).1).1 h)
  have sub : (S ×ˢ T).image f ⊆ Icc 1 (t ^ (d+1)) := by
    intro x hx
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨ha1,ha2⟩ := mem_Icc.mp (hs a ha).1
    obtain ⟨hb1,hb2⟩ := mem_Icc.mp hb
    rw [pow_succ, mul_comm]
    exact mem_Icc.mpr ⟨Nat.mul_pos hb1 ha1, Nat.mul_le_mul (by omega) ha2⟩
  have lo := log_add_one_le_harmonic (t-1)
  rw [Nat.sub_add_cancel (by omega), harmonic_eq_sum_Icc] at lo
  push_cast at lo
  have hi := harmonic_le_one_add_log (t^(d+1))
  rw [harmonic_eq_sum_Icc] at hi
  push_cast at hi
  rw [Real.log_pow] at hi
  apply le_of_mul_le_mul_right _ (show 0 < log t by linarith)
  calc
    _ ≤ (∑ n ∈ S, (n : ℝ)⁻¹) * ∑ m ∈ T, (m : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left lo (by positivity)
    _ = ∑ n ∈ (S ×ˢ T).image f, (n : ℝ)⁻¹ := by
      rw [sum_image inj, sum_product, sum_mul]
      simp [f, mul_sum, mul_comm]
    _ ≤ ∑ n ∈ Icc 1 (t^(d+1)), (n : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ ≤ _ := by push_cast at hi; linarith

private noncomputable def primes (t : ℕ) (y : ℝ) :=
  (Icc 0 ⌊y⌋₊).filter fun p => Nat.Prime p ∧ t ≤ p

private lemma countP (t : ℕ) (ht : 2 ≤ t) (y : ℝ) (hy : 0 ≤ y) :
    ((primes t y).card : ℝ) * log t ≤ log 4 * y := by
  apply le_trans _ (Chebyshev.theta_le_log4_mul_x hy)
  rw [Chebyshev.theta_eq_sum_Icc, ← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum (s := primes t y) (g := fun p : ℕ => log p) ?_).trans
    (sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · intro p hp
    exact log_le_log (by positivity) (Nat.cast_le.mpr (mem_filter.mp hp).2.2)
  · intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩
  · intro p hp _
    exact log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)

private lemma tuples (t d k X B : ℕ) (ht : 2 ≤ t) (hl : 1 ≤ log t) (hx : B ≤ X)
    (A : Finset (Fin k → ℕ))
    (ha : ∀ u ∈ A, (∀ i, u i ∈ Icc 1 (t^d) ∧ rough t (u i)) ∧
      X < B * (∏ i, u i) ∧ (∏ i, u i) ≤ 2 * X) :
    (A.card : ℝ) * log t ≤ k * (log 4 * (2 * X)) * ((d : ℝ) + 2)^k := by
  let S := (Icc 1 (t^d)).filter (rough t)
  let V := Fintype.piFinset (fun _ : Fin k => S)
  let Y := fun v : Fin k → ℕ => (2 : ℝ) * X / (∏ j, v j : ℕ)
  let U := fun (i : Fin k) (v : Fin k → ℕ) =>
    (primes t (Y v)).image fun p => Function.update v i (p * v i)
  have sub : A ⊆ univ.biUnion (fun i => V.biUnion (U i)) := by
    intro u hu
    obtain ⟨hs,h1,h2⟩ := ha u hu
    have ex : ∃ i, u i ≠ 1 := by
      by_contra! h
      simp [h] at h1
      omega
    obtain ⟨i,hi⟩ := ex
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hi
    obtain ⟨q,hq⟩ := hd
    let v := Function.update u i q
    have hv : v ∈ V := by
      apply Fintype.mem_piFinset.mpr
      intro j
      apply mem_filter.mpr
      by_cases h : j = i
      · subst j
        simp only [v,Function.update_self]
        obtain ⟨hlo,hhi⟩ := mem_Icc.mp (hs i).1
        have hq0 : 0 < q := Nat.pos_of_ne_zero (by intro e; simp [e] at hq; omega)
        exact ⟨mem_Icc.mpr ⟨hq0,(Nat.le_of_dvd hlo
          (show q ∣ u i by rw [hq]; exact dvd_mul_left _ _)).trans hhi⟩,
          fun r hr hrq => (hs i).2 r hr (by rw [hq]; exact dvd_mul_of_dvd_right hrq _)⟩
      · simpa [v,h] using hs j
    have he : Function.update v i (p * v i) = u := by simp [v, ← hq]
    have he' : p * (∏ j, v j) = ∏ j, u j := by
      conv_rhs => rw [← he, prod_update_of_mem (mem_univ i)]
      rw [mul_assoc, ← prod_update_of_mem (mem_univ i) v (v i)]
      simp
    have hv0 : 0 < ∏ j, v j := prod_pos fun j _ =>
      (mem_Icc.mp (mem_filter.mp (Fintype.mem_piFinset.mp hv j)).1).1
    refine mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨v,hv,
      mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,Nat.le_floor ?_⟩,
        hp,(hs i).2 p hp (by rw [hq]; exact dvd_mul_right _ _)⟩,he⟩⟩⟩
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < ↑(∏ j, v j))).mpr
    exact_mod_cast he'.le.trans h2
  have hc : A.card ≤ ∑ _i : Fin k, ∑ v ∈ V, (primes t (Y v)).card :=
    (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun i _ =>
      card_biUnion_le.trans (sum_le_sum fun v _ => card_image_le)))
  have hm : (∑ v ∈ V, ((∏ j, v j : ℕ) : ℝ)⁻¹) ≤ ((d : ℝ)+2)^k := by
    have h := pow_le_pow_left₀ (by positivity)
      (mass t d hl ht S (fun _ hn => mem_filter.mp hn)) k
    have e := prod_univ_sum (fun _ : Fin k => S) (fun _ n => (n : ℝ)⁻¹)
    simp only [prod_const,card_univ,Fintype.card_fin] at e
    rw [e] at h
    simpa only [V,Nat.cast_prod,prod_inv_distrib] using h
  calc
    _ ≤ (↑(∑ _i : Fin k, ∑ v ∈ V, (primes t (Y v)).card) : ℝ) * log t :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by linarith)
    _ ≤ ∑ _i : Fin k, ∑ v ∈ V, log 4 * Y v := by
      push_cast
      simp only [sum_mul]
      exact sum_le_sum fun _ _ => sum_le_sum fun v _ => countP t ht _ (by unfold Y; positivity)
    _ = k * (log 4 * (2 * (X : ℝ))) * ∑ v ∈ V, ((∏ j, v j : ℕ) : ℝ)⁻¹ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]
      simp only [Y,div_eq_mul_inv,mul_sum,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)

private lemma shell (t d k X B : ℕ) (ht : 2 ≤ t) (hl : 1 ≤ log t) (hx : B ≤ X)
    (hb : 3 ≤ B)
    (big : 32 * B * (k * (log 4 * 2) * ((d : ℝ)+2)^k) < log t)
    (A : Finset (Fin k → ℕ))
    (ha : ∀ u ∈ A, (∀ i, u i ∈ Icc 1 (t^d) ∧ rough t (u i)) ∧
      X < B * (∏ i, u i) ∧ (∏ i, u i) ≤ 2 * X) :
    (∑ u ∈ A, (1 : ℝ) / (∏ i, u i : ℕ)) < 1 / 32 := by
  have x0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have h := tuples t d k X B ht hl hx A ha
  calc
    _ ≤ ∑ _u ∈ A, (B : ℝ) / X := by
      apply sum_le_sum
      intro u hu
      have h1 := (ha u hu).2.1
      have hp : 0 < ∏ i, u i := prod_pos fun i _ => (mem_Icc.mp ((ha u hu).1 i).1).1
      apply (div_le_div_iff₀ (by positivity) x0).mpr
      rw [one_mul]
      exact_mod_cast h1.le
    _ < _ := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_lt_div_iff₀ x0 (by norm_num)]
      apply lt_of_mul_lt_mul_right _ (show 0 ≤ log t by linarith)
      nlinarith only [mul_lt_mul_of_pos_left big x0,
        mul_le_mul_of_nonneg_left h (show 0 ≤ 32 * (B : ℝ) by positivity)]

theorem OMA.solution : OMA.R_Erdos387_erdos_387_R1_H2_R2_H4_R1.H1 := by
  intro B k hb hk
  let d := 202 * k ^ 100
  let C := 32 * B * (k * (log 4 * 2) * ((d : ℝ)+2)^k)
  have ev : Tendsto (fun t : ℕ => log t) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ev.eventually (eventually_gt_atTop (max 1 C)))
  refine ⟨max B N, ?_⟩
  intro t ht X A
  have htB := (le_max_left B N).trans ht
  have lt := hN t ((le_max_right B N).trans ht)
  have hx : B ≤ X := htB.trans (Nat.le_self_pow (by positivity) t)
  apply shell t d k X B (by omega) ((le_max_left 1 C).trans lt.le) hx hb
    (lt_of_le_of_lt (le_max_right 1 C) lt) A
  intro u hu
  obtain ⟨hu,h1,h2,hr⟩ := mem_filter.mp hu
  exact ⟨fun i => ⟨Fintype.mem_piFinset.mp hu i,hr i⟩,h1,h2⟩
