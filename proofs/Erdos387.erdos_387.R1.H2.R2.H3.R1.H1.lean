import OMAReductions.R_Erdos387_erdos_387_R1_H2_R2_H3_R1

/-! A shell bound by removing one prime factor and applying Chebyshev’s estimate. -/
open Finset Real Filter
open scoped Classical

private noncomputable def roughSet (t N : ℕ) :=
  (Icc 1 N).filter (fun n => ∀ p : ℕ, p.Prime → p ∣ n → t ≤ p)

private lemma roughBound (t d : ℕ) (ht : 2 ≤ t) (hl : 1 ≤ log t) :
    ∑ n ∈ roughSet t (2 * t ^ d), (n : ℝ)⁻¹ ≤ 3 + d := by
  let N := 2 * t ^ d
  let S := roughSet t N
  let T := Icc 1 (t - 1)
  have divides (a b : ℕ × ℕ) (ha : a ∈ S ×ˢ T) (hb : b ∈ S ×ˢ T)
      (e : a.1 * a.2 = b.1 * b.2) : a.1 ∣ b.1 := by
    have cop : a.1.Coprime b.2 := by
      apply Nat.coprime_of_dvd
      intro p hp ha' hb'
      have h := (mem_filter.mp (mem_product.mp ha).1).2 p hp ha'
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_product.mp hb).2
      have := Nat.le_of_dvd h₁ hb'
      omega
    exact cop.dvd_of_dvd_mul_right (e ▸ dvd_mul_right a.1 a.2 : a.1 ∣ b.1 * b.2)
  have inj : Set.InjOn (fun a : ℕ × ℕ => a.1 * a.2) ↑(S ×ˢ T) := by
    intro a ha b hb e
    have eq := Nat.dvd_antisymm (divides a b ha hb e) (divides b a hb ha e.symm)
    have pos := (mem_Icc.mp (mem_filter.mp (mem_product.mp ha).1).1).1
    change a.1 * a.2 = b.1 * b.2 at e
    rw [← eq] at e
    exact Prod.ext eq (Nat.eq_of_mul_eq_mul_left pos e)
  have sub : (S ×ˢ T).image (fun a => a.1 * a.2) ⊆ Icc 1 (N * t) := by
    intro n hn
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
    obtain ⟨h₁,h₂⟩ := mem_product.mp ha
    obtain ⟨l,u⟩ := mem_Icc.mp (mem_filter.mp h₁).1
    obtain ⟨l',u'⟩ := mem_Icc.mp h₂
    exact mem_Icc.mpr ⟨Nat.mul_pos l l', Nat.mul_le_mul u (u'.trans (Nat.sub_le _ _))⟩
  have low := log_add_one_le_harmonic (t - 1)
  rw [Nat.sub_add_cancel (by omega)] at low
  have high := harmonic_le_one_add_log (N * t)
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at low high
  have h := (sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (n : ℝ)⁻¹)
    sub (fun _ _ _ => by positivity)).trans high
  rw [sum_image inj, sum_product] at h
  simp only [Nat.cast_mul, mul_inv, ← mul_sum, ← sum_mul] at h
  have tp : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  dsimp [N] at h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, log_mul (by positivity) tp.ne',
    log_mul (by norm_num) (by positivity), log_pow] at h
  apply le_of_mul_le_mul_right _ (show 0 < log t by linarith)
  refine (mul_le_mul_of_nonneg_left low (by positivity)).trans (h.trans ?_)
  linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

private lemma coverSum {α β : Type} (s : Finset α) (r : Finset β)
    (f : α → ℝ) (g : β → ℝ) (decode : β → α)
    (pos : ∀ b ∈ r, 0 ≤ g b)
    (cov : ∀ a ∈ s, ∃ b ∈ r, decode b = a ∧ f a ≤ g b) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ r, g b := by
  choose enc he hd hw using fun a : ↥s => cov a a.property
  have inj : Set.InjOn enc ↑s.attach := by
    intro a _ b _ e
    exact Subtype.ext ((hd a).symm.trans ((congrArg decode e).trans (hd b)))
  calc
    _ = ∑ a ∈ s.attach, f a.val := (sum_attach s f).symm
    _ ≤ ∑ a ∈ s.attach, g (enc a) := sum_le_sum fun a _ => hw a
    _ = ∑ b ∈ s.attach.image enc, g b := (sum_image inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (image_subset_iff.mpr fun a _ => he a) (fun b hb _ => pos b hb)

private def volume {k : ℕ} (v : Fin k → ℕ) := ∏ i, v i

private noncomputable def codes {k : ℕ} (X : ℕ) (v : Fin k → ℕ) :=
  (univ : Finset (Fin k)) ×ˢ ((Ioc 0 (2 * X / volume v)).filter Nat.Prime)

private lemma codeBound {k : ℕ} (X B : ℕ) (v : Fin k → ℕ) :
    (∑ z ∈ codes X v, (B : ℝ) * log z.2) ≤
      (k * (B : ℝ) * log 4 * 2 * X) * (volume v : ℝ)⁻¹ := by
  have h := Chebyshev.theta_le_log4_mul_x
    (Nat.cast_nonneg (α := ℝ) (2 * X / volume v))
  rw [Chebyshev.theta, Nat.floor_natCast] at h
  unfold codes
  rw [sum_product]
  simp only [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc
    _ ≤ (B : ℝ) * (k * (log 4 * ((↑(2 * X) : ℝ) / volume v))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact h.trans (mul_le_mul_of_nonneg_left (Nat.cast_div_le ..) (by positivity))
    _ = _ := by push_cast; rw [div_eq_mul_inv]; ring

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos387_erdos_387_R1_H2_R2_H3_R1.H1 := by
  intro B k d _ _ hd
  let C : ℝ := k * (B : ℝ) * log 4 * 2
  have ev : Tendsto (fun t : ℕ => log (t : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply Eventually.exists_forall_of_atTop
  filter_upwards [eventually_gt_atTop B, eventually_ge_atTop 2,
    ev.eventually (eventually_ge_atTop 1),
    ev.eventually (eventually_gt_atTop (32 * C * (3 + d) ^ k))] with t htB ht hl hc
  change 1 ≤ log t at hl
  change 32 * C * (3 + d) ^ k < log t at hc
  let X := t ^ d
  have hX : B < X := htB.trans_le (Nat.le_self_pow hd.ne' t)
  have xp : 0 < X := by omega
  let A := (Fintype.piFinset (fun _ : Fin k => Icc 1 (2 * X))).filter
    (fun u => X < B * volume u ∧ volume u ≤ 2 * X ∧
      ∀ p : ℕ, p.Prime → p ∣ volume u → t ≤ p)
  let V := Fintype.piFinset (fun _ : Fin k => roughSet t (2 * X))
  let decode := fun z : Σ _ : Fin k → ℕ, Fin k × ℕ =>
    Function.update z.1 z.2.1 (z.2.2 * z.1 z.2.1)
  have bound : (∑ u ∈ A, (1 / (volume u : ℝ)) * (X * log t)) ≤
      ∑ z ∈ V.sigma (codes X), (B : ℝ) * log z.2.2 := by
    apply coverSum _ _ _ _ decode
    · intro z hz
      have hp := (mem_filter.mp (mem_product.mp (mem_sigma.mp hz).2).2).2
      exact mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast hp.one_lt.le))
    intro u hu
    obtain ⟨hm,lo,hi,hr⟩ := mem_filter.mp hu
    have ne : ∃ i, u i ≠ 1 := by
      by_contra! h
      simp [volume, h] at lo
      omega
    obtain ⟨i,hi'⟩ := ne
    obtain ⟨p,hp,hpi⟩ := Nat.exists_prime_and_dvd hi'
    obtain ⟨q,hq⟩ := hpi
    let v := Function.update u i q
    have eq : volume u = p * volume v := by
      unfold volume v
      rw [prod_update_of_mem (mem_univ i), sdiff_singleton_eq_erase,
        ← mul_prod_erase univ u (mem_univ i), hq, mul_assoc]
    have vp : 0 < volume v := by
      by_contra! h
      rw [eq, Nat.eq_zero_of_le_zero h, mul_zero, mul_zero] at lo
      omega
    have tp := hr p hp (eq.symm ▸ dvd_mul_right p (volume v) : p ∣ volume u)
    refine ⟨⟨v,i,p⟩, mem_sigma.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩, ?_, ?_⟩
    · intro j
      have dv : v j ∣ volume u := by
        rw [eq]
        exact dvd_mul_of_dvd_right (dvd_prod_of_mem v (mem_univ j)) p
      have up : 0 < volume u := by rw [eq]; exact Nat.mul_pos hp.pos vp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos dv up,
        (Nat.le_of_dvd up dv).trans hi⟩, fun r hpr hdr => hr r hpr (hdr.trans dv)⟩
    · exact mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨hp.pos, (Nat.le_div_iff_mul_le vp).mpr (eq.symm.le.trans hi)⟩, hp⟩⟩
    · simp [decode, v, ← hq]
    · change 1 / (volume u : ℝ) * (X * log t) ≤ B * log p
      have up : 0 < (volume u : ℝ) := by rw [eq]; exact_mod_cast Nat.mul_pos hp.pos vp
      have le : (X : ℝ) / volume u ≤ B := (div_le_iff₀ up).mpr (by exact_mod_cast lo.le)
      rw [show 1 / (volume u : ℝ) * (X * log t) = X / (volume u : ℝ) * log t by ring]
      exact mul_le_mul le (log_le_log (by positivity) (by exact_mod_cast tp))
        (by linarith) (by positivity)
  have mass : ∑ v ∈ V, (volume v : ℝ)⁻¹ ≤ (3 + (d : ℝ)) ^ k := by
    have h := prod_univ_sum (fun _ : Fin k => roughSet t (2 * X))
      (fun _ n => (n : ℝ)⁻¹)
    simp only [prod_const, card_univ, Fintype.card_fin, prod_inv_distrib,
      ← Nat.cast_prod] at h
    exact h.symm.le.trans (pow_le_pow_left₀ (by positivity) (roughBound t d ht hl) k)
  rw [← sum_mul, sum_sigma] at bound
  change (∑ u ∈ A, 1 / (volume u : ℝ)) < 1 / 32
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (X : ℝ) * log t from
    mul_nonneg (by positivity) (by linarith))
  refine bound.trans_lt ((sum_le_sum fun v _ => codeBound X B v).trans_lt ?_)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left mass (by positivity)).trans_lt ?_
  change C * X * (3 + (d : ℝ)) ^ k < _
  linarith only [mul_lt_mul_of_pos_left hc (show (0 : ℝ) < X by positivity)]
