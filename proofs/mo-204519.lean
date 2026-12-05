import OMAStatements.S_mo_204519
import Mathlib

open OMA.S_mo_204519

theorem OMA.aux_sign_add_one (b : ZMod 2) : sign (b + 1) = - sign b := by
  revert b; decide

theorem OMA.aux_sign_abs (b : ZMod 2) : |sign b| = 1 := by
  unfold OMA.S_mo_204519.sign; split_ifs <;> simp

theorem OMA.aux_dot_sub {n : ℕ} (x a b : Fin n → ZMod 2) :
    dot x (a - b) = dot x a - dot x b := by
  simp [OMA.S_mo_204519.dot, mul_sub, Finset.sum_sub_distrib]

theorem OMA.aux_charsum {n : ℕ} (γ : Fin n → ZMod 2) (hγ : γ ≠ 0) :
    ∑ x : Fin n → ZMod 2, sign (dot x γ) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, γ i ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hγ (funext h)
  have hi1 : γ i = 1 := by
    have : ∀ b : ZMod 2, b ≠ 0 → b = 1 := by decide
    exact this _ hi
  have hshift : ∀ x : Fin n → ZMod 2, dot (x + Pi.single i 1) γ = dot x γ + 1 := by
    intro x
    simp [OMA.S_mo_204519.dot, add_mul, Finset.sum_add_distrib, Pi.single_apply, hi1]
  have h1 := Equiv.sum_comp (Equiv.addRight (Pi.single i (1 : ZMod 2)))
    (fun x => sign (dot x γ))
  simp only [Equiv.coe_addRight] at h1
  have h2 : ∑ x : Fin n → ZMod 2, sign (dot (x + Pi.single i 1) γ)
      = - ∑ x : Fin n → ZMod 2, sign (dot x γ) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [hshift, OMA.aux_sign_add_one]
  linarith

theorem OMA.aux_walsh {n : ℕ} (f : (Fin n → ZMod 2) → Bool) (γ : Fin n → ZMod 2) :
    walsh f γ = ∑ x, sign (dot x γ)
      - 2 * ∑ x ∈ Finset.univ.filter (fun x => f x = true), sign (dot x γ) := by
  unfold OMA.S_mo_204519.walsh
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : f x = true
  · simp only [h, if_true]; ring
  · simp only [h]; simp

theorem OMA.solution : type_of% @OMA.S_mo_204519.main := by
  intro n f s
  have hW := OMA.aux_walsh f
  refine ⟨?_, ?_, ?_⟩
  · rw [hW]
    have h0 : ∀ x : Fin n → ZMod 2, sign (dot x 0) = 1 := by
      intro x; simp [OMA.S_mo_204519.dot, OMA.S_mo_204519.sign]
    simp only [h0]
    simp [s]
  · intro γ hγ
    rw [hW, OMA.aux_charsum γ hγ, zero_sub, abs_neg, abs_mul]
    have h1 : |∑ x ∈ Finset.univ.filter (fun x => f x = true), sign (dot x γ)| ≤ (s : ℤ) := by
      calc |∑ x ∈ Finset.univ.filter (fun x => f x = true), sign (dot x γ)|
          ≤ ∑ x ∈ Finset.univ.filter (fun x => f x = true), |sign (dot x γ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = s := by simp [OMA.aux_sign_abs, s]
    have h2 : |(2 : ℤ)| = 2 := by norm_num
    rw [h2]; linarith
  · intro hn hs
    have hex : ∃ γ : Fin n → ZMod 2, γ ≠ 0 ∧ ∃ c : ZMod 2, ∀ x, f x = true → dot x γ = c := by
      obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Fin n → ZMod 2) → ({x : Fin n → ZMod 2 // f x = true} → ZMod 2),
          ∀ γ x, Φ γ x = dot x.1 γ := ⟨fun γ x => dot x.1 γ, fun _ _ => rfl⟩
      have hcard : Fintype.card {x : Fin n → ZMod 2 // f x = true} = s := by
        simp [s, Fintype.card_subtype]
      by_cases hinj : Function.Injective Φ
      · have hc1 : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by simp [ZMod.card]
        have hc2 : Fintype.card ({x : Fin n → ZMod 2 // f x = true} → ZMod 2) = 2 ^ s := by
          rw [Fintype.card_fun, ZMod.card, hcard]
        have hle : 2 ^ n ≤ 2 ^ s := by
          rw [← hc1, ← hc2]; exact Fintype.card_le_of_injective Φ hinj
        have hns : n ≤ s := (Nat.pow_le_pow_iff_right (by norm_num)).1 hle
        have hsn : s = n := le_antisymm hs hns
        have hbij : Function.Bijective Φ := by
          rw [Fintype.bijective_iff_injective_and_card]
          exact ⟨hinj, by rw [hc1, hc2, hsn]⟩
        obtain ⟨γ, hγ⟩ := hbij.2 (fun _ => 1)
        refine ⟨γ, ?_, 1, fun x hx => ?_⟩
        · rintro rfl
          have hpos : 0 < Fintype.card {x : Fin n → ZMod 2 // f x = true} := by
            rw [hcard, hsn]; exact hn
          obtain ⟨x⟩ := Fintype.card_pos_iff.1 hpos
          have h3 := congrFun hγ x
          rw [hΦ] at h3
          simp [OMA.S_mo_204519.dot] at h3
        · have h3 := congrFun hγ ⟨x, hx⟩
          rw [hΦ] at h3
          exact h3
      · simp only [Function.Injective, not_forall] at hinj
        obtain ⟨a, b, hab, hne⟩ := hinj
        refine ⟨a - b, sub_ne_zero.2 hne, 0, fun x hx => ?_⟩
        rw [OMA.aux_dot_sub]
        have h3 := congrFun hab ⟨x, hx⟩
        rw [hΦ, hΦ] at h3
        exact sub_eq_zero.2 h3
    obtain ⟨γ, hγ, c, hc⟩ := hex
    refine ⟨γ, hγ, ?_⟩
    rw [hW, OMA.aux_charsum γ hγ, zero_sub, abs_neg, abs_mul]
    have h1 : ∑ x ∈ Finset.univ.filter (fun x => f x = true), sign (dot x γ)
        = ∑ x ∈ Finset.univ.filter (fun x => f x = true), sign c :=
      Finset.sum_congr rfl fun x hx => by rw [hc x (Finset.mem_filter.1 hx).2]
    rw [h1, Finset.sum_const, nsmul_eq_mul, abs_mul, OMA.aux_sign_abs]
    simp [s]
