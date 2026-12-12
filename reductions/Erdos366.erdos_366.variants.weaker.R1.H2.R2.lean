import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R1

/-!
A cubefull integer has the form a³x with x dividing a². For two consecutive
integers of this form, the cofactors x and y are forced by the cube bases
a and b. The two least modular residues therefore give a test on a and b
alone, without factoring either candidate integer.
-/

namespace OMA.R_Erdos366_erdos_366_variants_weaker_R1_H2_R2

/-- Reciprocity for least residues of modular inverses. -/
def H1 : Prop :=
  ∀ A B : ℕ, 1 < A → 1 < B → A.Coprime B →
    A * (-(A : ZMod B)⁻¹).val + 1 = B * ((B : ZMod A)⁻¹).val

/-- Find two coprime bases whose inverse residues divide the respective squares. -/
def H2 : Prop :=
  ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a.Coprime b ∧
    100000 < a ^ 3 * (-((a ^ 3 : ℕ) : ZMod (b ^ 3))⁻¹).val ∧
    (-((a ^ 3 : ℕ) : ZMod (b ^ 3))⁻¹).val ∣ a ^ 2 ∧
    (((b ^ 3 : ℕ) : ZMod (a ^ 3))⁻¹).val ∣ b ^ 2

theorem inverse_reciprocity : H1 := by
  intro A B hA hB h
  haveI : NeZero A := ⟨by omega⟩
  haveI : NeZero B := ⟨by omega⟩
  let x := (-(A : ZMod B)⁻¹).val
  let y := ((B : ZMod A)⁻¹).val
  have ha : A * x + 1 ≡ B * y [MOD A] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      ZMod.natCast_self, zero_mul, zero_add, Nat.cast_one]
    exact (ZMod.mul_val_inv h.symm).symm
  have hb : A * x + 1 ≡ B * y [MOD B] := by
    unfold x
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      ZMod.natCast_zmod_val, mul_neg, ZMod.coe_mul_inv_eq_one _ h,
      Nat.cast_one, neg_add_cancel, ZMod.natCast_self, zero_mul]
  apply ((Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨ha, hb⟩).eq_of_lt_of_lt
  · have hx : x + 1 ≤ B := ZMod.val_lt _
    have hx' := Nat.mul_le_mul_left A hx
    rw [Nat.mul_add, Nat.mul_one] at hx'
    omega
  · rw [mul_comm A B]
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (by omega)

private theorem full_of_cofactor (a x : ℕ) (hx : x ∣ a ^ 2) : Nat.Full 3 (a ^ 3 * x) := by
  intro p hp
  obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
  have hpa : p ∣ a := by
    rcases hprime.dvd_mul.mp hd with h | h
    · exact hprime.dvd_of_dvd_pow h
    · exact hprime.dvd_of_dvd_pow (dvd_trans h hx)
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpa 3) x

/-- Group each prime exponent into triples and a remainder. Each nonzero
exponent contributes at least one triple, so the remainder fits in a². -/
private theorem extract_cube (n : ℕ) (hn : 1 < n) (hf : Nat.Full 3 n) :
    ∃ a x : ℕ, 1 < a ∧ n = a ^ 3 * x ∧ x ∣ a ^ 2 := by
  let a := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 3)
  let x := ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 3)
  have he : n = a ^ 3 * x := by
    unfold a x
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (show n ≠ 0 by omega)]
    change (∏ p ∈ n.primeFactors, p ^ n.factorization p) = _
    apply Finset.prod_congr rfl
    intro p _
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hx : x ∣ a ^ 2 := by
    unfold a x
    rw [← Finset.prod_pow]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have h3 := ((Nat.mem_primeFactors.mp hp).1.pow_dvd_iff_le_factorization
      (show n ≠ 0 by omega)).mp (hf p hp)
    rw [← pow_mul]
    exact pow_dvd_pow p (by omega)
  refine ⟨a, x, ?_, he, hx⟩
  by_contra! h
  interval_cases a
  · simp at he
    omega
  · simp at hx he
    omega

/-- The first cofactor is already reduced modulo the other cube. If the
first base is larger, use the upper bound on the second cofactor. -/
private theorem cofactor_lt (a b x y : ℕ) (ha : 1 < a) (hb : 1 < b)
    (hx : x ∣ a ^ 2) (hy : y ∣ b ^ 2) (he : a ^ 3 * x + 1 = b ^ 3 * y) :
    x < b ^ 3 := by
  have hb' : b ^ 2 < b ^ 3 := pow_lt_pow_right₀ hb (by decide)
  rcases le_or_gt a b with hab | hab
  · exact (Nat.le_of_dvd (by positivity) hx).trans_lt
      ((Nat.pow_le_pow_left hab 2).trans_lt hb')
  · by_contra! h
    have hy' : y ≤ a ^ 3 := (Nat.le_of_dvd (by positivity) hy).trans
      (hb'.le.trans (Nat.pow_le_pow_left hab.le 3))
    have hs := Nat.mul_le_mul_left (a ^ 3) h
    have ht := Nat.mul_le_mul_left (b ^ 3) hy'
    rw [mul_comm (b ^ 3) (a ^ 3)] at ht
    omega

/-- Every pair from the original question gives bases passing the residue test. -/
theorem bases_of_pair : OMA.R_Erdos366_erdos_366_variants_weaker_R1.H2 → H2 := by
  rintro ⟨n, hn, hf, hg⟩
  obtain ⟨a, x, ha, hax, hx⟩ := extract_cube n (by omega) hf
  obtain ⟨b, y, hb, hby, hy⟩ := extract_cube (n + 1) (by omega) hg
  have he : a ^ 3 * x + 1 = b ^ 3 * y := by omega
  have hc : (a ^ 3).Coprime (b ^ 3) :=
    Nat.Coprime.of_dvd (show a ^ 3 ∣ n from ⟨x, hax⟩)
      (show b ^ 3 ∣ n + 1 from ⟨y, hby⟩) (by simp [Nat.Coprime])
  have hab : a.Coprime b := hc.of_dvd (dvd_pow_self a (by decide : 3 ≠ 0))
    (dvd_pow_self b (by decide : 3 ≠ 0))
  have hA : 1 < a ^ 3 := one_lt_pow₀ ha (by decide)
  have hB : 1 < b ^ 3 := one_lt_pow₀ hb (by decide)
  haveI : NeZero (b ^ 3) := ⟨by omega⟩
  let u := (-((a ^ 3 : ℕ) : ZMod (b ^ 3))⁻¹).val
  let v := (((b ^ 3 : ℕ) : ZMod (a ^ 3))⁻¹).val
  have hu : a ^ 3 * u + 1 = b ^ 3 * v := inverse_reciprocity _ _ hA hB hc
  have hm : a ^ 3 * x + 1 ≡ a ^ 3 * u + 1 [MOD b ^ 3] := by
    rw [he, hu]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
  have hxu : x = u :=
    (Nat.ModEq.cancel_left_of_coprime hc.symm (hm.add_right_cancel' 1)).eq_of_lt_of_lt
      (cofactor_lt a b x y ha hb hx hy he) (ZMod.val_lt _)
  have hyv : y = v := Nat.eq_of_mul_eq_mul_left (by omega : 0 < b ^ 3)
    (by rw [← he, ← hu, hxu])
  rw [hxu] at hx hax
  rw [hyv] at hy
  rw [hax] at hn
  exact ⟨a, b, ha, hb, hab, hn, hx, hy⟩

theorem main : H1 → H2 → OMA.R_Erdos366_erdos_366_variants_weaker_R1.H2 := by
  rintro h ⟨a, b, ha, hb, hab, hsize, hx, hy⟩
  have he := h (a ^ 3) (b ^ 3) (one_lt_pow₀ ha (by decide))
    (one_lt_pow₀ hb (by decide)) ((hab.pow_left 3).pow_right 3)
  refine ⟨_, hsize, full_of_cofactor a _ hx, ?_⟩
  rw [he]
  exact full_of_cofactor b _ hy

end OMA.R_Erdos366_erdos_366_variants_weaker_R1_H2_R2
