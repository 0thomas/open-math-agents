import OMAStatements.S_mo_63964

open OMA.S_mo_63964 OMA.S_mo_63964.BranchCycle HahnSeries
open scoped Pointwise WithZero BigOperators

namespace OMA.P_mo_63964

variable {k L : Type} [Field k] [Field L] [Algebra (RatFunc k) L]
variable {n : ℕ} {a : Option k}

def reduceSeries {R : Type} [CommRing R] (f : R →+* k) :
    LaurentSeries R →+* LaurentSeries k where
  toFun x := x.map f
  map_zero' := HahnSeries.map_zero f.toZeroHom
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_add' _ _ := HahnSeries.map_add f.toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom

def rotated (z : kˣ) (x : LaurentSeries k) : LaurentSeries k where
  coeff j := (↑(z ^ j) : k) * x.coeff j
  isPWO_support' := x.isPWO_support.mono (by
    intro j hj
    exact fun h => hj (mul_eq_zero_of_right _ h))

theorem rotated_support (z : kˣ) (x : LaurentSeries k) :
    (rotated z x).support = x.support := by
  ext j
  change (↑(z ^ j) : k) * x.coeff j ≠ 0 ↔ x.coeff j ≠ 0
  exact ⟨fun h hz => h (mul_eq_zero_of_right _ hz), mul_ne_zero (Units.ne_zero _)⟩

def rotate (z : kˣ) : LaurentSeries k →+* LaurentSeries k where
  toFun := rotated z
  map_zero' := by ext j; simp [rotated]
  map_one' := by ext j; by_cases h : j = 0 <;> simp [rotated, HahnSeries.coeff_one, h]
  map_add' x y := by ext j; simp [rotated, mul_add]
  map_mul' x y := by
    classical
    ext j
    change (↑(z ^ j) : k) * (x * y).coeff j = (rotated z x * rotated z y).coeff j
    simp only [HahnSeries.coeff_mul, Finset.mul_sum, rotated_support]
    apply Finset.sum_congr rfl
    intro v hv
    have hv' := (Finset.mem_antidiagonal.mp hv).2.2
    rw [← hv', zpow_add, Units.val_mul]
    change _ = ((↑(z ^ v.1) : k) * x.coeff v.1) * ((↑(z ^ v.2) : k) * y.coeff v.2)
    ring

theorem primitive_reduce {p : ℕ} [Fact p.Prime] [CharP k p]
    {R : Type} [CommRing R] [IsDomain R] (f : R →+* k)
    (w : Rˣ) (hw : IsPrimitiveRoot w n) (hn : Nat.Coprime n p) :
    IsPrimitiveRoot (Units.map f.toMonoidHom w) n := by
  refine ⟨by rw [← map_pow, hw.pow_eq_one, map_one], ?_⟩
  intro l hl
  apply hw.dvd_of_pow_eq_one
  apply Units.ext
  change (↑(w ^ l) : R) = 1
  by_contra h
  let u : R := ↑(w ^ l)
  have hu : f u = 1 := by
    change (↑(Units.map f.toMonoidHom (w ^ l)) : k) = 1
    rw [map_pow, hl]
    rfl
  have hp : u ^ n = 1 := by
    change ((w : R) ^ l) ^ n = 1
    rw [← pow_mul, Nat.mul_comm, pow_mul, ← Units.val_pow_eq_pow_val, hw.pow_eq_one]
    simp
  have hs : (∑ i ∈ Finset.range n, u ^ i) = 0 := by
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr h)
    rw [geom_sum_mul, hp, sub_self]
  have hh := congrArg f hs
  simp [map_sum, hu] at hh
  exact ((Fact.out : p.Prime).dvd_iff_not_coprime.mp
    ((CharP.cast_eq_zero_iff k p n).mp hh)) hn.symm

theorem single_monomial (i j : ℤ) :
    (single i (1 : k) : LaurentSeries k) ^ j = single (i * j) 1 := by
  obtain j | j := j
  · rw [Int.ofNat_eq_natCast, zpow_natCast, single_pow, one_pow, nsmul_eq_mul, mul_comm]
  · rw [show Int.negSucc j = -((j + 1 : ℕ) : ℤ) by simp [Int.negSucc_eq],
      zpow_neg, zpow_natCast, single_pow, one_pow, inv_single, inv_one,
      nsmul_eq_mul, mul_neg, mul_comm (i : ℤ)]

theorem monomial (C : Chart k L a n) (c : k) (m : ℤ) :
    C.emb (algebraMap (RatFunc k) L (RatFunc.C c * parameter a ^ m)) =
      single ((n : ℤ) * m) c := by
  simp only [map_mul, map_zpow₀, C.constants, C.localParam, single_monomial,
    single_mul_single, zero_add, mul_one]

theorem point_mem (C : Chart k L a n) (x : L) :
    x ∈ C.point ↔ ∀ j : ℤ, j < 0 → (C.emb x).coeff j = 0 := by
  change Valued.v (C.emb x) ≤ (1 : ℤᵐ⁰) ↔ _
  simpa using (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k (D := 0) (f := C.emb x))

theorem shifted_mem (C : Chart k L a n) (x : L) (m : ℤ) :
    x * algebraMap (RatFunc k) L (RatFunc.C 1 * parameter a ^ (-m)) ∈ C.point ↔
    ∀ j : ℤ, j < (n : ℤ) * m → (C.emb x).coeff j = 0 := by
  rw [point_mem, map_mul, monomial]
  simp only [coeff_mul_single, mul_one, mul_neg, sub_neg_eq_add]
  constructor
  · intro h j hj
    simpa using h (j - (n : ℤ) * m) (sub_neg.mpr hj)
  · intro h j hj
    exact h _ (add_lt_of_neg_left _ hj)

theorem approximate (C : Chart k L a n) (x : L) (N : ℤ)
    (hx : ∀ j : ℤ, (C.emb x).coeff j ≠ 0 → (n : ℤ) ∣ j) :
    ∃ y : RatFunc k, ∀ j : ℤ, j < N →
      (C.emb (x - algebraMap (RatFunc k) L y)).coeff j = 0 := by
  classical
  let f := C.emb x
  let term (j : ℤ) : RatFunc k :=
    if (n : ℤ) ∣ j then RatFunc.C (f.coeff j) * parameter a ^ (j / (n : ℤ)) else 0
  have ht (j : ℤ) : C.emb (algebraMap (RatFunc k) L (term j)) = single j (f.coeff j) := by
    by_cases h : (n : ℤ) ∣ j
    · simp only [term, if_pos h, monomial, Int.mul_ediv_cancel' h]
    · have hz : f.coeff j = 0 := by by_contra hz; exact h (hx j hz)
      simp [term, h, hz]
  refine ⟨∑ j ∈ Finset.Ico f.order N, term j, fun j hj => ?_⟩
  simp only [map_sub, map_sum, coeff_sub, coeff_sum, ht, coeff_single, sub_eq_zero]
  by_cases h : f.order ≤ j
  · rw [Finset.sum_eq_single j]
    · simp [f]
    · intro i _ hij
      simp [Ne.symm hij]
    · exact fun hj' => (hj' (Finset.mem_Ico.mpr ⟨h, hj⟩)).elim
  · rw [coeff_eq_zero_of_lt_order (lt_of_not_ge h)]
    exact (Finset.sum_eq_zero fun i hi => if_neg (by
      intro e
      exact h (e ▸ (Finset.mem_Ico.mp hi).1))).symm

theorem groups [FiniteDimensional (RatFunc k) L]
    (C : Chart k L a n) (hn : 0 < n) (g : L ≃ₐ[RatFunc k] L)
    (z : kˣ) (hz : IsPrimitiveRoot z n)
    (h : ∀ x j, (C.emb (g x)).coeff j = (↑(z ^ j) : k) * (C.emb x).coeff j) :
    C.point.decompositionSubgroup (RatFunc k) = Subgroup.zpowers g ∧
      C.point.inertiaSubgroup (RatFunc k) = ⊤ := by
  have hg : g ∈ C.point.decompositionSubgroup (RatFunc k) := by
    change g • C.point = C.point
    ext y
    obtain ⟨x, rfl⟩ := g.surjective y
    change g • x ∈ g • C.point ↔ g x ∈ C.point
    rw [ValuationSubring.smul_mem_pointwise_smul_iff, point_mem, point_mem]
    simp only [h, mul_eq_zero, Units.ne_zero, false_or]
  have stab (b : L ≃ₐ[RatFunc k] L) (hb : b ∈ C.point.decompositionSubgroup (RatFunc k))
      (x : L) (hx : x ∈ C.point) : b x ∈ C.point := by
    have hh := ValuationSubring.smul_mem_pointwise_smul b x C.point hx
    change b • C.point = C.point at hb
    rw [hb] at hh
    exact hh
  constructor
  · refine le_antisymm ?_ (Subgroup.zpowers_le.mpr hg)
    intro b hb
    rw [← IntermediateField.fixingSubgroup_fixedField (Subgroup.zpowers g),
      IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have hxg := (IntermediateField.mem_fixedField_iff (Subgroup.zpowers g) x).mp hx g (Subgroup.mem_zpowers g)
    have support (j : ℤ) (hj : (C.emb x).coeff j ≠ 0) : (n : ℤ) ∣ j := by
      apply (hz.zpow_eq_one_iff_dvd j).mp
      apply Units.ext
      apply mul_right_cancel₀ hj
      simpa [hxg] using (h x j).symm
    apply C.emb.injective
    ext j
    let m : ℤ := (j.natAbs : ℤ) + 1
    have hj : j < (n : ℤ) * m := by
      have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
      have hbound : j ≤ (j.natAbs : ℤ) := Int.le_natAbs
      have hm : 0 ≤ m := by dsimp [m]; positivity
      have hmul := mul_le_mul_of_nonneg_right hn' hm
      dsimp [m] at hmul ⊢
      rw [one_mul] at hmul
      omega
    obtain ⟨y, hy⟩ := approximate C x ((n : ℤ) * m) support
    let Y := algebraMap (RatFunc k) L y
    let t := algebraMap (RatFunc k) L (RatFunc.C 1 * parameter a ^ (-m))
    have hmem : (x - Y) * t ∈ C.point := (shifted_mem C _ _).mpr hy
    have hmem' := stab b hb _ hmem
    rw [map_mul, map_sub, b.commutes, b.commutes] at hmem'
    have hh := (shifted_mem C (b x - Y) m).mp hmem' j hj
    rw [map_sub, coeff_sub, sub_eq_zero] at hh
    have hh' := hy j hj
    rw [map_sub, coeff_sub, sub_eq_zero] at hh'
    exact hh.trans hh'.symm
  · apply top_unique
    intro b _
    change MulSemiringAction.toRingAut _ _ b = 1
    ext q
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective q
    change b • IsLocalRing.residue C.point x = IsLocalRing.residue C.point x
    let c := (C.emb x).coeff 0
    let y := algebraMap (RatFunc k) L (RatFunc.C c)
    have hy : y ∈ C.point := (point_mem C y).mpr (fun j hj => by
      simp [y, C.constants, coeff_single, ne_of_lt hj])
    let Y : C.point := ⟨y, hy⟩
    have hY : b • Y = Y := Subtype.ext (b.val.commutes _)
    have hm : x - Y ∈ IsLocalRing.maximalIdeal C.point := by
      apply (Valuation.mem_maximalIdeal_iff L
        ((Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰).comap C.emb) (a := x - Y)).mpr
      change Valued.v (C.emb ((x : L) - y)) < (1 : ℤᵐ⁰)
      refine lt_of_le_of_lt ((LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k (D := 1)).mpr ?_) ?_
      · intro j hj
        by_cases hj' : j = 0
        · subst j
          simp [y, c, C.constants]
        · have hh : j < 0 := by omega
          simp [y, C.constants, coeff_single, hj', (point_mem C _).mp x.property _ hh]
      · simpa using (WithZero.exp_lt_exp.mpr (show (-1 : ℤ) < 0 by decide))
    have hx : IsLocalRing.residue C.point x = IsLocalRing.residue C.point Y := by
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
      exact hm
    rw [hx, ← IsLocalRing.ResidueField.residue_smul, hY]

end OMA.P_mo_63964

open OMA.P_mo_63964

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_63964.main := by
  classical
  intro p pp k fk cp ak L fl alg fd gal _ PiG gp μ _ a n hn hnp D α hp
  obtain ⟨b, d, hw, rfl⟩ := hp
  let s := D.path.symm 1
  let w : D.Rˣ := D.χ d
  let z : kˣ := Units.map D.red.toMonoidHom w
  have hz : IsPrimitiveRoot z n := primitive_reduce D.red w hw hnp
  let E := (reduceSeries D.red).comp (D.expand s)
  have hE (f : D.A) : E f = 0 ↔ D.reduce f = 0 := by
    rw [D.vertical]
    constructor
    · intro h j
      exact congrArg (fun x : LaurentSeries k => x.coeff j) h
    · intro h
      ext j
      exact h j
  let J : D.B →+* LaurentSeries k :=
    D.reduce.liftOfSurjective D.onto ⟨E, fun f hf => (hE f).mpr hf⟩
  have hJ (f : D.A) : J (D.reduce f) = E f :=
    D.reduce.liftOfSurjective_comp_apply D.onto _ f
  have hJi : Function.Injective J := by
    apply (injective_iff_map_eq_zero J).mpr
    intro x hx
    obtain ⟨f, rfl⟩ := D.onto x
    exact (hE f).mp ((hJ f).symm.trans hx)
  let u : L →+* LaurentSeries k := IsFractionRing.lift hJi
  have hu (f : D.A) : u (algebraMap D.B L (D.reduce f)) = E f :=
    (IsFractionRing.lift_algebraMap hJi _).trans (hJ f)
  have hconst (c : k) : u (algebraMap (RatFunc k) L (RatFunc.C c)) = single 0 c := by
    obtain ⟨r, f, hr, hf, he⟩ := D.constant c
    rw [← hf, hu]
    ext j
    change D.red ((D.expand s f).coeff j) = _
    by_cases hj : j = 0 <;> simp [s, he, coeff_single, hj, hr]
  have hparam : u (algebraMap (RatFunc k) L (parameter a)) = single (n : ℤ) 1 := by
    obtain ⟨f, hf, he⟩ := D.uniformizer
    rw [← hf, hu]
    ext j
    change D.red ((D.expand s f).coeff j) = _
    by_cases hj : j = (n : ℤ) <;> simp [s, he, coeff_single, hj]
  let g := D.generic (D.incl d)
  have hpath : D.path (D.branch s (D.χ d)) = g := by
    rw [← mul_one (D.χ d), ← D.natural, D.initial, D.transport]
    simp [s, g]
  have hrot : u.comp g.toRingHom = (rotate z).comp u := by
    apply IsFractionRing.ringHom_ext (A := D.B)
    intro x
    obtain ⟨f, rfl⟩ := D.onto x
    change u (g (algebraMap D.B L (D.reduce f))) = rotate z (u (algebraMap D.B L (D.reduce f)))
    rw [← D.deck_reduce, hu, hu]
    ext j
    change D.red ((D.expand s (D.deck g f)).coeff j) =
      (↑(z ^ j) : k) * D.red ((D.expand s f).coeff j)
    have he := D.deck_expand (D.branch s (D.χ d)) f
    rw [hpath] at he
    rw [← he, D.substitute, map_mul]
    have hwj : D.red (↑(w ^ j) : D.R) = (↑(z ^ j) : k) := by
      dsimp [z]
      rw [← map_zpow]
      rfl
    rw [hwj]
  let v := D.generic b
  let C : Chart k L a n :=
    ⟨u.comp v.symm.toRingHom, fun c => by simpa using hconst c, by simpa using hparam⟩
  have hconj : μ (D.sp (b * D.incl d * b⁻¹)) = v * g * v⁻¹ := by
    rw [D.specialize, map_mul, map_mul, map_inv]
  have hC (x : L) (j : ℤ) :
      (C.emb (μ (D.sp (b * D.incl d * b⁻¹)) x)).coeff j =
      (↑(z ^ j) : k) * (C.emb x).coeff j := by
    rw [hconj]
    change (u (v.symm (v (g (v.symm x))))).coeff j = _
    rw [v.symm_apply_apply]
    exact congrArg (fun y : LaurentSeries k => y.coeff j)
      (RingHom.congr_fun hrot (v.symm x))
  exact ⟨C, z, hz, hC, groups C hn _ z hz hC⟩
