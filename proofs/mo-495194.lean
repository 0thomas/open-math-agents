import OMAStatements.S_mo_495194

open OMA.S_mo_495194

namespace MO495194

private noncomputable def e4 : (Fin 4 → ℝ) ≃ₗ[ℝ] V2 where
  toFun f := (⟨f 0, f 2 / 2⟩, ⟨f 1, f 2 / 2 + f 3⟩)
  invFun v := ![v.1.re, v.2.re, 2 * v.1.im, v.2.im - v.1.im]
  map_add' f g := by
    apply Prod.ext <;> apply Complex.ext <;> simp <;> ring
  map_smul' r f := by
    apply Prod.ext <;> apply Complex.ext <;> simp <;> ring
  left_inv f := by
    ext i
    fin_cases i <;> simp <;> ring
  right_inv v := by
    apply Prod.ext <;> apply Complex.ext <;> simp <;> ring

private noncomputable def b4 : Module.Basis (Fin 4) ℝ V2 :=
  Module.Basis.ofEquivFun e4.symm

private theorem sum_b4_eq (f : Fin 4 → ℝ) :
    (∑ i : Fin 4, f i • b4 i) = (⟨f 0, f 2 / 2⟩, ⟨f 1, f 2 / 2 + f 3⟩) := by
  have h1 : (∑ i : Fin 4, f i • b4 i) = e4 f := by
    apply b4.repr.injective
    ext i
    simp only [b4, map_sum, map_smul, Module.Basis.ofEquivFun_repr_apply, e4.symm_apply_apply]
    fin_cases i <;> simp [Fin.sum_univ_four]
  rw [h1]
  rfl

private def Λ : AddSubgroup V2 where
  carrier := {v : V2 | ∃ c : Fin 4 → ℤ, v = ∑ i : Fin 4, (c i : ℝ) • b4 i}
  zero_mem' := ⟨fun _ => 0, by simp⟩
  add_mem' := by
    rintro a b ⟨ca, rfl⟩ ⟨cb, rfl⟩
    refine ⟨fun i => ca i + cb i, ?_⟩
    simp only [Int.cast_add, add_smul, Finset.sum_add_distrib]
  neg_mem' := by
    rintro a ⟨ca, rfl⟩
    refine ⟨fun i => -ca i, ?_⟩
    simp only [Int.cast_neg, neg_smul, Finset.sum_neg_distrib]

private def σ : V2 ≃ₗ[ℂ] V2 where
  toFun v := (v.1, -v.2)
  invFun v := (v.1, -v.2)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' c x := by ext <;> simp
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp

private def ι : ℂ →ₗ[ℂ] V2 where
  toFun z := (z, 0)
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

private noncomputable def e1 : (Fin 2 → ℝ) ≃ₗ[ℝ] ℂ where
  toFun f := ⟨f 0, f 1⟩
  invFun z := ![z.re, z.im]
  map_add' f g := by apply Complex.ext <;> simp
  map_smul' r f := by apply Complex.ext <;> simp
  left_inv f := by ext i; fin_cases i <;> simp
  right_inv z := by apply Complex.ext <;> simp

private noncomputable def b1 : Module.Basis (Fin 2) ℝ ℂ :=
  Module.Basis.ofEquivFun e1.symm

private theorem sum_b1_eq (f : Fin 2 → ℝ) :
    (∑ i : Fin 2, f i • b1 i) = (⟨f 0, f 1⟩ : ℂ) := by
  rw [Fin.sum_univ_two]
  apply Complex.ext <;> simp [b1, e1]

private noncomputable def e2 : (Fin 2 → ℝ) ≃ₗ[ℝ] ℂ where
  toFun f := ⟨2 * f 0, f 1⟩
  invFun z := ![z.re / 2, z.im]
  map_add' f g := by apply Complex.ext <;> simp <;> ring
  map_smul' r f := by apply Complex.ext <;> simp <;> ring
  left_inv f := by ext i; fin_cases i <;> simp <;> ring
  right_inv z := by apply Complex.ext <;> simp <;> ring

private noncomputable def b2 : Module.Basis (Fin 2) ℝ ℂ :=
  Module.Basis.ofEquivFun e2.symm

private theorem sum_b2_eq (f : Fin 2 → ℝ) :
    (∑ i : Fin 2, f i • b2 i) = (⟨2 * f 0, f 1⟩ : ℂ) := by
  rw [Fin.sum_univ_two]
  apply Complex.ext <;> simp [b2, e2] <;> ring

private theorem mem_fixed_iff (z : ℂ) :
    z ∈ fixedLattice Λ ι ↔ ∃ a b : ℤ, z = ⟨(a : ℝ), (b : ℝ)⟩ := by
  change (z, (0 : ℂ)) ∈ Λ ↔ _
  constructor
  · rintro ⟨c, hc⟩
    rw [sum_b4_eq] at hc
    have h1 : z = ⟨(c 0 : ℝ), (c 2 : ℝ) / 2⟩ := congrArg Prod.fst hc
    have h2 : (0 : ℂ) = ⟨(c 1 : ℝ), (c 2 : ℝ) / 2 + (c 3 : ℝ)⟩ := congrArg Prod.snd hc
    have him2 : (0 : ℝ) = (c 2 : ℝ) / 2 + (c 3 : ℝ) := congrArg Complex.im h2
    refine ⟨c 0, -c 3, ?_⟩
    rw [h1]
    apply Complex.ext
    · rfl
    · simp only [Int.cast_neg]
      linarith
  · rintro ⟨a, b, rfl⟩
    refine ⟨![a, 0, 2 * b, -b], ?_⟩
    rw [sum_b4_eq]
    apply Prod.ext <;> apply Complex.ext <;> simp <;> ring

private theorem mem_dual1_fixed_iff (w : ℂ) :
    w ∈ dualLattice1 (fixedLattice Λ ι) ↔ ∃ a b : ℤ, w = ⟨(a : ℝ), (b : ℝ)⟩ := by
  constructor
  · intro hw
    have h1_mem : (⟨1, 0⟩ : ℂ) ∈ fixedLattice Λ ι :=
      (mem_fixed_iff _).mpr ⟨1, 0, by simp⟩
    have hi_mem : (⟨0, 1⟩ : ℂ) ∈ fixedLattice Λ ι :=
      (mem_fixed_iff _).mpr ⟨0, 1, by simp⟩
    rcases hw ⟨1, 0⟩ h1_mem with ⟨b, hb⟩
    rcases hw ⟨0, 1⟩ hi_mem with ⟨a, ha⟩
    have hre : w.re = ((-a : ℤ) : ℝ) := by
      simp only [pairing1, Complex.mul_im, Complex.conj_re, Complex.conj_im, mul_zero, zero_add,
        mul_neg, mul_one] at ha
      push_cast
      linarith
    have him : w.im = (b : ℝ) := by
      simp only [pairing1, Complex.mul_im, Complex.conj_re, Complex.conj_im, neg_zero, mul_zero,
        add_zero, mul_one] at hb
      linarith
    exact ⟨-a, b, Complex.ext hre him⟩
  · rintro ⟨a, b, rfl⟩ z hz
    rcases (mem_fixed_iff z).mp hz with ⟨u, v, rfl⟩
    refine ⟨b * u - a * v, ?_⟩
    simp only [pairing1, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    push_cast
    ring

private theorem mem_fixed_dual_iff (z : ℂ) :
    z ∈ fixedLattice (dualLattice Λ) ι ↔ ∃ a b : ℤ, z = ⟨2 * (a : ℝ), (b : ℝ)⟩ := by
  change (z, (0 : ℂ)) ∈ dualLattice Λ ↔ _
  constructor
  · intro hz
    have hv1 : ((⟨1, 0⟩ : ℂ), (0 : ℂ)) ∈ Λ := by
      refine ⟨![1, 0, 0, 0], ?_⟩
      rw [sum_b4_eq]
      apply Prod.ext <;> apply Complex.ext <;> simp
    have hv3 : ((⟨0, 1 / 2⟩ : ℂ), (⟨0, 1 / 2⟩ : ℂ)) ∈ Λ := by
      refine ⟨![0, 0, 1, 0], ?_⟩
      rw [sum_b4_eq]
      apply Prod.ext <;> apply Complex.ext <;> simp
    rcases hz _ hv1 with ⟨b, hb⟩
    rcases hz _ hv3 with ⟨a, ha⟩
    have him : z.im = (b : ℝ) := by
      simp only [pairing, Complex.mul_im, Complex.conj_re, Complex.conj_im, zero_mul,
        Complex.zero_im, add_zero, neg_zero, mul_zero, mul_one] at hb
      linarith
    have hre : z.re = 2 * ((-a : ℤ) : ℝ) := by
      simp only [pairing, Complex.mul_im, Complex.conj_re, Complex.conj_im, zero_mul,
        Complex.zero_im, add_zero, mul_zero] at ha
      push_cast
      linarith
    exact ⟨-a, b, Complex.ext hre him⟩
  · rintro ⟨a, b, rfl⟩ v hv
    rcases hv with ⟨c, rfl⟩
    rw [sum_b4_eq]
    refine ⟨b * c 0 - a * c 2, ?_⟩
    simp only [pairing, Complex.mul_im, Complex.conj_re, Complex.conj_im, zero_mul,
      Complex.zero_im, add_zero]
    push_cast
    ring

end MO495194

theorem OMA.solution : type_of% @OMA.S_mo_495194.main := by
  refine ⟨MO495194.Λ, MO495194.σ, MO495194.σ, MO495194.ι, MO495194.ι, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- IsFullLattice Λ
    exact ⟨MO495194.b4, fun _ => Iff.rfl⟩
  · -- HasStdRiemannForm Λ (d = 2)
    refine ⟨2, by omega, ?_⟩
    rintro u ⟨cu, rfl⟩ v ⟨cv, rfl⟩
    rw [MO495194.sum_b4_eq, MO495194.sum_b4_eq]
    refine ⟨cu 2 * cv 0 - cu 0 * cv 2 + (cu 2 + 2 * cu 3) * cv 1 - cu 1 * (cv 2 + 2 * cv 3), ?_⟩
    simp only [pairing, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    push_cast
    ring
  · -- σ.trans σ = refl
    ext v <;> simp [MO495194.σ]
  · -- pairing (σ w) z = pairing w (σ z)
    intro w z
    simp only [MO495194.σ, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, pairing,
      neg_mul, mul_neg, map_neg, Complex.neg_im]
  · -- σ preserves Λ
    rintro v ⟨c, rfl⟩
    rw [MO495194.sum_b4_eq]
    refine ⟨![c 0, -c 1, c 2, -c 2 - c 3], ?_⟩
    rw [MO495194.sum_b4_eq]
    apply Prod.ext <;> apply Complex.ext <;> simp [MO495194.σ] <;> ring
  · -- Function.Injective ι
    intro a b h
    exact congrArg Prod.fst h
  · -- σ v = v ↔ ∃ z, v = ι z
    intro v
    constructor
    · intro hv
      refine ⟨v.1, ?_⟩
      have h2 : -v.2 = v.2 := congrArg Prod.snd hv
      have hv2 : v.2 = 0 := by
        have : (2 : ℂ) * v.2 = 0 := by linear_combination -h2
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      exact Prod.ext rfl hv2
    · rintro ⟨z, rfl⟩
      simp [MO495194.σ, MO495194.ι]
  · -- Function.Injective ιDual
    intro a b h
    exact congrArg Prod.fst h
  · -- σDual w = w ↔ ∃ z, w = ιDual z
    intro w
    constructor
    · intro hw
      refine ⟨w.1, ?_⟩
      have h2 : -w.2 = w.2 := congrArg Prod.snd hw
      have hw2 : w.2 = 0 := by
        have : (2 : ℂ) * w.2 = 0 := by linear_combination -h2
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      exact Prod.ext rfl hw2
    · rintro ⟨z, rfl⟩
      simp [MO495194.σ, MO495194.ι]
  · -- IsFullLattice1 (fixedLattice Λ ι)
    refine ⟨MO495194.b1, fun z => ?_⟩
    rw [MO495194.mem_fixed_iff]
    constructor
    · rintro ⟨a, b, rfl⟩
      refine ⟨![a, b], ?_⟩
      rw [MO495194.sum_b1_eq]
      simp
    · rintro ⟨c, rfl⟩
      rw [MO495194.sum_b1_eq]
      exact ⟨c 0, c 1, rfl⟩
  · -- IsFullLattice1 (fixedLattice (dualLattice Λ) ιDual)
    refine ⟨MO495194.b2, fun z => ?_⟩
    rw [MO495194.mem_fixed_dual_iff]
    constructor
    · rintro ⟨a, b, rfl⟩
      refine ⟨![a, b], ?_⟩
      rw [MO495194.sum_b2_eq]
      simp
    · rintro ⟨c, rfl⟩
      rw [MO495194.sum_b2_eq]
      exact ⟨c 0, c 1, rfl⟩
  · -- Torus1Isogenous (dualLattice1 (fixedLattice Λ ι)) (fixedLattice (dualLattice Λ) ιDual)
    refine ⟨(2 : ℂ), by norm_num, fun u hu => ?_⟩
    rcases (MO495194.mem_dual1_fixed_iff u).mp hu with ⟨a, b, rfl⟩
    rw [MO495194.mem_fixed_dual_iff]
    refine ⟨a, 2 * b, ?_⟩
    apply Complex.ext <;> simp <;> ring
  · -- ¬ Torus1Iso (dualLattice1 (fixedLattice Λ ι)) (fixedLattice (dualLattice Λ) ιDual)
    rintro ⟨α, _, hα⟩
    have h1_mem : (⟨1, 0⟩ : ℂ) ∈ dualLattice1 (fixedLattice MO495194.Λ MO495194.ι) :=
      (MO495194.mem_dual1_fixed_iff _).mpr ⟨1, 0, by simp⟩
    have hi_mem : (⟨0, 1⟩ : ℂ) ∈ dualLattice1 (fixedLattice MO495194.Λ MO495194.ι) :=
      (MO495194.mem_dual1_fixed_iff _).mpr ⟨0, 1, by simp⟩
    have hα_in : α ∈ fixedLattice (dualLattice MO495194.Λ) MO495194.ι :=
      (hα α).mpr ⟨⟨1, 0⟩, h1_mem, by apply Complex.ext <;> simp⟩
    have hαi_in : α * (⟨0, 1⟩ : ℂ) ∈ fixedLattice (dualLattice MO495194.Λ) MO495194.ι :=
      (hα (α * (⟨0, 1⟩ : ℂ))).mpr ⟨(⟨0, 1⟩ : ℂ), hi_mem, rfl⟩
    rcases (MO495194.mem_fixed_dual_iff α).mp hα_in with ⟨a, b, hα_eq⟩
    rcases (MO495194.mem_fixed_dual_iff (α * (⟨0, 1⟩ : ℂ))).mp hαi_in with ⟨c, _, hαi_eq⟩
    have hb_even : b = -2 * c := by
      have hre := congrArg Complex.re hαi_eq
      rw [hα_eq] at hre
      simp only [Complex.mul_re, mul_zero, mul_one, zero_sub] at hre
      have hZ : (-(b : ℤ) : ℝ) = ((2 * c : ℤ) : ℝ) := by push_cast; linarith
      have hZ' : -b = 2 * c := by exact_mod_cast hZ
      omega
    have hI_in : (⟨0, 1⟩ : ℂ) ∈ fixedLattice (dualLattice MO495194.Λ) MO495194.ι :=
      (MO495194.mem_fixed_dual_iff _).mpr ⟨0, 1, by simp⟩
    rcases (hα ⟨0, 1⟩).mp hI_in with ⟨u, hu, hIu⟩
    rcases (MO495194.mem_dual1_fixed_iff u).mp hu with ⟨x, y, rfl⟩
    have him := congrArg Complex.im hIu
    rw [hα_eq] at him
    simp only [Complex.mul_im] at him
    have hZ : ((1 : ℤ) : ℝ) = ((2 * (a * y - c * x) : ℤ) : ℝ) := by
      rw [hb_even] at him
      push_cast at him ⊢
      linarith
    have hZ' : (1 : ℤ) = 2 * (a * y - c * x) := by exact_mod_cast hZ
    omega
