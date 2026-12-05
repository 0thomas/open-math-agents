import OMAStatements.S_mo_322231
import Mathlib

namespace OMA.Aux_mo_322231

open OMA.S_mo_322231

/-- Squares modulo `5`. -/
lemma sq5 (x : ℤ) :
    (5 ∣ x ∧ x ^ 2 % 5 = 0) ∨ (¬ (5 ∣ x) ∧ (x ^ 2 % 5 = 1 ∨ x ^ 2 % 5 = 4)) := by
  have h : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  have e : x ^ 2 % 5 = (x % 5) * (x % 5) % 5 := by rw [pow_two, Int.mul_emod]
  rcases h with h | h | h | h | h
  · left; exact ⟨by omega, by rw [e, h]; rfl⟩
  · right; exact ⟨by omega, by rw [e, h]; left; rfl⟩
  · right; exact ⟨by omega, by rw [e, h]; right; rfl⟩
  · right; exact ⟨by omega, by rw [e, h]; right; rfl⟩
  · right; exact ⟨by omega, by rw [e, h]; left; rfl⟩

lemma bound (a b : ℤ) (n : ℕ) (h : a ^ 2 + b = n) (hb : 0 ≤ b) :
    a ∈ Set.Icc (-(n : ℤ)) n := by
  rw [Set.mem_Icc]
  constructor <;> nlinarith [sq_nonneg a, sq_nonneg (a - 1), sq_nonneg (a + 1)]

lemma fin25 (n : ℕ) : (R25 n).Finite := by
  apply Set.Finite.subset ((Set.finite_Icc (-(n : ℤ)) n).prod (Set.finite_Icc (-(n : ℤ)) n))
  rintro ⟨x, y⟩ h
  have h' : x ^ 2 + 25 * y ^ 2 = n := h
  exact Set.mem_prod.mpr ⟨bound x (25 * y ^ 2) n h' (by positivity),
    bound y (x ^ 2 + 24 * y ^ 2) n (by linarith) (by positivity)⟩

lemma fin2 (n : ℕ) : (R2 n).Finite := by
  apply Set.Finite.subset ((Set.finite_Icc (-(n : ℤ)) n).prod (Set.finite_Icc (-(n : ℤ)) n))
  rintro ⟨x, y⟩ h
  have h' : x ^ 2 + y ^ 2 = n := h
  exact Set.mem_prod.mpr ⟨bound x (y ^ 2) n h' (by positivity),
    bound y (x ^ 2) n (by linarith) (by positivity)⟩

lemma case14 (n : ℕ) (hn : n % 5 = 1 ∨ n % 5 = 4) :
    2 * (R25 n).ncard = (R2 n).ncard := by
  have hn' : (n : ℤ) % 5 = 1 ∨ (n : ℤ) % 5 = 4 := by omega
  have key : R2 n = (fun p : ℤ × ℤ => (p.1, 5 * p.2)) '' R25 n ∪
      (fun p : ℤ × ℤ => (5 * p.2, p.1)) '' R25 n := by
    ext ⟨x, y⟩
    simp only [Set.mem_union, Set.mem_image, Prod.mk.injEq, Prod.exists]
    constructor
    · intro h
      have h' : x ^ 2 + y ^ 2 = n := h
      rcases sq5 x with ⟨hx, hx2⟩ | ⟨hx, hx2⟩ <;> rcases sq5 y with ⟨hy, hy2⟩ | ⟨hy, hy2⟩
      · exfalso; omega
      · right
        obtain ⟨k, rfl⟩ := hx
        refine ⟨y, k, ?_, rfl, rfl⟩
        show y ^ 2 + 25 * k ^ 2 = n
        linarith
      · left
        obtain ⟨k, rfl⟩ := hy
        refine ⟨x, k, ?_, rfl, rfl⟩
        show x ^ 2 + 25 * k ^ 2 = n
        linarith
      · exfalso; omega
    · rintro (⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩)
      · have h' : a ^ 2 + 25 * b ^ 2 = n := hab
        show a ^ 2 + (5 * b) ^ 2 = n
        linarith
      · have h' : a ^ 2 + 25 * b ^ 2 = n := hab
        show (5 * b) ^ 2 + a ^ 2 = n
        linarith
  have disj : Disjoint ((fun p : ℤ × ℤ => (p.1, 5 * p.2)) '' R25 n)
      ((fun p : ℤ × ℤ => (5 * p.2, p.1)) '' R25 n) := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨a, b⟩, hab, rfl⟩ ⟨⟨c, d⟩, hcd, hEq⟩
    have h1 : a ^ 2 + 25 * b ^ 2 = n := hab
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨e1, e2⟩ := hEq
    rcases sq5 a with ⟨hx, hx2⟩ | ⟨hx, hx2⟩
    · omega
    · exact hx ⟨d, e1.symm⟩
  have inj1 : Function.Injective (fun p : ℤ × ℤ => (p.1, 5 * p.2)) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.1, by omega⟩
  have inj2 : Function.Injective (fun p : ℤ × ℤ => (5 * p.2, p.1)) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.2, by omega⟩
  rw [key, Set.ncard_union_eq disj ((fin25 n).image _) ((fin25 n).image _),
    Set.ncard_image_of_injective _ inj1, Set.ncard_image_of_injective _ inj2]
  ring

lemma case23 (n : ℕ) (hn : n % 5 = 2 ∨ n % 5 = 3) : R25 n = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro ⟨x, y⟩ h
  have h' : x ^ 2 + 25 * y ^ 2 = n := h
  rcases sq5 x with ⟨hx, hx2⟩ | ⟨hx, hx2⟩ <;> omega

lemma case5 (n : ℕ) (h5 : 5 ∣ n) (h25 : ¬ 25 ∣ n) : R25 n = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro ⟨x, y⟩ h
  have h' : x ^ 2 + 25 * y ^ 2 = n := h
  rcases sq5 x with ⟨hx, hx2⟩ | ⟨hx, hx2⟩
  · obtain ⟨k, rfl⟩ := hx
    have h2 : (n : ℤ) = 25 * (k ^ 2 + y ^ 2) := by linarith
    omega
  · omega

lemma case25 (n : ℕ) (h25 : 25 ∣ n) : (R25 n).ncard = (R2 (n / 25)).ncard := by
  obtain ⟨m, rfl⟩ := h25
  rw [Nat.mul_div_cancel_left m (by norm_num : 0 < 25)]
  have key : R25 (25 * m) = (fun p : ℤ × ℤ => (5 * p.1, p.2)) '' R2 m := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, Prod.mk.injEq, Prod.exists]
    constructor
    · intro h
      have h' : x ^ 2 + 25 * y ^ 2 = ((25 * m : ℕ) : ℤ) := h
      push_cast at h'
      rcases sq5 x with ⟨hx, hx2⟩ | ⟨hx, hx2⟩
      · obtain ⟨k, rfl⟩ := hx
        refine ⟨k, y, ?_, rfl, rfl⟩
        show k ^ 2 + y ^ 2 = (m : ℤ)
        linarith
      · exfalso; omega
    · rintro ⟨a, b, hab, rfl, rfl⟩
      have h' : a ^ 2 + b ^ 2 = (m : ℤ) := hab
      show (5 * a) ^ 2 + 25 * b ^ 2 = ((25 * m : ℕ) : ℤ)
      push_cast
      linarith
  have inj : Function.Injective (fun p : ℤ × ℤ => (5 * p.1, p.2)) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨by omega, h.2⟩
  rw [key, Set.ncard_image_of_injective _ inj]

end OMA.Aux_mo_322231

theorem OMA.solution : type_of% @OMA.S_mo_322231.main := by
  intro n
  exact ⟨OMA.Aux_mo_322231.fin25 n, OMA.Aux_mo_322231.fin2 n, OMA.Aux_mo_322231.case14 n,
    OMA.Aux_mo_322231.case23 n, OMA.Aux_mo_322231.case5 n, OMA.Aux_mo_322231.case25 n⟩
