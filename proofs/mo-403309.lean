import OMAStatements.S_mo_403309

/-!
We work directly with independent Gaussian coordinates indexed by unordered
pairs. The polynomial integration by parts rule is proved by factoring
monomial integrals. Applying it to a matrix power times a product of traces
gives the twisted, splitting and joining terms of the recursion.
-/

open OMA.S_mo_403309
open MeasureTheory
open ProbabilityTheory hiding moment
open scoped NNReal Matrix

namespace MO403309
noncomputable section

section Polynomial

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Separate out the exponent at the differentiated coordinate. -/
private def mon (i : ι) (n : ι → ℕ) (m : ℕ) (z : ι → ℝ) : ℝ :=
  z i ^ m * ∏ j ∈ Finset.univ.erase i, z j ^ n j

private theorem mon_mul (i : ι) (n q : ι → ℕ) (m k : ℕ) (z : ι → ℝ) :
    mon i n m z * mon i q k z = mon i (n + q) (m + k) z := by
  simp only [mon, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  ring

/-- A polynomial and its formal derivative in coordinate i, scaled by v. -/
private inductive PD (i : ι) (v : ℝ) : ((ι → ℝ) → ℝ) → ((ι → ℝ) → ℝ) → Prop
  | term (n : ι → ℕ) (m : ℕ) :
      PD i v (mon i n m) (fun z => v * m * mon i n (m - 1) z)
  | scale (a : ℝ) {f f'} (h : PD i v f f') :
      PD i v (fun z => a * f z) (fun z => a * f' z)
  | add {f g f' g'} (h : PD i v f f') (k : PD i v g g') :
      PD i v (fun z => f z + g z) (fun z => f' z + g' z)

variable {i : ι} {v : ℝ} {f g f' g' : (ι → ℝ) → ℝ}

private theorem PD.changeDer (h : PD i v f f') (he : ∀ z, f' z = g' z) :
    PD i v f g' := (funext he : f' = g') ▸ h

private theorem PD.const (i : ι) (v c : ℝ) :
    PD i v (fun _ => c) (fun _ => 0) := by
  simpa [mon] using (PD.term (i := i) (v := v) (fun _ => 0) 0).scale c

private theorem PD.coord (i : ι) (v : ℝ) (j : ι) :
    PD i v (fun z => z j) (fun _ => if j = i then v else 0) := by
  by_cases h : j = i
  · subst j
    have he : mon i (fun _ => 0) 1 = (fun z => z i) := by funext z; simp [mon]
    simpa [he, mon] using PD.term (i := i) (v := v) (fun _ => 0) 1
  · have he : mon i (fun k => if k = j then 1 else 0) 0 = (fun z => z j) := by
      funext z
      simp [mon, h]
    simpa [he, h] using PD.term (i := i) (v := v) (fun k => if k = j then 1 else 0) 0

private theorem PD.sum {α : Type} (s : Finset α)
    {F D : α → (ι → ℝ) → ℝ} (h : ∀ a ∈ s, PD i v (F a) (D a)) :
    PD i v (fun z => ∑ a ∈ s, F a z) (fun z => ∑ a ∈ s, D a z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PD.const i v 0
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using (h a (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem PD.mul_mon (h : PD i v f f') (q : ι → ℕ) (k : ℕ) :
    PD i v (fun z => f z * mon i q k z)
      (fun z => f' z * mon i q k z + f z * (v * k * mon i q (k - 1) z)) := by
  induction h with
  | term n m =>
    simp only [mon_mul]
    apply (PD.term (i := i) (v := v) (n + q) (m + k)).changeDer
    intro z
    rw [Nat.cast_add, mul_add, add_mul]
    congr 1
    · cases m with
      | zero => simp
      | succ m =>
        rw [show m + 1 + k - 1 = m + k by omega, ← mon_mul]
        simp only [Nat.add_sub_cancel]
        ring
    · cases k with
      | zero => simp
      | succ k =>
        rw [show m + (k + 1) - 1 = m + k by omega, ← mon_mul]
        simp only [Nat.add_sub_cancel]
        ring
  | scale a h ih =>
    convert ih.scale a using 1 <;> funext z <;> ring
  | add h₁ h₂ ih₁ ih₂ =>
    convert ih₁.add ih₂ using 1 <;> funext z <;> ring

private theorem PD.mul (h : PD i v f f') (k : PD i v g g') :
    PD i v (fun z => f z * g z) (fun z => f' z * g z + f z * g' z) := by
  induction k with
  | term q k => exact h.mul_mon q k
  | scale a k ih =>
    convert ih.scale a using 1 <;> funext z <;> ring
  | add k₁ k₂ ih₁ ih₂ =>
    convert ih₁.add ih₂ using 1 <;> funext z <;> ring

private theorem gaussian_power (w : ℝ≥0) (m : ℕ) :
    (∫ x : ℝ, x ^ (m + 1) ∂gaussianReal 0 w) =
      (w : ℝ) * m * ∫ x : ℝ, x ^ (m - 1) ∂gaussianReal 0 w := by
  let f := mgf (fun x : ℝ => x) (gaussianReal 0 w)
  have hf : f = fun t : ℝ => Real.exp ((w : ℝ) * t ^ 2 / 2) := by
    simp [f, mgf_fun_id_gaussianReal]
  have hd : deriv f = fun t => (w : ℝ) * (t * f t) := by
    rw [hf]
    ext t
    rw [deriv_exp (by fun_prop)]
    simp only [deriv_div_const, differentiableAt_const, differentiableAt_fun_id, Nat.cast_ofNat,
      DifferentiableAt.fun_pow, deriv_fun_mul, deriv_const', zero_mul, deriv_fun_pow,
      Nat.add_one_sub_one, pow_one, deriv_id'', mul_one, zero_add]
    ring
  have hm (p : ℕ) : iteratedDeriv p f 0 = ∫ x : ℝ, x ^ p ∂gaussianReal 0 w := by
    rw [show f = mgf (fun x : ℝ => x) (gaussianReal 0 w) from rfl,
      iteratedDeriv_mgf_zero (by simp)]
    rfl
  rw [← hm (m + 1), ← hm (m - 1), iteratedDeriv_succ', hd,
    iteratedDeriv_const_mul_field]
  have hc : ContDiffAt ℝ m f 0 := by rw [hf]; fun_prop
  rw [iteratedDeriv_fun_mul (f := fun t : ℝ => t) (by fun_prop) hc]
  cases m with
  | zero => simp
  | succ m =>
    rw [Finset.sum_eq_single 1]
    · simp [iteratedDeriv_fun_id_zero, mul_assoc]
    · intro j _ hj
      simp [iteratedDeriv_fun_id_zero, hj]
    · simp

private def gauss (w : ι → ℝ≥0) : Measure (ι → ℝ) :=
  Measure.pi (fun j => gaussianReal 0 (w j))

private theorem mon_eq (i : ι) (n : ι → ℕ) (m : ℕ) (z : ι → ℝ) :
    mon i n m z = ∏ j, z j ^ (if j = i then m else n j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [mon, if_true]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]

private theorem integrable_mon (w : ι → ℝ≥0) (i : ι) (n : ι → ℕ) (m : ℕ) :
    Integrable (mon i n m) (gauss w) := by
  rw [funext (mon_eq i n m)]
  refine Integrable.fintype_prod (f := fun j (x : ℝ) => x ^ (if j = i then m else n j)) ?_
  intro j
  simpa using integrable_pow_of_mem_interior_integrableExpSet
    (X := fun x : ℝ => x) (μ := gaussianReal 0 (w j)) (by simp) (if j = i then m else n j)

private theorem integral_mon (w : ι → ℝ≥0) (i : ι) (n : ι → ℕ) (m : ℕ) :
    (∫ z, mon i n m z ∂gauss w) =
      (∫ x, x ^ m ∂gaussianReal 0 (w i)) *
      ∏ j ∈ Finset.univ.erase i, ∫ x, x ^ n j ∂gaussianReal 0 (w j) := by
  simp_rw [mon_eq]
  unfold gauss
  rw [integral_fintype_prod_eq_prod (fun j x => x ^ (if j = i then m else n j)),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [if_true]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]

private theorem PD.int (h : PD i v f f') (w : ι → ℝ≥0) :
    Integrable f (gauss w) ∧ Integrable f' (gauss w) := by
  induction h with
  | term n m => exact ⟨integrable_mon w i n m, (integrable_mon w i n (m - 1)).const_mul _⟩
  | scale a h ih => exact ⟨ih.1.const_mul _, ih.2.const_mul _⟩
  | add h k ih ik => exact ⟨ih.1.add ik.1, ih.2.add ik.2⟩

private theorem PD.int_coord (h : PD i v f f') (w : ι → ℝ≥0) :
    Integrable (fun z => z i * f z) (gauss w) := ((PD.coord i v i |>.mul h).int w).1

private theorem PD.stein {w : ι → ℝ≥0} (h : PD i (w i : ℝ) f f') :
    (∫ z, z i * f z ∂gauss w) = ∫ z, f' z ∂gauss w := by
  induction h with
  | term n m =>
    have he (z : ι → ℝ) : z i * mon i n m z = mon i n (m + 1) z := by
      rw [mon, mon, pow_succ']
      ring
    simp_rw [he]
    rw [integral_const_mul, integral_mon, integral_mon, gaussian_power]
    ring
  | scale a h ih =>
    simp_rw [mul_left_comm _ a]
    rw [integral_const_mul, integral_const_mul, ih]
  | add h k ih ik =>
    simp_rw [mul_add]
    rw [integral_add (h.int_coord w) (k.int_coord w),
      integral_add (h.int w).2 (k.int w).2, ih, ik]

end Polynomial

variable {N : ℕ}

private abbrev Der (i j : Fin N) := PD s(i, j) (varianceAt s(i, j) : ℝ)

private theorem symm_pow (z : Sample N) (n : ℕ) (i j : Fin N) :
    (X z ^ n) i j = (X z ^ n) j i := by
  have ht : (X z)ᵀ = X z := by
    ext a b
    simp [X, Sym2.eq_swap]
  have he : (X z ^ n)ᵀ = X z ^ n := by rw [Matrix.transpose_pow, ht]
  exact congrArg (fun M => M j i) he

private theorem power_contract (z : Sample N) (r s : ℕ) (i j : Fin N) :
    (∑ a, (X z ^ r) i a * (X z ^ s) a j) = (X z ^ (r + s)) i j := by
  rw [pow_add, Matrix.mul_apply]

private theorem trace_contract (z : Sample N) (r s : ℕ) :
    (∑ i, ∑ j, (X z ^ r) i j * (X z ^ s) i j) = Matrix.trace (X z ^ (r + s)) := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = (X z ^ (r + s)) i i
  rw [← power_contract]
  exact Finset.sum_congr rfl fun j _ => by rw [symm_pow z s i j]

private theorem entry_der (i j a b : Fin N) :
    Der i j (fun z => X z a b)
      (fun _ => (if a = i then (if j = b then 1 else 0) else 0) +
        (if a = j then (if i = b then 1 else 0) else 0)) := by
  apply (PD.coord s(i, j) (varianceAt s(i, j) : ℝ) s(a, b)).changeDer
  intro z
  simp only [Sym2.eq_iff, varianceAt, Sym2.mk_isDiag_iff]
  by_cases h : i = j
  · subst j
    by_cases ha : a = i
    · subst a
      by_cases hb : i = b <;> norm_num [hb, eq_comm (a := b)]
    · simp [ha]
  · by_cases ha : a = i
    · subst a
      simp [h, eq_comm (a := b)]
    by_cases ha' : a = j
    · subst a
      simp [h, ha, eq_comm (a := b)]
    simp [ha, ha']

private def dPower (i j : Fin N) (n : ℕ) (a b : Fin N) (z : Sample N) : ℝ :=
  ∑ r ∈ Finset.range n,
    ((X z ^ r) a i * (X z ^ (n - 1 - r)) j b + (X z ^ r) a j * (X z ^ (n - 1 - r)) i b)

private theorem dPower_mul (i j a b : Fin N) (n : ℕ) (z : Sample N) :
    (∑ c, dPower i j n a c z * X z c b) =
      ∑ r ∈ Finset.range n, ((X z ^ r) a i * (X z ^ (n - r)) j b +
        (X z ^ r) a j * (X z ^ (n - r)) i b) := by
  simp only [dPower, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  have ht := Finset.mem_range.mp hr
  rw [show n - r = n - 1 - r + 1 by omega, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
  simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

private theorem power_der (i j : Fin N) (n : ℕ) (a b : Fin N) :
    Der i j (fun z => (X z ^ n) a b) (dPower i j n a b) := by
  induction n generalizing a b with
  | zero =>
    have he : dPower i j 0 a b = fun _ => 0 := by funext z; simp [dPower]
    simp only [he, pow_zero]
    exact PD.const _ _ _
  | succ n ih =>
    simp only [pow_succ, Matrix.mul_apply]
    have ht := PD.sum (i := s(i, j)) (v := (varianceAt s(i, j) : ℝ))
      (F := fun c z => (X z ^ n) a c * X z c b)
      (D := fun c z => dPower i j n a c z * X z c b +
        (X z ^ n) a c * ((if c = i then (if j = b then 1 else 0) else 0) +
          (if c = j then (if i = b then 1 else 0) else 0))) Finset.univ
      (fun c _ => (ih a c).mul (entry_der i j c b))
    apply ht.changeDer
    intro z
    rw [Finset.sum_add_distrib, dPower_mul, dPower, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_apply, mul_add,
      Finset.sum_add_distrib]
    simp [mul_ite]

private theorem trace_dPower (i j : Fin N) (n : ℕ) (z : Sample N) :
    (∑ a, dPower i j n a a z) = 2 * (n : ℝ) * (X z ^ (n - 1)) i j := by
  unfold dPower
  rw [Finset.sum_comm]
  calc
    _ = ∑ _r ∈ Finset.range n, 2 * (X z ^ (n - 1)) i j := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have h := Finset.mem_range.mp hr
      rw [Finset.sum_add_distrib]
      have aux (a b : Fin N) :
          (∑ t, (X z ^ r) t a * (X z ^ (n - 1 - r)) b t) = (X z ^ (n - 1)) a b := by
        calc
          _ = ∑ t, (X z ^ r) a t * (X z ^ (n - 1 - r)) t b :=
            Finset.sum_congr rfl fun t _ => by
              rw [symm_pow z r t a, symm_pow z (n - 1 - r) b t]
          _ = _ := by rw [power_contract, show r + (n - 1 - r) = n - 1 by omega]
      rw [aux i j, aux j i, symm_pow z (n - 1) j i]
      ring
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private theorem trace_der (i j : Fin N) (n : ℕ) :
    Der i j (fun z => Matrix.trace (X z ^ n))
      (fun z => 2 * (n : ℝ) * (X z ^ (n - 1)) i j) := by
  have h := PD.sum (F := fun a z => (X z ^ n) a a) (D := fun a => dPower i j n a a)
    Finset.univ (fun a _ => power_der i j n a a)
  exact h.changeDer (fun z => trace_dPower i j n z)

private def dTraces (i j : Fin N) : List ℕ → Sample N → ℝ
  | [], _ => 0
  | k :: L, z => 2 * (k : ℝ) * (X z ^ (k - 1)) i j * traces L z +
      Matrix.trace (X z ^ k) * dTraces i j L z

private theorem traces_der (i j : Fin N) (L : List ℕ) :
    Der i j (traces L) (dTraces i j L) := by
  induction L with
  | nil =>
    simpa only [show traces (N := N) [] = fun _ => 1 by funext z; rfl,
      show dTraces i j [] = fun _ => 0 by funext z; rfl] using
        (PD.const s(i, j) (varianceAt s(i, j) : ℝ) 1)
  | cons k L ih => exact (trace_der i j k).mul ih

private theorem traces_int (i : Fin N) (L : List ℕ) :
    Integrable (traces L) (law N) := ((traces_der i i L).int varianceAt).1

private theorem prod_int (i : Fin N) (L K : List ℕ) :
    Integrable (fun z => traces L z * traces K z) (law N) :=
  (((traces_der i i L).mul (traces_der i i K)).int varianceAt).1

private theorem contracted_dPower (z : Sample N) (n : ℕ) :
    (∑ i, ∑ j, dPower i j n i j z) =
      (n : ℝ) * Matrix.trace (X z ^ (n - 1)) +
      ∑ r ∈ Finset.range n,
        Matrix.trace (X z ^ r) * Matrix.trace (X z ^ (n - 1 - r)) := by
  unfold dPower
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  have he : (n : ℝ) * Matrix.trace (X z ^ (n - 1)) =
      ∑ _r ∈ Finset.range n, Matrix.trace (X z ^ (n - 1)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [he, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr => ?_
  have h := Finset.mem_range.mp hr
  simp only [Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · rw [trace_contract, show r + (n - 1 - r) = n - 1 by omega]
  · simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]

/-- Sum over the two indices of the derivative hitting an auxiliary trace. -/
private def merge (n : ℕ) (L : List ℕ) (z : Sample N) : ℝ :=
  ∑ i, ∑ j, (X z ^ n) i j * dTraces i j L z

private theorem merge_cons (n k : ℕ) (L : List ℕ) (z : Sample N) :
    merge n (k :: L) z =
      2 * (k : ℝ) * traces ((n + (k - 1)) :: L) z +
      Matrix.trace (X z ^ k) * merge n L z := by
  simp only [merge, dTraces, traces, mul_add, Finset.sum_add_distrib]
  rw [← trace_contract z n (k - 1)]
  simp only [Finset.mul_sum, Finset.sum_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_ <;> ring

private theorem merge_int_aux (a : Fin N) (n : ℕ) (L U : List ℕ) :
    Integrable (fun z => merge n L z * traces U z) (law N) ∧
    (∫ z, merge n L z * traces U z ∂law N) =
      joins n L (fun K => ∫ z, traces K z * traces U z ∂law N) := by
  induction L generalizing U with
  | nil => simp [merge, dTraces, joins]
  | cons k L ih =>
    have he (z : Sample N) : merge n (k :: L) z * traces U z =
        2 * (k : ℝ) * (traces ((n + (k - 1)) :: L) z * traces U z) +
          merge n L z * traces (k :: U) z := by
      simp only [merge_cons, traces]
      ring
    have hp := (prod_int a ((n + (k - 1)) :: L) U).const_mul (2 * (k : ℝ))
    obtain ⟨hi, hm⟩ := ih (k :: U)
    simp_rw [he]
    refine ⟨hp.add hi, ?_⟩
    rw [integral_add hp hi, integral_const_mul, hm, joins]
    have hs : (fun K => ∫ z, traces K z * traces (k :: U) z ∂law N) =
        (fun K => ∫ z, traces (k :: K) z * traces U z ∂law N) := by
      funext K
      apply integral_congr_ae
      filter_upwards with z
      simp only [traces]
      ring
    rw [hs]

private theorem merge_int (a : Fin N) (n : ℕ) (L : List ℕ) :
    Integrable (merge n L) (law N) ∧
    (∫ z, merge n L z ∂law N) = joins n L (moment N) := by
  rw [show moment N = (fun K => ∫ z, traces K z ∂law N) by rfl]
  simpa only [traces, mul_one] using merge_int_aux a n L []

private def splitTerm (n : ℕ) (L : List ℕ) (z : Sample N) : ℝ :=
  (n : ℝ) * traces ((n - 1) :: L) z +
    ∑ r ∈ Finset.range n, traces (r :: (n - 1 - r) :: L) z

private theorem split_int (a : Fin N) (n : ℕ) (L : List ℕ) :
    Integrable (splitTerm n L) (law N) ∧
    (∫ z, splitTerm n L z ∂law N) =
      (n : ℝ) * moment N ((n - 1) :: L) +
      ∑ r ∈ Finset.range n, moment N (r :: (n - 1 - r) :: L) := by
  have hp := (traces_int a ((n - 1) :: L)).const_mul (n : ℝ)
  have hq (r : ℕ) (_ : r ∈ Finset.range n) := traces_int a (r :: (n - 1 - r) :: L)
  have hi := integrable_finsetSum _ hq
  refine ⟨hp.add hi, ?_⟩
  unfold splitTerm moment
  rw [integral_add hp hi, integral_const_mul, integral_finsetSum _ hq]

private theorem sum_stein (f g : Fin N → Fin N → Sample N → ℝ)
    (h : ∀ i j, Der i j (f i j) (g i j)) :
    (∫ z, ∑ i, ∑ j, z s(i, j) * f i j z ∂law N) =
      ∫ z, ∑ i, ∑ j, g i j z ∂law N := by
  have hf (i j : Fin N) : Integrable (fun z => z s(i, j) * f i j z) (law N) :=
    (h i j).int_coord varianceAt
  have hg (i j : Fin N) : Integrable (g i j) (law N) := ((h i j).int varianceAt).2
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hf i j),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hg i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hf i j), integral_finsetSum _ (fun j _ => hg i j)]
  exact Finset.sum_congr rfl fun j _ => (h i j).stein (w := varianceAt)

private theorem recursion (a : Fin N) (n : ℕ) (L : List ℕ) :
    moment N ((n + 1) :: L) =
      (n : ℝ) * moment N ((n - 1) :: L) +
      (∑ r ∈ Finset.range n, moment N (r :: (n - 1 - r) :: L)) +
      joins n L (moment N) := by
  let f := fun (i j : Fin N) (z : Sample N) => (X z ^ n) i j * traces L z
  let g := fun (i j : Fin N) (z : Sample N) =>
    dPower i j n i j z * traces L z + (X z ^ n) i j * dTraces i j L z
  have hd (i j : Fin N) : Der i j (f i j) (g i j) :=
    (power_der i j n i j).mul (traces_der i j L)
  have hl (z : Sample N) : (∑ i, ∑ j, z s(i, j) * f i j z) = traces ((n + 1) :: L) z := by
    rw [traces, ← trace_contract z n 1, pow_one]
    simp only [f, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change X z i j * _ = _
    ring
  have hr (z : Sample N) : (∑ i, ∑ j, g i j z) = splitTerm n L z + merge n L z := by
    simp only [g, merge, Finset.sum_add_distrib, ← Finset.sum_mul, contracted_dPower]
    simp only [splitTerm, traces, add_mul, Finset.sum_mul, mul_assoc]
  have he := sum_stein f g hd
  simp_rw [hl, hr] at he
  obtain ⟨hs, hsi⟩ := split_int a n L
  obtain ⟨hm, hmi⟩ := merge_int a n L
  rw [integral_add hs hm, hsi, hmi] at he
  exact he

private theorem initial (N : ℕ) : moment N [] = 1 := by
  simp [moment, traces, law]

private theorem trace_zero (N : ℕ) (L : List ℕ) :
    moment N (0 :: L) = N * moment N L := by
  simp [moment, traces, integral_const_mul]

private theorem singleton (a : Fin N) (n : ℕ) :
    (∫ z, Matrix.trace (X z ^ (n + 1)) ∂law N) = (n : ℝ) * moment N [n - 1] +
      ∑ r ∈ Finset.range n, moment N [r, n - 1 - r] := by
  have h : moment N [n + 1] = ∫ z, Matrix.trace (X z ^ (n + 1)) ∂law N := by
    simp [moment, traces]
  rw [← h, recursion a n [], joins, add_zero]

end

end MO403309

theorem OMA.solution : type_of% @OMA.S_mo_403309.main := by
  intro N hN
  let a : Fin N := ⟨0, hN⟩
  exact ⟨MO403309.traces_int a, MO403309.initial N, MO403309.trace_zero N,
    MO403309.recursion a, MO403309.singleton a⟩
