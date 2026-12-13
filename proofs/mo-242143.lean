import OMAStatements.S_mo_242143

namespace OMA.P_mo_242143

open OMA.S_mo_242143
open scoped TensorProduct
noncomputable section

variable (R I : Type) [CommRing R]

section

/-! ### The quotient algebra and its universal property -/

abbrev T := FreeAlgebra R (I ⊕ I × I)

def rel (u v : T R I) : Prop :=
  ∃ i j r : I,
    u = FreeAlgebra.ι R (.inr (i,j)) * FreeAlgebra.ι R (.inl r) ∧
    v = FreeAlgebra.ι R (.inl i) * FreeAlgebra.ι R (.inr (r,j))

abbrev Cross := RingQuot (rel R I)

variable {I}

def X (i : I) : Cross R I :=
  RingQuot.mkAlgHom R (rel R I) (FreeAlgebra.ι R (.inl i))

def E (i j : I) : Cross R I :=
  RingQuot.mkAlgHom R (rel R I) (FreeAlgebra.ι R (.inr (i,j)))

theorem crossing (i j r : I) : E R i j * X R r = X R i * E R r j := by
  unfold E X
  rw [← map_mul, ← map_mul]
  exact RingQuot.mkAlgHom_rel R (show rel R I _ _ from ⟨i,j,r,rfl,rfl⟩)

variable {R} {B : Type} [Ring B] [Algebra R B]

def extend (x : I → B) (e : I → I → B) (h : ∀ i j r, e i j * x r = x i * e r j) :
    Cross R I →ₐ[R] B :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (Sum.elim x (Function.uncurry e)), by
    rintro _ _ ⟨i,j,r,rfl,rfl⟩
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    exact h i j r⟩

@[simp] theorem extend_X (x : I → B) (e : I → I → B)
    (h : ∀ i j r, e i j * x r = x i * e r j) (i : I) :
    extend x e h (X R i) = x i := by
  rw [extend, X, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  rfl

@[simp] theorem extend_E (x : I → B) (e : I → I → B)
    (h : ∀ i j r, e i j * x r = x i * e r j) (i j : I) :
    extend x e h (E R i j) = e i j := by
  rw [extend, E, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  rfl

end

section

variable {R I} {B : Type} [Semiring B] [Algebra R B]

theorem cross_ext {f g : Cross R I →ₐ[R] B}
    (hx : ∀ i, f (X R i) = g (X R i)) (he : ∀ i j, f (E R i j) = g (E R i j)) :
    f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext a
  rcases a with i | ⟨i,j⟩
  · exact hx i
  · exact he i j

end

section

/-! ### Normal forms

The quotient has a left action on the free module of pairs of words.
The matrix letters pass across the first word by recursion, so there is
no need to assume a normal form theorem for smash products.
-/

variable {I}

def prepend (i : I) (w : Words I) : Words I := (i :: w.1, w.2)

def pass (j : I) : I → List I → List (I × I) → Words I
  | i, [], t => ([], (i,j) :: t)
  | i, r :: u, t => prepend i (pass j r u t)

def vx (i : I) : Module.End R (Words I →₀ R) := Finsupp.lmapDomain R R (prepend i)

def ve (i j : I) : Module.End R (Words I →₀ R) :=
  Finsupp.lmapDomain R R (fun w => pass j i w.1 w.2)

theorem ve_vx (i j r : I) : ve R i j * vx R r = vx R i * ve R r j := by
  apply Finsupp.lhom_ext
  intro w a
  simp only [Module.End.mul_apply, vx, ve, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]
  rfl

variable (I)

def action : Cross R I →ₐ[R] Module.End R (Words I →₀ R) :=
  extend (vx R) (ve R) (ve_vx R)

def expand : (Words I →₀ R) →ₗ[R] Cross R I :=
  Finsupp.linearCombination R (normal (X R) (E R))

def reduce : Cross R I →ₗ[R] (Words I →₀ R) :=
  (LinearMap.applyₗ (R := R) (Finsupp.single ([],[]) 1)).comp (action R I).toLinearMap

variable {I}

theorem normal_X (i : I) (w : Words I) :
    normal (X R) (E R) (prepend i w) = X R i * normal (X R) (E R) w := by
  simp [normal, prepend, mul_assoc]

theorem normal_E (i j : I) (u : List I) (t : List (I × I)) :
    normal (X R) (E R) (pass j i u t) = E R i j * normal (X R) (E R) (u,t) := by
  induction u generalizing i with
  | nil => simp [pass, normal, Function.uncurry]
  | cons r u ih =>
    rw [pass, normal_X, ih, ← mul_assoc, ← crossing, mul_assoc]
    exact congrArg (E R i j * ·) (normal_X R r (u,t)).symm

theorem expand_X (i : I) (v : Words I →₀ R) :
    expand R I (action R I (X R i) v) = X R i * expand R I v := by
  suffices (expand R I).comp (action R I (X R i)) =
      (LinearMap.mul R (Cross R I) (X R i)).comp (expand R I) from
    LinearMap.congr_fun this v
  apply Finsupp.lhom_ext
  intro w c
  simp [expand, action, vx, normal_X]

theorem expand_E (i j : I) (v : Words I →₀ R) :
    expand R I (action R I (E R i j) v) = E R i j * expand R I v := by
  suffices (expand R I).comp (action R I (E R i j)) =
      (LinearMap.mul R (Cross R I) (E R i j)).comp (expand R I) from
    LinearMap.congr_fun this v
  apply Finsupp.lhom_ext
  intro w c
  simp [expand, action, ve, normal_E]

theorem expand_action (a : Cross R I) (v : Words I →₀ R) :
    expand R I (action R I a v) = a * expand R I v := by
  obtain ⟨z,rfl⟩ := RingQuot.mkAlgHom_surjective R (rel R I) a
  induction z using FreeAlgebra.induction generalizing v with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
        map_smul, Algebra.smul_def]
  | grade1 t =>
    rcases t with i | ⟨i,j⟩
    · exact expand_X R i v
    · exact expand_E R i j v
  | mul a b ha hb =>
    rw [map_mul, map_mul, Module.End.mul_apply, ha, hb, mul_assoc]
  | add a b ha hb =>
    rw [map_add, map_add, LinearMap.add_apply, map_add, ha, hb, add_mul]

theorem expand_reduce (a : Cross R I) : expand R I (reduce R I a) = a := by
  change expand R I (action R I a (Finsupp.single ([],[]) 1)) = a
  rw [expand_action]
  simp [expand, normal]

end

section

variable {I}

theorem reduce_mul (a b : Cross R I) :
    reduce R I (a * b) = action R I a (reduce R I b) := by
  change action R I (a * b) _ = _
  rw [map_mul]
  rfl

theorem reduce_normal (w : Words I) :
    reduce R I (normal (X R) (E R) w) = Finsupp.single w 1 := by
  rcases w with ⟨u,t⟩
  induction u with
  | nil =>
    induction t with
    | nil =>
      simp only [normal, List.map_nil, List.prod_nil, one_mul]
      change action R I 1 _ = _
      rw [map_one]
      rfl
    | cons p t ih =>
      rcases p with ⟨i,j⟩
      change reduce R I (normal (X R) (E R) (pass j i [] t)) = _
      rw [normal_E, reduce_mul, ih]
      simp [action, ve, pass]
  | cons i u ih =>
    change reduce R I (normal (X R) (E R) (prepend i (u,t))) = _
    rw [normal_X, reduce_mul, ih]
    simp [action, vx, prepend]

theorem reduce_expand (v : Words I →₀ R) : reduce R I (expand R I v) = v := by
  suffices (reduce R I).comp (expand R I) = .id from LinearMap.congr_fun this v
  apply Finsupp.lhom_ext
  intro w c
  simp [expand, reduce_normal]

variable (I)

def ordered : Module.Basis (Words I) R (Cross R I) :=
  .ofRepr (LinearEquiv.ofLinearMap (reduce R I) (expand R I)
    (LinearMap.ext (reduce_expand R)) (LinearMap.ext (expand_reduce R)))

theorem ordered_apply (w : Words I) : ordered R I w = normal (X R) (E R) w := by
  change expand R I (Finsupp.single w 1) = _
  simp [expand]

theorem noncommuting [Nontrivial R] (i j r : I) (h : i ≠ r) :
    E R i j * X R r ≠ X R r * E R i j := by
  have neq : ordered R I ([i],[(r,j)]) ≠ ordered R I ([r],[(i,j)]) := by
    exact (ordered R I).injective.ne (by simp [h])
  rw [crossing]
  simpa [ordered_apply, normal, Function.uncurry] using neq

end

section

/-! ### Compatibility on generators -/

variable {I} [Fintype I]

def matrix (i j : I) : Cross R I ⊗[R] Cross R I := ∑ k, E R i k ⊗ₜ[R] E R k j

def vector (i : I) : Cross R I ⊗[R] Cross R I :=
  X R i ⊗ₜ[R] (1 : Cross R I) + ∑ k, E R i k ⊗ₜ[R] X R k

theorem compatible (i j r : I) :
    matrix R i j * vector R r = vector R i * matrix R r j := by
  unfold matrix vector
  rw [mul_add, add_mul]
  simp only [Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul, crossing]

variable (I)

def delta : Cross R I →ₐ[R] (Cross R I ⊗[R] Cross R I) :=
  extend (vector R) (matrix R) (compatible R)

@[simp] theorem delta_X (i : I) : delta R I (X R i) =
    X R i ⊗ₜ[R] (1 : Cross R I) + ∑ k, E R i k ⊗ₜ[R] X R k :=
  extend_X _ _ _ _

@[simp] theorem delta_E (i j : I) : delta R I (E R i j) =
    ∑ k, E R i k ⊗ₜ[R] E R k j :=
  extend_E _ _ _ _ _

omit [Fintype I]
variable [DecidableEq I]

def epsilon : Cross R I →ₐ[R] R :=
  extend (fun _ => 0) (fun i j => if i = j then 1 else 0) (by intros; simp)

@[simp] theorem epsilon_X (i : I) : epsilon R I (X R i) = 0 :=
  extend_X _ _ _ _

@[simp] theorem epsilon_E (i j : I) :
    epsilon R I (E R i j) = if i = j then 1 else 0 :=
  extend_E _ _ _ _ _

end

section
variable [Fintype I] [DecidableEq I]

/-- The two double sums in the coassociativity identities differ only
by the order of the two summation indices. -/
abbrev bialg : Bialgebra R (Cross R I) := by
  refine Bialgebra.ofAlgHom (delta R I) (epsilon R I) ?_ ?_ ?_
  · apply cross_ext
    · intro i
      simp [TensorProduct.sum_tmul, TensorProduct.tmul_sum,
        TensorProduct.add_tmul, TensorProduct.tmul_add, Finset.sum_add_distrib,
        Algebra.TensorProduct.one_def, add_assoc]
      rw [Finset.sum_comm]
    · intro i j
      simp [TensorProduct.sum_tmul, TensorProduct.tmul_sum]
      exact Finset.sum_comm
  · apply cross_ext
    · intro i
      simp [TensorProduct.ite_tmul]
    · intro i j
      simp [TensorProduct.ite_tmul]
  · apply cross_ext
    · intro i
      simp
    · intro i j
      simp [TensorProduct.tmul_ite]

end

section

/-! ### Why the original indices do not work -/

variable [Fintype I] [DecidableEq I]

/-- Look in the left tensor factor for the word `eᵢᵢ eᵢᵣ`.
The coefficient of that word in Δ(eᵢᵢ) Δ(xᵣ) is ∑ₖ xₖ eₖᵢ.
The original crossing would give zero if i ≠ r. -/
theorem incompatible [Nontrivial R] [Nontrivial I]
    (A : Type) [Ring A] [Bialgebra R A]
    (b : Module.Basis (Words I) R A) (x : I → A) (e : I → I → A)
    (hb : ∀ w, b w = normal x e w)
    (hc : ∀ i j r, e i j * x r = if i = r then ∑ k, x k * e k j else 0)
    (he : ∀ i j, Coalgebra.comul (R := R) (e i j) = ∑ k, e i k ⊗ₜ[R] e k j)
    (hx : ∀ i, Coalgebra.comul (R := R) (x i) =
        x i ⊗ₜ[R] (1 : A) + ∑ k, e k i ⊗ₜ[R] x k) : False := by
  obtain ⟨i,r,h⟩ := exists_pair_ne I
  let w : Words I := ([],[(i,i),(i,r)])
  let proj : (A ⊗[R] A) →ₗ[R] A :=
    (TensorProduct.lid R A).toLinearMap.comp
      (TensorProduct.map (b.coord w) (LinearMap.id : A →ₗ[R] A))
  have proj_pure (a c : A) : proj (a ⊗ₜ[R] c) = b.repr a w • c := by
    simp [proj]
  have zero : Coalgebra.comul (R := R) (e i i) * Coalgebra.comul (R := R) (x r) = 0 := by
    rw [← Bialgebra.comul_mul, hc, if_neg h, map_zero]
  have eew (p s : I) : e i p * e s r = b ([],[(i,p),(s,r)]) := by
    simp [hb, normal, Function.uncurry]
  have xew (p : I) : x p * e p i = b ([p],[(p,i)]) := by
    simp [hb, normal, Function.uncurry]
  have check := congrArg proj zero
  rw [he, hx, mul_add] at check
  simp only [Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul,
    map_add, map_sum, map_zero, proj_pure] at check
  simp [hc, h, eew, w, Finsupp.single_apply, ite_and, ite_smul] at check
  have coord := congrArg (b.coord ([i],[(i,i)])) check
  simp [xew, Finsupp.single_apply] at coord

end

end

end OMA.P_mo_242143

open OMA.P_mo_242143

theorem OMA.solution : type_of% @OMA.S_mo_242143.main := by
  intro R I _ _ _
  constructor
  · let : Bialgebra R (Cross R I) := bialg R I
    refine ⟨Cross R I, inferInstance, inferInstance, ordered R I, X R, E R,
      ordered_apply R I, crossing R, delta_E R I, epsilon_E R I, delta_X R I,
      epsilon_X R I, ?_⟩
    intro _
    exact noncommuting R I
  · intro _ _
    exact incompatible R I
