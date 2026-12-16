import OMAStatements.S_mo_422886

open OMA.S_mo_422886
namespace NoOrigin

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
  {σ : K ≃+* K} {F : (V → Prop) → V → Prop}

theorem cancel_inv {a : K} (ha : a ≠ 0) : ∃ b : K, b * a = 1 :=
  ⟨_,(mul_comm _ _).trans (Field.mul_inv_cancel a ha)⟩

theorem cancel_l {a b c : K} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  obtain ⟨t,ht⟩ := cancel_inv ha
  have h' := congrArg (fun x : K => t * x) h
  rw [← mul_assoc,← mul_assoc,ht,one_mul,one_mul] at h'
  exact h'

theorem product_ne {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 :=
  fun h => hb (cancel_l ha (h.trans (mul_zero _).symm))

theorem scalar_of_ray {v w : V} (h : ray K v = ray K w) :
    ∃ a : K, v = a • w := by
  have hv : ray K v v := ⟨1,(one_smul _ _).symm⟩
  rw [h] at hv
  exact hv

theorem ray_scaled {a : K} (ha : a ≠ 0) (v : V) :
    ray K (a • v) = ray K v := by
  funext w
  apply propext
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨b*a,smul_smul _ _ _⟩
  · rintro ⟨b,rfl⟩
    obtain ⟨t,ht⟩ := cancel_inv ha
    refine ⟨b * t, ?_⟩
    rw [smul_smul,mul_assoc,ht,mul_one]

theorem scaled_ne {a : K} {u : V} (ha : a ≠ 0) (hu : u ≠ 0) :
    a • u ≠ 0 := by
  intro h
  apply hu
  obtain ⟨t,ht⟩ := cancel_inv ha
  have e := congrArg (fun w : V => t • w) h
  rwa [smul_smul,ht,one_smul,smul_zero] at e

theorem nonzero_ray {v w : V} (hv : v ≠ 0) (h : ray K v = ray K w) :
    w ≠ 0 := by
  obtain ⟨a,rfl⟩ := scalar_of_ray h
  intro e
  exact hv (by rw [e,smul_zero])

/-- Fix the scale at a single reference point. A second point on a line
then has a unique representative compatible with that normalization. -/
def Lift (σ : K ≃+* K) (F : (V → Prop) → V → Prop) (v u w z : V) : Prop :=
  z ≠ 0 ∧ F (ray K w) = ray K z ∧
    ∀ b : K, F (ray K (v + b • w)) = ray K (u + σ b • z)

theorem lift_exists (H : Companion σ F) {v u w : V} (hv : v ≠ 0) (hu : u ≠ 0)
    (e : F (ray K v) = ray K u) (hw : w ≠ 0) (d : ray K v ≠ ray K w) :
    ∃ z, Lift σ F v u w z := by
  obtain ⟨r,s,hs⟩ := H.lines v w hv hw d
  have hr := hs 1 0 (Or.inl one_ne_zero)
  have hw' := hs 0 1 (Or.inr one_ne_zero)
  rw [map_one,map_zero,zero_smul,zero_smul,one_smul,one_smul,add_zero,add_zero] at hr
  rw [map_one,map_zero,zero_smul,zero_smul,one_smul,one_smul,zero_add,zero_add] at hw'
  obtain ⟨a,ha⟩ := scalar_of_ray (e.symm.trans hr)
  have na : a ≠ 0 := fun h => hu (by rw [ha,h,zero_smul])
  obtain ⟨z,hz,ez⟩ := H.points w hw
  have ns : s ≠ 0 := nonzero_ray hz (ez.symm.trans hw')
  refine ⟨a • s,scaled_ne na ns,hw'.trans (ray_scaled na s).symm,?_⟩
  intro b
  have t := hs 1 b (Or.inl one_ne_zero)
  rw [map_one,one_smul,one_smul] at t
  rw [t,ha,← ray_scaled na (r + σ b • s),smul_add,smul_smul,smul_smul,mul_comm a]

theorem lift_unique (em : ∀ P : Prop, P ∨ ¬P) (H : Companion σ F)
    {v u w y z : V} (hv : v ≠ 0) (hu : u ≠ 0) (e : F (ray K v) = ray K u)
    (hw : w ≠ 0) (d : ray K v ≠ ray K w)
    (hy : Lift σ F v u w y) (hz : Lift σ F v u w z) : y = z := by
  have neq : ray K u ≠ ray K z := by
    rw [← e, ← hz.2.1]
    exact H.injective _ _ hv hw d
  obtain ⟨c,hc⟩ := scalar_of_ray (hy.2.1.symm.trans hz.2.1)
  have h := (hy.2.2 1).symm.trans (hz.2.2 1)
  rw [map_one,one_smul,one_smul] at h
  obtain ⟨a,ha⟩ := scalar_of_ray h
  rcases em (a = 1) with rfl | ne
  · rw [one_smul] at ha
    exact add_left_cancel ha
  · have nz : (1:K) - a ≠ 0 := fun h => ne (sub_eq_zero.mp h).symm
    have H1 : (1-a) • u = (a-c) • z := by
      rw [hc,smul_add] at ha
      rw [sub_smul,sub_smul,one_smul,sub_eq_sub_iff_add_eq_add]
      exact ha.trans (add_comm _ _)
    have H2 : a-c ≠ 0 := by
      intro h0
      rw [h0,zero_smul] at H1
      exact scaled_ne nz hu H1
    apply False.elim
    apply neq
    rw [← ray_scaled nz u, H1, ray_scaled H2]

theorem lift_scaled {v u w y : V} (hy : Lift σ F v u w y) {a : K} (ha : a ≠ 0) :
    Lift σ F v u (a • w) (σ a • y) := by
  have n : σ a ≠ 0 := fun h => ha (σ.injective (h.trans (map_zero σ).symm))
  refine ⟨scaled_ne n hy.1,?_,?_⟩
  · rw [ray_scaled ha,ray_scaled n,hy.2.1]
  · intro b
    rw [smul_smul,hy.2.2,map_mul,smul_smul]

end NoOrigin

open OMA.S_mo_422886
namespace NoOrigin

variable {K : Type} [Field K] {σ : K ≃+* K} {X : ℕ → Type} (C : Cycles σ X)

/-- A vector in one factor, expressed relative to every possible origin. -/
def axis (i : ℕ) (x : X i) : Space C := by
  refine ⟨(fun j y => if h : i = j then C.ratio j (h ▸ x) y else 0), ?_⟩
  intro j y z
  dsimp only
  by_cases h : i = j
  · subst j
    rw [dif_pos rfl, dif_pos rfl]
    exact (C.compose i x y z).symm
  rw [dif_neg h, dif_neg h, zero_mul]

lemma axis_own (i : ℕ) (x y : X i) : (axis C i x).val i y = C.ratio i x y := by
  unfold axis
  exact dif_pos rfl

lemma axis_other {i j : ℕ} (h : i ≠ j) (x : X i) (y : X j) : (axis C i x).val j y = 0 := by
  unfold axis
  exact dif_neg h

lemma axis_ne (i : ℕ) (x : X i) : axis C i x ≠ 0 := by
  intro hz
  have e : (axis C i x).val i x = 0 := congrArg (fun z : Space C => z.val i x) hz
  rw [axis_own, C.diagonal] at e
  exact one_ne_zero e

lemma axis_diff {i j : ℕ} (h : i ≠ j) (x : X i) (y : X j) :
    ray K (axis C i x) ≠ ray K (axis C j y) := by
  intro eq
  have hx : ray K (axis C i x) (axis C i x) := ⟨1, (one_smul K _).symm⟩
  rw [eq] at hx
  obtain ⟨a, ha⟩ := hx
  have e : (axis C i x).val i x = a * (axis C j y).val i x :=
    congrArg (fun z : Space C => z.val i x) ha
  rw [axis_own, C.diagonal, axis_other C (Ne.symm h), mul_zero] at e
  exact one_ne_zero e

lemma axis_change (i : ℕ) (x y : X i) : axis C i x = C.ratio i x y • axis C i y := by
  apply Subtype.ext
  funext j z
  change (axis C i x).val j z = C.ratio i x y * (axis C i y).val j z
  by_cases h : i = j
  · subst j
    rw [axis_own, axis_own, C.compose]
  rw [axis_other C h, axis_other C h, mul_zero]

lemma ratio_ne (i : ℕ) (x y : X i) : C.ratio i x y ≠ 0 := by
  intro h
  have e := C.compose i x y x
  rw [h, zero_mul, C.diagonal] at e
  exact zero_ne_one e

lemma some_coord (em : ∀ P : Prop, P ∨ ¬ P) (z : Space C) (hz : z ≠ 0) :
    ∃ j y, z.val j y ≠ 0 := by
  rcases em (∃ j y, z.val j y ≠ 0) with h | h
  · exact h
  apply False.elim
  apply hz
  apply Subtype.ext
  funext j y
  rcases em (z.val j y = 0) with e | e
  · exact e
  exact False.elim (h ⟨j, y, e⟩)

lemma coord_change (a : K) (z : Space C) (i : ℕ) (x y : X i) :
    (a • z : Space C).val i x = a * (z.val i y * C.ratio i y x) := by
  exact congrArg (fun b => a*b) (z.property i y x)

end NoOrigin

open OMA.S_mo_422886
namespace NoOrigin

theorem minimum (em : ∀ P : Prop, P ∨ ¬P) {P : ℕ → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases em (∃ m, m < n ∧ P m) with ⟨m, hm, hpm⟩ | hnone
    · exact ih m hm hpm
    · exact ⟨n, hn, fun m hpm => Nat.le_of_not_gt (fun hm => hnone ⟨m, hm, hpm⟩)⟩

/-- Select the least occupied coordinate, then the value of least code there. -/
theorem least_pair (em : ∀ P : Prop, P ∨ ¬P) {K X : Type}
    (code : K → ℕ) (hc : Function.Injective code) (R : X → ℕ → K → Prop)
    (h : ∃ x j a, R x j a) (uniq : ∀ x y j a, R x j a → R y j a → x = y) :
    ∃! x, ∃ j a, R x j a ∧ (∀ y k b, R y k b → j ≤ k) ∧
      (∀ y b, R y j b → code a ≤ code b) := by
  obtain ⟨x, i, c, hx⟩ := h
  obtain ⟨j, ⟨u, d, hu⟩, hj⟩ := minimum em (P := fun j => ∃ u d, R u j d)
    ⟨i, x, c, hx⟩
  obtain ⟨n, ⟨v, a, hv, rfl⟩, hn⟩ := minimum em
    (P := fun n => ∃ v a, R v j a ∧ code a = n) ⟨code d, u, d, hu, rfl⟩
  refine ⟨v, ⟨j, a, hv, fun y k b hy => hj k ⟨y, b, hy⟩,
    fun y b hy => hn (code b) ⟨y, b, hy, rfl⟩⟩, ?_⟩
  rintro y ⟨k, b, hy, hk, hb⟩
  have ek : k = j := Nat.le_antisymm (hk v j a hv) (hj k ⟨y, b, hy⟩)
  subst k
  have eb : b = a := hc (Nat.le_antisymm (hb v a hv) (hn (code b) ⟨y, b, hy, rfl⟩))
  subst b
  exact uniq y v j a hy hv

end NoOrigin

open OMA.S_mo_422886
namespace NoOrigin

variable {K : Type} [Field K] {σ : K ≃+* K} {X : ℕ → Type}

/-- A common root of unity of two coprime orders is trivial. -/
theorem root_one {a : K} {m n : ℕ} (hm : a^m = 1) (hn : a^n = 1)
    (cop : Nat.Coprime m n) : a = 1 := by
  have aux (p q : ℕ) : a^p = 1 → a^q = 1 → a^(Nat.gcd p q) = 1 := by
    induction p, q using Nat.gcd.induction with
    | H0 n =>
      intro _ en
      rw [Nat.gcd_zero_left,en]
    | H1 m n _ ih =>
      intro em en
      rw [Nat.gcd_rec]
      apply ih _ em
      have eq := congrArg (fun k => a^k) (Nat.mod_add_div n m)
      rw [pow_add,pow_mul,em,one_pow,mul_one,en] at eq
      exact eq
  have e := aux _ _ hm hn
  change Nat.gcd m n = 1 at cop
  rwa [cop,pow_one] at e

variable (C : Cycles σ X)
  {F : (Space C → Prop) → Space C → Prop}

/-- A candidate coordinate in component j. In the diagonal case use the
same origin for input and output. -/
def Value (F : (Space C → Prop) → Space C → Prop) (v u : Space C)
    (i : ℕ) (x : X i) (j : ℕ) (a : K) : Prop :=
  ∃ z : Space C, Lift σ F v u (axis C i x) z ∧ a ≠ 0 ∧
    ((i = j ∧ a = z.val i x) ∨ (i ≠ j ∧ ∃ y, a = z.val j y))

theorem value_exists (em : ∀ P : Prop, P ∨ ¬P) (H : Companion σ F)
    (x₀ : X 0) (u : Space C) (hu : u ≠ 0)
    (e : F (ray K (axis C 0 x₀)) = ray K u) (i : ℕ) (hi : 0 ≠ i) :
    ∃ x j a, Value C F (axis C 0 x₀) u i x j a := by
  obtain ⟨x⟩ := C.inhabited i
  obtain ⟨z,hz⟩ := lift_exists H (axis_ne C 0 x₀) hu e (axis_ne C i x)
    (axis_diff C hi x₀ x)
  obtain ⟨j,y,hy⟩ := some_coord C em z hz.1
  rcases em (i = j) with rfl | h
  · refine ⟨x,i,z.val i x,z,hz,?_,Or.inl ⟨rfl,rfl⟩⟩
    rw [z.property i y x]
    exact product_ne hy (ratio_ne C i y x)
  · exact ⟨x,j,z.val j y,z,hz,hy,Or.inr ⟨h,y,rfl⟩⟩

theorem changed {i j : ℕ} {x x' : X i} (z : Space C) {y y' : X j}
    (a : K) (ha : a ≠ 0) (e : a = z.val j y)
    (f : a = (σ (C.ratio i x' x) • z : Space C).val j y') :
    C.ratio i x' x = C.ratio j y y' := by
  rw [coord_change C _ z j y' y, ← e, mul_left_comm] at f
  have h : σ (C.ratio i x' x) * C.ratio j y y' = 1 :=
    cancel_l ha (f.symm.trans (mul_one _).symm)
  have nz : σ (C.ratio i x' x) ≠ 0 := by
    intro hn
    rw [hn,zero_mul] at h
    exact zero_ne_one h
  exact cancel_l nz ((C.invert i x' x).trans h.symm)

/-- For different indices the common ratio has coprime orders.
On the diagonal it has order dividing two as well as an odd order. -/
theorem value_unique (em : ∀ P : Prop, P ∨ ¬P) (H : Companion σ F)
    (x₀ : X 0) (u : Space C) (hu : u ≠ 0)
    (e : F (ray K (axis C 0 x₀)) = ray K u) (i : ℕ) (hi : 0 ≠ i)
    (x' x : X i) (j : ℕ) (a : K)
    (hx' : Value C F (axis C 0 x₀) u i x' j a)
    (hx : Value C F (axis C 0 x₀) u i x j a) : x' = x := by
  obtain ⟨z',hz',_,mem'⟩ := hx'
  obtain ⟨z,hz,ha,mem⟩ := hx
  have hs := lift_scaled hz (ratio_ne C i x' x)
  rw [← axis_change] at hs
  have eq := lift_unique em H (axis_ne C 0 x₀) hu e (axis_ne C i x')
    (axis_diff C hi x₀ x') hz' hs
  subst z'
  apply C.faithful
  rcases mem with ⟨same,v⟩ | ⟨diff,y,v⟩
  · rcases mem' with ⟨_,v'⟩ | ⟨diff,_⟩
    · have rev := changed C z a ha v v'
      apply root_one (C.roots i x' x) _ (C.odd i)
      rw [pow_two]
      exact (congrArg (fun b => C.ratio i x' x * b) rev).trans
        ((C.compose i x' x x').trans (C.diagonal _ _))
    · exact False.elim (diff same)
  · rcases mem' with ⟨same,_⟩ | ⟨_,y',v'⟩
    · exact False.elim (diff same)
    · have eq' := changed C z a ha v v'
      exact root_one (C.roots i x' x) (by rw [eq'];exact C.roots _ _ _) (C.separate i j diff)

theorem selector (em : ∀ P : Prop, P ∨ ¬ P) (code : K → ℕ)
    (hc : Function.Injective code) (H : Companion σ F) :
    ∃ S : ∀ i, X i → Prop, ∀ i, ∃! x, S i x := by
  obtain ⟨x₀⟩ := C.inhabited 0
  obtain ⟨u,hu,e⟩ := H.points _ (axis_ne C 0 x₀)
  let R := Value C F (axis C 0 x₀) u
  let best := fun (i : ℕ) (x : X i) => ∃ j a, R i x j a ∧
    (∀ y k b, R i y k b → j ≤ k) ∧ (∀ y b, R i y j b → code a ≤ code b)
  refine ⟨fun i => match i with
    | 0 => fun x => x = x₀
    | n+1 => best (n+1), ?_⟩
  intro i
  cases i with
  | zero => exact ⟨x₀,rfl,fun _ h => h⟩
  | succ n =>
    have h := Nat.zero_ne_add_one n
    exact least_pair em code hc (R (n+1)) (value_exists C em H x₀ u hu e _ h)
      (value_unique C em H x₀ u hu e _ h)

end NoOrigin

theorem OMA.solution : type_of% @OMA.S_mo_422886.main := by
  rintro K _ σ X em code hc C ⟨F,H⟩
  exact NoOrigin.selector C em code hc H
