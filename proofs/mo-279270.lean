import OMAStatements.S_mo_279270
import Mathlib

namespace OMA.W3017f
open Matrix OMA.S_mo_279270
open scoped Classical TensorProduct

variable {k : Type} [CommRing k] {d : ℕ}

lemma comp_perm_inj {n : ℕ} (s : Equiv.Perm (Fin d)) {u v : Word d n} (h : u ∘ s = v ∘ s) : u = v := by
  funext j
  obtain ⟨t, rfl⟩ := s.surjective j
  exact congrFun h t

lemma inv_mul {n m l : ℕ} {a : Matrix (Word d n) (Word d m) k} {b : Matrix (Word d m) (Word d l) k}
    (ha : Invariant a) (hb : Invariant b) : Invariant (a * b) := by
  intro u v s
  rw [Matrix.mul_apply, Matrix.mul_apply]
  let p := Equiv.arrowCongr s.symm (Equiv.refl (Fin m))
  refine Fintype.sum_equiv p.symm _ _ fun w => ?_
  obtain ⟨z, rfl⟩ := p.surjective w
  rw [p.symm_apply_apply]
  change a (u ∘ s) (z ∘ s) * b (z ∘ s) (v ∘ s) = _
  rw [ha u z s, hb z v s]

lemma inv_smul {n m : ℕ} {a : Matrix (Word d n) (Word d m) k} (c : k) (ha : Invariant a) :
    Invariant (c • a) := by
  intro u v s; simp [ha u v s]

lemma inv_push {n : ℕ} (x : Word d n) : Invariant (push k x) := by
  intro u v s
  simp only [push, Matrix.of_apply]
  have : x ∘ (v ∘ s) = u ∘ s ↔ x ∘ v = u := by
    constructor
    · intro h; exact comp_perm_inj s h
    · rintro rfl; rfl
  simp only [this]

lemma inv_pushT {n : ℕ} (x : Word d n) : Invariant (push k x)ᵀ := by
  intro u v s
  simp only [transpose_apply]
  exact inv_push x v u s

lemma inv_weight (c : Word d d) : Invariant (weight k c) := by
  intro u v s
  simp only [weight, diagonal_apply]
  have h1 : u ∘ s = v ∘ s ↔ u = v := ⟨comp_perm_inj s, by rintro rfl; rfl⟩
  have h2 : (∃ s' : Equiv.Perm (Fin d), c ∘ s' = u ∘ s) ↔ ∃ s' : Equiv.Perm (Fin d), c ∘ s' = u := by
    constructor
    · rintro ⟨s', hs'⟩
      refine ⟨s' * s⁻¹, ?_⟩
      funext j
      have := congrFun hs' (s⁻¹ j)
      simpa using this
    · rintro ⟨s', hs'⟩
      refine ⟨s' * s, ?_⟩
      funext j
      simp [← hs']
  simp only [h1, h2]

/-- the orbit relation on pairs of words -/
def orb {n m : ℕ} : Setoid (Word d n × Word d m) where
  r p q := ∃ s : Equiv.Perm (Fin d), q.1 = p.1 ∘ s ∧ q.2 = p.2 ∘ s
  iseqv := by
    constructor
    · intro p; exact ⟨1, rfl, rfl⟩
    · rintro p q ⟨s, h1, h2⟩
      refine ⟨s⁻¹, ?_, ?_⟩
      · rw [h1]; funext j; simp
      · rw [h2]; funext j; simp
    · rintro p q r ⟨s, h1, h2⟩ ⟨t, h3, h4⟩
      refine ⟨s * t, ?_, ?_⟩
      · rw [h3, h1]; rfl
      · rw [h4, h2]; rfl

noncomputable def code {n m : ℕ} (x : Word d n) (y : Word d m) : Word d d := fun i =>
  (Finset.univ.filter (fun j => x j = x i ∧ y j = y i)).min' ⟨i, by simp⟩

lemma code_spec {n m : ℕ} (x : Word d n) (y : Word d m) (i : Fin d) :
    x (code x y i) = x i ∧ y (code x y i) = y i := by
  have := Finset.min'_mem (Finset.univ.filter (fun j => x j = x i ∧ y j = y i)) ⟨i, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact this

lemma code_congr {n m : ℕ} (x : Word d n) (y : Word d m) {i i' : Fin d}
    (h1 : x i = x i') (h2 : y i = y i') : code x y i = code x y i' := by
  simp only [code, h1, h2]

noncomputable def xi {n m : ℕ} (x : Word d n) (y : Word d m) :
    Matrix (Word d n) (Word d m) k :=
  push k x * weight k (code x y) * (push k y)ᵀ

lemma xi_sum {n m : ℕ} (x : Word d n) (y : Word d m) (w : Word d n) (w' : Word d m) :
    xi (k := k) x y w w' = ∑ t : Word d d,
      if (x ∘ t = w ∧ (∃ s : Equiv.Perm (Fin d), code x y ∘ s = t) ∧ y ∘ t = w') then 1 else 0 := by
  rw [xi, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro t _
  rw [weight, mul_diagonal]
  simp only [push, Matrix.of_apply, transpose_apply]
  split_ifs <;> simp_all

lemma xi_apply {n m : ℕ} (x : Word d n) (y : Word d m) (w : Word d n) (w' : Word d m) :
    xi (k := k) x y w w' = if (orb.r (x, y) (w, w')) then 1 else 0 := by
  have hxc : x ∘ code x y = x := funext fun i => (code_spec x y i).1
  have hyc : y ∘ code x y = y := funext fun i => (code_spec x y i).2
  rw [xi_sum]
  split_ifs with hr
  · obtain ⟨s, h1, h2⟩ := hr
    simp only at h1 h2
    rw [Finset.sum_eq_single (code x y ∘ s)]
    · have e1 : x ∘ (code x y ∘ s) = w := by rw [h1, ← Function.comp_assoc, hxc]
      have e2 : y ∘ (code x y ∘ s) = w' := by rw [h2, ← Function.comp_assoc, hyc]
      rw [if_pos ⟨e1, ⟨s, rfl⟩, e2⟩]
    · intro t _ ht
      rw [if_neg]
      rintro ⟨c3, ⟨s', rfl⟩, c1⟩
      apply ht
      funext i
      simp only [Function.comp_apply]
      apply code_congr
      · have := congrFun (c3.trans h1) i
        simp only [Function.comp_apply] at this
        rw [(code_spec x y (s' i)).1] at this
        exact this
      · have := congrFun (c1.trans h2) i
        simp only [Function.comp_apply] at this
        rw [(code_spec x y (s' i)).2] at this
        exact this
    · intro h; exact absurd (Finset.mem_univ _) h
  · apply Finset.sum_eq_zero
    intro t _
    rw [if_neg]
    rintro ⟨c3, ⟨s', rfl⟩, c1⟩
    apply hr
    refine ⟨s', ?_, ?_⟩
    · simp only; rw [← c3, ← Function.comp_assoc, hxc]
    · simp only; rw [← c1, ← Function.comp_assoc, hyc]


lemma decomp {n m : ℕ} (a : Matrix (Word d n) (Word d m) k) (ha : Invariant a) :
    a = ∑ q : Quotient (orb (d := d) (n := n) (m := m)),
      a q.out.1 q.out.2 • xi q.out.1 q.out.2 := by
  ext w w'
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, xi_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (⟦(w, w')⟧ : Quotient (orb (d := d) (n := n) (m := m)))]
  · have h := Quotient.mk_out (s := orb (d := d) (n := n) (m := m)) (w, w')
    rw [if_pos h]
    obtain ⟨s, h1, h2⟩ := h
    have := ha (⟦(w, w')⟧ : Quotient (orb (d := d) (n := n) (m := m))).out.1
      (⟦(w, w')⟧ : Quotient (orb (d := d) (n := n) (m := m))).out.2 s
    simp only at h1 h2
    rw [← h1, ← h2] at this
    exact this
  · intro q _ hq
    rw [if_neg]
    intro h
    apply hq
    rw [← Quotient.out_eq q]
    exact Quotient.sound h
  · intro h; exact absurd (Finset.mem_univ _) h

lemma xi_inv {n m : ℕ} (x : Word d n) (y : Word d m) : Invariant (xi (k := k) x y) :=
  inv_mul (inv_mul (inv_push x) (inv_weight _)) (inv_pushT y)

def gP (x : Word d d) : Mor (E k d) (E k d) :=
  ⟨push k x, inv_push x, Matrix.one_mul _, Matrix.mul_one _⟩

def gW (c : Word d d) : Mor (E k d) (E k d) :=
  ⟨weight k c, inv_weight c, Matrix.one_mul _, Matrix.mul_one _⟩

def gT (y : Word d d) : Mor (E k d) (E k d) :=
  ⟨(push k y)ᵀ, inv_pushT y, Matrix.one_mul _, Matrix.mul_one _⟩

lemma gP_gen (x : Word d d) : Generator (gP (k := k) x) := Or.inl ⟨x, rfl⟩
lemma gW_gen (c : Word d d) : Generator (gW (k := k) c) := Or.inr (Or.inr ⟨c, rfl⟩)
lemma gT_gen (y : Word d d) : Generator (gT (k := k) y) := Or.inr (Or.inl ⟨y, rfl⟩)

lemma mor_decomp (m : Mor (E k d) (E k d)) :
    m = ∑ q : Quotient (orb (d := d) (n := d) (m := d)),
      m.val q.out.1 q.out.2 • after (after (gP q.out.1) (gW (code q.out.1 q.out.2))) (gT q.out.2) := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  conv_lhs => rw [decomp m.val m.property.1]
  rfl

lemma ident_val (U : Obj k d) : (ident U).val = U.e := rfl

lemma after_val {U V W : Obj k d} (b : Mor V W) (a : Mor U V) : (after b a).val = b.val * a.val := rfl

lemma after_ident {U V : Obj k d} (g : Mor U V) : after g (ident U) = g :=
  Subtype.ext g.property.2.2

lemma ident_after {U V : Obj k d} (g : Mor U V) : after (ident V) g = g :=
  Subtype.ext g.property.2.1

lemma after_assoc {U V W X : Obj k d} (c : Mor W X) (b : Mor V W) (a : Mor U V) :
    after (after c b) a = after c (after b a) := Subtype.ext (Matrix.mul_assoc _ _ _)

noncomputable def fa (U : Obj k d) (q : Quotient (orb (d := d) (n := U.rank) (m := U.rank))) :
    Mor U (E k d) :=
  ⟨(push k q.out.2)ᵀ * U.e, inv_mul (inv_pushT _) U.inv, Matrix.one_mul _,
    by show (push k q.out.2)ᵀ * U.e * U.e = (push k q.out.2)ᵀ * U.e
       rw [Matrix.mul_assoc, U.idem]⟩

noncomputable def fb (U : Obj k d) (q : Quotient (orb (d := d) (n := U.rank) (m := U.rank))) :
    Mor (E k d) U :=
  ⟨U.e q.out.1 q.out.2 • (U.e * (push k q.out.1 * weight k (code q.out.1 q.out.2))),
    inv_smul _ (inv_mul U.inv (inv_mul (inv_push _) (inv_weight _))),
    by show U.e * (U.e q.out.1 q.out.2 • (U.e * (push k q.out.1 * weight k (code q.out.1 q.out.2))))
          = U.e q.out.1 q.out.2 • (U.e * (push k q.out.1 * weight k (code q.out.1 q.out.2)))
       rw [Matrix.mul_smul, ← Matrix.mul_assoc, U.idem], Matrix.mul_one _⟩

lemma fac (U : Obj k d) :
    ∑ q, after (fb U q) (fa U q) = ident U := by
  apply Subtype.ext
  rw [Submodule.coe_sum, ident_val]
  have h := decomp U.e U.inv
  have e1 : ∀ q : Quotient (orb (d := d) (n := U.rank) (m := U.rank)),
      (after (fb U q) (fa U q)).val = U.e * (U.e q.out.1 q.out.2 • xi q.out.1 q.out.2) * U.e := by
    intro q
    show U.e q.out.1 q.out.2 • (U.e * (push k q.out.1 * weight k (code q.out.1 q.out.2))) *
        ((push k q.out.2)ᵀ * U.e) = _
    simp only [xi, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  rw [Finset.sum_congr rfl (fun q _ => e1 q), ← Finset.sum_mul, ← Finset.mul_sum, ← h, U.idem,
    U.idem]


lemma after_add_right {U V W : Obj k d} (b : Mor V W) (a a' : Mor U V) :
    after b (a + a') = after b a + after b a' := Subtype.ext (Matrix.mul_add _ _ _)

lemma after_smul_right {U V W : Obj k d} (b : Mor V W) (c : k) (a : Mor U V) :
    after b (c • a) = c • after b a := Subtype.ext (Matrix.mul_smul _ _ _)

lemma after_sum_right {U V W : Obj k d} {ι : Type} (s : Finset ι) (b : Mor V W) (a : ι → Mor U V) :
    after b (∑ i ∈ s, a i) = ∑ i ∈ s, after b (a i) := by
  apply Subtype.ext
  rw [after_val, Submodule.coe_sum, Submodule.coe_sum, Matrix.mul_sum]
  rfl

lemma after_sum_left {U V W : Obj k d} {ι : Type} (s : Finset ι) (b : ι → Mor V W) (a : Mor U V) :
    after (∑ i ∈ s, b i) a = ∑ i ∈ s, after (b i) a := by
  apply Subtype.ext
  rw [after_val, Submodule.coe_sum, Submodule.coe_sum, Matrix.sum_mul]
  rfl

noncomputable def afterL {U V W : Obj k d} (b : Mor V W) : Mor U V →ₗ[k] Mor U W where
  toFun := after b
  map_add' := after_add_right b
  map_smul' c a := after_smul_right b c a

section functor
variable (F G : Strict k d) (H : Contra k d)

def Good (m : Mor (E k d) (E k d)) : Prop :=
  ∀ (x : F.val (E k d)) (y : G.val (H.val (E k d))),
    (relations F G H).mkQ (F.act m x ⊗ₜ[k] y) =
      (relations F G H).mkQ (x ⊗ₜ[k] G.act (H.act m) y)

lemma good_gen (a : Mor (E k d) (E k d)) (ha : Generator a) : Good F G H a := by
  intro x y
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  exact Submodule.subset_span ⟨a, ha, x, y, rfl⟩

lemma good_add {a b : Mor (E k d) (E k d)} (ha : Good F G H a) (hb : Good F G H b) :
    Good F G H (a + b) := by
  intro x y
  simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, TensorProduct.tmul_add]
  rw [ha, hb]

lemma good_zero : Good F G H 0 := by
  intro x y
  simp

lemma good_smul (c : k) {a : Mor (E k d) (E k d)} (ha : Good F G H a) : Good F G H (c • a) := by
  intro x y
  simp only [map_smul, LinearMap.smul_apply]
  rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul, ha]

lemma good_after {a b : Mor (E k d) (E k d)} (ha : Good F G H a) (hb : Good F G H b) :
    Good F G H (after a b) := by
  intro x y
  rw [F.comp, ha, hb, H.comp, G.comp]

lemma good_all (m : Mor (E k d) (E k d)) : Good F G H m := by
  rw [mor_decomp m]
  apply Finset.sum_induction _ (Good F G H) (fun a b => good_add F G H) (good_zero F G H)
  intro q _
  exact good_smul F G H _ (good_after F G H (good_after F G H (good_gen F G H _ (gP_gen _))
    (good_gen F G H _ (gW_gen _))) (good_gen F G H _ (gT_gen _)))

lemma good_pair {U V : Obj k d} (x : F.val U) (y : G.val V) (α : Mor U (E k d))
    (m : Mor (E k d) (E k d)) (g : Mor V (H.val (E k d))) :
    (relations F G H).mkQ (F.act (after m α) x ⊗ₜ[k] G.act g y) =
      (relations F G H).mkQ (F.act α x ⊗ₜ[k] G.act (after (H.act m) g) y) := by
  rw [F.comp, good_all F G H m, G.comp]

noncomputable def Bm : F.val (E k d) →ₗ[k] G.val (H.val (E k d)) →ₗ[k] Value F G H :=
  (TensorProduct.mk k _ _).compr₂ (relations F G H).mkQ

noncomputable def Phi (U V : Obj k d) (q : Quotient (orb (d := d) (n := U.rank) (m := U.rank))) :
    Mor V (H.val U) →ₗ[k] F.val U →ₗ[k] G.val V →ₗ[k] Value F G H where
  toFun f := (Bm F G H).compl₁₂ (F.act (fa U q)) (G.act (after (H.act (fb U q)) f))
  map_add' f g := by
    ext x y
    simp [after_add_right]
  map_smul' c f := by
    ext x y
    simp [after_smul_right]

noncomputable def tc : Cone F G H (Value F G H) := fun U V => ∑ q, Phi F G H U V q

lemma tc_apply (U V : Obj k d) (f : Mor V (H.val U)) (x : F.val U) (y : G.val V) :
    tc F G H U V f x y = ∑ q, (relations F G H).mkQ
      (F.act (fa U q) x ⊗ₜ[k] G.act (after (H.act (fb U q)) f) y) := by
  simp [tc, Phi, Bm]


lemma sumF {U W : Obj k d} {ι : Type} (s : Finset ι) (A : ι → Mor U W) (x : F.val U) :
    ∑ q ∈ s, F.act (A q) x = F.act (∑ q ∈ s, A q) x := by
  rw [map_sum, LinearMap.sum_apply]

lemma sumG {U W : Obj k d} {ι : Type} (s : Finset ι) (A : ι → Mor U W) (y : G.val U) :
    ∑ q ∈ s, G.act (A q) y = G.act (∑ q ∈ s, A q) y := by
  rw [map_sum, LinearMap.sum_apply]

lemma nat2 {U V V' : Obj k d} (a : Mor V V') (f : Mor V' (H.val U)) (x : F.val U)
    (y : G.val V) : tc F G H U V' f x (G.act a y) = tc F G H U V (after f a) x y := by
  rw [tc_apply, tc_apply]
  apply Finset.sum_congr rfl
  intro q _
  rw [← G.comp, after_assoc]

lemma nat1 {U U' V : Obj k d} (a : Mor U U') (f : Mor V (H.val U')) (x : F.val U)
    (y : G.val V) : tc F G H U' V f (F.act a x) y = tc F G H U V (after (H.act a) f) x y := by
  rw [tc_apply, tc_apply]
  have e1 : ∀ q', F.act (fa U' q') (F.act a x) =
      ∑ q, F.act (after (after (fa U' q') (after a (fb U q))) (fa U q)) x := by
    intro q'
    rw [← F.comp]
    have : after (fa U' q') a = ∑ q, after (after (fa U' q') (after a (fb U q))) (fa U q) := by
      conv_lhs => rw [← after_ident a, ← fac U, after_sum_right, after_sum_right]
      simp only [after_assoc]
    rw [this, sumF]
  simp only [e1, TensorProduct.sum_tmul, map_sum, good_pair]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [← map_sum, ← TensorProduct.tmul_sum, sumG]
  have t1 : ∀ q', after (H.act (after (fa U' q') (after a (fb U q))))
      (after (H.act (fb U' q')) f) =
      after (H.act (after (after (fb U' q') (fa U' q')) (after a (fb U q)))) f := by
    intro q'
    rw [← after_assoc, ← H.comp, after_assoc (fb U' q')]
  rw [Finset.sum_congr rfl (fun q' _ => t1 q'), ← after_sum_left, ← map_sum, ← after_sum_left,
    fac U', ident_after, H.comp, after_assoc]

lemma tc_norm (x : F.val (E k d)) (y : G.val (H.val (E k d))) :
    tc F G H (E k d) (H.val (E k d)) (ident _) x y = (relations F G H).mkQ (x ⊗ₜ[k] y) := by
  rw [tc_apply]
  have e : ∀ q, (relations F G H).mkQ (F.act (fa (E k d) q) x ⊗ₜ[k]
      G.act (after (H.act (fb (E k d) q)) (ident _)) y) =
      (relations F G H).mkQ (F.act (after (fb (E k d) q) (fa (E k d) q)) x ⊗ₜ[k]
        G.act (ident _) y) :=
    fun q => (good_pair F G H x y (fa _ q) (fb _ q) (ident _)).symm
  rw [Finset.sum_congr rfl (fun q _ => e q), ← map_sum, ← TensorProduct.sum_tmul, sumF, fac,
    F.unit, G.unit]

lemma univ {Y : Type} [AddCommGroup Y] [Module k Y] (u : Cone F G H Y) (hu : Natural F G H u) :
    ∃! l : Value F G H →ₗ[k] Y, ∀ U V f x y, l (tc F G H U V f x y) = u U V f x y := by
  obtain ⟨hu1, hu2⟩ := hu
  set B := u (E k d) (H.val (E k d)) (ident _) with hB
  have hrel : relations F G H ≤ LinearMap.ker (TensorProduct.lift B) := by
    rw [relations, Submodule.span_le]
    rintro _ ⟨a, -, x, y, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, TensorProduct.lift.tmul,
      TensorProduct.lift.tmul, sub_eq_zero, hB,
      hu1 (E k d) (E k d) (H.val (E k d)) a (ident _) x y,
      hu2 (E k d) (H.val (E k d)) (H.val (E k d)) (H.act a) (ident _) x y, after_ident,
      ident_after]
  refine ⟨(relations F G H).liftQ (TensorProduct.lift B) hrel, ?_, ?_⟩
  · intro U V f x y
    rw [tc_apply, map_sum]
    simp only [Submodule.mkQ_apply, Submodule.liftQ_apply, TensorProduct.lift.tmul]
    have e : ∀ q, B (F.act (fa U q) x) (G.act (after (H.act (fb U q)) f) y) =
        u U V (after (H.act (after (fb U q) (fa U q))) f) x y := by
      intro q
      rw [hB, hu1 U (E k d) (H.val (E k d)) (fa U q) (ident _) x, after_ident,
        hu2 U V (H.val (E k d)) (after (H.act (fb U q)) f) (H.act (fa U q)) x y, H.comp,
        after_assoc]
    rw [Finset.sum_congr rfl (fun q _ => e q)]
    have e2 : ∑ q, u U V (after (H.act (after (fb U q) (fa U q))) f) x y =
        u U V (∑ q, after (H.act (after (fb U q) (fa U q))) f) x y := by
      rw [map_sum]; simp [LinearMap.sum_apply]
    rw [e2, ← after_sum_left, ← map_sum, fac, H.unit, ident_after]
  · intro l' hl'
    apply Submodule.linearMap_qext
    apply TensorProduct.ext'
    intro x y
    have := hl' (E k d) (H.val (E k d)) (ident _) x y
    rw [tc_norm] at this
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply] at this ⊢
    rw [this, Submodule.liftQ_apply, TensorProduct.lift.tmul]

end functor

section action
variable (F G : Strict k d)

noncomputable def Tq (H J : Contra k d) (s : changes H J) : Value F G H →ₗ[k] Value F G J :=
  (relations F G H).mapQ (relations F G J) (TensorProduct.map LinearMap.id (G.act (s.val (E k d))))
    (by
      rw [relations, Submodule.span_le]
      rintro _ ⟨a, ha, x, y, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, map_sub, TensorProduct.map_tmul,
        LinearMap.id_apply]
      have hs := s.property (E k d) (E k d) a
      rw [← G.comp, hs, G.comp]
      exact Submodule.subset_span ⟨a, ha, x, G.act (s.val (E k d)) y, rfl⟩)

lemma Tq_mk (H J : Contra k d) (s : changes H J) (x : F.val (E k d)) (y : G.val (H.val (E k d))) :
    Tq F G H J s ((relations F G H).mkQ (x ⊗ₜ[k] y)) =
      (relations F G J).mkQ (x ⊗ₜ[k] G.act (s.val (E k d)) y) := by
  simp [Tq]

noncomputable def TT (H J : Contra k d) : changes H J →ₗ[k] (Value F G H →ₗ[k] Value F G J) where
  toFun s := Tq F G H J s
  map_add' s t := by
    apply Submodule.linearMap_qext
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply]
    rw [Tq_mk, Tq_mk, Tq_mk]
    simp [TensorProduct.tmul_add]
  map_smul' c s := by
    apply Submodule.linearMap_qext
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply, RingHom.id_apply]
    rw [Tq_mk, Tq_mk]
    simp [TensorProduct.tmul_smul]

lemma action : Action F G := by
  refine ⟨fun H J => TT F G H J, ?_, ?_, ?_⟩
  · intro H J s x y
    exact Tq_mk F G H J s x y
  · intro H s hs
    apply Submodule.linearMap_qext
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.coe_comp, Function.comp_apply]
    show Tq F G H H s _ = _
    rw [Tq_mk, hs, G.unit]
    rfl
  · intro H J K s t u hu
    apply Submodule.linearMap_qext
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.coe_comp, Function.comp_apply]
    show Tq F G H K u _ = Tq F G J K t (Tq F G H J s _)
    rw [Tq_mk, Tq_mk, Tq_mk, hu, G.comp]

end action


end OMA.W3017f

open OMA.W3017f in
theorem OMA.solution : type_of% @OMA.S_mo_279270.main := by
  intro k _ d F G
  refine ⟨fun H => ⟨tc F G H, ⟨fun U U' V a f x y => nat1 F G H a f x y,
    fun U V V' a f x y => nat2 F G H a f x y⟩, tc_norm F G H, fun u hu => univ F G H u hu⟩,
    action F G⟩
