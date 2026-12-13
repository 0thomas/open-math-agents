import OMAReductions.R_Erdos387_erdos_387_R1_H2_R2_H1_R1

/-! Lower sieve weights by truncation on successive square-root intervals. -/

open Finset
open scoped Classical

namespace Brun387

abbrev Fn := (ℕ → ℝ) → ℝ

def Poly (S : Finset ℕ) (b : ℕ) (f : Fn) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (d : ι → Finset ℕ) (w : ι → ℝ),
    (∀ i ∈ s, d i ⊆ S ∧ (∏ p ∈ d i, p) ≤ b) ∧
    (∑ i ∈ s, |w i|) ≤ (b : ℝ) ∧
    ∀ x, f x = ∑ i ∈ s, w i * ∏ p ∈ d i, x p

variable {S T : Finset ℕ} {a b : ℕ} {f g : Fn}

lemma Poly.weaken (h : Poly S a f) (hs : S ⊆ T) (hb : a ≤ b) : Poly T b f := by
  obtain ⟨ι,s,d,w,H,N,E⟩ := h
  exact ⟨ι,s,d,w,fun i hi => ⟨(H i hi).1.trans hs,(H i hi).2.trans hb⟩,
    N.trans (Nat.cast_le.mpr hb),E⟩

lemma atom (d : Finset ℕ) (hd : d ⊆ S) (hp : (∏ p ∈ d, p) ≤ b)
    (c : ℝ) (hc : |c| ≤ b) : Poly S b (fun x => c * ∏ p ∈ d, x p) := by
  exact ⟨Unit,{()},fun _ => d,fun _ => c,by simp [hd,hp],by simpa,by simp⟩

lemma cn (h : 1 ≤ b) (c : ℝ) (hc : |c| ≤ 1) : Poly S b (fun _ => c) := by
  simpa using atom (S := S) ∅ (empty_subset _) (by simpa using h : (∏ p ∈ (∅ : Finset ℕ), p) ≤ b)
    c (hc.trans (by exact_mod_cast h))

lemma Poly.sub (h : Poly S a f) (j : Poly S b g) :
    Poly S (a+b) (fun x => f x - g x) := by
  obtain ⟨ι,s,d,w,H,N,E⟩ := h
  obtain ⟨κ,t,e,v,J,M,F⟩ := j
  refine ⟨ι ⊕ κ,s.disjSum t,Sum.elim d e,Sum.elim w (fun i => -v i),?_,?_,?_⟩
  · rintro (i|i) hi
    · simp at hi
      exact ⟨(H i hi).1,(H i hi).2.trans (by omega)⟩
    · simp at hi
      exact ⟨(J i hi).1,(J i hi).2.trans (by omega)⟩
  · simpa [sum_disjSum] using add_le_add N M
  · intro x
    simp [sum_disjSum,E,F,sub_eq_add_neg]

lemma Poly.mul (h : Poly S a f) (j : Poly T b g) (dis : Disjoint S T) :
    Poly (S ∪ T) (a*b) (fun x => f x * g x) := by
  obtain ⟨ι,s,d,w,H,N,E⟩ := h
  obtain ⟨κ,t,e,v,J,M,F⟩ := j
  refine ⟨ι × κ,s ×ˢ t,fun i => d i.1 ∪ e i.2,fun i => w i.1 * v i.2,?_,?_,?_⟩
  · rintro ⟨i,l⟩ hi
    obtain ⟨u,r⟩ := H i (mem_product.mp hi).1
    obtain ⟨z,q⟩ := J l (mem_product.mp hi).2
    refine ⟨union_subset_union u z,?_⟩
    rw [prod_union (dis.mono u z)]
    exact Nat.mul_le_mul r q
  · rw [sum_product,Nat.cast_mul]
    simp only [abs_mul,← mul_sum,← sum_mul]
    exact mul_le_mul N M (by positivity) (by positivity)
  · intro x
    simp only [sum_product,E,F,sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l hl => ?_
    rw [prod_union (dis.mono (H i hi).1 (J l hl).1)]
    ring

lemma collect (h : Poly S b f) :
    ∃ (D : Finset (Finset ℕ)) (w : Finset ℕ → ℝ),
    (∀ d ∈ D, d ⊆ S ∧ (∏ p ∈ d, p) ≤ b) ∧
    (∑ d ∈ D, |w d|) ≤ (b : ℝ) ∧
    ∀ x, f x = ∑ d ∈ D, w d * ∏ p ∈ d, x p := by
  obtain ⟨ι,s,d,w,H,N,E⟩ := h
  refine ⟨s.image d,fun u => ∑ i ∈ s, if d i = u then w i else 0,?_,?_,?_⟩
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact H i hi
  · refine le_trans (sum_le_sum fun u _ => abs_sum_le_sum_abs _ _) ?_
    rw [sum_comm]
    refine le_trans (sum_le_sum fun i hi => ?_) N
    simp [apply_ite abs,mem_image_of_mem d hi]
  · intro x
    simp only [sum_mul,ite_mul,zero_mul]
    rw [sum_comm,E]
    exact sum_congr rfl fun i hi => by simp [mem_image_of_mem d hi]

noncomputable def V (s : Finset ℕ) (x : ℕ → ℝ) := ∏ p ∈ s, (1 - x p)
noncomputable def W (s : Finset ℕ) (x : ℕ → ℝ) := ∏ p ∈ s, (1 + 2*x p)
def Good (s : Finset ℕ) (x : ℕ → ℝ) := ∀ p ∈ s, 0 ≤ x p ∧ x p ≤ 1

lemma vpos {x : ℕ → ℝ} (h : Good S x) : 0 ≤ V S x :=
  prod_nonneg fun p hp => sub_nonneg.mpr (h p hp).2

def Box (s : Finset ℕ) (b : ℕ) (l u : Fn) : Prop :=
  Poly s b l ∧ Poly s b u ∧ ∀ x, Good s x → l x ≤ V s x ∧ V s x ≤ u x

lemma cost (m t r : ℕ) :
    (1+m*t)^(r+1) + t*(1+m*t)^r ≤ (1+(m+1)*t)^(r+1) := by
  rw [pow_succ',← add_mul,pow_succ' (1+(m+1)*t)]
  exact Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left (by nlinarith) _)

set_option maxHeartbeats 800000 in
lemma trunc (t : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, 1 ≤ p ∧ p ≤ t) (r : ℕ) :
    ∃ l u, Box s ((1+s.card*t)^r) l u ∧
      ∀ x, Good s x → (u x - l x)*2^r ≤ W s x := by
  induction s using Finset.induction_on generalizing r with
  | empty =>
    refine ⟨fun _ => 1,fun _ => 1,⟨cn (by simp) _ (by simp),cn (by simp) _ (by simp),
      by simp [V]⟩,by simp [W]⟩
  | @insert p s hp ih =>
    have ht := hs p (mem_insert_self _ _)
    have hsub : s ⊆ insert p s := subset_insert _ _
    have hs' := fun q (hq : q ∈ s) => hs q (hsub hq)
    cases r with
    | zero =>
      refine ⟨fun _ => 0,fun _ => 1,⟨cn (by simp) _ (by simp),cn (by simp) _ (by simp),?_⟩,?_⟩
      · intro x hx
        exact ⟨vpos hx,prod_le_one (fun q hq => sub_nonneg.mpr (hx q hq).2)
          (fun q hq => sub_le_self _ (hx q hq).1)⟩
      · intro x hx
        simp only [sub_zero,pow_zero,mul_one]
        exact one_le_prod fun q hq => by linarith [(hx q hq).1]
    | succ r =>
      obtain ⟨l,u,⟨hl,hu,H⟩,G⟩ := ih hs' (r+1)
      obtain ⟨a,b,⟨ha,hb,J⟩,F⟩ := ih hs' r
      have X : Poly {p} t (fun x => x p) := by
        simpa using atom {p} (Subset.refl _) (by simpa using ht.2 : (∏ q ∈ ({p} : Finset ℕ), q) ≤ t)
          1 (by rw [abs_one]; exact_mod_cast ht.1.trans ht.2)
      have step {f g : Fn} (hf : Poly s ((1+s.card*t)^(r+1)) f)
          (hg : Poly s ((1+s.card*t)^r) g) :
          Poly (insert p s) ((1+(insert p s).card*t)^(r+1)) (fun x => f x - x p*g x) := by
        have m := X.mul hg (by simpa)
        rw [singleton_union] at m
        rw [card_insert_of_notMem hp]
        exact ((hf.weaken hsub le_rfl).sub m).weaken (Subset.refl _) (cost _ _ _)
      refine ⟨_,_,⟨step hl hb,step hu ha,?_⟩,?_⟩
      · intro x hx
        have h : Good s x := fun q hq => hx q (hsub hq)
        have z := (hx p (mem_insert_self _ _)).1
        rw [show V (insert p s) x = (1-x p)*V s x from prod_insert hp]
        constructor <;> linarith [(H x h).1,(H x h).2,mul_le_mul_of_nonneg_left (J x h).1 z,
          mul_le_mul_of_nonneg_left (J x h).2 z]
      · intro x hx
        have h : Good s x := fun q hq => hx q (hsub hq)
        have z := (hx p (mem_insert_self _ _)).1
        rw [show W (insert p s) x = (1+2*x p)*W s x from prod_insert hp]
        have g := G x h
        rw [pow_succ] at g ⊢
        linarith [mul_le_mul_of_nonneg_left (F x h) z]

lemma gap {l u v m w z c : ℝ} (hv : 0 ≤ v) (hz : 0 ≤ z)
    (hl : l ≤ v) (hu : v ≤ u) (hm : m ≤ z) (hw : z ≤ w)
    (hc : 1 ≤ c) (h : (u-l)*(c*4) ≤ v) (j : (w-m)*(c*4) ≤ z) :
    (u*w - (l*w-u*(w-m)))*c ≤ v*z := by
  have ub : u ≤ 2*v := by nlinarith
  have wb : w ≤ 2*z := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h (hz.trans hw),
    mul_le_mul_of_nonneg_right j (hv.trans hu),
    mul_le_mul_of_nonneg_left wb hv,mul_le_mul_of_nonneg_right ub hz]

lemma combine {l u m w : Fn} (A : Box S a l u) (B : Box T b m w) (d : Disjoint S T) :
    Box (S ∪ T) (a*b+a*(b+b)) (fun x => l x*w x-u x*(w x-m x)) (fun x => u x*w x) := by
  refine ⟨(A.1.mul B.2.1 d).sub (A.2.1.mul (B.2.1.sub B.1) d),
    (A.2.1.mul B.2.1 d).weaken (Subset.refl _) (by omega),?_⟩
  intro x hx
  have s : Good S x := fun p hp => hx p (mem_union_left _ hp)
  have t : Good T x := fun p hp => hx p (mem_union_right _ hp)
  obtain ⟨hl,hu⟩ := A.2.2 x s
  obtain ⟨hm,hw⟩ := B.2.2 x t
  rw [show V (S ∪ T) x = V S x * V T x from prod_union d]
  refine ⟨?_,mul_le_mul hu hw (vpos t) ((vpos s).trans hu)⟩
  linarith [mul_le_mul_of_nonneg_right hl ((vpos t).trans hw),
    mul_le_mul hu (sub_le_sub_left hm (w x)) (sub_nonneg.mpr hw) ((vpos s).trans hu)]

lemma fac (t : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ p ≤ t) :
    (∏ p ∈ s, p^(t/p)) ≤ t^t := by
  have sub : s ⊆ t.factorial.primeFactors := by
    intro p hp
    obtain ⟨pr,h⟩ := hs p hp
    exact Nat.mem_primeFactors.mpr ⟨pr,Nat.dvd_factorial pr.pos h,(Nat.factorial_pos _).ne'⟩
  refine le_trans ?_ (Nat.factorial_le_pow t)
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization (Nat.factorial_pos t).ne']
  refine le_trans (b := ∏ p ∈ s, p^t.factorial.factorization p) ?_
    (prod_le_prod_of_subset_of_one_le' sub fun p hp _ =>
      Nat.one_le_pow _ _ (Nat.mem_primeFactors.mp hp).1.pos)
  refine prod_le_prod' fun p hp => Nat.pow_le_pow_right (hs p hp).1.pos ?_
  rw [Nat.factorization_factorial (hs p hp).1 (show Nat.log p t < Nat.log p t + 2 by omega)]
  simpa using single_le_sum (f := fun i => t / p^i) (fun _ _ => Nat.zero_le _)
    (show 1 ∈ Ico 1 (Nat.log p t + 2) by simp)

open Real in
lemma mass (t : ℕ) (ht : 1 < t) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≤ t ∧ t < p^2) :
    (∑ p ∈ s, 1/(p : ℝ)) ≤ 4 := by
  have h : 1 < (t : ℝ) := by exact_mod_cast ht
  have lt := log_pos h
  have z := fac t s fun p hp => ⟨(hs p hp).1,(hs p hp).2.1⟩
  have pp : ∀ p ∈ s, (0 : ℝ) < p := fun p hp => by exact_mod_cast (hs p hp).1.pos
  have Z : (∏ p ∈ s, (p : ℝ)^(t/p)) ≤ (t : ℝ)^t := by exact_mod_cast z
  have L := log_le_log (prod_pos fun p hp => pow_pos (pp p hp) _) Z
  rw [log_prod (fun p hp => (pow_pos (pp p hp) _).ne'),log_pow] at L
  simp only [log_pow] at L
  apply le_of_mul_le_mul_right _ (show 0 < (t : ℝ)*log t by positivity)
  rw [sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left L (by norm_num : (0 : ℝ) ≤ 4))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨pr,pt,sq⟩ := hs p hp
  have q := pp p hp
  have lp := log_le_log (by linarith : 0 < (t : ℝ)) (show (t : ℝ) ≤ (p : ℝ)^2 by exact_mod_cast sq.le)
  rw [log_pow] at lp
  push_cast at lp
  have div : t / (p : ℝ) ≤ 2 * ↑(t/p) := by
    rw [div_le_iff₀ q]
    have d := Nat.div_add_mod t p
    have e := Nat.mod_lt t pr.pos
    have j : 1 ≤ t/p := Nat.div_pos pt pr.pos
    exact_mod_cast (show t ≤ 2*(t/p)*p by nlinarith)
  rw [one_div,← mul_assoc,inv_mul_eq_div]
  linarith [mul_le_mul div lp lt.le (by positivity)]

noncomputable def density (k : ℕ) (p : ℕ) : ℝ := k / (p : ℝ)

lemma goodD {k : ℕ} (hs : ∀ p ∈ S, k < p) : Good S (density k) := by
  intro p hp
  have h := hs p hp
  have q : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  exact ⟨by unfold density; positivity, (div_le_one q).mpr (by exact_mod_cast h.le)⟩

open Real in
lemma ratio (k : ℕ) (hs : ∀ p ∈ S, k < p) (h : (∑ p ∈ S, 1/(p : ℝ)) ≤ 4) :
    W S (density k) ≤ V S (density k) * 2^(24*k*(k+1)) := by
  let C := 3*k*(k+1)
  have z : ∀ p ∈ S, 0 ≤ density k p := fun p hp => (goodD hs p hp).1
  unfold W V
  calc
    _ ≤ ∏ p ∈ S, ((1-density k p)*exp ((C : ℝ)*(1/(p : ℝ)))) := by
      refine prod_le_prod (fun p hp => by linarith [z p hp]) fun p hp => ?_
      have hp' : (k : ℝ)+1 ≤ p := by exact_mod_cast hs p hp
      have q : 0 < (p : ℝ) := by linarith
      have y : 1 ≤ ((k : ℝ)+1)*(1-density k p) := by
        unfold density
        field_simp
        nlinarith [mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg (α := ℝ) k)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _)
        (sub_nonneg.mpr (goodD hs p hp).2))
      have j := mul_le_mul_of_nonneg_left y (z p hp)
      unfold C density at *
      push_cast
      simp only [div_eq_mul_inv] at j ⊢
      linarith
    _ = V S (density k) * exp ((C : ℝ) * ∑ p ∈ S, 1/(p : ℝ)) := by
      rw [prod_mul_distrib,← exp_sum,← mul_sum]
      rfl
    _ ≤ V S (density k) * exp (↑(C*4 : ℕ)*1) := by
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (vpos (goodD hs))
      push_cast
      simpa using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) C)
    _ ≤ V S (density k) * 2^(24*k*(k+1)) := by
      rw [exp_nat_mul,show 24*k*(k+1) = 2*(C*4) by unfold C; ring,pow_mul (2 : ℝ) 2]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos 1).le
        (by linarith [exp_one_lt_d9] : exp 1 ≤ 2^2) (C*4)) (vpos (goodD hs))

lemma budget (t m r : ℕ) (ht : 2 ≤ t) (hm : m ≤ t) :
    let a := t.sqrt^(8*(r+6))
    let b := (1+m*t)^(r+2)
    a*b+a*(b+b) ≤ t^(8*(r+4)) := by
  intro a b
  have ha : a ≤ t^(4*(r+6)) := by
    unfold a
    rw [show 8*(r+6) = 2*(4*(r+6)) by ring,pow_mul]
    exact Nat.pow_le_pow_left (Nat.sqrt_le' _) _
  have hb : b ≤ t^(3*(r+2)) := by
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    nlinarith [Nat.mul_le_mul_right t hm,Nat.mul_le_mul_right (t^2) ht]
  calc
    _ = 3*(a*b) := by ring
    _ ≤ t^2*(t^(4*(r+6))*t^(3*(r+2))) :=
      Nat.mul_le_mul (by nlinarith) (Nat.mul_le_mul ha hb)
    _ ≤ _ := by
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)

lemma block (k t n : ℕ) (ht : 1 < t)
    (hs : ∀ p ∈ S, p.Prime ∧ k < p ∧ p ≤ t ∧ t < p^2) :
    ∃ l u, Box S ((1+S.card*t)^(24*k*(k+1)+n)) l u ∧
      (u (density k) - l (density k))*2^n ≤ V S (density k) := by
  obtain ⟨l,u,A,G⟩ := trunc t S (fun p hp => ⟨(hs p hp).1.pos,(hs p hp).2.2.1⟩)
    (24*k*(k+1)+n)
  have H := fun p (hp : p ∈ S) => (hs p hp).2.1
  have z := (G _ (goodD H)).trans (ratio k H (mass t ht S fun p hp =>
    ⟨(hs p hp).1,(hs p hp).2.2⟩))
  rw [pow_add,mul_comm (2^(24*k*(k+1)) : ℝ),← mul_assoc] at z
  exact ⟨l,u,A,le_of_mul_le_mul_right z (by positivity)⟩

set_option maxHeartbeats 900000 in
lemma sieve (k : ℕ) (hk : 3 ≤ k) (t : ℕ) (ht : 1 ≤ t) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ k < p ∧ p ≤ t) (n : ℕ) :
    ∃ l u, Box s (t^(8*(24*k*(k+1)+n+4))) l u ∧
      (u (density k) - l (density k))*2^n ≤ V s (density k) := by
  induction t using Nat.strong_induction_on generalizing s n with
  | h t ih =>
    by_cases h : t ≤ k
    · have e : s = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp =>
        (hs p hp).2.1.not_ge ((hs p hp).2.2.trans h)
      subst s
      refine ⟨fun _ => 1,fun _ => 1,⟨cn (Nat.one_le_pow _ _ ht) _ (by simp),
        cn (Nat.one_le_pow _ _ ht) _ (by simp),by simp [V]⟩,by simp [V]⟩
    have t2 : 1 < t := by omega
    let A := s.filter (fun p => p ≤ t.sqrt)
    let B := s.filter (fun p => ¬ p ≤ t.sqrt)
    have d : Disjoint A B := by
      exact disjoint_left.mpr fun _ u v => (mem_filter.mp v).2 (mem_filter.mp u).2
    have e : A ∪ B = s := by
      ext p
      simp only [A,B,mem_union,mem_filter]
      tauto
    have ha : ∀ p ∈ A, p.Prime ∧ k < p ∧ p ≤ t.sqrt := by
      intro p hp
      obtain ⟨u,v⟩ := mem_filter.mp hp
      exact ⟨(hs p u).1,(hs p u).2.1,v⟩
    have hb : ∀ p ∈ B, p.Prime ∧ k < p ∧ p ≤ t ∧ t < p^2 := by
      intro p hp
      obtain ⟨u,v⟩ := mem_filter.mp hp
      exact ⟨(hs p u).1,(hs p u).2.1,(hs p u).2.2,Nat.sqrt_lt'.mp (lt_of_not_ge v)⟩
    have m : B.card ≤ t := by
      have sub : B ⊆ Icc 1 t := fun p hp => mem_Icc.mpr ⟨(hb p hp).1.pos,(hb p hp).2.2.1⟩
      simpa using card_le_card sub
    obtain ⟨l,u,X,G⟩ := ih t.sqrt (Nat.sqrt_lt_self t2) (Nat.sqrt_pos.mpr ht) A ha (n+2)
    obtain ⟨a,b,Y,F⟩ := block k t (n+2) t2 hb
    have C := combine X Y d
    rw [e] at C
    have R := budget t B.card (24*k*(k+1)+n) t2 m
    simp only [Nat.add_assoc] at R C
    refine ⟨_,_,⟨C.1.weaken (Subset.refl _) R,C.2.1.weaken (Subset.refl _) R,C.2.2⟩,?_⟩
    have xa := goodD (fun p hp => (ha p hp).2.1)
    have xb := goodD (fun p hp => (hb p hp).2.1)
    obtain ⟨hl,hu⟩ := X.2.2 _ xa
    obtain ⟨hm,hw⟩ := Y.2.2 _ xb
    rw [show V s (density k) = V A (density k)*V B (density k) by
      unfold V; rw [← prod_union d,e]]
    rw [pow_add,show (2:ℝ)^2 = 4 by norm_num] at G F
    exact gap (vpos xa) (vpos xb) hl hu hm hw (one_le_pow₀ (by norm_num)) G F

lemma indicator (s A : Finset ℕ) :
    (∏ p ∈ s, if p ∈ A then (1 : ℝ) else 0) = if s ⊆ A then 1 else 0 := by
  split_ifs with h
  · exact prod_eq_one fun p hp => if_pos (h hp)
  · obtain ⟨p,hp,q⟩ := not_subset.mp h
    exact prod_eq_zero hp (if_neg q)

lemma finalCost (k : ℕ) (hk : 3 ≤ k) :
    8*(24*k*(k+1)+2+4) ≤ 100*k^100 := by
  have h := Nat.pow_le_pow_right (show 0 < k by omega) (show 3 ≤ 100 by decide)
  nlinarith [Nat.mul_le_mul_right (k^2) hk,Nat.mul_le_mul_right k hk]

end Brun387

open Brun387

theorem OMA.solution : OMA.R_Erdos387_erdos_387_R1_H2_R2_H1_R1.H1 := by
  refine ⟨3,?_⟩
  intro k hk
  refine ⟨k,?_⟩
  intro t ht
  let s := (Ioo k t).filter Nat.Prime
  have H : ∀ p ∈ s, p.Prime ∧ k < p ∧ p ≤ t := by
    intro p hp
    obtain ⟨h,pr⟩ := mem_filter.mp hp
    exact ⟨pr,(mem_Ioo.mp h).1,(mem_Ioo.mp h).2.le⟩
  obtain ⟨l,u,B,G⟩ := sieve k (by omega) t (by omega) s H 2
  obtain ⟨D,w,hd,hw,E⟩ := collect (B.1.weaken (Subset.refl _)
    (Nat.pow_le_pow_right (by omega) (finalCost k (by omega))))
  refine ⟨D,w,hd,hw,?_,?_⟩
  · intro A hA
    let x : ℕ → ℝ := fun p => if p ∈ A then 1 else 0
    have hx : Good s x := by
      intro p _
      unfold x
      split <;> norm_num
    have L := (B.2.2 x hx).1
    rw [E] at L
    simp only [x,indicator,mul_ite,mul_one,mul_zero] at L
    refine L.trans ?_
    by_cases h : A = ∅
    · simp [h,V,x]
    · rw [if_neg h]
      obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr h
      exact le_of_eq (prod_eq_zero (hA hp) (by simp [hp]))
  · rw [← show l (density k) = ∑ d ∈ D, w d * ∏ p ∈ d, (k : ℝ) / p from E _]
    change 3 / 4 * V s (density k) ≤ _
    linarith [(B.2.2 _ (goodD (fun p hp => (H p hp).2.1))).2]
