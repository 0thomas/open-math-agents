import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3: hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1
-- Credit: @para1lel
-- H3 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3, 1, true), (5, 1, true), (17, 1, false), (19, 1, false), (23, 1, false), (37, 2, true), (43, 1, false)] 45 3 (10 ^ 21)

-- Primitive deficiency and an interval of sums of distinct divisors
-- cover all excesses from 31 up. For the other excesses the inverse
-- congruence singles out the possible products of the three prime
-- powers. The first of them must divide Z, its divisor sum must divide Y.
namespace SquareThirtySeven
open Finset

private abbrev M : ℕ := 6559844145
private abbrev Base (a : ℕ) := a ∣ M ∧ a < M

private def Covers (P : ℕ → Prop) (b : ℕ) : Prop :=
  ∀ t, 31 ≤ t → t ≤ b → ∃ s : Finset ℕ, (∀ d ∈ s, P d) ∧ ∑ d ∈ s, d = t

private def extend : ℕ → ℕ → List ℕ → Bool
  | _, b, [] => decide (3000000000 ≤ b)
  | lo, b, x :: l => decide (lo < x ∧ x ∣ M ∧ x < M ∧ x + 30 ≤ b) && extend x (b+x) l

private lemma extend_sound (l : List ℕ) (lo b : ℕ)
    (h : Covers (fun d => Base d ∧ d ≤ lo) b) (ok : extend lo b l = true) :
    Covers (Base) 3000000000 := by
  induction l generalizing lo b with
  | nil =>
    have endpt : 3000000000 ≤ b := by simpa [extend] using ok
    intro t ht hu
    obtain ⟨s,hs,he⟩ := h t ht (hu.trans endpt)
    exact ⟨s,fun d hd => (hs d hd).1,he⟩
  | cons x l ih =>
    rw [extend, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨gt,dv,lt,gap⟩,tail⟩ := ok
    apply ih x (b+x) _ tail
    intro t ht hu
    by_cases small : t ≤ b
    · obtain ⟨s,hs,he⟩ := h t ht small
      exact ⟨s,fun d hd => ⟨(hs d hd).1,(hs d hd).2.trans gt.le⟩,he⟩
    obtain ⟨s,hs,he⟩ := h (t-x) (by omega) (by omega)
    have fresh : x ∉ s := fun hx => (not_le.mpr gt) (hs x hx).2
    refine ⟨insert x s, ?_, by rw [sum_insert fresh,he]; omega⟩
    intro d hd
    rcases mem_insert.mp hd with rfl|hd
    · exact ⟨⟨dv,lt⟩,le_rfl⟩
    · exact ⟨(hs d hd).1,(hs d hd).2.trans gt.le⟩

private def small : Finset ℕ := {1, 3, 5, 15, 17, 19, 23, 37}

private lemma base_interval : Covers (Base) 3000000000 := by
  have box : ∀ i : Fin 59, ∃ s ∈ small.powerset, ∑ d ∈ s, d = i.val + 31 := by decide +kernel
  have good : ∀ d ∈ small, d ∣ M ∧ d < M ∧ d ≤ 37 := by decide
  let l := [57, 115, 215, 437, 851, 1615, 3145, 5865, 12255, 23865, 43401, 90687, 179265, 349095, 695267, 1374365, 2676395, 5003695, 10429005, 20309115, 35458617, 69050991, 128624395, 177293085, 345254955, 385873185, 437322943, 1311968829, 2186614715]
  apply extend_sound l 37 89 _ (by decide +kernel)
  intro t hl hu
  obtain ⟨s,hs,he⟩ := box ⟨t-31,by omega⟩
  refine ⟨s, ?_, he.trans (Nat.sub_add_cancel hl)⟩
  intro d hd
  exact and_assoc.mpr (good d (mem_powerset.mp hs hd))

-- The quotient gives the coefficient of the new copy. The remainder,
-- buffered by 31, is still in the old interval.
private lemma add_copy {X P : ℕ → Prop} {L : ℕ} (base : Covers X L) (len : 31 ≤ L) {b r : ℕ} (hc : Covers P b) (hr : 0 < r)
    (gap : 31 + r*31 ≤ b) (dis : ∀ d, X d → ¬P (r*d)) :
    Covers (fun d => P d ∨ ∃ a, X a ∧ d = r*a) (b+r*L) := by
  intro t ht hu
  by_cases low : t ≤ b
  · obtain ⟨s,hs,h⟩ := hc t ht low
    exact ⟨s,fun d hd => .inl (hs d hd),h⟩
  let k := min ((t-31)/r) L
  have kl : 31 ≤ k := by
    apply le_min _ len
    rw [Nat.le_div_iff_mul_le hr, mul_comm]
    omega
  have ku : k ≤ L := min_le_right _ _
  have upper : r*k ≤ t-31 := by
    apply le_trans (Nat.mul_le_mul_left _ (min_le_left _ _))
    exact Nat.mul_div_le _ _
  have lower : t-r*k ≤ b := by
    unfold k
    rcases le_total ((t-31)/r) L with hm|hm
    · rw [min_eq_left hm]
      have h := Nat.lt_mul_div_succ (t-31) hr
      rw [mul_add, mul_one] at h
      omega
    · rw [min_eq_right hm]; omega
  obtain ⟨s,hs,hse⟩ := hc (t-r*k) (by omega) lower
  obtain ⟨u,hu,hue⟩ := base k kl ku
  have hd : Disjoint s (u.image (r * ·)) := by
    refine disjoint_left.mpr ?_
    intro d hd hdu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hdu
    exact dis a (hu a ha) (hs _ hd)
  refine ⟨s ∪ u.image (r * ·), ?_, ?_⟩
  · intro d h
    rcases mem_union.mp h with hh|hh
    · exact .inl (hs d hh)
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hh
    exact .inr ⟨a,hu a ha,rfl⟩
  · rw [sum_union hd, hse, sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hr h),
      ← Finset.mul_sum, hue]
    omega

private abbrev Div (m a : ℕ) := a ∣ m ∧ a < m

private lemma prime_copy {m r b c : ℕ} (base : Covers (Div m) b)
    (hr : 0 < r) (nr : ¬r ∣ m) (gap : 31 + r*31 ≤ b) (le : c ≤ b+r*b) :
    Covers (Div (m*r)) c := by
  have dis : ∀ d, Div m d → ¬Div m (r*d) := by
    intro d _ h
    exact nr (dvd_trans (dvd_mul_right _ _) h.1)
  have full := add_copy base (by omega) base hr gap dis
  intro t ht hu
  obtain ⟨s,hs,he⟩ := full t ht (hu.trans le)
  refine ⟨s,?_,he⟩
  intro d hd
  rcases hs d hd with h|⟨a,ha,rfl⟩
  · exact ⟨dvd_mul_of_dvd_left h.1 _,h.2.trans_le (Nat.le_mul_of_pos_right _ hr)⟩
  · rw [mul_comm r]
    exact ⟨Nat.mul_dvd_mul ha.1 (dvd_refl r),Nat.mul_lt_mul_of_pos_right ha.2 hr⟩


-- Source: submitted/f865a9ce5e76bcb0f4ba.lean (via LTS Wiki)
-- Complement a divisor set summing to the abundance excess.
private lemma no_gap {B p R : ℕ} (hb : B.Prime) (hp : p.Prime)
    (bm : ¬B ∣ M) (pm : ¬p ∣ M*B) (qm : ∀ d, Div M d → ¬Div (M*B*p) (R*d))
    (dv : B*p ∣ R) (lb : 45 ≤ B) (bp : B < p) (bound : R ≤ 152442646181)
    (weird : (M*R).Weird)
    (lo : 2*(M*R)+31 ≤ ArithmeticFunction.sigma 1 (M*R))
    (hi : ArithmeticFunction.sigma 1 (M*R) ≤ 2*(M*R)+3000000000*R) : False := by
  have rn : 0 < R := by
    by_contra! hz
    have : R = 0 := by omega
    simp [this,Nat.Weird,Nat.Abundant] at weird
  have prod := Nat.le_of_dvd rn dv
  have pp := (Nat.mul_le_mul_right p lb).trans prod
  have bb := (Nat.mul_le_mul_left B bp.le).trans prod
  have bnd : B < 1000000 := by
    by_contra! hh
    have := Nat.mul_le_mul hh hh
    omega
  have base : Covers (Div M) 3000000000 := base_interval
  have first : Covers (Div (M*B)) 135000000000 :=
    prime_copy base hb.pos bm (by omega) (by omega)
  have second : Covers (Div (M*B*p)) 6075000000000 :=
    prime_copy first hp.pos pm (by omega) (by omega)
  have both := add_copy base (by omega) second rn (by omega) qm
  rw [ArithmeticFunction.sigma_one_apply] at lo hi
  obtain ⟨s,hs,he⟩ := both ((∑ d ∈ (M*R).divisors, d) - 2*(M*R)) (by omega) (by omega)
  have subset : s ⊆ (M*R).properDivisors := by
    intro d hd
    rw [Nat.mem_properDivisors]
    rcases hs d hd with h|⟨a,ha,rfl⟩
    · have sub : M*B*p ∣ M*R := by rw [mul_assoc]; exact Nat.mul_dvd_mul_left _ dv
      exact ⟨dvd_trans h.1 sub, h.2.trans_le (Nat.le_of_dvd (by unfold M; positivity) sub)⟩
    · rw [mul_comm R]
      exact ⟨Nat.mul_dvd_mul ha.1 dvd_rfl, Nat.mul_lt_mul_of_pos_right ha.2 rn⟩
  refine weird.2 ⟨by unfold M; positivity, (M*R).properDivisors \ s, sdiff_subset, ?_⟩
  have sub := sum_sdiff (f := fun d : ℕ => d) subset
  have tot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := M*R)
  omega

open ArithmeticFunction

private def ps (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => ps p e + p^(e+1)

private lemma ps_sigma {p : ℕ} (h : Nat.Prime p) (e : ℕ) : sigma 1 (p^e) = ps p e := by
  rw [sigma_one_apply_prime_pow h]
  induction e with
  | zero => simp [ps]
  | succ e ih => rw [sum_range_succ, ih, ps]

private lemma ps_bound {p k : ℕ} (h : k+1 ≤ p) (e : ℕ) : k * ps p e ≤ (k+1)*p^e := by
  induction e with
  | zero => simp [ps]
  | succ e ih =>
    rw [ps,pow_succ]
    have hi := Nat.mul_le_mul_right (p^e) h
    linarith only [ih,hi]

private lemma prod_sigma {a b : ℕ} (hc : a.Coprime b) : sigma 1 (a*b) = sigma 1 a * sigma 1 b :=
  isMultiplicative_sigma.map_mul_of_coprime hc

private lemma weak {n a : ℕ} (h : ∀ d ∈ n.properDivisors, d.Deficient)
    (ha : a ∣ n) (lt : a < n) : sigma 1 a < 2*a := by
  have defic := h a (Nat.mem_properDivisors.mpr ⟨ha,lt⟩)
  unfold Nat.Deficient at defic
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

-- The prefix gcd d divides the excess. Check every positive
-- multiplier up to 30/d, including repeated powers in the prefix.
private lemma tiny {U V Z Y : ℕ} (pos : 0 < U)
    (lo : 2*(U*Z) < V*Y) (hi : V*Y < 2*(U*Z)+31) :
    ∃ t, 0 < t ∧ t ≤ 30 / (2*U).gcd V ∧ V*Y = 2*(U*Z)+(2*U).gcd V*t := by
  have hv := dvd_mul_of_dvd_left (Nat.gcd_dvd_right (2*U) V) Y
  have hu := dvd_mul_of_dvd_left (Nat.gcd_dvd_left (2*U) V) Z
  rw [mul_assoc 2] at hu
  obtain ⟨t,et⟩ := Nat.dvd_sub hv hu
  have dp := Nat.gcd_pos_of_pos_left V (by omega : 0 < 2*U)
  refine ⟨t, Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at et; omega),
    (Nat.le_div_iff_mul_le dp).mpr ?_, by omega⟩
  rw [mul_comm]; omega

-- A modular inverse turns a small excess into a short arithmetic
-- progression containing the product Z of the three largest prime powers.
private lemma residue {U V Z Y d t : ℕ} (k : ℕ) (hk : k*(2*U) ≡ d [MOD V])
    (he : V*Y = 2*(U*Z)+d*t) : V ∣ d*(Z+k*t) := by
  have h : k*(V*Y) ≡ d*(Z+k*t) [MOD V] := by
    rw [he,← mul_assoc 2 U Z,mul_add,mul_add d,← mul_assoc k,← mul_assoc k d,
      mul_comm k d,mul_assoc d k]
    exact (hk.mul_right Z).add_right _
  exact (h.dvd_iff dvd_rfl).mp (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

private def U (c d e g : ℕ) : ℕ :=
  3^1*5^1*17^(c+1)*19^(d+1)*23^(e+1)*37^2*43^(g+1)
private def V (c d e g : ℕ) : ℕ :=
  ps 3 1*ps 5 1*ps 17 (c+1)*ps 19 (d+1)*ps 23 (e+1)*ps 37 2*ps 43 (g+1)

private def excluded (U V Z Y : ℕ) : Prop :=
  V*163^3 ≤ 2*U*162^3 ∧ (5 ∣ Z ∨ ∀ r : Fin 118, (45+r.val) ∣ Z →
    ∀ m : Fin 6, (45+r.val)^(m.val+1) ∣ Z → ¬ ps (45+r.val) (m.val+1) ∣ Y)

private instance (U V Z Y : ℕ) : Decidable (excluded U V Z Y) := by
  unfold excluded
  infer_instance

private def checkPair (U V : ℕ) : Prop :=
  let d := (2*U).gcd V
  30 < d ∨
    (let k := (Nat.gcdA (2*U) V % (↑(V/d) : ℤ)).toNat
     k*(2*U) ≡ d [MOD V] ∧
     ∀ t : Fin (30/d),
       let a := k*(t.val+1)
       let bound := d*(10^21/U+a)
       ∀ i : Fin (bound/V), d*a < V*(i.val+1) → V*(i.val+1) ≤ bound →
         let Z := V*(i.val+1)/d-a
         let Y := (2*U*Z+d*(t.val+1))/V
         excluded U V Z Y)

private instance (U V : ℕ) : Decidable (checkPair U V) := by
  unfold checkPair
  infer_instance

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 7000 in
private lemma checked : ∀ c : Fin 6, ∀ d : Fin (6-c.val),
    ∀ e : Fin (6-c.val-d.val), ∀ g : Fin (6-c.val-d.val-e.val),
    let u := U c.val d.val e.val g.val
    let v := V c.val d.val e.val g.val
    u*45^3 < 10^21 → v < 2*u → checkPair u v := by decide +kernel

private lemma cert_sound {Z Y U V : ℕ} (pos : 0 < U) (vp : 0 < V) (zp : 0 < Z)
    (bound : U*Z < 10^21) (good : checkPair U V) (lo : 2*(U*Z) < V*Y) (bad : ¬excluded U V Z Y) :
    2*(U*Z)+31 ≤ V*Y := by
  by_contra! hi
  let d := (2*U).gcd V
  have dp : 0 < d := Nat.gcd_pos_of_pos_left V (by omega : 0 < 2*U)
  obtain ⟨t,tp,tl,he⟩ := tiny pos lo hi
  rcases good with large|ok
  · have ht := (Nat.le_div_iff_mul_le dp).mp tl
    have := Nat.le_mul_of_pos_left d tp
    omega
  let k := (Nat.gcdA (2*U) V % (↑(V/d) : ℤ)).toNat
  let a := k*t
  have check := ok.2 ⟨t-1,by omega⟩
  dsimp only at check
  rw [Nat.sub_add_cancel tp] at check
  obtain ⟨s,hs⟩ := residue k ok.1 he
  change d*(Z+a) = V*s at hs
  have le : Z ≤ 10^21/U := (Nat.le_div_iff_mul_le pos).mpr ((mul_comm Z U).trans_le bound.le)
  have lower : d*a < V*s := hs ▸ Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_left zp) dp
  have upper : V*s ≤ d*(10^21/U+a) := hs ▸ Nat.mul_le_mul_left _ (Nat.add_le_add_right le _)
  have lt : s ≤ d*(10^21/U+a)/V := (Nat.le_div_iff_mul_le vp).mpr (by rw [mul_comm s]; exact upper)
  have sp : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at lower; omega)
  have hab := check ⟨s-1,by change s-1 < d*(10^21/U+a)/V; omega⟩
  dsimp only at hab
  rw [Nat.sub_add_cancel sp] at hab
  have no := hab lower upper
  have hz : V*s/d-a = Z := by rw [←hs,Nat.mul_div_cancel_left _ dp,Nat.add_sub_cancel]
  have hy : (2*U*Z+d*t)/V = Y := by rw [mul_assoc 2, ←he, Nat.mul_div_cancel_left _ vp]
  change excluded U V (V*s/d-a) ((2*U*(V*s/d-a)+d*t)/V) at no
  rw [hz,hy] at no
  exact bad no

private def D (c d e g : ℕ) := 17^c*19^d*23^e*43^g

private lemma factored (c d e g : ℕ) : U c d e g = M * D c d e g := by
  unfold U M D; ring

private lemma sig (c d e g : ℕ) : sigma 1 (U c d e g) = V c d e g := by
  unfold U V
  have rule (x y z : ℕ) (hc : x.Coprime y) (hy : Nat.Prime y) :
      sigma 1 (x * y^z) = sigma 1 x * ps y z := by rw [prod_sigma (hc.pow_right _), ps_sigma hy]
  rw [rule,rule,rule,rule,rule,rule,ps_sigma (by decide : Nat.Prime 3)]
  all_goals first | rfl | decide +kernel | (simp only [Nat.coprime_mul_iff_left,
    Nat.coprime_pow_left_iff (Nat.succ_pos _)]; decide +kernel)

private lemma cop {r : ℕ} (hr : r.Prime) (l : 45 ≤ r) (c d e g : ℕ) :
    r.Coprime (U c d e g) := by
  have step (x : ℕ) (hx : 0 < x) (h : x < 45) : r.Coprime x :=
    hr.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hx hd; omega)
  unfold U
  simp only [Nat.coprime_mul_iff_right,Nat.coprime_pow_right_iff (Nat.succ_pos _)]
  repeat' first | constructor | exact step _ (by omega) (by omega)

private lemma exact_check {c d e g : ℕ}
    (size : U c d e g*45^3 < 10^21) (strict : V c d e g < 2*U c d e g) :
    checkPair (U c d e g) (V c d e g) := by
  have lim : D c d e g ≤ 1672895 := by rw [factored] at size; unfold M at size; omega
  unfold D at lim
  have sum : 17^(c+d+e+g) ≤ 17^c*19^d*23^e*43^g := by
    simp only [pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
      (Nat.pow_le_pow_left (by decide) d)) (Nat.pow_le_pow_left (by decide) e))
      (Nat.pow_le_pow_left (by decide) g)
  have ht : c+d+e+g < 6 := by
    by_contra! h; have := Nat.pow_le_pow_right (by decide : 0 < 17) h; omega
  exact checked ⟨c,by omega⟩ ⟨d,by dsimp; omega⟩ ⟨e,by dsimp; omega⟩
    ⟨g,by dsimp; omega⟩ size strict

private lemma ratio {B p q k : ℕ} (l : k+1 ≤ B) (bp : B < p) (pq : p < q) (m i j : ℕ) :
    k^3*(ps B m*(ps p i*ps q j)) ≤ (k+1)^3*(B^m*(p^i*q^j)) := by
  have r := Nat.mul_le_mul (ps_bound l m) (Nat.mul_le_mul (ps_bound (l.trans bp.le) i)
    (ps_bound (l.trans (bp.trans pq).le) j))
  convert r using 1 <;> ring

set_option maxHeartbeats 1800000 in
private lemma finish (c d e g : ℕ) {B p q m i j : ℕ} (hB : B.Prime)
    (hp : p.Prime) (hq : q.Prime) (lb : 45 ≤ B) (bp : B < p) (pq : p < q)
    (hm : 0 < m) (hi : 0 < i) (hj : 0 < j)
    (bound : U c d e g*(B^m*(p^i*q^j)) < 10^21)
    (weird : (U c d e g*(B^m*(p^i*q^j))).Weird)
    (defic : ∀ x ∈ (U c d e g*(B^m*(p^i*q^j))).properDivisors, x.Deficient) : False := by
  let u := U c d e g
  let v := V c d e g
  let z := B^m*(p^i*q^j)
  let y := ps B m*(ps p i*ps q j)
  let r := D c d e g
  have hu : 0 < u := by unfold u U; positivity
  have hB0 := hB.pos
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hz : 0 < z := by unfold z; positivity
  have zm : 45^3 ≤ z := by
    change 45*(45*45) ≤ B^m*(p^i*q^j)
    exact Nat.mul_le_mul (lb.trans (Nat.le_self_pow hm.ne' B))
      (Nat.mul_le_mul ((lb.trans bp.le).trans (Nat.le_self_pow hi.ne' p))
        ((lb.trans (bp.trans pq).le).trans (Nat.le_self_pow hj.ne' q)))
  have strict : v < 2*u := by
    have := weak defic (dvd_mul_right u z) (lt_mul_of_one_lt_right hu (by omega))
    unfold u at this; rw [sig] at this; exact this
  have fit : checkPair u v := exact_check ((Nat.mul_le_mul_left u zm).trans_lt bound) strict
  have prime1 := (Nat.coprime_primes hB hp).mpr bp.ne
  have prime2 := (Nat.coprime_primes hB hq).mpr (bp.trans pq).ne
  have prime3 := (Nat.coprime_primes hp hq).mpr pq.ne
  have cb := cop hB lb c d e g
  have cp := cop hp (lb.trans bp.le) c d e g
  have cq := cop hq (lb.trans (bp.trans pq).le) c d e g
  have sigprod : sigma 1 (u*z) = v*y := by
    have tail := (cb.pow_left m).mul_left ((cp.pow_left i).mul_left (cq.pow_left j))
    have prod := (prime1.pow_left m |>.pow_right i).mul_right (prime2.pow_left m |>.pow_right j)
    unfold u z v y
    rw [prod_sigma tail.symm,prod_sigma prod,prod_sigma (prime3.pow_left i |>.pow_right j),
      sig,ps_sigma hB,ps_sigma hp,ps_sigma hq]
  have ab : 2*(u*z) < v*y := by
    rw [←sigprod, sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp weird.1
  have hv : 0 < v := by by_contra! h; rw [show v = 0 by omega,zero_mul] at ab; omega
  have no : ¬excluded u v z y := by
    rintro ⟨boundv,tests⟩
    have top : B < 163 := by
      by_contra! too
      have ht := Nat.mul_le_mul_left v (ratio (k := 162) too bp pq m i j)
      change v*(162^3*y) ≤ v*(163^3*z) at ht
      have comp := Nat.mul_le_mul_right z boundv
      linarith only [ht,comp,ab]
    have mt : m ≤ 6 := by
      have umin : M ≤ u := by
        rw [show u = M*r from factored _ _ _ _]
        exact Nat.le_mul_of_pos_right _ (by unfold r D; positivity)
      by_contra! h
      have too := (Nat.pow_le_pow_right (by decide : 0 < 45) h).trans (Nat.pow_le_pow_left lb m)
      have low : 45^7 ≤ z := too.trans (Nat.le_mul_of_pos_right _ (by positivity))
      have contra := (Nat.mul_le_mul umin low).trans_lt bound
      exact (by decide : ¬ M*45^7 < 10^21) contra
    rcases tests with five|notdiv
    · have nz {x : ℕ} (h : x.Prime) (l : 45 ≤ x) : x.Coprime 5 :=
        h.coprime_iff_not_dvd.mpr (fun hc => by have := Nat.le_of_dvd (by decide : 0 < 5) hc; omega)
      have hcop : z.Coprime 5 := ((nz hB lb).pow_left m).mul_left
        (((nz hp (by omega)).pow_left i).mul_left ((nz hq (by omega)).pow_left j))
      exact (by decide : Nat.Prime 5).coprime_iff_not_dvd.mp hcop.symm five
    have ex := notdiv ⟨B-45,by omega⟩
    dsimp only at ex
    rw [Nat.add_sub_of_le lb] at ex
    have ex2 := ex (dvd_mul_of_dvd_left (dvd_pow_self _ hm.ne') _) ⟨m-1,by omega⟩
    dsimp only at ex2
    rw [Nat.sub_add_cancel hm] at ex2
    exact ex2 (dvd_mul_right _ _) (dvd_mul_right _ _)
  have wide := cert_sound hu hv hz bound fit ab no
  have eq : u = M*r := factored c d e g
  have up : v*y ≤ 2*(u*z)+3000000000*(r*z) := by
    have yb : 44^3*y ≤ 45^3*z := ratio (k := 44) lb bp pq m i j
    have hh := Nat.mul_le_mul strict.le yb
    rw [eq] at hh ⊢
    unfold M at hh ⊢
    linarith only [hh, Nat.zero_le (r*z)]
  rw [←sigprod,eq,mul_assoc M] at up wide
  have size : r*z ≤ 152442646181 := by
    change u*z < 10^21 at bound
    rw [eq,mul_assoc M] at bound; unfold M at bound; omega
  rw [factored] at cb cp cq weird
  have bM := (Nat.coprime_mul_iff_right.mp cb).1
  have pM := (Nat.coprime_mul_iff_right.mp cp).1
  have qM := (Nat.coprime_mul_iff_right.mp cq).1
  have dis : ∀ d, Div M d → ¬Div (M*B*p) (r*z*d) := by
    intro x _ hx
    have dvd : q ∣ r*z := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (dvd_pow_self _ hj.ne') _) _) _
    exact hq.coprime_iff_not_dvd.mp ((qM.mul_right prime2.symm).mul_right prime3.symm)
      (dvd_trans (dvd_mul_of_dvd_left dvd _) hx.1)
  have dv : B*p ∣ r*z := dvd_mul_of_dvd_right (Nat.mul_dvd_mul (dvd_pow_self _ hm.ne')
    (dvd_mul_of_dvd_left (dvd_pow_self _ hi.ne') _)) _
  rw [mul_assoc M] at weird
  exact no_gap hB hp (hB.coprime_iff_not_dvd.mp bM) (hp.coprime_iff_not_dvd.mp
    (pM.mul_right prime1.symm)) dis dv lb bp size weird wide up

private abbrev Fit (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private lemma fixed {r m : ℕ} {s xs} (h : List.Forall₂ Fit ((r,m,true) :: s) xs) :
    ∃ ys, List.Forall₂ Fit s ys ∧ xs = (r,m)::ys := by
  obtain ⟨⟨a,b⟩,ys,hx,hy,rfl⟩ := List.forall₂_cons_left_iff.mp h
  exact ⟨ys,hy,by rw [show r = a from hx.2.1, show m = b from hx.2.2.2 rfl]⟩

private lemma flexible {r : ℕ} {s xs} (h : List.Forall₂ Fit ((r,1,false) :: s) xs) :
    ∃ k ys, List.Forall₂ Fit s ys ∧ xs = (r,k+1)::ys := by
  obtain ⟨⟨a,b⟩,ys,hx,hy,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have hb : 1 ≤ b := hx.2.2.1
  exact ⟨b-1,ys,hy,by rw [show r = a from hx.2.1,Nat.sub_add_cancel hb]⟩

private lemma tail :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ Fit [(3,1,true),(5,1,true),(17,1,false),(19,1,false),
        (23,1,false),(37,2,true),(43,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 45) ∧ ys.length = 3 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys input _
  obtain ⟨hx,hy,hsize⟩ := input
  obtain _ | ⟨⟨B,m⟩,ys⟩ := ys
  · simp at hsize
  have ln : ys.length = 2 := by simpa using hsize
  obtain ⟨⟨p,i⟩,⟨q,j⟩,rfl⟩ := List.length_eq_two.mp ln
  obtain ⟨lb,_,hB,_,hm,lp,_,hp,_,pi,next,_,hq,_,qj,_⟩ := hy
  obtain ⟨_,h1,rfl⟩ := fixed hx
  obtain ⟨_,h2,rfl⟩ := fixed h1
  obtain ⟨u,_,h3,rfl⟩ := flexible h2
  obtain ⟨e,_,h4,rfl⟩ := flexible h3
  obtain ⟨f,_,h5,rfl⟩ := flexible h4
  obtain ⟨_,h6,rfl⟩ := fixed h5
  obtain ⟨v,_,h7,rfl⟩ := flexible h6
  rw [List.forall₂_nil_left_iff.mp h7]
  change 45 ≤ B at lb
  have bp : B < p := by change B+2 ≤ p at lp; omega
  have pq : p < q := by change p+2 ≤ q at next; omega
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one]
  simpa only [U,mul_assoc] using finish u e f v hB hp hq lb bp pq hm pi qj

end SquareThirtySeven

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
  exact SquareThirtySeven.tail

