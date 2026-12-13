import OMAReductions.R_oeis_a370789_R1

-- Reduction oeis-a370789.R1.H1.R1 of step oeis-a370789.R1.H1
-- Credit: @para1lel

namespace OMA.R_oeis_a370789_R1_H1_R1

/-!
For an odd harmonic divisor d the integer H satisfies Hσ(d)=τ(d)d.
An adaptive Euler-product cut gives d ≤ (τ(d)k+1)^(4^k) for k=ω(d).
Raise this inequality to the second power and absorb τ(d)^(2·4^k)
using the elementary divisor bound below. This bounds d independently
of its perfect host. For n=d*c the second search is bounded in terms of
d and ω(c) alone. In the unitary case it suffices to search multiples
of the reduced numerator, with a lower bound on every prime divisor.
Both exclusions as the two ranks vary remain open.

Credits: Ivan N. Ianakiev, Sudharsan Rajendiran (OEIS A370789), @Value-DD
(#129421), G. L. Cohen and R. M. Sorli, Harmonic seeds, Fibonacci Quarterly
36 (1998), 386–390, for the unitary perspective. The Euler cut adapts
our #276023 and #277072. See also Artjuhov and Kanold via Paul Pollack,
https://www.pollack-math.net/dickson-fixed.pdf.
-/
open Finset ArithmeticFunction
/-- Admit a weight whenever it is at most A times the running product.
The threshold at most squares at each admission. -/
private lemma product_threshold {ι : Type} (w : ι → ℕ) (A : ℕ) (s : Finset ι)
    (hw : ∀ i ∈ s, 0 < w i) (B : ℕ) (hb : 0 < B) :
    ∃ U, A*B ≤ U ∧ U ≤ (A*B)^(2^s.card) ∧
      A*B*∏ i ∈ s, (if w i ≤ U then w i else 1) ≤ U := by
  classical
  induction s using Finset.strongInductionOn generalizing B with
  | _ s ih =>
    by_cases h : ∃ i ∈ s, w i ≤ A*B
    · obtain ⟨i,hi,hi'⟩ := h
      have hwi := hw i hi
      obtain ⟨U,hU,hmax,hprod⟩ := ih (s.erase i) (erase_ssubset hi)
        (fun j hj => hw j (mem_of_mem_erase hj)) _ (Nat.mul_pos hb hwi)
      have hstep : A*B ≤ A*(B*w i) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hwi)
      refine ⟨U,hstep.trans hU,hmax.trans ?_,?_⟩
      · have hcard : s.card = (s.erase i).card + 1 := by
          rw [card_erase_of_mem hi];have := card_pos.mpr ⟨i,hi⟩;omega
        rw [hcard,pow_succ',pow_mul]
        exact Nat.pow_le_pow_left (by rw [← mul_assoc,sq];exact Nat.mul_le_mul_left _ hi') _
      · rw [← mul_prod_erase _ _ hi,if_pos (hi'.trans (hstep.trans hU)),← mul_assoc,mul_assoc A B]
        exact hprod
    · push Not at h
      refine ⟨A*B,le_rfl,Nat.le_self_pow (by positivity) _,?_⟩
      rw [prod_eq_one (fun i hi => if_neg (h i hi).not_ge),mul_one]

private lemma mc_block_ratio {p i : ℕ} (hp : Nat.Prime p) :
    0 < sigma 1 (p^i) ∧ p^i ≤ sigma 1 (p^i) ∧
    ((p^i : ℕ) : ℚ) / sigma 1 (p^i) - ((p-1 : ℕ) : ℚ) / p =
      1 / ((p : ℚ) * sigma 1 (p^i)) := by
  have hp0 := hp.pos
  have ha : p^i ≤ sigma 1 (p^i) := by
    rw [sigma_one_apply_prime_pow hp, sum_range_succ]
    exact Nat.le_add_left _ _
  have hs : 0 < sigma 1 (p^i) := lt_of_lt_of_le (pow_pos hp0 i) ha
  have hg : sigma 1 (p^i) * (p-1) + 1 = p^i * p := by
    rw [sigma_one_apply_prime_pow hp, ← pow_succ]
    simpa only [Nat.sub_add_cancel (show 1 ≤ p from hp0)] using geom_sum_mul_add (p-1) (i+1)
  have he : (sigma 1 (p^i) : ℚ) * ((p-1 : ℕ) : ℚ) + 1 = ((p^i : ℕ) : ℚ) * p := by
    exact_mod_cast hg
  refine ⟨hs, ha, ?_⟩
  field_simp
  linarith only [he]

private lemma mc_mul_error {x y a b e f : ℚ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hx : |x-a| ≤ e) (hb : |y-b| ≤ f) :
    |x*y-a*b| ≤ e+f := by
  calc
    |x*y-a*b| ≤ |x*y-a*y| + |a*y-a*b| := abs_sub_le _ _ _
    _ = |x-a| * y + a * |y-b| := by
      rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hy, abs_of_nonneg ha]
    _ ≤ e+f := add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hy').trans hx)
      ((mul_le_of_le_one_left (abs_nonneg _) ha').trans hb)


/-- Odd approximate numerator means that no limiting factor (p−1)/p was
used. The only remaining errors then all have the same sign. -/
private lemma merge_order {x y a b X Y A B : ℕ}
    (ha : 0 < a) (hA : 0 < A) (hy : 0 < y) (hY : 0 < Y)
    (hl : Odd x → a*y ≤ x*b ∧ (a*y=x*b → y=b))
    (hr : Odd X → A*Y ≤ X*B ∧ (A*Y=X*B → Y=B))
    (ho : Odd (x*X)) : (a*A)*(y*Y) ≤ (x*X)*(b*B) ∧
        ((a*A)*(y*Y)=(x*X)*(b*B) → y*Y=b*B) := by
  obtain ⟨h₁,e₁⟩ := hl (ho.of_dvd_nat (dvd_mul_right _ _))
  obtain ⟨h₂,e₂⟩ := hr (ho.of_dvd_nat (dvd_mul_left _ _))
  rw [mul_mul_mul_comm a A y Y,mul_mul_mul_comm x X b B]
  refine ⟨Nat.mul_le_mul h₁ h₂,fun he => ?_⟩
  have el : a*y=x*b := h₁.eq_or_lt.resolve_right fun h =>
    (Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos hA hY)).not_ge
      (le_trans (Nat.mul_le_mul_left _ h₂) he.ge)
  have er : A*Y=X*B := by
    rw [← el] at he
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha hy) he
  rw [e₁ el,e₂ er]

private lemma super_local {p e U : ℕ} (hp : p.Prime) (ho : Odd p) (he : e ≠ 0) (hu : 0 < U) :
    ∃ x y : ℕ, 0 < y ∧ x ≤ y ∧ y ∣ p^e*sigma 1 (p^e) ∧
      y ≤ (if p ≤ U then p else 1)*(if sigma 1 (p^e) ≤ U then sigma 1 (p^e) else 1) ∧
      |(x:ℚ)/y - ((p^e:ℕ):ℚ)/sigma 1 (p^e)| ≤ 1/(U:ℚ) ∧
      (Odd x → p^e*y ≤ x*sigma 1 (p^e) ∧ (p^e*y=x*sigma 1 (p^e) → y=sigma 1 (p^e))) := by
  have hp0 := hp.pos
  obtain ⟨hsp,ha,heq⟩ := mc_block_ratio (i := e) hp
  by_cases h : sigma 1 (p^e) ≤ U
  · have h₁ : p ≤ U := (Nat.le_self_pow he p).trans (ha.trans h)
    refine ⟨p^e,_,hsp,ha,dvd_mul_left _ _,?_,?_,fun _ => ⟨le_rfl,fun _ => rfl⟩⟩
    · simp only [if_pos h₁,if_pos h];exact Nat.le_mul_of_pos_left _ hp0
    · rw [sub_self,abs_zero];positivity
  by_cases h₁ : p ≤ U
  · refine ⟨p-1,p,hp0,Nat.sub_le _ _,dvd_mul_of_dvd_left (dvd_pow_self _ he) _,by simp [h,h₁],?_,?_⟩
    · rw [abs_sub_comm,heq,abs_of_nonneg (by positivity)]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact_mod_cast (le_of_not_ge h).trans (Nat.le_mul_of_pos_left _ hp0)
    · intro heven
      rw [Nat.odd_iff] at ho heven
      omega
  refine ⟨1,1,Nat.one_pos,le_rfl,one_dvd _,by simp [h,h₁],?_,?_⟩
  · have hle : ((p^e:ℕ):ℚ)/sigma 1 (p^e) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast ha)
    rw [Nat.cast_one,div_one,abs_of_nonneg (sub_nonneg.mpr hle)]
    have hdiff : (1:ℚ) - ((p-1:ℕ):ℚ)/p = 1/p := by
      rw [Nat.cast_sub hp0,Nat.cast_one];field_simp;ring
    have hn : (0:ℚ) ≤ 1/((p:ℚ)*sigma 1 (p^e)) := by positivity
    exact le_trans (by linarith only [heq,hdiff,hn] : _ ≤ (1:ℚ)/p)
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast le_of_not_ge h₁))
  · intro _
    rw [mul_one,one_mul]
    refine ⟨ha,fun heq => False.elim ?_⟩
    rw [sigma_one_apply_prime_pow hp,sum_range_succ] at heq
    have h1 : 1 ≤ ∑ i ∈ range e, p^i := by
      simpa using single_le_sum (f:=fun i => p^i) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (Nat.pos_of_ne_zero he))
    omega

private lemma super_product {m U : ℕ} (hm : 0 < m) (ho : Odd m) (hu : 0 < U) :
    ∃ X Y : ℕ, 0 < Y ∧ X ≤ Y ∧ Y ∣ m*sigma 1 m ∧ Y ≤ ∏ p ∈ m.primeFactors,
      (if p ≤ U then p else 1)*(if sigma 1 (p^m.factorization p) ≤ U then sigma 1 (p^m.factorization p) else 1) ∧
      |(X:ℚ)/Y - (m:ℚ)/sigma 1 m| ≤ (m.primeFactors.card:ℚ)/U ∧
      (Odd X → m*Y ≤ X*sigma 1 m ∧ (m*Y=X*sigma 1 m → Y=sigma 1 m)) := by
  have hsprod : (∏ p ∈ m.primeFactors, sigma 1 (p^m.factorization p)) = sigma 1 m :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hm.ne').symm
  have hall (s : Finset ℕ) (hsub : s ⊆ m.primeFactors) :
      let a := ∏ p ∈ s, p^m.factorization p
      let b := ∏ p ∈ s, sigma 1 (p^m.factorization p)
      ∃ X Y : ℕ, 0 < Y ∧ X ≤ Y ∧ Y ∣ a*b ∧ Y ≤ ∏ p ∈ s,
        (if p ≤ U then p else 1)*(if sigma 1 (p^m.factorization p) ≤ U then sigma 1 (p^m.factorization p) else 1) ∧
        |(X:ℚ)/Y - (a:ℚ)/b| ≤ (s.card:ℚ)/U ∧
        (Odd X → a*Y ≤ X*b ∧ (a*Y=X*b → Y=b)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,1,by simp⟩
    | @insert p s hps ih =>
      have hp := hsub (mem_insert_self _ _)
      have hp' := Nat.prime_of_mem_primeFactors hp
      have he : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
      obtain ⟨x,y,hy,hxy,hdy,hwy,herr,hord⟩ := super_local hp' (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)) he hu
      obtain ⟨X,Y,hY,hXY,hdY,hwY,hErr,hOrd⟩ := ih (fun q hq => hsub (mem_insert_of_mem hq))
      refine ⟨x*X,y*Y,Nat.mul_pos hy hY,Nat.mul_le_mul hxy hXY,?_,?_,?_,?_⟩
      · rw [prod_insert hps,prod_insert hps,mul_mul_mul_comm (p^_)]
        exact mul_dvd_mul hdy hdY
      · rw [prod_insert hps]; exact Nat.mul_le_mul hwy hwY
      · simp only [prod_insert hps,card_insert_of_notMem hps,Nat.cast_mul,mul_div_mul_comm,
          Nat.cast_add,Nat.cast_one,add_div]
        obtain ⟨hsp,ha,_⟩ := mc_block_ratio (i := m.factorization p) hp'
        rw [add_comm]
        exact mc_mul_error (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast ha))
          (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hXY)) herr hErr
      · rw [prod_insert hps,prod_insert hps]
        exact merge_order (pow_pos hp'.pos _) (prod_pos fun q hq => pow_pos
          (Nat.prime_of_mem_primeFactors (hsub (mem_insert_of_mem hq))).pos _) hy hY hord hOrd
  have h := hall m.primeFactors (Subset.refl _)
  have hmp : (∏ p ∈ m.primeFactors, p^m.factorization p) = m := Nat.prod_factorization_pow_eq_self hm.ne'
  rw [hmp,hsprod] at h
  exact h

-- Adapted from the integral forcing argument of @para1lel (#276023).
private lemma fixed_force92 {a b x y k U D M : ℕ} (hM : 0 < M) (ho : Odd a) (he : M*b=D*a)
    (hD : 0<D) (hy : 0 < y) (hd : y ∣ a*b) (hden : (D*k+1)*y ≤ U)
    (hgap : |(x:ℚ)/y - (a:ℚ)/b| ≤ (k:ℚ)/U)
    (hord : Odd x → a*y ≤ x*b ∧ (a*y=x*b → y=b)) : b ≤ U := by
  have hu : 0 < U := lt_of_lt_of_le (by positivity) hden
  have hb : 0 < b := Nat.pos_of_ne_zero fun h =>
    (Nat.mul_pos hD ho.pos).ne (by rw [← he,h,mul_zero])
  have hex : (a:ℚ)/b = (M:ℚ)/D := by
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    exact_mod_cast (show a*D=M*b by rw [he,mul_comm])
  rw [hex] at hgap
  have hs : |(D:ℚ)*x-M*y| < 1 := by
    rw [show (D:ℚ)*x-M*y=((x:ℚ)/y-M/D)*(D*y) by field_simp,abs_mul,
      abs_of_pos (by positivity : (0:ℚ)<D*y)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hgap (by positivity))
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast (show k*(D*y)<U by nlinarith only [hden,hy])
  obtain ⟨hl,hr⟩ := abs_lt.mp hs
  have h₁ : D*x < M*y+1 := by exact_mod_cast (show (D:ℚ)*x<M*y+1 by linarith)
  have h₂ : M*y < D*x+1 := by exact_mod_cast (show (M:ℚ)*y<D*x+1 by linarith)
  have hxy : M*y=D*x := by omega
  have hx : Odd x := by
    have hd' := Nat.mul_dvd_mul_left M hd
    rw [hxy,mul_left_comm M a,he,mul_left_comm a D] at hd'
    exact (ho.mul ho).of_dvd_nat ((Nat.mul_dvd_mul_iff_left hD).mp hd')
  have hab : a*y=x*b := by
    apply Nat.eq_of_mul_eq_mul_left hM
    rw [mul_left_comm M a,hxy,mul_left_comm M x,he,mul_left_comm a D,mul_left_comm x D,mul_comm a x]
  have hyb := (hord hx).2 hab
  exact hyb ▸ (Nat.le_mul_of_pos_left y (by omega : 0 < D*k+1)).trans hden

private lemma fixed92 {m D M : ℕ} (ho : Odd m) (hd : 0<D) (hm : 0<M)
    (he : M*sigma 1 m=D*m) :
    sigma 1 m ≤ (D*m.primeFactors.card+1)^(2^(m.primeFactors.card*2)) := by
  let w (i : ℕ × Bool) := if i.2 then sigma 1 (i.1^m.factorization i.1) else i.1
  have hw (i : ℕ × Bool) (hi : i ∈ m.primeFactors ×ˢ (univ : Finset Bool)) : 0 < w i := by
    have hp := Nat.prime_of_mem_primeFactors (mem_product.mp hi).1
    unfold w
    split
    · exact (mc_block_ratio hp).1
    · exact hp.pos
  obtain ⟨U,hU,hmax,hprod⟩ := product_threshold _ (D*m.primeFactors.card+1) _ hw 1 Nat.one_pos
  rw [mul_one,card_product,show (univ : Finset Bool).card=2 by decide] at hmax
  obtain ⟨x,y,hy,_,hdy,hwy,hg,hord⟩ := super_product ho.pos ho
    (lt_of_lt_of_le (by positivity) hU)
  rw [mul_one,prod_product] at hprod
  simp only [Fintype.prod_bool,w,if_true,if_false,Bool.false_eq_true] at hprod
  apply le_trans _ hmax
  refine fixed_force92 hm ho he hd hy hdy ?_ hg hord
  apply le_trans _ hprod
  exact Nat.mul_le_mul_left _ (hwy.trans (le_of_eq (prod_congr rfl (fun _ _ => mul_comm _ _))))
private lemma tau122 {d : ℕ} (hd : 0 < d) (B : ℕ) (hB : 0 < B) :
    d.divisors.card ^ B ≤ (2 * B) ^ (B * d.primeFactors.card) * d := by
  rw [Nat.card_divisors hd.ne', ← Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ d.primeFactors, (2 * B) ^ B * p ^ d.factorization p := by
      refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) ?_
      intro p hp
      let e := d.factorization p
      have he : e + 1 ≤ 2 ^ (e / B) * B := (Nat.div_lt_iff_lt_mul hB).mp Nat.lt_two_pow_self
      refine (Nat.pow_le_pow_left he B).trans ?_
      rw [mul_comm _ B, mul_pow, ← pow_mul]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : B ≤ 2 * B) B)
        ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_mul_le_self e B)).trans
          (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le e))
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul,
        ← Nat.prod_primeFactors_pow_factorization hd.ne']
private lemma unit122 {d c T H : ℕ} (hd : Odd d) (hc : Odd c) (hc1 : 1 < c)
    (hcop : d.Coprime c) (ht : 0 < T) (htodd : Odd T) (he : H * sigma 1 d = T * d)
    (hn : sigma 1 (d*c) = 2*(d*c)) : T * sigma 1 c = 2*H*c ∧ T / Nat.gcd T H ∣ c ∧
    (∀ p ∈ c.primeFactors, T ≤ (2*H-T)*p ∧ (T = (2*H-T)*p → c=p)) := by
  have hσ : T * sigma 1 c = 2*H*c := by
    apply Nat.eq_of_mul_eq_mul_left hd.pos
    calc
      d * (T * sigma 1 c) = (T*d) * sigma 1 c := by ac_rfl
      _ = H * sigma 1 (d*c) := by
        rw [← he, isMultiplicative_sigma.map_mul_of_coprime hcop, Nat.mul_assoc]
      _ = d * (2*H*c) := by rw [hn]; ac_rfl
  refine ⟨hσ, ?_, ?_⟩
  · have hg := Nat.gcd_pos_of_pos_left H ht
    have htwo := Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left T H))
      htodd.coprime_two_right
    apply (htwo.mul_right (Nat.coprime_div_gcd_div_gcd hg)).dvd_of_dvd_mul_left
    apply (Nat.mul_dvd_mul_iff_left hg).mp
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left T H), ← Nat.mul_assoc,
      Nat.mul_left_comm (T.gcd H) 2, Nat.mul_div_cancel' (Nat.gcd_dvd_right T H), ← hσ]
    exact dvd_mul_right _ _
  · intro p hp
    obtain ⟨hpp, hpc, hc0⟩ := Nat.mem_primeFactors.mp hp
    let s := c.divisors.erase c
    have hcc : c ∈ c.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, hc0⟩
    have hq : c / p ∈ s := mem_erase.mpr ⟨(Nat.div_lt_self hc.pos hpp.one_lt).ne,
      Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hpc, hc0⟩⟩
    have hsum : T * (∑ x ∈ s, x) = (2*H-T)*p*(c/p) := by
      rw [Nat.mul_assoc (2*H-T), Nat.mul_div_cancel' hpc, Nat.sub_mul, ← hσ,
        sigma_one_apply, ← add_sum_erase _ _ hcc, Nat.mul_add, Nat.add_sub_cancel_left]
    constructor
    · apply Nat.le_of_mul_le_mul_right _ (Nat.div_pos (Nat.le_of_dvd hc.pos hpc) hpp.pos)
      rw [← hsum]
      exact Nat.mul_le_mul_left T (single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hq)
    · intro heq
      rw [← heq] at hsum
      have heqsum := Nat.eq_of_mul_eq_mul_left ht hsum
      have hq1 : c / p = 1 := by
        by_contra hne
        have hmem : 1 ∈ s.erase (c / p) := mem_erase.mpr ⟨Ne.symm hne,
          mem_erase.mpr ⟨hc1.ne, Nat.one_mem_divisors.mpr hc0⟩⟩
        have hle := single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hmem
        rw [← add_sum_erase _ _ hq] at heqsum
        omega
      simpa [hq1] using (Nat.mul_div_cancel' hpc).symm
private lemma base122 {m D M : ℕ} (ho : Odd m) (hd : 0<D) (hm : 0<M)
    (he : M*sigma 1 m=D*m) : m ≤ (D*m.primeFactors.card+1)^(2^(m.primeFactors.card*2)) := by
  refine le_trans ?_ (fixed92 ho hd hm he)
  rw [sigma_one_apply]
  exact single_le_sum (f:=fun i => i) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self m ho.pos.ne')

private lemma ore122 {d H : ℕ} (ho : Odd d) (ht : 0<d.divisors.card) (hh : 0<H)
    (he : H*sigma 1 d=d.divisors.card*d) :
    let k := d.primeFactors.card
    let B := 2^(k*2)*2
    d ≤ (k+1)^B*(2*B)^(B*k) := by
  intro k B
  have h := base122 ho ht hh he
  have hB : 0<B := by unfold B; positivity
  have hT := tau122 ho.pos B hB
  apply Nat.le_of_mul_le_mul_right _ ho.pos
  calc
    d*d = d^2 := (sq _).symm
    _ ≤ ((d.divisors.card*k+1)^(2^(k*2)))^2 := Nat.pow_le_pow_left h _
    _ = (d.divisors.card*k+1)^B := (pow_mul _ _ _).symm
    _ ≤ ((k+1)*d.divisors.card)^B := Nat.pow_le_pow_left (by rw [add_mul,one_mul,mul_comm k];omega) _
    _ ≤ (k+1)^B*((2*B)^(B*k)*d) := by rw [mul_pow];exact Nat.mul_le_mul_left _ hT
    _ = _ := (mul_assoc _ _ _).symm

private lemma squareTau122 {d : ℕ} (hd : 0<d) (hs : IsSquare d) : Odd d.divisors.card := by
  rw [Nat.card_divisors hd.ne']
  have oddBlock (p : ℕ) : Odd (d.factorization p + 1) := by
    obtain ⟨x,hx⟩ := hs
    have h : x ≠ 0 := by rintro rfl; simp at hx; omega
    rw [hx,Nat.factorization_mul h h,Finsupp.add_apply]
    exact ⟨x.factorization p,by omega⟩
  have all (S : Finset ℕ) : Odd (∏ p ∈ S, (d.factorization p + 1)) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih => rw [prod_insert hp];exact (oddBlock p).mul ih
  exact all _

-- Keep precisely the blocks of d that do not grow in the extension d*c.
private lemma split122 {d c : ℕ} (hd : 0<d) (hc : 0<c) :
    ∃ u s : ℕ, d=u*s ∧ u.Coprime (s*c) ∧ s.primeFactors ⊆ c.primeFactors := by
  let part (Q : ℕ → Prop) [DecidablePred Q] : ℕ := (d.factorization.filter Q).prod (· ^ ·)
  have key (Q : ℕ → Prop) [DecidablePred Q] {p : ℕ} (hp : p ∈ (part Q).primeFactors) : Q p := by
    have hf : (part Q).factorization = d.factorization.filter Q := by
      unfold part
      apply Nat.prod_pow_factorization_eq_self
      intro q hq
      rw [Finsupp.support_filter, Nat.support_factorization, mem_filter] at hq
      exact Nat.prime_of_mem_primeFactors hq.1
    rw [← Nat.support_factorization, hf, Finsupp.support_filter, mem_filter] at hp
    exact hp.2
  let P (p : ℕ) := p ∣ c
  let N (p : ℕ) := ¬ P p
  have he : d=part N*part P := by
    rw [mul_comm]
    exact ((Finsupp.prod_filter_mul_prod_filter_not P d.factorization (· ^ ·)).trans
      (Nat.prod_factorization_pow_eq_self hd.ne')).symm
  obtain ⟨hu,hs⟩ := mul_ne_zero_iff.mp (show part N*part P ≠ 0 by rw [← he];exact hd.ne')
  refine ⟨part N,part P,he,Nat.coprime_of_dvd ?_,?_⟩
  · intro p hp hd1 hd2
    apply key N (hp.mem_primeFactors hd1 hu)
    exact (hp.dvd_mul.mp hd2).elim (fun h => key P (hp.mem_primeFactors h hs)) id
  · intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).mem_primeFactors (key P hp) hc.ne'
/-- Unitary extensions. First enumerate d independently, then test only
multiples of the reduced numerator of its abundancy. The harmonic mean H
is determined by d. -/
def H1 : Prop := ∀ k j : ℕ,
    let B := 2^(k*2)*2
    ∀ d : ℕ, 1<d → Odd d → IsSquare d → ¬ IsPrimePow d → d.primeFactors.card=k →
    d ≤ (k+1)^B*(2*B)^(B*k) →
    let T := d.divisors.card
    ∀ H : ℕ, 0<H → H*sigma 1 d=T*d →
    ∀ c : ℕ, 1<c → Odd c → d.Coprime c → c.primeFactors.card=j →
    c ≤ (2*H*j+1)^(2^(j*2)) → T / Nat.gcd T H ∣ c →
    (∀ p ∈ c.primeFactors, T ≤ (2*H-T)*p ∧ (T = (2*H-T)*p → c=p)) →
    T*sigma 1 c ≠ 2*H*c

/-- Nonunitary extensions. Split d into unchanged blocks u and blocks s
whose primes occur in the multiplier c. Bound s*c using the rank of c. -/
def H2 : Prop := ∀ k j : ℕ,
    let B := 2^(k*2)*2
    ∀ d : ℕ, 1<d → Odd d → IsSquare d → ¬ IsPrimePow d → d.primeFactors.card=k →
    d ≤ (k+1)^B*(2*B)^(B*k) → sigma 1 d ∣ d.divisors.card*d →
    ∀ u s c : ℕ, d=u*s → 1<s → 1<c → Odd c → u.Coprime (s*c) →
    s.primeFactors ⊆ c.primeFactors → c.primeFactors.card=j →
    s*c ≤ (2*u*j+1)^(2^(j*2)) → sigma 1 u*sigma 1 (s*c) ≠ 2*u*(s*c)

theorem main : H1 → H2 → OMA.R_oeis_a370789_R1.H1 := by
  intro one two n ho hp d hd hd1 hlt hnp hsq hor
  obtain ⟨hdn,_⟩ := Nat.mem_divisors.mp hd
  have hodd := ho.of_dvd_nat hdn
  have ht := squareTau122 hodd.pos hsq
  have hdv : sigma 1 d ∣ d.divisors.card*d := by rw [sigma_one_apply,mul_comm];exact hor.2
  obtain ⟨H,hH⟩ := hdv
  have he : H*sigma 1 d=d.divisors.card*d := by rw [mul_comm];exact hH.symm
  have hh := Nat.pos_of_mul_pos_right (show 0<H*sigma 1 d by rw [he];exact Nat.mul_pos ht.pos hodd.pos)
  have hbound := ore122 hodd ht.pos hh he
  have hn : sigma 1 n = 2*n := by
    rw [sigma_one_apply];exact (Nat.perfect_iff_sum_divisors_eq_two_mul hp.2).mp hp
  obtain ⟨c,rfl⟩ := hdn
  have hc := ho.of_dvd_nat (dvd_mul_left c d)
  have hc1 : 1<c := by
    by_contra! h
    exact (show d*c ≤ d by simpa using Nat.mul_le_mul_left d h).not_gt hlt
  by_cases hcop : d.Coprime c
  · obtain ⟨hs,ha,hb⟩ := unit122 hodd hc hc1 hcop ht.pos ht he hn
    have hcb := base122 hc (by positivity : 0<2*H) ht.pos hs
    exact one _ _ d hd1 hodd hsq hnp rfl hbound H hh he c hc1 hc hcop rfl hcb ha hb hs
  · obtain ⟨u,s,hdus,hu,hsc⟩ := split122 hodd.pos hc.pos
    have hu0 := Nat.pos_of_mul_pos_right (show 0<u*s by rw [← hdus];exact hodd.pos)
    have hs0 := Nat.pos_of_mul_pos_left (show 0<u*s by rw [← hdus];exact hodd.pos)
    have hs : 1<s := by
      by_contra! h
      have h1 : s=1 := by omega
      rw [h1,mul_one] at hdus
      rw [h1,one_mul,← hdus] at hu
      exact hcop hu
    rw [hdus,mul_assoc] at hn ho
    rw [isMultiplicative_sigma.map_mul_of_coprime hu,← mul_assoc] at hn
    have hcb := base122 (ho.of_dvd_nat (dvd_mul_left (s*c) u)) (by positivity : 0<2*u)
      (sigma_pos 1 u hu0.ne') hn
    rw [Nat.primeFactors_mul hs0.ne' hc.pos.ne',Finset.union_eq_right.mpr hsc] at hcb
    exact two _ _ d hd1 hodd hsq hnp rfl hbound ⟨H,hH⟩ u s c hdus hs hc1 hc hu hsc rfl hcb hn

end OMA.R_oeis_a370789_R1_H1_R1
