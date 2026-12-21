import OMAReductions.R_oeis_a351871_R3

-- Reduction oeis-a351871.R3.H1.R2 of step oeis-a351871.R3.H1
-- Credit: @PythonProgrammer77

/-!
# Two arithmetic tests for odd cycles of A351871

Write the consecutive entries around a maximum as y, M, w, v, with
d = gcd(y,M) and e = gcd(M,w). Necessarily d and e exceed one.
Write y = d*a, M = d*b. Then a < b, a and b are coprime, and w = d+a+b.
Each prime factor of e divides exactly one of d and b. In particular,
no odd cycle can attain its maximum at a prime power.

If e divides d, w lies in the progression d + 2*e*t with b < 2*e*t < 2*b.
Otherwise take the factor h = e / gcd(e,d) of b. It is coprime to d
and w lies in the progression b + 2*h*t with d < 2*h*t < d+b.
The tests only ask for one term above M from these restricted starts.
-/

namespace OMA.R_oeis_a351871_R3_H1_R2

open OMA.S_oeis_a351871

lemma no_common {d a b h : ℕ} (cop : a.Coprime b)
    (hw : h ∣ d + (a+b)) (hd : h ∣ d) (hb : h ∣ b) : h = 1 := by
  have ha := (Nat.dvd_add_iff_left hb).mpr ((Nat.dvd_add_iff_right hd).mpr hw)
  have h1 := Nat.dvd_gcd ha hb
  rw [cop.gcd_eq_one] at h1
  exact Nat.eq_one_of_dvd_one h1

lemma split_prime {d a b q : ℕ} (cop : a.Coprime b)
    (hq : q.Prime) (hm : q ∣ d*b) (hw : q ∣ d + (a+b)) :
    (q ∣ d ∧ ¬q ∣ b) ∨ (q ∣ b ∧ ¬q ∣ d) := by
  rcases hq.dvd_mul.mp hm with hd | hb
  · exact Or.inl ⟨hd, fun hb => hq.ne_one (no_common cop hw hd hb)⟩
  · exact Or.inr ⟨hb, fun hd => hq.ne_one (no_common cop hw hd hb)⟩

lemma prime_base {r s p k : ℕ} (hp : p.Prime) (eq : r*s = p^k) (hr : 1 < r) :
    p ∣ r := by
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hr.ne'
  have hd' : q ∣ p^k := eq ▸ dvd_mul_of_dvd_left hd s
  have h := (Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hd')
  rwa [← h.resolve_left hq.ne_one]

lemma not_prime_power {d a b : ℕ} (cop : a.Coprime b) (hd : 1 < d) (hb : 1 < b)
    (he : 1 < Nat.gcd (d*b) (d + (a+b))) : ¬IsPrimePow (d*b) := by
  rintro ⟨p,k,pp,_,eq⟩
  have hp := Nat.prime_iff.mpr pp
  obtain ⟨q,hq,hqe⟩ := Nat.exists_prime_and_dvd he.ne'
  have qm := hqe.trans (Nat.gcd_dvd_left _ _)
  have qw := hqe.trans (Nat.gcd_dvd_right _ _)
  have hqp := hq.dvd_of_dvd_pow (n := k) (m := p) (by rw [eq]; exact qm)
  have h := ((Nat.dvd_prime hp).mp hqp).resolve_left hq.ne_one
  subst q
  have pd := prime_base hp eq.symm hd
  have pb := prime_base hp ((mul_comm b d).trans eq.symm) hb
  exact hp.ne_one (no_common cop qw pd pb)

lemma peak_data {y m w v : ℕ} (oy : Odd y) (om : Odd m)
    (ew : w = y.gcd m + (y+m)/y.gcd m)
    (ev : v = m.gcd w + (m+w)/m.gcd w) (byy : y ≤ m) (bw : w ≤ m) (bv : v ≤ m) :
    ∃ d a b : ℕ, Odd d ∧ Odd a ∧ Odd b ∧ 1 < d ∧ a < b ∧ a.Coprime b ∧
      y = d*a ∧ m = d*b ∧ w = d+(a+b) ∧ 1 < m.gcd w := by
  have ym : y ≠ m := by
    intro h
    subst y
    rw [Nat.gcd_self, Nat.add_div_of_dvd_right dvd_rfl, Nat.div_self om.pos] at ew
    omega
  have dg : 0 < y.gcd m := Nat.gcd_pos_of_pos_left _ oy.pos
  have hd : 1 < y.gcd m := by
    by_contra! h
    rw [show y.gcd m = 1 by omega, Nat.div_one] at ew
    omega
  have he : 1 < m.gcd w := by
    have := Nat.gcd_pos_of_pos_left w om.pos
    by_contra! h
    rw [show m.gcd w = 1 by omega, Nat.div_one] at ev
    omega
  let d := y.gcd m
  let a := y/d
  let b := m/d
  have ya : y = d*a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left y m)).symm
  have mb : m = d*b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right y m)).symm
  have w' : w = d + (a+b) := by
    rw [Nat.add_div_of_dvd_right (Nat.gcd_dvd_left y m)] at ew
    exact ew
  refine ⟨d,a,b,oy.of_dvd_nat (Nat.gcd_dvd_left y m),oy.of_dvd_nat ⟨d,ya.trans (mul_comm d a)⟩,
    om.of_dvd_nat ⟨d,mb.trans (mul_comm d b)⟩,hd,?_,Nat.coprime_div_gcd_div_gcd dg,ya,mb,w',he⟩
  exact (Nat.mul_lt_mul_left dg).mp (by rw [← ya,← mb]; omega)

lemma peak_not_prime_power {y m w v : ℕ} (oy : Odd y) (om : Odd m)
    (ew : w = y.gcd m + (y+m)/y.gcd m)
    (ev : v = m.gcd w + (m+w)/m.gcd w)
    (byy : y ≤ m) (bw : w ≤ m) (bv : v ≤ m) : ¬IsPrimePow m := by
  obtain ⟨d,a,b,_,oa,_,hd,ab,cop,_,mb,w',he⟩ := peak_data oy om ew ev byy bw bv
  rw [mb, w'] at he
  rw [mb]
  exact not_prime_power cop hd (lt_of_le_of_lt oa.pos ab) he

lemma twice_factor {s h : ℕ} (es : Even s) (oh : Odd h) (hs : h ∣ s) :
    ∃ t : ℕ, s = 2*h*t := by
  obtain ⟨k,rfl⟩ := hs
  have ek := (Nat.even_mul.mp es).resolve_left (by simpa using oh)
  obtain ⟨t,rfl⟩ := ek
  exact ⟨t,by ring⟩

lemma peak_progression {d a b : ℕ} (od : Odd d) (oa : Odd a) (ob : Odd b)
    (ab : a < b) (cop : a.Coprime b)
    (he : 1 < Nat.gcd (d*b) (d+(a+b))) :
    (∃ e t : ℕ, 1 < e ∧ e ∣ d ∧ e.Coprime b ∧ e = Nat.gcd (d*b) (d+(a+b)) ∧
      b < 2*e*t ∧ 2*e*t < 2*b ∧ d+(a+b) = d+2*e*t) ∨
    (∃ h t : ℕ, 1 < h ∧ h ∣ b ∧ h.Coprime d ∧
      d < 2*h*t ∧ 2*h*t < d+b ∧ d+(a+b) = b+2*h*t) := by
  let e := Nat.gcd (d*b) (d+(a+b))
  have ew : e ∣ d+(a+b) := Nat.gcd_dvd_right _ _
  have em : e ∣ d*b := Nat.gcd_dvd_left _ _
  have ap := oa.pos
  by_cases ed : e ∣ d
  · have ec : e.Coprime b := by
      exact no_common cop ((Nat.gcd_dvd_left e b).trans ew)
        ((Nat.gcd_dvd_left e b).trans ed) (Nat.gcd_dvd_right e b)
    obtain ⟨t,ht⟩ := twice_factor (oa.add_odd ob) (od.of_dvd_nat ed)
      ((Nat.dvd_add_iff_right ed).mpr ew)
    exact Or.inl ⟨e,t,he,ed,ec,rfl,by omega,by omega,by omega⟩
  · let g := e.gcd d
    let h := e/g
    have ep : 0 < e := by change 1 < e at he; omega
    have gp : 0 < g := Nat.gcd_pos_of_pos_left d ep
    have ge : g ∣ e := Nat.gcd_dvd_left _ _
    have gd : g ∣ d := Nat.gcd_dvd_right _ _
    have eq : g*h = e := Nat.mul_div_cancel' ge
    have he' : h ∣ e := ⟨g,by rw [mul_comm,eq]⟩
    have hh : 1 < h := by
      by_contra! hh
      rcases Nat.eq_zero_or_pos h with hz | hz
      · rw [hz,mul_zero] at eq; omega
      · rw [show h = 1 by omega,mul_one] at eq
        exact ed (eq ▸ gd)
    have hdb : h ∣ (d/g)*b := by
      apply Nat.dvd_of_mul_dvd_mul_left gp
      rw [← mul_assoc,eq,Nat.mul_div_cancel' gd]
      exact em
    have hb : h ∣ b := (Nat.coprime_div_gcd_div_gcd gp).dvd_of_dvd_mul_left hdb
    have hw := he'.trans ew
    have hc : h.Coprime d := no_common cop ((Nat.gcd_dvd_left h d).trans hw)
      (Nat.gcd_dvd_right h d) ((Nat.gcd_dvd_left h d).trans hb)
    rw [← add_assoc] at hw
    obtain ⟨t,ht⟩ := twice_factor (od.add_odd oa) (ob.of_dvd_nat hb)
      ((Nat.dvd_add_iff_left hb).mpr hw)
    exact Or.inr ⟨h,t,hh,hb,hc,by omega,by omega,by omega⟩

/-- The second gcd divides the first. -/
def H1 : Prop := ∀ d b e t : ℕ, Odd d → Odd b → 1 < d → 1 < b →
  1 < e → e ∣ d → e.Coprime b → e = Nat.gcd (d*b) (d+2*e*t) →
  b < 2*e*t → 2*e*t < 2*b → (2*e*t-b).Coprime b →
  ∃ n : ℕ, d*b < term (d*b) (d+2*e*t) n

/-- The second gcd has a nontrivial factor from the normalized peak. -/
def H2 : Prop := ∀ d b h t : ℕ, Odd d → Odd b → 1 < d → 1 < b →
  1 < h → h ∣ b → h.Coprime d →
  d < 2*h*t → 2*h*t < d+b → (2*h*t-d).Coprime b →
  ∃ n : ℕ, d*b < term (d*b) (b+2*h*t) n

lemma grow (h₁ : H1) (h₂ : H2) {y m w v : ℕ} (oy : Odd y) (om : Odd m)
    (ew : w = y.gcd m + (y+m)/y.gcd m)
    (ev : v = m.gcd w + (m+w)/m.gcd w)
    (byy : y ≤ m) (bw : w ≤ m) (bv : v ≤ m) :
    ∃ n : ℕ, m < term m w n := by
  obtain ⟨d,a,b,od,oa,ob,hd,ab,cop,_,mb,w',he⟩ := peak_data oy om ew ev byy bw bv
  rw [mb,w'] at he ⊢
  have hb : 1 < b := lt_of_le_of_lt oa.pos ab
  rcases peak_progression od oa ob ab cop he with
    ⟨e,t,he,ed,ec,eq,lo,hi,hw⟩ | ⟨h,t,hh,hb',hc,lo,hi,hw⟩
  · rw [hw] at eq ⊢
    exact h₁ d b e t od ob hd hb he ed ec eq lo hi (by rw [show 2*e*t-b = a by omega]; exact cop)
  · rw [hw]
    exact h₂ d b h t od ob hd hb hh hb' hc lo hi (by rw [show 2*h*t-d = a by omega]; exact cop)

open Finset

theorem main : H1 → H2 → OMA.R_oeis_a351871_R3.H1 := by
  intro h₁ h₂ p hp x _ y _ ox oy ret
  have h : st x y 0 = st x y (0+p) := by simpa only [zero_add,st] using ret.symm
  have per : Function.Periodic (term x y) p := OMA.R_oeis_a351871_R3.period_at h
  obtain ⟨i,_,top⟩ := exists_max_image (range p) (fun k => term x y (k+2))
    ⟨0, mem_range.mpr hp⟩
  have bound (j : ℕ) : term x y j ≤ term x y (i+2) := by
    obtain ⟨k,hk,e⟩ := OMA.R_oeis_a351871_R3.shifted_cover hp per j
    exact e.trans_le (top k (mem_range.mpr hk))
  have odd := OMA.R_oeis_a351871_R3.term_odd ox oy
  obtain ⟨n,big⟩ := grow h₁ h₂ (odd (i+1)) (odd (i+2)) (w := term x y (i+3))
    (v := term x y (i+4)) rfl rfl (bound _) (bound _) (bound _)
  change term x y (i+2) < (st (term x y (i+2)) (term x y (i+2+1)) n).1 at big
  rw [OMA.R_oeis_a351871_R3.rebase] at big
  exact (bound _).not_gt big

/-- Conversely, exclusion of the bounded returns in the parent forces both
progression tests. No uniform bound on the first larger term is assumed. -/
theorem necessary (test : OMA.R_oeis_a351871_R3.H1) : H1 ∧ H2 := by
  have rise (m w : ℕ) (om : Odd m) (ow : Odd w) : ∃ n, m < term m w n := by
    have inj (i j : ℕ) (e : st m w i = st m w j) : i = j := by
      have no (u v : ℕ) (lt : u < v) (eq : st m w u = st m w v) : False := by
        apply OMA.R_oeis_a351871_R3.exclude_return (i := u) (p := v-u)
          test om.pos ow.pos om ow (by omega)
        rwa [Nat.add_sub_of_le lt.le]
      exact le_antisymm (le_of_not_gt (fun h => no j i h e.symm))
        (le_of_not_gt (fun h => no i j h e))
    obtain ⟨n,hn⟩ := OMA.R_oeis_a351871_R3.escape_of_no_repeat m w inj (m+1)
    exact ⟨n, hn n le_rfl⟩
  constructor
  · intro d b e t od ob _ _ _ _ _ _ _ _ _
    exact rise _ _ (od.mul ob) (od.add_even (by rw [mul_assoc]; exact even_two_mul _))
  · intro d b h t od ob _ _ _ _ _ _ _ _
    exact rise _ _ (od.mul ob) (ob.add_even (by rw [mul_assoc]; exact even_two_mul _))

end OMA.R_oeis_a351871_R3_H1_R2
