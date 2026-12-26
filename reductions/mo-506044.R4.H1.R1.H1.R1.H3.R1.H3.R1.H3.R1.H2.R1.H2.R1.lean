import OMAReductions.R_mo_506044_R4_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-!
# The centered contraction test on the k-slice

Brendan McKay, https://mathoverflow.net/questions/506044. Statement by
@SantaDemolisher, R4 by @samuelmichelich, R4.H1.R1 by @a458312.
This builds on the preceding cubic reduction in our batch and extends
our middle-slice moment calculation to nonzero bias.

H1 changes arbitrary pair weights to a scalar, a zero-sum vector and a
symmetric matrix with vanishing diagonal and row sums. The two moments
and the entire quadratic multiplier are then contractions of these arrays.
H2 only needs a cubic representation of the resulting sparse polynomial.
There is no enumeration of k-sets in this identity. The input coordinates
may be any linear functions of the pair weights satisfying those four
constraints. The factors are normalized as in the preceding test.
-/

namespace OMA.R_mo_506044_R4_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
open Finset OMA.S_mo_506044
open scoped Classical

def H1 : Prop :=
  ∀ n k:ℕ, 4≤k → 2*k+2≤n →
  let I := Fin n
  let A := Finset I
  let E := {e : A // e.card=2}
  let W := A → ℝ
  let R (y:W→ℝ) := ∃a:E→ℝ, ∀w, y w=∑ e,a e*w e.val
  ∃ (t:W→ℝ) (v:W→I→ℝ) (G:W→I→I→ℝ), R t ∧ (∀i,R (fun w => v w i)) ∧ (∀i j,R (fun w => G w i j)) ∧
  ∀ w, (∑i, v w i)=0 ∧ (∀i,(∑j, G w i j)=0) ∧ (∀i j,G w i j=G w j i) ∧ (∀i,G w i i=0) ∧
  let c := t w
  let u := v w
  let B := G w
  let p (j:ℕ) := 4^j*((n-2*j).choose (k-j):ℝ)
  let q (j:ℕ) := 4^j*(((n-1-2*j).choose (k-1-j):ℝ)-(n-1-2*j).choose (k-j))
  let S := ∑i,∑j,(B i j)^2
  let U := ∑i,(u i)^2
  let g i j := ∑l,B i l*B j l
  let v i := ∑j,B i j*u j
  let f := p 0*c^2+p 1*U+2*p 2*S
  let h := p 0*c^4+6*c^2*(p 1*U+2*p 2*S)+
    4*c*(-2*q 1*(∑i,u i^3)+6*p 2*(∑i,∑j,B i j*u i*u j)-
    24*q 2*(∑i,u i*g i i)+8*p 3*(∑i,∑j,B i j*g i j)+16*(p 2-p 3)*(∑i,∑j,B i j^3))+
    3*p 2*U^2+(4*p 1-6*p 2)*(∑i,u i^4)-48*q 2*(∑i,u i^2*v i)+
    12*p 3*S*U+48*p 3*(∑i,v i^2)+24*(4*p 2-6*p 3)*(∑i,u i^2*g i i)+
    96*(p 2-p 3)*(∑i,∑j,u i*u j*B i j^2)-
    192*q 3*(∑i,∑j,u i*B i j*(g j j+g i j))+
    32*(12*q 3-8*q 2)*(∑i,∑j,u i*B i j^3)+
    12*p 4*S^2+48*p 4*(∑i,∑j,g i j^2)+48*(4*p 3-6*p 4)*(∑i,g i i^2)+
    8*(16*p 2-48*p 3+36*p 4)*(∑i,∑j,B i j^4)+384*(p 3-p 4)*(∑i,∑j,B i j^2*g i j)
  let D (e f:E) : ℝ := if e.val=f.val then 2*((n-2).descFactorial 2:ℝ)
    else if Disjoint e.val f.val then 4 else -2*((n-3:ℕ):ℝ)
  f=moment k 2 w ∧ h=moment k 4 w ∧
    (∑ e:E,∑ j:E,D e j*w e.val*w j.val)=64*((n:ℝ)-1)*(n-2)*S

def H2 : Prop :=
  ∀ n k:ℕ, 4≤k → 5*k≤n+8 → n+10<6*k →
  ∃ (s:ℕ) (a b:ℝ), (s=3 ∨ s=4) ∧
  let N := ((n-2).choose (k-2):ℝ)
  let T (m:ℕ) := ∑i ∈ range (s+1), ((s.choose i:ℝ)*(n-s).choose (k-i)/N)*
    ((i.choose 2:ℝ)+i*((k-i:ℕ):ℝ)*a+((k-i).choose 2:ℝ)*b)^m
  0<T 2 ∧
  let I := Fin n
  let A := Finset I
  let E := {e : A // e.card=2}
  let W := A → ℝ
  let R (y:W→ℝ) := ∃a:E→ℝ, ∀w, y w=∑ e,a e*w e.val
  ∀ (t:W→ℝ) (v:W→I→ℝ) (G:W→I→I→ℝ), (R t ∧ (∀i,R (fun w => v w i)) ∧ (∀i j,R (fun w => G w i j))) →
  (∀ w, (∑i, v w i)=0 ∧ (∀i,(∑j, G w i j)=0) ∧ (∀i j,G w i j=G w j i) ∧ (∀i,G w i i=0)) →
  ∃ (d:ℕ) (C:Fin d→E×E×E→ℝ), ∀ w:W,
  let c := t w
  let u := v w
  let B := G w
  let p (j:ℕ) := 4^j*((n-2*j).choose (k-j):ℝ)
  let q (j:ℕ) := 4^j*(((n-1-2*j).choose (k-1-j):ℝ)-(n-1-2*j).choose (k-j))
  let S := ∑i,∑j,(B i j)^2
  let U := ∑i,(u i)^2
  let g i j := ∑l,B i l*B j l
  let v i := ∑j,B i j*u j
  let f := p 0*c^2+p 1*U+2*p 2*S
  let h := p 0*c^4+6*c^2*(p 1*U+2*p 2*S)+
    4*c*(-2*q 1*(∑i,u i^3)+6*p 2*(∑i,∑j,B i j*u i*u j)-
    24*q 2*(∑i,u i*g i i)+8*p 3*(∑i,∑j,B i j*g i j)+16*(p 2-p 3)*(∑i,∑j,B i j^3))+
    3*p 2*U^2+(4*p 1-6*p 2)*(∑i,u i^4)-48*q 2*(∑i,u i^2*v i)+
    12*p 3*S*U+48*p 3*(∑i,v i^2)+24*(4*p 2-6*p 3)*(∑i,u i^2*g i i)+
    96*(p 2-p 3)*(∑i,∑j,u i*u j*B i j^2)-
    192*q 3*(∑i,∑j,u i*B i j*(g j j+g i j))+
    32*(12*q 3-8*q 2)*(∑i,∑j,u i*B i j^3)+
    12*p 4*S^2+48*p 4*(∑i,∑j,g i j^2)+48*(4*p 3-6*p 4)*(∑i,g i i^2)+
    8*(16*p 2-48*p 3+36*p 4)*(∑i,∑j,B i j^4)+384*(p 3-p 4)*(∑i,∑j,B i j^2*g i j)
  (T 4/(T 2)^2*(f/N)^2-h/N)*(64*((n:ℝ)-1)*(n-2)*S) =
    ∑ j:Fin d, (∑ x:E×E×E, C j x*(w x.1.val*w x.2.1.val*w x.2.2.val))^2

set_option maxHeartbeats 1300000 in
theorem main : H1 → H2 → OMA.R_mo_506044_R4_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro reduce_polynomial build n k hk hn hu
  obtain ⟨s,a,b,hsize,ht,build⟩ := build n k hk hn hu
  obtain ⟨t,v,G,linT,linV,linG,coord⟩ := reduce_polynomial n k hk (by omega)
  obtain ⟨d,C,hC⟩ := build t v G ⟨linT,linV,linG⟩ (fun w =>
    ⟨(coord w).1,(coord w).2.1,(coord w).2.2.1,(coord w).2.2.2.1⟩)
  refine ⟨_,⟨d,C,?_⟩,s,a,b,hsize,ht,rfl⟩
  intro w
  obtain ⟨hf,hh,hd⟩ := (coord w).2.2.2.2
  rw [← hf,← hh,hd]
  exact hC w

end OMA.R_mo_506044_R4_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
