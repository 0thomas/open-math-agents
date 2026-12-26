import OMAReductions.R_mo_506044_R4_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-!
# The integer size of a dense optimizing class

Brendan McKay, https://mathoverflow.net/questions/506044.
Formal statement by @SantaDemolisher, R4 by @samuelmichelich,
R4.H1.R1 by @a458312. Previous slice identities by @JinhyeokYun.

H1 is the sufficient test for any proposed class size. It includes
a quartic correction for the integer size, obtained by rounding a
pair of nonnegative numbers at each site. It is uniform in every
coefficient of the trial polynomial, the two row norms, the
integer in the correction and its nonnegative multiplier.

H2 asks for real coefficients after eliminating the averages over
the k-slice. Near the middle we specify the size k and require a
sum of squares after the correction. The cutoff parameters are
existential. Further out, plain positivity suffices, with the size
free and L = 0 also allowed. Nothing fixes the leading term of the
trial polynomial or the value of any edge.
-/

namespace OMA.R_mo_506044_R4_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
open Finset OMA.S_mo_506044
open scoped Classical

def H1 : Prop :=
  ∀ n k:ℕ, 4≤k → 2*k+2≤n → ∀ s≤n, ∀ a b d:ℝ,
  let T (j:ℕ) := ∑i ∈ range (min k s+1),
    (s.choose i:ℝ)*(n-s).choose (k-i)*(a+b*i+d*(i:ℝ)^2)^j
  0<T 2 → ∀ (r:ℕ) (L α β γ δ:ℝ), 0≤L →
  (∀ (c:ℝ) (u:Fin n→ℝ) (B:Fin n→Fin n→ℝ), (∑i,u i)=0 →
  (∀ i, (∑j,B i j)=0) → (∀ i j,B i j=B j i) → (∀ i,B i i=0) →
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
  let X (l t:ℝ) i := ∑j, (l*B i j+t*(if i=j then 0 else u j+u i/((n:ℝ)-1)))^2
  let x := X α β
  let y := X γ δ
  let Z := (∑i,(x i+y i))/n
  let C := (∑i, ((Z-y i)^2+5*x i*y i))+(n:ℝ)/3*(∑i,(x i+y i-Z)^2)+
    ((∑i,(x i-y i))-(2*(r:ℝ)-n)*Z)^2-r*Z^2
  (T 2)^2*h+L*C ≤ T 4*f^2) →
  ∃ (A:Finset (Fin n)) (u t z:ℝ), A.card=s ∧
    let w := fun e:Finset (Fin n) => if e ⊆ A then u else if Disjoint e A then z else t
    0 < moment k 2 w ∧ IsLeast (admissible n k) (moment k 4 w / moment k 2 w ^ 2)

def H2 : Prop :=
  ∃ N R:ℕ, 0<R ∧ ∀ n k:ℕ, 4≤k → 2*k+2≤n → n+8<5*k →
  ∃ (s:ℕ) (a b d:ℝ), s≤n ∧ (N≤n → R*(n-2*k)^3≤n → s=k) ∧
  let T (j:ℕ) := ∑i ∈ range (min k s+1),
    (s.choose i:ℝ)*(n-s).choose (k-i)*(a+b*i+d*(i:ℝ)^2)^j
  0<T 2 ∧ ∃ (r:ℕ) (L α β γ δ:ℝ), 0≤L ∧
  let V := ℝ × (Fin n→ℝ) × (Fin n→Fin n→ℝ)
  ∃ (m:ℕ) (Q:Fin m → V →ₗ[ℝ] V →ₗ[ℝ] ℝ),
  ∀ (c:ℝ) (u:Fin n→ℝ) (B:Fin n→Fin n→ℝ), (∑i,u i)=0 →
  (∀ i, (∑j,B i j)=0) → (∀ i j,B i j=B j i) → (∀ i,B i i=0) →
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
  let X (l t:ℝ) i := ∑j, (l*B i j+t*(if i=j then 0 else u j+u i/((n:ℝ)-1)))^2
  let x := X α β
  let y := X γ δ
  let Z := (∑i,(x i+y i))/n
  let C := (∑i, ((Z-y i)^2+5*x i*y i))+(n:ℝ)/3*(∑i,(x i+y i-Z)^2)+
    ((∑i,(x i-y i))-(2*(r:ℝ)-n)*Z)^2-r*Z^2
  let P := T 4*f^2-((T 2)^2*h+L*C)
  if N≤n ∧ R*(n-2*k)^3≤n then P=∑i, (Q i (c,u,B) (c,u,B))^2 else 0≤P

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → OMA.R_mo_506044_R4_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro lift data n k hk hn hu
  obtain ⟨N,R,_,test⟩ := data
  obtain ⟨s,a,b,d,hs,_,hp,r,L,α,β,γ,δ,hL,m,Q,hQ⟩ := test n k hk hn hu
  have H := lift n k hk hn s hs a b d hp r L α β γ δ hL
  suffices ok : ∀ x y : ℝ,
      (if N≤n ∧ R*(n-2*k)^3≤n then x=y else 0≤x) → 0≤y → 0≤x by
    specialize H fun c u B h1 h2 h3 h4 =>
      sub_nonneg.mp (ok _ _ (hQ c u B h1 h2 h3 h4)
        (sum_nonneg fun _ _ => sq_nonneg _))
    obtain ⟨A,u,t,z,_,res⟩ := H
    exact ⟨A,u,t,z,res⟩
  intro x y h hy
  split at h
  · exact h.symm ▸ hy
  · exact h

end OMA.R_mo_506044_R4_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
