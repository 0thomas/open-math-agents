import OMAReductions.R_mo_506044_R4_H1_R1_H1_R1_H3_R1_H3_R1
import Mathlib

/-!
# Six-edge identity for optimizing a pair score

Brendan McKay, https://mathoverflow.net/questions/506044.
Statement by @SantaDemolisher, R4 by @samuelmichelich, R4.H1.R1 by
@a458312 and the preceding bounds by @JinhyeokYun.

H1 lifts a finite identity on twelve vertices to all real weights,
whenever the bound is attained by a three- or four-point profile. The
signed cubic squares use up to six marks and a two-mark multiplier.
H2 asks for these certificates in the band from 5k−8 up to 6k−11.
H3 concerns all remaining denser slices.
-/

namespace OMA.R_mo_506044_R4_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
open Finset OMA.S_mo_506044
open scoped Classical


def H1 : Prop :=
  ∀ n k:ℕ, 4≤k → 2*k+2≤n → 12≤n → ∀ L:ℝ,
  let F := Finset (Fin 12)
  let h := 1/((n:ℝ)-2)
  let q (r:ℕ) := ∏ i ∈ range (r-2), (((k:ℝ)-2)*h-i*h)/(1-i*h)
  let M (r:ℕ) (A:F) (s:Fin r → Fin 12) : ℕ := ∑ i, if s i ∈ A then 2^i.val else 0
  let S (r:ℕ) (A:F) := univ.filter fun s:Fin r → Fin 12 => Function.Injective s ∧ ∀ i, s i ∈ A
  let K (r:ℕ) (s t:Fin r → Fin 12) :=
    @ite ℝ (∀ i j, i≠j → Disjoint ({s i,t i}:F) {s j,t j}) (Classical.propDecidable _)
      (let u := (univ.filter fun i => s i=t i).card
       (-1:ℝ)^(r-u)*((n+u-2*r).descFactorial u:ℝ)) 0
  let cert : Prop :=
    ∃ (m:ℕ) (H:ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→Fin m→ℝ),
    let Y (r:ℕ) (j:Fin m) (a b c:F) (s:Fin r → Fin 12) :=
      H r (a∪b).card (a∪c).card (b∪c).card ((a∪b)∪c).card (M r a s) (M r b s) (M r c s) j
    let G (a b c d e f:F) :=
      (L*q (a∪b).card*q (c∪d).card-q ((a∪b)∪(c∪d)).card)*
      (∑ s ∈ S 2 e, ∑ t ∈ S 2 f, 1*1*K 2 s t)-
      ∑ r ∈ range 7, ∑ j:Fin m, ∑ s ∈ S r ((a∪b)∪c), ∑ t ∈ S r ((d∪e)∪f),
        Y r j a b c s*Y r j d e f t*K r s t
    ∀ x:Fin 6→F, (∀ i, (x i).card=2) →
      ∑ π:Equiv.Perm (Fin 6), G (x (π 0)) (x (π 1)) (x (π 2)) (x (π 3)) (x (π 4)) (x (π 5)) = 0
  let opt : Prop :=
    ∃ (s:ℕ) (a b:ℝ), (s=3 ∨ s=4) ∧
    let V (i:ℕ) := (i.choose 2:ℝ)+i*((k-i:ℕ):ℝ)*a+((k-i).choose 2:ℝ)*b
    let T (j:ℕ) := ∑ i ∈ range (s+1),
      ((s.choose i:ℝ)*((n-s).choose (k-i):ℝ)/((n-2).choose (k-2):ℝ))*V i^j
    0 < T 2 ∧ T 4/(T 2)^2 = L
  cert → opt →
  ∃ (A:Finset (Fin n)) (a b:ℝ), (A.card=3 ∨ A.card=4) ∧
    let w := fun e:Finset (Fin n) => if e ⊆ A then (1:ℝ) else if Disjoint e A then b else a
    0 < moment k 2 w ∧ IsLeast (admissible n k) (moment k 4 w / moment k 2 w ^ 2)

def H2 : Prop :=
  ∀ n k:ℕ, 4≤k → 5*k≤n+8 → n+10<6*k → ∃ L:ℝ,
  let F := Finset (Fin 12)
  let h := 1/((n:ℝ)-2)
  let q (r:ℕ) := ∏ i ∈ range (r-2), (((k:ℝ)-2)*h-i*h)/(1-i*h)
  let M (r:ℕ) (A:F) (s:Fin r → Fin 12) : ℕ := ∑ i, if s i ∈ A then 2^i.val else 0
  let S (r:ℕ) (A:F) := univ.filter fun s:Fin r → Fin 12 => Function.Injective s ∧ ∀ i, s i ∈ A
  let K (r:ℕ) (s t:Fin r → Fin 12) :=
    @ite ℝ (∀ i j, i≠j → Disjoint ({s i,t i}:F) {s j,t j}) (Classical.propDecidable _)
      (let u := (univ.filter fun i => s i=t i).card
       (-1:ℝ)^(r-u)*((n+u-2*r).descFactorial u:ℝ)) 0
  let cert : Prop :=
    ∃ (m:ℕ) (H:ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→Fin m→ℝ),
    let Y (r:ℕ) (j:Fin m) (a b c:F) (s:Fin r → Fin 12) :=
      H r (a∪b).card (a∪c).card (b∪c).card ((a∪b)∪c).card (M r a s) (M r b s) (M r c s) j
    let G (a b c d e f:F) :=
      (L*q (a∪b).card*q (c∪d).card-q ((a∪b)∪(c∪d)).card)*
      (∑ s ∈ S 2 e, ∑ t ∈ S 2 f, 1*1*K 2 s t)-
      ∑ r ∈ range 7, ∑ j:Fin m, ∑ s ∈ S r ((a∪b)∪c), ∑ t ∈ S r ((d∪e)∪f),
        Y r j a b c s*Y r j d e f t*K r s t
    ∀ x:Fin 6→F, (∀ i, (x i).card=2) →
      ∑ π:Equiv.Perm (Fin 6), G (x (π 0)) (x (π 1)) (x (π 2)) (x (π 3)) (x (π 4)) (x (π 5)) = 0
  let opt : Prop :=
    ∃ (s:ℕ) (a b:ℝ), (s=3 ∨ s=4) ∧
    let V (i:ℕ) := (i.choose 2:ℝ)+i*((k-i:ℕ):ℝ)*a+((k-i).choose 2:ℝ)*b
    let T (j:ℕ) := ∑ i ∈ range (s+1),
      ((s.choose i:ℝ)*((n-s).choose (k-i):ℝ)/((n-2).choose (k-2):ℝ))*V i^j
    0 < T 2 ∧ T 4/(T 2)^2 = L
  cert ∧ opt

def H3 : Prop :=
  ∀ n k:ℕ, 4≤k → 2*k+2≤n → n+8<5*k →
  ∃ (A:Finset (Fin n)) (u t z:ℝ),
    let w := fun e:Finset (Fin n) => if e ⊆ A then u else if Disjoint e A then z else t
    0 < moment k 2 w ∧ IsLeast (admissible n k) (moment k 4 w / moment k 2 w ^ 2)

theorem main : H1 → H2 → H3 → OMA.R_mo_506044_R4_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro lift eval rest n k hk hn hu
  by_cases h : 5*k ≤ n+8
  · obtain ⟨L,hcert,hopt⟩ := eval n k hk h hu
    obtain ⟨A,a,b,_,hA⟩ := lift n k hk hn (by omega) L hcert hopt
    exact ⟨A,1,a,b,hA⟩
  · exact rest n k hk hn (by omega)

end OMA.R_mo_506044_R4_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
