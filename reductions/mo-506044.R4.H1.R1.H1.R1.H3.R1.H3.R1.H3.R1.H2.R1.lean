import OMAReductions.R_mo_506044_R4_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-!
# Ordinary cubic squares suffice in the transition regime

Brendan McKay, https://mathoverflow.net/questions/506044, statement
by @SantaDemolisher. R4 by @samuelmichelich, R4.H1.R1 by @a458312,
and subsequent steps on this branch by @JinhyeokYun.

The twelve-vertex test asks for highly structured coefficients. H1
proves that ordinary real cubic squares in the unrestricted pair
weights already imply the entire test. The summands can distinguish
all vertices and use arbitrary ordered triples with repetitions.
The quadratic multiplier D has just three entries. H2 is the
remaining task of finding those squares at the optimal ratio.
-/

namespace OMA.R_mo_506044_R4_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
open Finset OMA.S_mo_506044
open scoped Classical

def H1 : Prop :=
  ∀ n k:ℕ, 4≤k → 2*k+2≤n → 12≤n → ∀ L:ℝ,
  let A := Finset (Fin n)
  let I := {e:A // e.card=2}
  let N := ((n-2).choose (k-2) : ℝ)
  let D (e f:I) : ℝ := if e.val=f.val then 2*((n-2).descFactorial 2:ℝ)
    else if Disjoint e.val f.val then 4 else -2*((n-3:ℕ):ℝ)
  let sos : Prop := ∃ (d:ℕ) (C:Fin d→I×I×I→ℝ), ∀ w:A→ℝ,
    (L*(moment k 2 w/N)^2-moment k 4 w/N)*
      (∑ e:I, ∑ f:I, D e f*w e.val*w f.val) =
      ∑ j:Fin d, (∑ x:I×I×I, C j x*(w x.1.val*w x.2.1.val*w x.2.2.val))^2
  sos →
  let F := Finset (Fin 12)
  let h := 1/((n:ℝ)-2)
  let q (r:ℕ) := ∏ i ∈ range (r-2), (((k:ℝ)-2)*h-i*h)/(1-i*h)
  let M (r:ℕ) (A:F) (s:Fin r → Fin 12) : ℕ := ∑ i, if s i ∈ A then 2^i.val else 0
  let S (r:ℕ) (A:F) := univ.filter fun s:Fin r → Fin 12 => Function.Injective s ∧ ∀ i, s i ∈ A
  let K (r:ℕ) (s t:Fin r → Fin 12) :=
    @ite ℝ (∀ i j, i≠j → Disjoint ({s i,t i}:F) {s j,t j}) (Classical.propDecidable _)
      (let u := (univ.filter fun i => s i=t i).card
       (-1:ℝ)^(r-u)*((n+u-2*r).descFactorial u:ℝ)) 0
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

def H2 : Prop :=
  ∀ n k:ℕ, 4≤k → 5*k≤n+8 → n+10<6*k → ∃ L:ℝ,
  let A := Finset (Fin n)
  let I := {e:A // e.card=2}
  let N := ((n-2).choose (k-2) : ℝ)
  let D (e f:I) : ℝ := if e.val=f.val then 2*((n-2).descFactorial 2:ℝ)
    else if Disjoint e.val f.val then 4 else -2*((n-3:ℕ):ℝ)
  let sos : Prop := ∃ (d:ℕ) (C:Fin d→I×I×I→ℝ), ∀ w:A→ℝ,
    (L*(moment k 2 w/N)^2-moment k 4 w/N)*
      (∑ e:I, ∑ f:I, D e f*w e.val*w f.val) =
      ∑ j:Fin d, (∑ x:I×I×I, C j x*(w x.1.val*w x.2.1.val*w x.2.2.val))^2
  let opt : Prop :=
    ∃ (s:ℕ) (a b:ℝ), (s=3 ∨ s=4) ∧
    let V (i:ℕ) := (i.choose 2:ℝ)+i*((k-i:ℕ):ℝ)*a+((k-i).choose 2:ℝ)*b
    let T (j:ℕ) := ∑ i ∈ range (s+1),
      ((s.choose i:ℝ)*((n-s).choose (k-i):ℝ)/((n-2).choose (k-2):ℝ))*V i^j
    0 < T 2 ∧ T 4/(T 2)^2 = L
  sos ∧ opt

theorem main : H1 → H2 → OMA.R_mo_506044_R4_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro convert build n k hk hn hu
  obtain ⟨L,hS,hO⟩ := build n k hk hn hu
  exact ⟨L,convert n k hk (by omega) (by omega) L hS,hO⟩

end OMA.R_mo_506044_R4_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
