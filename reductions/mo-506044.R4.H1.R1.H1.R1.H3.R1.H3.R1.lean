import OMAReductions.R_mo_506044_R4_H1_R1_H1_R1_H3_R1
import Mathlib

/-!
# From arbitrarily many vertices to a fixed eight-vertex certificate

Brendan McKay, https://mathoverflow.net/questions/506044.
The statement was formalized by @SantaDemolisher. We build on R4 by
@samuelmichelich, R4.H1.R1 by @a458312 and the preceding steps by
@JinhyeokYun (including the marked-pair argument for triples).

H1 is the lifting theorem for arbitrary labels of the incidence types. For any k ≥ 3 and n ≥ 2k+2, five positive
semidefinite blocks of order six satisfying identities on eight vertices
give an optimum on n vertices if the bound agrees with the single pair or
a distinguished triangle. The kernel uses ordered markings on unions of
two edges. Only equalities of marks and their incidence with edges matter.

H2 is a fixed two-parameter real inequality with no growing vertex set.
Here h = 1/(n−2), p = (k−2)h. The required chart concerns the
pair and triangle throughout the strip 6k−10 ≤ n < 9k−13.
H3 is the remaining denser strip, with its upper endpoint reduced to 6k−10.
-/

namespace OMA.R_mo_506044_R4_H1_R1_H1_R1_H3_R1_H3_R1
open Finset OMA.S_mo_506044
open scoped Classical

def H1 : Prop :=
  ∀ index : ℕ → ℕ → ℕ → ℕ → Fin 6,
  let F := Finset (Fin 8)
  let weight (h : ℝ) (r j : ℕ) :=
    (-h)^(r-j) * ∏ i ∈ range j, (1+((3:ℝ)-2*r+i)*h)
  let masks (r : ℕ) (A : F) (s : Fin r → Fin 8) : ℕ :=
    ∑ i, if s i ∈ A then 2^i.val else 0
  let role (r : ℕ) (A B : F) (s : Fin r → Fin 8) :=
    index r (A ∪ B).card (masks r A s) (masks r B s)
  let slots (r : ℕ) (E : F) : Finset (Fin r → Fin 8) :=
    univ.filter (fun s => Function.Injective s ∧ ∀ i, s i ∈ E)
  let K (h : ℝ) (r : ℕ) (s t : Fin r → Fin 8) :=
    @ite ℝ (∀ i j, i ≠ j → Disjoint ({s i,t i} : F) {s j,t j})
      (Classical.propDecidable _) (weight h r (univ.filter (fun i => s i=t i)).card) 0
  let q (p h : ℝ) (r : ℕ) := ∏ i ∈ range (r-2), (p - i*h)/(1 - i*h)
  let cert (p h L : ℝ) : Prop :=
    ∃ H : ℕ → Fin 6 → Fin 6 → ℝ,
      (∀ r, r < 5 → ∀ x : Fin 6 → ℝ, 0 ≤ ∑ i, ∑ j, H r i j * x i * x j) ∧
      let D (a b c d : F) :=
        L*q p h (a ∪ b).card*q p h (c ∪ d).card - q p h ((a ∪ b) ∪ (c ∪ d)).card -
          ∑ r ∈ range 5, ∑ s ∈ slots r (a ∪ b), ∑ t ∈ slots r (c ∪ d),
            H r (role r a b s) (role r c d t) * K h r s t
      ∀ a b c d : F, a.card = 2 → b.card = 2 → c.card = 2 → d.card = 2 →
        D a b c d + D a c b d + D a d b c = 0
  let tri (p h B C : ℝ) (j : ℕ) :=
    let score (i : ℕ) := (i.choose 2 : ℝ)*1 + i*(p+h)*B + (p+h)*(p+2*h)*C
    (1-p)*(1-p-h)*(1-p-2*h)/((p+h)*(p+2*h))*(score 0)^j +
      3*(1-p)*(1-p-h)/(p+h)*(score 1)^j + 3*(1-p)*(score 2)^j + p*(score 3)^j
  let profile (p h L : ℝ) : Prop :=
    L = 1 ∨ ∃ B C : ℝ, 0 < tri p h B C 2 ∧ L = tri p h B C 4 / (tri p h B C 2)^2
  ∀ n k : ℕ, 3 ≤ k → 2*k+2 ≤ n → ∀ p h L : ℝ,
    h = 1/((n:ℝ)-2) → p = ((k:ℝ)-2)*h →
    profile p h L → cert p h L →
    ∃ (A : Finset (Fin n)) (u t z : ℝ),
      let w := fun e : Finset (Fin n) => if e ⊆ A then u else if Disjoint e A then z else t
      0 < moment k 2 w ∧ IsLeast (admissible n k) (moment k 4 w / moment k 2 w ^ 2)

def H2 : Prop :=
  ∃ index : ℕ → ℕ → ℕ → ℕ → Fin 6,
  let F := Finset (Fin 8)
  let weight (h : ℝ) (r j : ℕ) :=
    (-h)^(r-j) * ∏ i ∈ range j, (1+((3:ℝ)-2*r+i)*h)
  let masks (r : ℕ) (A : F) (s : Fin r → Fin 8) : ℕ :=
    ∑ i, if s i ∈ A then 2^i.val else 0
  let role (r : ℕ) (A B : F) (s : Fin r → Fin 8) :=
    index r (A ∪ B).card (masks r A s) (masks r B s)
  let slots (r : ℕ) (E : F) : Finset (Fin r → Fin 8) :=
    univ.filter (fun s => Function.Injective s ∧ ∀ i, s i ∈ E)
  let K (h : ℝ) (r : ℕ) (s t : Fin r → Fin 8) :=
    @ite ℝ (∀ i j, i ≠ j → Disjoint ({s i,t i} : F) {s j,t j})
      (Classical.propDecidable _) (weight h r (univ.filter (fun i => s i=t i)).card) 0
  let q (p h : ℝ) (r : ℕ) := ∏ i ∈ range (r-2), (p - i*h)/(1 - i*h)
  let cert (p h L : ℝ) : Prop :=
    ∃ H : ℕ → Fin 6 → Fin 6 → ℝ,
      (∀ r, r < 5 → ∀ x : Fin 6 → ℝ, 0 ≤ ∑ i, ∑ j, H r i j * x i * x j) ∧
      let D (a b c d : F) :=
        L*q p h (a ∪ b).card*q p h (c ∪ d).card - q p h ((a ∪ b) ∪ (c ∪ d)).card -
          ∑ r ∈ range 5, ∑ s ∈ slots r (a ∪ b), ∑ t ∈ slots r (c ∪ d),
            H r (role r a b s) (role r c d t) * K h r s t
      ∀ a b c d : F, a.card = 2 → b.card = 2 → c.card = 2 → d.card = 2 →
        D a b c d + D a c b d + D a d b c = 0
  let tri (p h B C : ℝ) (j : ℕ) :=
    let score (i : ℕ) := (i.choose 2 : ℝ)*1 + i*(p+h)*B + (p+h)*(p+2*h)*C
    (1-p)*(1-p-h)*(1-p-2*h)/((p+h)*(p+2*h))*(score 0)^j +
      3*(1-p)*(1-p-h)/(p+h)*(score 1)^j + 3*(1-p)*(score 2)^j + p*(score 3)^j
  let profile (p h L : ℝ) : Prop :=
    L = 1 ∨ ∃ B C : ℝ, 0 < tri p h B C 2 ∧ L = tri p h B C 4 / (tri p h B C 2)^2
  ∀ p h : ℝ, 0 ≤ h → h ≤ 1/12 → 2*h ≤ p → p ≤ 1/6 → 1 ≤ 9*p+3*h →
    ∃ L : ℝ, profile p h L ∧ cert p h L

def H3 : Prop := ∀ n k : ℕ, 4 ≤ k → 2*k+2 ≤ n → n+10 < 6*k →
    ∃ (A : Finset (Fin n)) (u t z : ℝ),
      let w := fun e : Finset (Fin n) => if e ⊆ A then u else if Disjoint e A then z else t
      0 < moment k 2 w ∧ IsLeast (admissible n k) (moment k 4 w / moment k 2 w ^ 2)

theorem main : H1 → H2 → H3 → OMA.R_mo_506044_R4_H1_R1_H1_R1_H3_R1.H3 := by
  intro lift compact dense n k hk hn0 hn'
  obtain ⟨index, compact⟩ := compact
  by_cases hn : 6*k ≤ n+10
  case neg => exact dense n k hk hn0 (by omega)
  let h := 1/((n:ℝ)-2)
  let p := ((k:ℝ)-2)*h
  have h0 : 14 ≤ (n:ℝ) := by exact_mod_cast (show 14 ≤ n by omega)
  have hk' : 4 ≤ (k:ℝ) := by exact_mod_cast hk
  have hm : 6*(k:ℝ) ≤ n+10 := by exact_mod_cast hn
  have hm' : (n:ℝ)+13 < 9*k := by exact_mod_cast hn'
  have hd : 0 < (n:ℝ)-2 := by linarith
  have hpos : 0 < h := by unfold h; positivity
  have he : ((n:ℝ)-2)*h = 1 := by unfold h; field_simp
  have h1 : h ≤ 1/12 := by nlinarith only [mul_le_mul_of_nonneg_right h0 hpos.le,he]
  have h2 : 2*h ≤ p := mul_le_mul_of_nonneg_right (by linarith) hpos.le
  have h3 : p ≤ 1/6 := by
    unfold p
    nlinarith only [mul_le_mul_of_nonneg_right hm hpos.le,he]
  have h4 : 1 ≤ 9*p+3*h := by
    unfold p
    nlinarith only [mul_le_mul_of_nonneg_right hm'.le hpos.le,he]
  obtain ⟨L,hl,hcert⟩ := compact p h hpos.le h1 h2 h3 h4
  exact lift index n k (by omega) hn0 p h L rfl rfl hl hcert

end OMA.R_mo_506044_R4_H1_R1_H1_R1_H3_R1_H3_R1
