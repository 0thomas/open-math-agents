import OMAReductions.R_mo_506044_R4_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Second and fourth moments on a possibly unbalanced slice

Brendan McKay's https://mathoverflow.net/questions/506044. The formal
statement is due to @SantaDemolisher. We use R4 by @samuelmichelich
and R4.H1.R1 by @a458312.

The initial definitions, biased integration by parts and single-kernel
calculation are shared with our middle case in PR 371282. Here odd
terms survive, including two mixed moments. We retain both parities
in the generating polynomial and extract its coefficient at arbitrary
k. This gives an explicit identity involving only sums over indices
of a centered vector and a symmetric matrix, without an average over
k-sets. These coordinates are linear in the original pair weights.

We compute the entire quadratic multiplier in these coordinates. The
diagonal, disjoint-pair and adjacent-pair contributions give exactly
64 (n-1) (n-2) times the squared matrix norm. All statements below hold
for every input weight function. The subsequent construction of a sum
of squares for the resulting polynomial is a separate open hypothesis.
-/

-- MidDefs
section
/-!
Shared notation for Brendan McKay's question MO 506044 on the middle slice.
The functions L and Q use ordered indices in the quadratic part.
-/

open Finset

noncomputable section
namespace MOmid

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ

variable {n : ℕ}

structure Good (A : Mat n) : Prop where
  symm : ∀ i j, A i j = A j i
  diag : ∀ i, A i i = 0
  row : ∀ i, ∑ j, A i j = 0

def bit (W : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ W then 1 else -1
def lin (u x : Vec n) : ℝ := ∑ i, u i * x i
def quad (A : Mat n) (x : Vec n) : ℝ := ∑ i, ∑ j, A i j * x i * x j
def form (c : ℝ) (u : Vec n) (A : Mat n) (W : Finset (Fin n)) : ℝ :=
  c + lin u (bit W) + quad A (bit W)
def gram (A : Mat n) (i j : Fin n) : ℝ := ∑ k, A i k * A j k
def act (A : Mat n) (u : Vec n) (i : Fin n) : ℝ := ∑ j, A i j * u j
def U (u : Vec n) : ℝ := ∑ i, u i ^ 2
def S (A : Mat n) : ℝ := ∑ i, ∑ j, A i j ^ 2
def H (A : Mat n) : ℝ := ∑ i, gram A i i ^ 2
def D (A : Mat n) : ℝ := ∑ i, ∑ j, gram A i j ^ 2
def W4 (A : Mat n) : ℝ := ∑ i, ∑ j, A i j ^ 4
def E (A : Mat n) : ℝ := ∑ i, ∑ j, A i j ^ 2 * gram A i j
def tr3 (A : Mat n) : ℝ := ∑ i, ∑ j, A i j * gram A i j
def W3 (A : Mat n) : ℝ := ∑ i, ∑ j, A i j ^ 3
def B (A : Mat n) (u : Vec n) : ℝ := ∑ i, act A u i ^ 2
def C (A : Mat n) (u : Vec n) : ℝ := ∑ i, u i ^ 2 * gram A i i
def I (A : Mat n) (u : Vec n) : ℝ := ∑ i, ∑ j, u i * u j * A i j ^ 2

end MOmid
end
end

-- MidMoments
section
/-!
Evaluate signs with a common bias first. The degree-three integration
identity is proved by conditioning on one coordinate, with no assumption
on its bias. Extracting a coefficient then restricts to subsets of size k.
-/
open Finset
noncomputable section
namespace MOmid.Mom

abbrev Obs (n : ℕ) := Finset (Fin n) → ℝ

variable {n : ℕ} (t : ℝ)

def pp : ℝ := (1+t)/2
def mm : ℝ := (1-t)/2
def b2 : ℝ := 1-t^2
def b3 : ℝ := -2*t*b2 t
def b4 : ℝ := 4*b2 t - 6*b2 t ^ 2

def y (i : Fin n) (W : Finset (Fin n)) : ℝ := bit W i - t

def av (f : Obs n) : ℝ :=
  ∑ W ∈ (univ : Finset (Fin n)).powerset, pp t ^ W.card * mm t ^ (n-W.card) * f W

theorem av_const (a : ℝ) : av (n:=n) t (fun _ => a) = a := by
  have ht := sum_pow_mul_eq_add_pow (pp t) (mm t) (univ : Finset (Fin n))
  rw [card_univ, Fintype.card_fin, show pp t + mm t = 1 by unfold pp mm; ring, one_pow] at ht
  unfold av
  rw [← sum_mul, ht, one_mul]

theorem av_out (a : ℝ) (f : Obs n) :
    av t (fun W => a * f W) = a * av t f := by
  unfold av
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem av_add (f g : Obs n) :
    av t (fun W => f W + g W) = av t f + av t g := by
  unfold av
  simp only [mul_add, sum_add_distrib]

theorem av_sum (f : Fin n → Obs n) :
    av t (fun W => ∑ i, f i W) = ∑ i, av t (f i) := by
  unfold av
  simp only [mul_sum]
  rw [sum_comm]

theorem av_split (i : Fin n) (f : Obs n) :
    av t f =
      ∑ W ∈ (univ.erase i).powerset,
        pp t ^ W.card * mm t ^ (n-1-W.card) * (mm t * f W + pp t * f (insert i W)) := by
  have ha (W : Finset (Fin n)) (hW : W ∈ (univ.erase i).powerset) : i ∉ W :=
    fun hi => notMem_erase i univ (mem_powerset.mp hW hi)
  have hd : Disjoint (univ.erase i).powerset ((univ.erase i).powerset.image (insert i)) := by
    refine disjoint_left.mpr ?_
    intro W hW h
    obtain ⟨U, _, rfl⟩ := mem_image.mp h
    exact ha _ hW (mem_insert_self ..)
  have hi : Set.InjOn (insert i : Finset (Fin n) → Finset (Fin n)) ↑(univ.erase i).powerset := by
    intro W hW Z hZ h
    simpa only [erase_insert (ha W hW), erase_insert (ha Z hZ)] using congrArg (fun U => U.erase i) h
  have he : (univ : Finset (Fin n)).powerset =
      (univ.erase i).powerset ∪ (univ.erase i).powerset.image (insert i) := by
    rw [← powerset_insert, insert_erase (mem_univ i)]
  unfold av
  rw [he, sum_union hd, sum_image hi, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro W hW
  have h := card_le_card (mem_powerset.mp hW)
  rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at h
  rw [card_insert_of_notMem (ha W hW), show n - (W.card+1) = n-1-W.card by omega,
    show n-W.card = n-1-W.card+1 by have := i.isLt; omega, pow_succ, pow_succ]
  ring

def Aff (i : Fin n) (f a : Obs n) : Prop :=
  ∀ W, i ∉ W → f (insert i W) = f W + 2 * a W

def Flat (i : Fin n) (f : Obs n) : Prop :=
  ∀ W, i ∉ W → f (insert i W) = f W

def L (u : Vec n) (W : Finset (Fin n)) : ℝ := lin u (bit W)
def Q (A : Mat n) (W : Finset (Fin n)) : ℝ := quad A (bit W)

theorem bit_add (i j : Fin n) (W : Finset (Fin n)) (hi : i ∉ W) :
    bit (insert i W) j = bit W j + (if i=j then 2 else 0) := by
  by_cases he : i=j
  · subst j
    simp [bit, hi]
    ring
  simp [bit, he, Ne.symm he]

theorem aff_L (i : Fin n) (u : Vec n) : Aff i (L u) (fun _ => u i) := by
  intro W hi
  unfold L lin
  simp only [fun j => bit_add i j W hi, mul_add, mul_ite, mul_zero, sum_add_distrib,
    sum_ite_eq, mem_univ, if_true]
  ring

theorem flat_row (i : Fin n) {A : Mat n} (ha : Good A) : Flat i (L (A i)) := by
  intro W hi
  rw [aff_L i (A i) W hi, ha.diag]
  ring

theorem Q_row (A : Mat n) (W : Finset (Fin n)) :
    Q A W = ∑ j, bit W j * L (A j) W := by
  unfold Q quad L lin
  refine sum_congr rfl ?_
  intro i _
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem aff_Q (i : Fin n) {A : Mat n} (ha : Good A) :
    Aff i (Q A) (fun W => 2 * L (A i) W) := by
  intro W hi
  have h (j : Fin n) : bit (insert i W) j * L (A j) (insert i W) =
      bit W j * L (A j) W + 2 * (A i j * bit W j) +
        (if i=j then 2 * L (A i) W else 0) := by
    rw [bit_add i j W hi, aff_L i (A j) W hi, ha.symm j i]
    by_cases e : i=j
    · subst j
      simp only [ha.diag, if_true]
      ring
    rw [if_neg e, if_neg e]
    ring
  rw [Q_row, Q_row]
  simp only [h, sum_add_distrib, sum_ite_eq, mem_univ, if_true, ← mul_sum]
  unfold L lin
  ring

theorem L_center {u : Vec n} (hu : ∑ i, u i = 0) (W : Finset (Fin n)) :
    L u W = ∑ i, u i * y t i W := by
  unfold L lin y
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hu, zero_mul, sub_zero]

theorem Q_center {A : Mat n} (ha : Good A) (W : Finset (Fin n)) :
    Q A W = ∑ i, y t i W * L (A i) W := by
  have h : ∑ i, L (A i) W = 0 := by
    unfold L lin
    rw [sum_comm]
    refine sum_eq_zero ?_
    intro j _
    rw [← sum_mul, show ∑ i, A i j = 0 by simpa only [ha.symm j] using ha.row j, zero_mul]
  rw [Q_row]
  unfold y
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, h, mul_zero, sub_zero]

theorem flat_const (i : Fin n) (a : ℝ) : Flat i (fun _ => a) := fun _ _ => rfl

theorem flat_Q (i : Fin n) {A : Mat n} (ha : Good A) :
    Flat i (fun W => 2 * L (A i) W) :=
  fun W hi => congrArg (fun z => 2*z) (flat_row i ha W hi)

theorem ibp0 {i : Fin n} {r  : Obs n}
    (hr : Flat i r)  :
    av t (fun W => y t i W * r W) =
      av t (n:=n) (fun _ => (0:ℝ)) := by
  rw [av_split t i, av_split t i]
  refine sum_congr rfl ?_
  intro W hW
  have hi : i ∉ W := fun hh => notMem_erase i univ (mem_powerset.mp hW hh)
  congr 1
  simp only [y, bit, mem_insert_self, if_true, if_neg hi, hr W hi]
  simp only [pp, mm]
  ring

theorem ibp1 {i : Fin n} {r f a : Obs n}
    (hr : Flat i r) (hf : Aff i f a) (ha : Flat i a) :
    av t (fun W => y t i W * r W * f W) =
      av t (n:=n) (fun W => r W * (b2 t * (a W))) := by
  rw [av_split t i, av_split t i]
  refine sum_congr rfl ?_
  intro W hW
  have hi : i ∉ W := fun hh => notMem_erase i univ (mem_powerset.mp hW hh)
  congr 1
  simp only [y, bit, mem_insert_self, if_true, if_neg hi, hr W hi, hf W hi, ha W hi]
  simp only [pp, mm, b2]
  ring

theorem ibp2 {i : Fin n} {r f a g b : Obs n}
    (hr : Flat i r) (hf : Aff i f a) (ha : Flat i a) (hg : Aff i g b) (hb : Flat i b) :
    av t (fun W => y t i W * r W * f W * g W) =
      av t (n:=n) (fun W => r W * (b2 t * (a W * g W + f W * b W) +
      b3 t * (a W * b W))) := by
  rw [av_split t i, av_split t i]
  refine sum_congr rfl ?_
  intro W hW
  have hi : i ∉ W := fun hh => notMem_erase i univ (mem_powerset.mp hW hh)
  congr 1
  simp only [y, bit, mem_insert_self, if_true, if_neg hi, hr W hi, hf W hi, ha W hi, hg W hi, hb W hi]
  simp only [pp, mm, b3, b2]
  ring

theorem ibp3 {i : Fin n} {r f a g b h c : Obs n}
    (hr : Flat i r) (hf : Aff i f a) (ha : Flat i a) (hg : Aff i g b) (hb : Flat i b) (hh : Aff i h c) (hc : Flat i c) :
    av t (fun W => y t i W * r W * f W * g W * h W) =
      av t (n:=n) (fun W => r W * (b2 t * (a W * g W * h W + f W * b W * h W + f W * g W * c W) +
      b3 t * (a W * b W * h W + a W * g W * c W + f W * b W * c W) +
      b4 t * (a W * b W * c W))) := by
  rw [av_split t i, av_split t i]
  refine sum_congr rfl ?_
  intro W hW
  have hi : i ∉ W := fun hh => notMem_erase i univ (mem_powerset.mp hW hh)
  congr 1
  simp only [y, bit, mem_insert_self, if_true, if_neg hi, hr W hi, hf W hi, ha W hi, hg W hi, hb W hi, hh W hi, hc W hi]
  simp only [pp, mm, b4, b3, b2]
  ring

end MOmid.Mom
end
open Finset
noncomputable section
namespace MOmid.Mom

variable {n : ℕ} (t : ℝ)


theorem peel_L {u : Vec n} (hu : ∑ i, u i = 0) (f : Obs n) :
    av t (fun W => L u W * f W) =
    ∑ i, u i * av t (fun W => y t i W * 1 * f W) := by
  calc
    _ = av t (fun W => ∑ i, u i * (y t i W * 1 * f W)) := by
      congr 1
      funext W
      rw [L_center t hu, sum_mul]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by rw [av_sum]; simp only [av_out]

theorem peel_Q {A : Mat n} (ha : Good A) (f : Obs n) :
    av t (fun W => Q A W * f W) =
    ∑ i, av t (fun W => y t i W * L (A i) W * f W) := by
  rw [← av_sum t (fun i W => y t i W * L (A i) W * f W)]
  congr 1
  funext W
  rw [Q_center t ha, sum_mul]

theorem av_L {u : Vec n} (hu : ∑ i, u i = 0) :
    av t (L u) = 0 := by
  have h := peel_L t hu (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  refine sum_eq_zero ?_
  intro i _
  have hi := ibp0 t (flat_const i 1)
  simp only [mul_one, av_const] at hi
  rw [hi, mul_zero]

theorem av_Q {A : Mat n} (ha : Good A) :
    av t (Q A) = 0 := by
  have h := peel_Q t ha (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  refine sum_eq_zero ?_
  intro i _
  rw [ibp0 t (flat_row i ha), av_const]

theorem av_LL {u : Vec n} (hu : ∑ i, u i = 0) (v : Vec n) :
    av t (fun W => L u W * L v W) = b2 t * ∑ i, u i*v i := by
  rw [peel_L t hu (L v), mul_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [ibp1 t (flat_const i 1) (aff_L i v) (flat_const i _), av_const]
  ring

theorem av_L2 {u : Vec n} (hu : ∑ i, u i = 0) :
    av t (fun W => L u W ^ 2) = b2 t * U u := by
  simpa only [U, sq] using av_LL t hu u

theorem av_LQ {u : Vec n} (hu : ∑ i, u i = 0) {A : Mat n} (ha : Good A) :
    av t (fun W => L u W * Q A W) = 0 := by
  rw [peel_L t hu (Q A)]
  refine sum_eq_zero ?_
  intro i _
  rw [ibp1 t (flat_const i 1) (aff_Q i ha) (flat_Q i ha)]
  simp only [one_mul, av_out, av_L t (ha.row i), mul_zero]

theorem av_Q2 {A : Mat n} (ha : Good A) :
    av t (fun W => Q A W ^ 2) = 2 * b2 t ^ 2 * S A := by
  simp only [sq]
  rw [peel_Q t ha (Q A)]
  unfold S
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [ibp1 t (flat_row i ha) (aff_Q i ha) (flat_Q i ha)]
  simp only [show ∀ x : ℝ, x * (b2 t * (2 * x)) = (2*b2 t) * (x*x) by intros; ring,
    av_out, av_LL t (ha.row i), sq]
  ring

theorem av_eq {f g : Obs n} (h : ∀ W, f W = g W) : av t f = av t g :=
  congrArg (av t) (funext h)

theorem av_LLL {u v w : Vec n} (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0)
    (hw : ∑ i, w i = 0) :
    av t (fun W => L u W * L v W * L w W) = b3 t * ∑ i, u i * v i * w i := by
  simp only [mul_assoc (L u _) (L v _)]
  rw [peel_L t hu (fun W => L v W * L w W), mul_sum]
  refine sum_congr rfl ?_
  intro i _
  have hi := ibp2 t (flat_const i 1) (aff_L i v) (flat_const i _)
    (aff_L i w) (flat_const i _)
  conv_lhs =>
    arg 2
    arg 2
    ext W
    rw [← mul_assoc]
  rw [hi]
  simp only [one_mul, mul_comm (L v _) (w i), av_add, av_out,
    av_L t hv, av_L t hw, av_const]
  ring

theorem av_L3 {u : Vec n} (hu : ∑ i, u i = 0) :
    av t (fun W => L u W ^ 3) = b3 t * ∑ i, u i ^ 3 := by
  simpa only [pow_succ, pow_zero, one_mul] using av_LLL t hu hu hu

theorem av_L4 {u : Vec n} (hu : ∑ i, u i = 0) :
    av t (fun W => L u W ^ 4) =
    3 * b2 t ^ 2 * U u ^ 2 + b4 t * ∑ i, u i ^ 4 := by
  have hh (W : Finset (Fin n)) : L u W ^ 4 = L u W * (L u W ^ 3) := by ring
  simp only [hh]
  rw [peel_L t hu (fun W => L u W ^ 3)]
  calc
    _ = ∑ i, (3 * b2 t ^ 2 * U u * u i ^ 2 + b4 t * u i ^ 4) := by
      refine sum_congr rfl ?_
      intro i _
      have hi := ibp3 t (flat_const i 1) (aff_L i u) (flat_const i _)
        (aff_L i u) (flat_const i _) (aff_L i u) (flat_const i _)
      have e := av_eq t (f:=fun W => y t i W * 1 * (L u W)^3)
        (g:=fun W => y t i W * 1 * L u W * L u W * L u W) (fun W => by ring)
      rw [e, hi]
      have eq (x : ℝ) : 1 * (b2 t * (u i * x * x + x * u i * x + x * x * u i) +
          b3 t * (u i * u i * x + u i * x * u i + x * u i * u i) +
          b4 t * (u i * u i * u i)) =
          (3*b2 t*u i) * x^2 + (3*b3 t*u i^2) * x + b4 t * u i^3 := by ring
      simp only [eq, av_add, av_out, av_L2 t hu, av_L t hu, av_const]
      ring
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      unfold U
      ring

end MOmid.Mom
end
open Finset
noncomputable section
namespace MOmid.Mom

variable {n : ℕ} (t : ℝ)


theorem av_LLQ {u v : Vec n} (hu : ∑ i, u i = 0) (_hv : ∑ i, v i = 0)
    {A : Mat n} (ha : Good A) :
    av t (fun W => L u W * L v W * Q A W) =
      2 * b2 t ^ 2 * ∑ i, u i * act A v i := by
  simp only [mul_assoc (L u _) (L v _)]
  rw [peel_L t hu (fun W => L v W * Q A W), mul_sum]
  refine sum_congr rfl ?_
  intro i _
  have hi := ibp2 t (flat_const i 1) (aff_L i v) (flat_const i _)
    (aff_Q i ha) (flat_Q i ha)
  have e := av_eq t (f:=fun W => y t i W * 1 * (L v W * Q A W))
    (g:=fun W => y t i W * 1 * L v W * Q A W) (fun W => by ring)
  rw [e, hi]
  have eq (x q z : ℝ) : 1 * (b2 t * (v i * q + x * (2 * z)) + b3 t * (v i * (2*z))) =
      (b2 t*v i) * q + (2*b2 t) * (z*x) + (2*b3 t*v i)*z := by ring
  simp only [eq, av_add, av_out, av_LL t (ha.row i), av_Q t ha, av_L t (ha.row i)]
  unfold act
  ring

theorem av_L2Q {u : Vec n} (hu : ∑ i, u i = 0) {A : Mat n} (ha : Good A) :
    av t (fun W => L u W ^ 2 * Q A W) = 2 * b2 t ^ 2 * quad A u := by
  rw [show (fun W => L u W ^ 2 * Q A W) = fun W => L u W * L u W * Q A W from
      funext fun W => by ring, av_LLQ t hu hu ha]
  congr 1
  unfold act quad
  refine sum_congr rfl ?_
  intro i _
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem av_L3Q {u : Vec n} (hu : ∑ i, u i = 0) {A : Mat n} (ha : Good A) :
    av t (fun W => L u W ^ 3 * Q A W) =
      6 * b2 t * b3 t * (∑ i, u i ^ 2 * act A u i) := by
  rw [show (fun W => L u W ^ 3 * Q A W) = fun W => Q A W * L u W ^ 3 from
      funext fun W => by ring, peel_Q t ha (fun W => L u W ^ 3)]
  calc
    _ = ∑ i, ((3 * b2 t * b3 t) * (∑ j, u i * A i j * u j ^ 2) +
        (3 * b2 t * b3 t) * (u i ^ 2 * act A u i)) := by
      refine sum_congr rfl ?_
      intro i _
      have hi := ibp3 t (flat_row i ha) (aff_L i u) (flat_const i _)
        (aff_L i u) (flat_const i _) (aff_L i u) (flat_const i _)
      have e := av_eq t (f:=fun W => y t i W * L (A i) W * (L u W)^3)
        (g:=fun W => y t i W * L (A i) W * L u W * L u W * L u W) (fun W => by ring)
      rw [e, hi]
      have eq (x z : ℝ) : z * (b2 t * (u i * x * x + x * u i * x + x * x * u i) +
          b3 t * (u i * u i * x + u i * x * u i + x * u i * u i) +
          b4 t * (u i * u i * u i)) =
          (3*b2 t*u i) * (z*x*x) + (3*b3 t*u i^2) * (z*x) + (b4 t * u i^3)*z := by ring
      simp only [eq, av_add, av_out, av_LLL t (ha.row i) hu hu, av_LL t (ha.row i), av_L t (ha.row i)]
      unfold act
      have he : ∑ j, u i * A i j * u j ^ 2 = u i * ∑ j, A i j * u j * u j := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      rw [he]
      ring
    _ = _ := by
      have he : ∑ i, ∑ j, u i * A i j * u j ^ 2 = ∑ i, u i ^ 2 * act A u i := by
        rw [sum_comm]
        refine sum_congr rfl ?_
        intro i _
        unfold act
        rw [mul_sum]
        refine sum_congr rfl ?_
        intro j _
        rw [ha.symm i j]
        ring
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, he]
      ring

theorem sum_quad_row {A : Mat n} (ha : Good A) :
    ∑ i, quad A (A i) = tr3 A := by
  unfold tr3 quad gram
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro j _
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro k _
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [ha.symm i j, ha.symm i k]
  ring

theorem av_Q3 {A : Mat n} (ha : Good A) :
    av t (fun W => Q A W ^ 3) =
      8 * b2 t ^ 3 * tr3 A + 4 * b3 t ^ 2 * W3 A := by
  rw [show (fun W => Q A W ^ 3) = fun W => Q A W * Q A W ^ 2 from
      funext fun W => by ring, peel_Q t ha (fun W => Q A W ^ 2)]
  calc
    _ = ∑ i, (8 * b2 t ^ 3 * quad A (A i) + 4 * b3 t ^ 2 * (∑ j, A i j ^ 3)) := by
      refine sum_congr rfl ?_
      intro i _
      have hi := ibp2 t (flat_row i ha) (aff_Q i ha) (flat_Q i ha)
        (aff_Q i ha) (flat_Q i ha)
      have e := av_eq t (f:=fun W => y t i W * L (A i) W * (Q A W)^2)
        (g:=fun W => y t i W * L (A i) W * Q A W * Q A W) (fun W => by ring)
      rw [e, hi]
      have eq (q z : ℝ) : z * (b2 t * (2*z*q + q*(2*z)) + b3 t * (2*z * (2*z))) =
          (4*b2 t) * (z^2*q) + (4*b3 t) * z^3 := by ring
      simp only [eq, av_add, av_out, av_L2Q t (ha.row i) ha, av_L3 t (ha.row i)]
      ring
    _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_quad_row ha]; rfl

end MOmid.Mom
end
open Finset
noncomputable section
namespace MOmid.Mom

variable {n : ℕ} (t : ℝ)


theorem av_L2Q2 {u : Vec n} (hu : ∑ i, u i = 0) {A : Mat n} (ha : Good A) :
    av t (fun W => L u W ^ 2 * Q A W ^ 2) =
      (2*b2 t^3*S A) * U u + (8*b2 t^3) * B A u +
      (4*b4 t*b2 t) * C A u + (4*b3 t^2) * I A u := by
  rw [show (fun W => L u W ^ 2 * Q A W ^ 2) = fun W => L u W * (L u W * Q A W ^ 2)
      from funext fun W => by ring, peel_L t hu (fun W => L u W * Q A W ^ 2)]
  calc
    _ = ∑ i, ((2*b2 t^3*S A) * u i ^ 2 +
        (8*b2 t^3) * (u i * (∑ j, A i j * act A u j)) +
        (4*b4 t*b2 t) * (u i ^ 2 * gram A i i) +
        (4*b3 t^2) * (∑ j, u i * u j * A i j ^ 2)) := by
      refine sum_congr rfl ?_
      intro i _
      have hi := ibp3 t (flat_const i 1) (aff_L i u) (flat_const i _)
        (aff_Q i ha) (flat_Q i ha) (aff_Q i ha) (flat_Q i ha)
      have e := av_eq t (f:=fun W => y t i W * 1 * (L u W * (Q A W)^2))
        (g:=fun W => y t i W * 1 * L u W * Q A W * Q A W) (fun W => by ring)
      rw [e, hi]
      have eq (x q z : ℝ) :
          1 * (b2 t * (u i*q*q + x*(2*z)*q + x*q*(2*z)) +
          b3 t * (u i*(2*z)*q + u i*q*(2*z) + x*(2*z)*(2*z)) +
          b4 t * (u i*(2*z)*(2*z))) =
          (u i*b2 t)*q^2 + (4*b2 t)*(z*x*q) +
          (4*u i*b3 t)*(z*q) + (4*b3 t)*(x*z*z) + (4*u i*b4 t)*z^2 := by ring
      simp only [eq, av_add, av_out, av_Q2 t ha, av_LLQ t (ha.row i) hu ha,
        av_LQ t (ha.row i) ha, av_LLL t hu (ha.row i) (ha.row i), av_L2 t (ha.row i)]
      have e1 : ∑ j, u i * u j * A i j ^ 2 = u i * ∑ j, u j * A i j * A i j := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      have e2 : U (A i) = gram A i i := by simp only [U, gram, sq]
      rw [e1, e2]
      ring
    _ = _ := by
      have he : (∑ i, u i * (∑ j, A i j * act A u j)) = B A u := by
        simp only [mul_sum]
        rw [sum_comm]
        unfold B
        refine sum_congr rfl ?_
        intro i _
        rw [sq, show act A u i * act A u i = (∑ j, A i j * u j) * act A u i by rfl, sum_mul]
        refine sum_congr rfl ?_
        intro j _
        rw [ha.symm j i]
        ring
      simp only [sum_add_distrib, ← mul_sum]
      rw [he]
      rfl

theorem rowU (A : Mat n) (i : Fin n) : U (A i) = gram A i i := by simp [U, gram, sq]

theorem rowsU (A : Mat n) : ∑ i, U (A i) = S A := rfl

theorem rowsB (A : Mat n) : ∑ i, B A (A i) = D A := by
  unfold B D act gram
  rw [sum_comm]

theorem rowsC {A : Mat n} (ha : Good A) : ∑ i, C A (A i) = H A := by
  unfold C H
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  rw [← sum_mul, sq]
  congr 1
  unfold gram
  refine sum_congr rfl ?_
  intro j _
  rw [ha.symm i j, sq]

theorem rowsI {A : Mat n} (ha : Good A) : ∑ i, I A (A i) = E A := by
  unfold I E gram
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro j _
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro k _
  rw [ha.symm i k, ha.symm j k]
  ring

theorem row3 (A : Mat n) (i : Fin n) : (∑ j, A i j ^ 2 * act A (A i) j) =
    ∑ j, A i j ^ 2 * gram A i j := by
  refine sum_congr rfl ?_
  intro j _
  unfold act gram
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem av_Q4 {A : Mat n} (ha : Good A) :
    av t (fun W => Q A W ^ 4) =
      12*b2 t^4*S A^2 + 48*b2 t^4*D A + 48*b4 t*b2 t^2*H A +
      8*b4 t^2*W4 A + 96*b3 t^2*b2 t*E A := by
  rw [show (fun W => Q A W ^ 4) = fun W => Q A W * Q A W ^ 3 from
      funext fun W => by ring, peel_Q t ha (fun W => Q A W ^ 3)]
  calc
    _ = ∑ i, ((12*b2 t^4*S A)*U (A i) + 48*b2 t^4*B A (A i) +
        (24*b4 t*b2 t^2)*C A (A i) + (24*b3 t^2*b2 t)*I A (A i) +
        (72*b3 t^2*b2 t)*(∑ j, A i j ^ 2 * gram A i j) +
        (24*b4 t*b2 t^2)*(gram A i i)^2 + (8*b4 t^2)*(∑ j, A i j^4)) := by
      refine sum_congr rfl ?_
      intro i _
      have hi := ibp3 t (flat_row i ha) (aff_Q i ha) (flat_Q i ha)
        (aff_Q i ha) (flat_Q i ha) (aff_Q i ha) (flat_Q i ha)
      have e := av_eq t (f:=fun W => y t i W * L (A i) W * (Q A W)^3)
        (g:=fun W => y t i W * L (A i) W * Q A W * Q A W * Q A W) (fun W => by ring)
      rw [e, hi]
      have eq (q z : ℝ) : z * (b2 t * (2*z*q*q + q*(2*z)*q + q*q*(2*z)) +
          b3 t * (2*z*(2*z)*q + 2*z*q*(2*z) + q*(2*z)*(2*z)) +
          b4 t * (2*z*(2*z)*(2*z))) =
          (6*b2 t) * (z^2*q^2) + (12*b3 t) * (z^3*q) + (8*b4 t)*z^4 := by ring
      simp only [eq, av_add, av_out, av_L2Q2 t (ha.row i) ha, av_L3Q t (ha.row i) ha,
        av_L4 t (ha.row i), row3, rowU]
      ring
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, rowsU, rowsB, rowsC ha, rowsI ha]
      unfold H E W4
      ring

end MOmid.Mom
end

open Finset
noncomputable section
namespace MOmid.Mom
open Polynomial

variable {n k : ℕ}

def gen (f : Obs n) : ℝ[X] :=
  ∑ W ∈ (univ : Finset (Fin n)).powerset, Polynomial.C (f W) * X ^ W.card

def mid (k : ℕ) (f : Obs n) : ℝ :=
  ∑ W ∈ (univ : Finset (Fin n)).powersetCard k, f W

theorem gen_coeff (f : Obs n) (k : ℕ) : (gen f).coeff k = mid k f := by
  unfold gen mid
  rw [finsetSum_coeff, powersetCard_eq_filter, sum_filter]
  exact sum_congr rfl fun _ _ => by simp only [coeff_C_mul_X_pow, eq_comm]

theorem gen_eval (f : Obs n) (z : ℝ) (hz : z+1 ≠ 0) :
    eval z (gen f) = (z+1)^n * av ((z-1)/(z+1)) f := by
  have hp : pp ((z-1)/(z+1)) = z/(z+1) := by unfold pp; field_simp; ring
  have hm : mm ((z-1)/(z+1)) = 1/(z+1) := by unfold mm; field_simp; ring
  unfold gen av
  rw [eval_finsetSum, mul_sum]
  refine sum_congr rfl ?_
  intro W _
  have hw : W.card ≤ n := by simpa using card_le_univ W
  rw [eval_mul, eval_C, eval_pow, eval_X, hp, hm, div_pow, div_pow, one_pow,
    div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hw]
  field_simp

def kernel (n j : ℕ) (a : ℝ) : ℝ[X] :=
    Polynomial.C (a * 4^j) * (X^j * (X+1)^(n-2*j))

theorem kernel_eval {j : ℕ} (hj : 2*j ≤ n) (a z : ℝ) (hz : z+1 ≠ 0) :
    eval z (kernel n j a) = (z+1)^n * (a * b2 ((z-1)/(z+1)) ^ j) := by
  have hb : b2 ((z-1)/(z+1)) = 4*z/(z+1)^2 := by unfold b2; field_simp; ring
  unfold kernel
  rw [eval_mul, eval_C, eval_mul, eval_pow, eval_X, eval_pow, eval_add, eval_X, eval_one,
    hb, div_pow, mul_pow, ← pow_mul]
  have hz' := pow_ne_zero (2*j) hz
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply (eq_div_iff hz').2
  calc
    _ = (z+1)^(n-2*j) * (z+1)^(2*j) * (a * (4^j*z^j)) := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hj]

def comb (n k j : ℕ) : ℝ := 4^j * ((n-2*j).choose (k-j) : ℝ)

theorem kernel_coeff {j : ℕ} (hj : j ≤ k) (a : ℝ) :
    (kernel n j a).coeff k = a * comb n k j := by
  unfold kernel comb
  rw [coeff_C_mul, coeff_X_pow_mul', if_pos hj, coeff_X_add_one_pow]
  ring

end MOmid.Mom
end
end

-- OddMixed
section
noncomputable section
namespace MOmid.Mom
open Finset
variable {n k : ℕ}

variable (t : ℝ)

/-- Extra contractions in the fourth moment away from the central slice. -/
def incident (u : Vec n) (A : Mat n) : ℝ := ∑ i, u i * U (A i)
def nested (u : Vec n) (A : Mat n) : ℝ := ∑ i, u i * incident (A i) A
def triangles (u : Vec n) (A : Mat n) : ℝ := ∑ i, u i * quad A (A i)
def parallel (u : Vec n) (A : Mat n) : ℝ := ∑ i, u i * (∑ j, A i j ^ 3)

theorem av_LQ2 {u : Vec n} (hu : ∑ i, u i = 0) {A : Mat n} (ha : Good A) :
    av t (fun W => L u W * Q A W ^ 2) = 4*b2 t*b3 t * incident u A := by
  rw [peel_L t hu (fun W => Q A W ^ 2),incident,mul_sum]
  apply sum_congr rfl
  intro i _
  have h := ibp2 t (flat_const i 1) (aff_Q i ha) (flat_Q i ha) (aff_Q i ha) (flat_Q i ha)
  rw [av_eq t (f:=fun W => y t i W * 1 * Q A W ^ 2)
    (g:=fun W => y t i W * 1 * Q A W * Q A W) (fun W => by ring),h]
  have id (q z : ℝ) : 1 * (b2 t * (2*z*q + q*(2*z)) + b3 t * (2*z * (2*z))) =
      (4*b2 t)*(z*q) + (4*b3 t)*z^2 := by ring
  simp only [id,av_add,av_out,av_LQ t (ha.row i) ha,av_L2 t (ha.row i)]
  ring

theorem av_LQ3 {u : Vec n} (hu : ∑ i, u i = 0) {A : Mat n} (ha : Good A) :
    av t (fun W => L u W * Q A W ^ 3) =
      24*b2 t^2*b3 t*(nested u A + triangles u A) + 8*b3 t*b4 t*parallel u A := by
  rw [peel_L t hu (fun W => Q A W ^ 3),nested,triangles,parallel,← sum_add_distrib,
      mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have h := ibp3 t (flat_const i 1) (aff_Q i ha) (flat_Q i ha) (aff_Q i ha)
    (flat_Q i ha) (aff_Q i ha) (flat_Q i ha)
  rw [av_eq t (f:=fun W => y t i W * 1 * Q A W ^ 3)
    (g:=fun W => y t i W * 1 * Q A W * Q A W * Q A W) (fun W => by ring),h]
  have id (q z : ℝ) : 1 * (b2 t * (2*z*q*q + q*(2*z)*q + q*q*(2*z)) +
      b3 t * (2*z*(2*z)*q + 2*z*q*(2*z) + q*(2*z)*(2*z)) + b4 t * (2*z*(2*z)*(2*z))) =
      (6*b2 t)*(z*q^2) + (12*b3 t)*(z^2*q) + (8*b4 t)*z^3 := by ring
  simp only [id,av_add,av_out,av_LQ2 t (ha.row i) ha,av_L2Q t (ha.row i) ha,av_L3 t (ha.row i)]
  ring

end MOmid.Mom
end
end

-- OddProjection
section
noncomputable section
namespace MOmid.Mom
open Finset
variable {n k : ℕ}

open Polynomial

/-- The averaged even and odd bias monomials on an arbitrary k-slice. -/
def oddComb (n k j : ℕ) := comb (n-1) (k-1) j - comb (n-1) k j
def oddK (n j : ℕ) (a : ℝ) : ℝ[X] := (X-1) * kernel (n-1) j a

theorem oddK_eval {j : ℕ} (hj : 2*j < n) (a z : ℝ) (hz : z+1 ≠ 0) :
    eval z (oddK n j a) =
      (z+1)^n * (a * ((z-1)/(z+1)) * b2 ((z-1)/(z+1)) ^ j) := by
  have add : n-1+1=n := by omega
  rw [oddK,eval_mul,eval_sub,eval_one,eval_X,kernel_eval (by omega) a z hz,
    ← add, pow_succ, add]
  field_simp

theorem oddK_coeff {j : ℕ} (hj : j < k) (a : ℝ) :
    (oddK n j a).coeff k = a * oddComb n k j := by
  unfold oddK oddComb
  rw [sub_mul,one_mul,coeff_sub, kernel_coeff (by omega)]
  have add : k-1+1=k := by omega
  conv_lhs =>
    lhs
    rw [← add,coeff_X_mul,kernel_coeff (by omega)]
  ring

/- Switching from bias to a fixed slice does not require central symmetry. -/
set_option maxHeartbeats 900000 in
theorem project_general (hn : 8 ≤ n) (hk : 4 ≤ k) (f : Obs n)
    (a b c d e g i j : ℝ)
    (p : ∀ t, av t f = a + b * b2 t + c * b2 t ^ 2 + d * b2 t ^ 3 + e * b2 t ^ 4 +
        g*t*b2 t + i*t*b2 t^2 + j*t*b2 t^3) :
    mid k f = a * comb n k 0 + b * comb n k 1 + c * comb n k 2 + d * comb n k 3 +
      e * comb n k 4 + g * oddComb n k 1 + i * oddComb n k 2 + j * oddComb n k 3 := by
  have he : gen f = kernel n 0 a + kernel n 1 b + kernel n 2 c +
      kernel n 3 d + kernel n 4 e + oddK n 1 g + oddK n 2 i + oddK n 3 j := by
    apply mul_right_cancel₀ (show (X+1 : ℝ[X]) ≠ 0 by simpa using X_add_C_ne_zero (1:ℝ))
    apply Polynomial.funext
    intro z
    by_cases hz : z+1=0
    · simp only [eval_mul, eval_add, eval_X, eval_one, hz, mul_zero]
    rw [eval_mul,eval_mul,eval_add,eval_add,eval_add,eval_add,eval_add,eval_add,eval_add,eval_add,
      gen_eval f z hz,kernel_eval (n:=n) (j:=0) (by omega) a z hz,
      kernel_eval (n:=n) (j:=1) (by omega) b z hz,kernel_eval (n:=n) (j:=2) (by omega) c z hz,
      kernel_eval (n:=n) (j:=3) (by omega) d z hz,kernel_eval (n:=n) (j:=4) (by omega) e z hz,
      oddK_eval (n:=n) (j:=1) (by omega) g z hz,oddK_eval (n:=n) (j:=2) (by omega) i z hz,
      oddK_eval (n:=n) (j:=3) (by omega) j z hz,p]
    simp only [pow_zero,pow_one,mul_one,mul_add]
  rw [← gen_coeff, he]
  simp only [coeff_add,kernel_coeff (show 0 ≤ k by omega),kernel_coeff (show 1 ≤ k by omega),
    kernel_coeff (show 2 ≤ k by omega),kernel_coeff (show 3 ≤ k by omega),
    kernel_coeff (show 4 ≤ k by omega),oddK_coeff (show 1 < k by omega),
    oddK_coeff (show 2 < k by omega),oddK_coeff (show 3 < k by omega)]

end MOmid.Mom
end
end

-- OddRaw
section
noncomputable section
namespace MOmid.Mom
open Finset
variable {n k : ℕ}

/-- Use the same polynomial for product measure and the slice. Each variable
corresponds to one complete contraction type, before division by the mass. -/
structure Moments where
  z : ℝ
  x2 : ℝ
  x3 : ℝ
  x4 : ℝ
  x22 : ℝ
  x23 : ℝ
  x24 : ℝ
  x33 : ℝ
  x34 : ℝ
  x44 : ℝ
  x222 : ℝ
  x223 : ℝ
  x224 : ℝ
  x233 : ℝ
  x2222 : ℝ

def productLaw (t : ℝ) : Moments :=
  ⟨1, b2 t, b3 t, b4 t, b2 t^2, b2 t*b3 t, b2 t*b4 t, b3 t^2,
    b3 t*b4 t, b4 t^2, b2 t^3, b2 t^2*b3 t, b2 t^2*b4 t, b2 t*b3 t^2, b2 t^4⟩

def value2 (m : Moments) (c : ℝ) (u : Vec n) (A : Mat n) : ℝ :=
  m.z*c^2 + m.x2*U u + 2*m.x22*S A

def value4 (m : Moments) (c : ℝ) (u : Vec n) (A : Mat n) : ℝ :=
  m.z*c^4 + 6*c^2*(m.x2*U u + 2*m.x22*S A) +
    4*c*(m.x3*(∑ i, u i^3) + 6*m.x22*quad A u +
      12*m.x23*incident u A + 8*m.x222*tr3 A + 4*m.x33*W3 A) +
    3*m.x22*U u^2 + m.x4*(∑ i, u i^4) +
    24*m.x23*(∑ i, u i^2 * act A u i) +
    6*(2*m.x222*S A*U u + 8*m.x222*B A u + 4*m.x24*C A u + 4*m.x33*I A u) +
    4*(24*m.x223*(nested u A+triangles u A) + 8*m.x34*parallel u A) +
    12*m.x2222*S A^2 + 48*m.x2222*D A + 48*m.x224*H A + 8*m.x44*W4 A + 96*m.x233*E A

variable (t : ℝ) {u : Vec n} {A : Mat n}

theorem biased_second (hu : ∑ i, u i = 0) (ha : Good A) (c : ℝ) :
    av t (fun W => form c u A W ^ 2) = value2 (productLaw t) c u A := by
  have he (W : Finset (Fin n)) : form c u A W ^ 2 =
      c^2 + (2*c)*(L u W + Q A W) + L u W^2 + 2*(L u W * Q A W) + Q A W^2 := by
    rw [show form c u A W = c + L u W + Q A W from rfl]
    ring
  simp only [he,av_add,av_out,av_const,av_L t hu,av_Q t ha,
    av_L2 t hu,av_LQ t hu ha,av_Q2 t ha,value2,productLaw]
  ring

set_option maxHeartbeats 1000000 in
theorem biased_fourth (hu : ∑ i, u i = 0) (ha : Good A) (c : ℝ) :
    av t (fun W => form c u A W ^ 4) = value4 (productLaw t) c u A := by
  have he (W : Finset (Fin n)) : form c u A W ^ 4 =
      c^4 + (4*c^3)*(L u W + Q A W) +
      (6*c^2)*(L u W^2 + 2*(L u W * Q A W) + Q A W^2) +
      (4*c)*(L u W^3 + 3*(L u W^2*Q A W) + 3*(L u W*Q A W^2) + Q A W^3) +
      L u W^4 + 4*(L u W^3 * Q A W) + 6*(L u W^2 * Q A W^2) +
      4*(L u W * Q A W^3) + Q A W^4 := by
    rw [show form c u A W = c + L u W + Q A W from rfl]
    ring
  simp only [he,av_add,av_out,av_const,av_L t hu,av_Q t ha,av_L2 t hu,av_LQ t hu ha,
    av_Q2 t ha,av_L3 t hu,av_L2Q t hu ha,av_LQ2 t hu ha,av_Q3 t ha,av_L4 t hu,
    av_L3Q t hu ha,av_L2Q2 t hu ha,av_LQ3 t hu ha,av_Q4 t ha,value4,productLaw]
  ring

end MOmid.Mom
end
end

-- OddTransfer
section
noncomputable section
namespace MOmid.Mom
open Finset
variable {n k : ℕ}

/-- A change of basis in the degree-eight bias polynomials. The eight inputs
record 1, P, P², P³, P⁴, tP, tP², tP³ with P = 1 - t². -/
def law (a b c d e f g j : ℝ) : Moments :=
  ⟨a,b,-2*f,4*b-6*c,c,-2*g,4*c-6*d,4*c-4*d,-8*g+12*j,16*c-48*d+36*e,
    d,-2*j,4*d-6*e,4*d-4*e,e⟩

def sliceLaw (n k : ℕ) : Moments :=
  law (comb n k 0) (comb n k 1) (comb n k 2) (comb n k 3) (comb n k 4)
    (oddComb n k 1) (oddComb n k 2) (oddComb n k 3)

theorem productLaw_eq (t : ℝ) :
    productLaw t = law 1 (b2 t) (b2 t^2) (b2 t^3) (b2 t^4) (t*b2 t)
      (t*b2 t^2) (t*b2 t^3) := by
  unfold productLaw law b4 b3 b2
  congr 1 <;> ring

abbrev Functional := ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ

def expand (L : Functional) (a b c d e f g j : ℝ) : ℝ :=
  L 1 0 0 0 0 0 0 0 * a + L 0 1 0 0 0 0 0 0 * b + L 0 0 1 0 0 0 0 0 * c +
    L 0 0 0 1 0 0 0 0 * d + L 0 0 0 0 1 0 0 0 * e +
    L 0 0 0 0 0 1 0 0 * f + L 0 0 0 0 0 0 1 0 * g + L 0 0 0 0 0 0 0 1 * j

lemma transfer_moments (hn : 8 ≤ n) (hk : 4 ≤ k) (f : Obs n) (L : Moments → ℝ)
    (he : ∀ t, av t f = L (productLaw t))
    (linear : ∀ a b c d e i j l, L (law a b c d e i j l) =
      expand (fun a b c d e i j l => L (law a b c d e i j l)) a b c d e i j l) :
    mid k f = L (sliceLaw n k) := by
  rw [sliceLaw,linear]
  apply project_general hn hk
  intro t
  rw [he,productLaw_eq,linear]
  unfold expand
  ring

variable {u : Vec n} {A : Mat n}

theorem slice_second (hn : 8 ≤ n) (hk : 4 ≤ k) (hu : ∑ i, u i = 0) (ha : Good A) (c : ℝ) :
    mid k (fun W => form c u A W ^ 2) = value2 (sliceLaw n k) c u A := by
  apply transfer_moments hn hk _ (fun m => value2 m c u A) (fun t => biased_second t hu ha c)
  intro a b c d e i j l
  simp only [expand,value2,law]
  ring

set_option maxHeartbeats 2600000 in
theorem slice_fourth (hn : 8 ≤ n) (hk : 4 ≤ k) (hu : ∑ i, u i = 0) (ha : Good A) (c : ℝ) :
    mid k (fun W => form c u A W ^ 4) = value4 (sliceLaw n k) c u A := by
  apply transfer_moments hn hk _ (fun m => value4 m c u A) (fun t => biased_fourth t hu ha c)
  intro a b c d e i j l
  simp only [expand,value4,law,zero_mul,mul_zero,sub_zero,add_zero,zero_add,mul_one,one_mul]
  ring

end MOmid.Mom
end
end

-- SpinScalars
section
noncomputable section
namespace MOmid.Mom
open Finset
variable {n k : ℕ}

lemma diagonal_pair (B : Mat n) (i : Fin n) : gram B i i = U (B i) := by
  simp only [gram,U,sq]

lemma joint_sum (u : Vec n) (B : Mat n) :
    (∑ i, ∑ j, u i * B i j * (gram B j j + gram B i j)) =
      nested u B + triangles u B := by
  unfold nested incident triangles quad
  simp only [mul_add,sum_add_distrib,mul_sum]
  congr 1
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [diagonal_pair]; ring
  · apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [gram,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

lemma entry_sum (u : Vec n) (B : Mat n) :
    (∑ i, ∑ j, u i * B i j ^ 3) = parallel u B := by
  simp only [parallel,mul_sum]

lemma twice_sum (u : Vec n) (B : Mat n) :
    (∑ i, u i * gram B i i) = incident u B := by
  simp only [incident,diagonal_pair]

lemma comb_diff (n k j : ℕ) :
    4^j*(((n-1-2*j).choose (k-1-j):ℝ)-(n-1-2*j).choose (k-j)) =
    oddComb n k j := by rw [mul_sub]; rfl

set_option maxHeartbeats 1400000 in
lemma contractions (n k : ℕ) (c : ℝ) (u : Vec n) (B : Mat n) :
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
  f=value2 (sliceLaw n k) c u B ∧ h=value4 (sliceLaw n k) c u B := by
  dsimp only
  refine ⟨rfl,?_⟩
  rw [value4,← joint_sum u B,← entry_sum u B,← twice_sum u B]
  simp only [comb_diff,sliceLaw,law]
  unfold comb tr3 W3 W4 U S H D E C I MOmid.B act quad gram
  ring

end MOmid.Mom
end
end

-- SpinCoordinates
section
noncomputable section
namespace MOmid.Lift
open Finset OMA.S_mo_506044
open scoped Classical

abbrev Edge (n : ℕ) := Finset (Fin n)
abbrev Space (n : ℕ) := Edge n → ℝ
abbrev CardEdge (n : ℕ) := {e : Edge n // e.card = 2}

variable {n k : ℕ}

def LinEval (g : Space n → ℝ) : Prop :=
  ∃ B : CardEdge n → ℝ, ∀ w, g w = ∑ e, B e * w e.val

/-- Double-count an unordered pair by its two possible first vertices. -/
lemma ordered_pairs (W : Finset (Fin n)) (B : Mat n) (w : Finset (Fin n) → ℝ)
    (hd : ∀ i, B i i = 0) (he : ∀ i j, i ≠ j → B i j = w {i,j}) :
    ∑ i ∈ W, ∑ j ∈ W, B i j = 2 * ∑ e ∈ W.powersetCard 2, w e := by
  classical
  induction W using Finset.induction_on with
  | empty =>
      have h : powersetCard 2 (∅ : Finset (Fin n)) = ∅ := by simp
      rw [h]; simp
  | @insert x W hx ih =>
      have hdis : Disjoint (W.powersetCard 2) ((W.powersetCard 1).image (insert x)) := by
        rw [disjoint_left]
        intro e he' him
        obtain ⟨e', _, rfl⟩ := mem_image.mp him
        exact hx ((mem_powersetCard.mp he').1 (mem_insert_self _ _))
      have hinj : Set.InjOn (insert x) (↑(W.powersetCard 1) : Set (Finset (Fin n))) := by
        intro e he' f hf' h
        have he0 : x ∉ e := fun h' => hx ((mem_powersetCard.mp he').1 h')
        have hf0 : x ∉ f := fun h' => hx ((mem_powersetCard.mp hf').1 h')
        simpa [he0,hf0] using congrArg (fun s : Finset (Fin n) => s.erase x) h
      have row : ∑ j ∈ W, B x j = ∑ j ∈ W, w {x,j} := by
        refine sum_congr rfl fun j hj => he x j ?_
        exact fun e => hx (e.symm ▸ hj)
      have col : ∑ i ∈ W, B i x = ∑ i ∈ W, w {x,i} := by
        refine sum_congr rfl fun i hi => ?_
        rw [he i x (by rintro rfl; contradiction), pair_comm]
      rw [powersetCard_succ_insert hx 1, sum_union hdis, sum_image hinj, powersetCard_one, sum_map]
      simp only [Function.Embedding.coeFn_mk, sum_insert hx, hd, zero_add, sum_add_distrib]
      rw [row, col, ih]
      ring

lemma bit_mul (W : Finset (Fin n)) (u : Vec n) :
    (∑ i, u i * bit W i) = 2 * ∑ i ∈ W, u i - ∑ i, u i := by
  calc
    _ = ∑ i, (2 * (if i ∈ W then u i else 0) - u i) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ W
      · simp [bit,hi]; ring
      · simp [bit,hi]
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, sum_ite_mem, univ_inter]

lemma bit_two (W : Finset (Fin n)) (A : Mat n) (ha : Good A) :
    quad A (bit W) = 4 * ∑ i ∈ W, ∑ j ∈ W, A i j := by
  unfold quad
  calc
    _ = ∑ i, (2 * ∑ j ∈ W, A i j) * bit W i := by
      refine sum_congr rfl fun i _ => ?_
      rw [← sub_zero (2 * ∑ j ∈ W, A i j), ← ha.row i, ← bit_mul W (A i), sum_mul]
      refine sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by
      rw [bit_mul W (fun i => 2 * ∑ j ∈ W, A i j), ← mul_sum, ← mul_sum,
          sum_comm (s := univ) (t := W)]
      have h (j : Fin n) : ∑ i, A i j = 0 := by
        rw [← ha.row j]
        exact sum_congr rfl fun i _ => ha.symm i j
      simp only [h, sum_const_zero, mul_zero, sub_zero]
      ring

def edgeModel (A : Mat n) (t : Vec n) : Mat n :=
  fun i j => if i=j then 0 else 8 * A i j + t i + t j

lemma model_sum (W : Finset (Fin n)) (A : Mat n) (ha : Good A) (t : Vec n) :
    ∑ i ∈ W, ∑ j ∈ W, edgeModel A t i j =
      8 * (∑ i ∈ W, ∑ j ∈ W, A i j) + 2 * ((W.card:ℝ)-1) * (∑ i ∈ W, t i) := by
  have e : ∀ i j, edgeModel A t i j =
      (8 * A i j + t i + t j) - (if i = j then 2 * t i else 0) := by
    intro i j
    by_cases h : i=j
    · subst j; simp [edgeModel,ha.diag]; ring
    · simp [edgeModel,h]
  have g (i : Fin n) (hi : i ∈ W) :
      ∑ j ∈ W, edgeModel A t i j =
      8 * (∑ j ∈ W, A i j) + (W.card:ℝ) * t i + (∑ j ∈ W, t j) - 2*t i := by
    simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    rw [sum_ite_eq W i (fun _ => 2*t i), if_pos hi]
  rw [sum_congr rfl g]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  ring


/-- A row-zero pair kernel plus a vertex potential gives a function on the slice. -/
lemma representation (hk : 0 < k) (w : Finset (Fin n) → ℝ) (c : ℝ)
    (u t : Vec n) (A : Mat n) (ha : Good A) (hu : ∑ i, u i = 0)
    (hu' : ∀ i, 2 * u i = ((k:ℝ)-1) * t i - c / k)
    (he : ∀ i j, i ≠ j → w {i,j} = 8 * A i j + t i + t j)
    (W : Finset (Fin n)) (hw : W.card = k) :
    ∑ e ∈ W.powersetCard 2, w e = form c u A W := by
  have hpair := ordered_pairs W (edgeModel A t) w (by intro i; simp [edgeModel])
    (by intro i j hij; simp [edgeModel, hij, he i j hij])
  rw [model_sum W A ha t, hw] at hpair
  have hk' : (k:ℝ) ≠ 0 := by positivity
  have hlin := Finset.sum_congr (s₁ := W) rfl (fun i _ => hu' i)
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, sum_const, hw, nsmul_eq_mul,
      mul_div_cancel₀ _ hk'] at hlin
  unfold form lin
  rw [bit_mul, hu, bit_two W A ha]
  linarith

lemma lin_scalar {u : Space n → ℝ} (hu : LinEval u) (c : ℝ) :
    LinEval (fun w => c * u w) := by
  obtain ⟨B,hB⟩ := hu
  exact ⟨fun e => c*B e,fun w => by simp only [hB,mul_sum,mul_assoc]⟩

lemma lin_divide {u : Space n → ℝ} (hu : LinEval u) (c : ℝ) :
    LinEval (fun w => u w / c) := by
  simpa only [div_eq_mul_inv,mul_comm] using lin_scalar hu c⁻¹

lemma lin_subtract {u v : Space n → ℝ} (hu : LinEval u) (hv : LinEval v) :
    LinEval (fun w => u w - v w) := by
  obtain ⟨A,hA⟩ := hu
  obtain ⟨B,hB⟩ := hv
  exact ⟨fun e => A e - B e,fun w => by simp only [hA,hB,sum_sub_distrib,sub_mul]⟩

lemma lin_sum (u : Fin n → Space n → ℝ) (hu : ∀ i, LinEval (u i)) :
    LinEval (fun w => ∑ i, u i w) := by
  unfold LinEval at hu
  choose B hB using hu
  refine ⟨fun e => ∑ i, B i e,fun w => ?_⟩
  simp only [hB,sum_mul]
  exact sum_comm

lemma lin_zero : LinEval (n:=n) (fun _ => 0) := ⟨fun _ => 0,by simp⟩

def pair (w : Space n) (i j : Fin n) : ℝ := if i=j then 0 else w {i,j}
def row (w : Space n) (i : Fin n) : ℝ := ∑ j, pair w i j
def avg (w : Space n) : ℝ := (∑ i,row w i) / (2*(n:ℝ)-2)
def t (w : Space n) (i : Fin n) : ℝ := (row w i - avg w)/((n:ℝ)-2)
def center (w : Space n) (i j : Fin n) : ℝ :=
  if i=j then 0 else (pair w i j - t w i - t w j) / 8
def c (k : ℕ) (w : Space n) := ((k:ℝ)*((k:ℝ)-1))*avg w / (n:ℝ)
def linear (k : ℕ) (w : Space n) (i : Fin n) := (((k:ℝ)-1)*t w i - c k w/k)/2

lemma pair_lin (i j : Fin n) : LinEval (fun w : Space n => pair w i j) := by
  by_cases h : i=j
  · simp only [pair,if_pos h]
    exact lin_zero
  let e : CardEdge n := ⟨{i,j},card_eq_two.mpr ⟨i,j,h,rfl⟩⟩
  refine ⟨fun f => if f=e then 1 else 0, fun w => ?_⟩
  simp [pair,h,ite_mul,e]

lemma row_lin (i : Fin n) : LinEval (fun w : Space n => row w i) :=
  lin_sum (fun j w => pair w i j) (pair_lin i)

lemma avg_lin : LinEval (avg (n:=n)) :=
  lin_divide (lin_sum (fun i w => row w i) row_lin) _

lemma t_lin (i : Fin n) : LinEval (fun w : Space n => t w i) :=
  lin_divide (lin_subtract (row_lin i) avg_lin) _

lemma center_lin (i j : Fin n) :
    LinEval (fun w : Space n => center w i j) := by
  by_cases h : i=j
  · simp only [center,if_pos h]
    exact lin_zero
  simp only [center,if_neg h]
  exact lin_divide (lin_subtract (lin_subtract (pair_lin i j) (t_lin i)) (t_lin j)) _

lemma c_lin (k : ℕ) : LinEval (n:=n) (c k) :=
  lin_divide (lin_scalar avg_lin _) _

lemma linear_lin (k : ℕ) (i : Fin n) : LinEval (fun w : Space n => linear k w i) :=
  lin_divide (lin_subtract (lin_scalar (t_lin i) _) (lin_divide (c_lin k) _)) _

lemma avg_eq (hn : 3 ≤ n) (w : Space n) :
    ∑ i, row w i = avg w * (2*(n:ℝ)-2) := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  exact (div_mul_cancel₀ _ (by linarith : 2*(n:ℝ)-2 ≠ 0)).symm

lemma t_sum (hn : 3 ≤ n) (w : Space n) : (∑ i,t w i) = avg w := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  unfold t
  rw [← sum_div,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    avg_eq hn,div_eq_iff (by linarith : (n:ℝ)-2 ≠ 0)]
  ring

lemma row_eq (hn : 3 ≤ n) (w : Space n) (i : Fin n) :
    row w i = ((n:ℝ)-2)*t w i + avg w := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  rw [t,mul_div_cancel₀ _ (by linarith : (n:ℝ)-2 ≠ 0),sub_add_cancel]

lemma pair_sym (w : Space n) (i j : Fin n) : pair w i j = pair w j i := by
  by_cases hi : i=j
  · rw [hi]
  simp [pair,hi,Ne.symm hi,pair_comm i j]

lemma center_at (w : Space n) (i j : Fin n) :
    center w i j = (pair w i j - t w i - t w j + if i=j then 2*t w i else 0) / 8 := by
  by_cases h : i=j
  · subst j; simp [center,pair]; ring
  simp [center,h]

lemma good_center (hn : 3 ≤ n) (w : Space n) : Good (center w) := by
  refine ⟨fun i j => ?_,fun i => ?_,fun i => ?_⟩
  · by_cases eq : i=j
    · rw [eq]
    rw [center,center,if_neg eq,if_neg (Ne.symm eq),pair_sym w i j]
    ring
  · simp [center]
  · simp_rw [center_at]
    rw [← sum_div,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← row,row_eq hn,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,t_sum hn,
      sum_ite_eq univ i (fun _ => 2*t w i),if_pos (mem_univ i)]
    ring

lemma center_eq (w : Space n) {i j : Fin n} (hi : i ≠ j) :
    w {i,j} = 8 * center w i j + t w i + t w j := by
  rw [center,if_neg hi,pair,if_neg hi]
  ring

lemma lin_zero_sum (hn : 3 ≤ n) (hk : 1 ≤ k) (w : Space n) :
    ∑ i, linear k w i = 0 := by
  have hN : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  unfold linear
  rw [← sum_div,sum_sub_distrib,← mul_sum,t_sum hn,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,c]
  field_simp
  <;> ring

theorem equality (hn : 3 ≤ n) (hk : 1 ≤ k) (w : Space n)
    (W : Finset (Fin n)) (hw : W.card = k) :
    ∑ e ∈ W.powersetCard 2, w e =
      MOmid.form (c k w) (linear k w) (center w) W := by
  apply representation hk w (c k w) (linear k w) (t w) (center w)
    (good_center hn w) (lin_zero_sum hn hk w) _ (fun _ _ hj => center_eq w hj) W hw
  intro i
  rw [linear]
  ring

def multiplier (n : ℕ) (a b : Edge n) : ℝ :=
  if a=b then 2*((n-2).descFactorial 2:ℝ) else if Disjoint a b then 4 else -2*((n-3:ℕ):ℝ)

lemma via_pairs (g : Edge n → ℝ) :
    (∑ x ∈ (univ : Edge n).powersetCard 2, g x) = ∑ x : CardEdge n, g x.val := by
  exact Finset.sum_subtype _ (p:=fun a : Edge n => a.card=2) (by simp) _


def den (w : Space n) : ℝ :=
  ∑ e ∈ (univ : Edge n).powersetCard 2, ∑ f ∈ (univ : Edge n).powersetCard 2, multiplier n e f * w e * w f

lemma total_eq (hn : 3 ≤ n) (w : Space n) :
    (∑ e ∈ (univ : Edge n).powersetCard 2,w e) = ((n:ℝ)-1)*avg w := by
  have q := ordered_pairs (univ : Edge n) (pair w) w
    (by intro i; simp [pair]) (by intro i j h; simp [pair,h])
  change (∑ i,row w i) = 2*_ at q
  rw [avg_eq hn] at q
  linarith only [q]

lemma row_eq_pairs (w : Space n) (i : Fin n) :
    (∑ e ∈ (univ : Edge n).powersetCard 2, if i ∈ e then w e else 0) = row w i := by
  let B : Mat n := fun a b =>
    (if i=a then pair w a b else 0) + if i=b then pair w b a else 0
  have h := ordered_pairs (univ : Edge n) B (fun e => if i ∈ e then w e else 0)
    (by intro x; simp [B,pair]) (by
      intro a b ab
      by_cases x : i = a <;> by_cases y : i = b
      · exact False.elim (ab (x.symm.trans y))
      all_goals simp only [B,pair,mem_insert,mem_singleton,if_neg ab,if_neg (Ne.symm ab)]
      all_goals simp [x,y,pair_comm b a,ab,Ne.symm ab])
  have z : ∑ a,∑ b,B a b = row w i + row w i := by
    unfold B row
    simp only [sum_add_distrib,← ite_sum_zero, sum_ite_eq,mem_univ,if_true]
  rw [z] at h
  linarith only [h]

lemma entry_expanded (hn : 4 ≤ n) (i j : Fin n) (h : i ≠ j)
    (e : Edge n) (he : e.card=2) :
    multiplier n {i,j} e =
      (if {i,j}=e then 2*((n:ℝ)-1)*(n-2) else 0) -
      2*((n:ℝ)-1)*((if i ∈ e then (1:ℝ) else 0) + if j ∈ e then 1 else 0) + 4 := by
  have hd : Disjoint ({i,j} : Edge n) e ↔ i ∉ e ∧ j ∉ e := by
    rw [disjoint_insert_left,disjoint_singleton_left]
  have heq : ({i,j} : Edge n) = e ↔ i ∈ e ∧ j ∈ e := by
    refine ⟨fun t => by rw [← t]; simp,fun p => ?_⟩
    exact eq_of_subset_of_card_le (insert_subset p.1 (singleton_subset_iff.mpr p.2))
      (by rw [he,card_eq_two.mpr ⟨i,j,h,rfl⟩])
  have ff : ((n-2).descFactorial 2:ℝ) = ((n:ℝ)-3)*(n-2) := by
    change ((n-2).descFactorial (1+1):ℝ) = _
    rw [Nat.descFactorial_succ,Nat.descFactorial_one,Nat.cast_mul,
      show n-2-1=n-3 by omega,Nat.cast_sub (by omega : 3≤n),Nat.cast_sub (by omega : 2≤n)]
    norm_num
  rw [multiplier,ff,Nat.cast_sub (by omega : 3 ≤ n)]
  by_cases hi : i ∈ e <;> by_cases hj : j ∈ e <;>
    simp [hd,heq,hi,hj] <;> ring

def applyD (w : Space n) (e : Edge n) : ℝ :=
  ∑ f ∈ (univ : Edge n).powersetCard 2, multiplier n e f * w f

lemma project (hn : 4 ≤ n) (w : Space n) (i j : Fin n) (h : i ≠ j) :
    applyD w {i,j} = 16*((n:ℝ)-1)*(n-2)*center w i j := by
  have step (e) (he : e ∈ (univ : Edge n).powersetCard 2) :
      multiplier n {i,j} e * w e =
        (if {i,j}=e then 2*((n:ℝ)-1)*(n-2)*w e else 0) -
        2*((n:ℝ)-1)*((if i ∈ e then w e else 0)+(if j ∈ e then w e else 0)) +
        4*w e := by
    rw [entry_expanded hn i j h e (mem_powersetCard.mp he).2]
    simp only [add_mul,sub_mul,mul_assoc,ite_mul,zero_mul,one_mul]
  have here : ({i,j} : Edge n) ∈ (univ : Edge n).powersetCard 2 :=
    mem_powersetCard.mpr ⟨subset_univ _,card_eq_two.mpr ⟨i,j,h,rfl⟩⟩
  have hn' : 3 ≤ n := by omega
  rw [applyD,sum_congr rfl step,sum_add_distrib,sum_sub_distrib,
    sum_ite_eq,if_pos here,← mul_sum,sum_add_distrib,row_eq_pairs,row_eq_pairs,
    ← mul_sum,total_eq hn',row_eq hn',row_eq hn',center,if_neg h,pair,if_neg h]
  ring

def sumB (w : Space n) := ∑ i,∑ j,(center w i j)^2

lemma ortho (hn : 4 ≤ n) (w : Space n) :
    ∑ i,∑ j,center w i j * pair w i j = 8 * sumB w := by
  have step (i j : Fin n) :
      center w i j * pair w i j =
        8 * (center w i j)^2 + center w i j*t w i + center w i j*t w j := by
    by_cases h : i=j
    · rw [h]; simp [center]
    · rw [pair,if_neg h,center_eq w h];ring
  obtain ⟨hs,_,hz⟩ := good_center (by omega) w
  have l : ∑ i,∑ j, center w i j*t w i = 0 := by
    simp only [← sum_mul,hz,zero_mul,sum_const_zero]
  have r : ∑ i,∑ j, center w i j*t w j = 0 := by
    rw [sum_comm]
    convert l using 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]
  simp only [step,sum_add_distrib,l,r,add_zero,← mul_sum,sumB]

lemma den_as_sum (w : Space n) :
    den w = ∑ e ∈ (univ : Edge n).powersetCard 2, applyD w e * w e := by
  simp only [den,applyD,sum_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem den_formula (hn : 4 ≤ n) (w : Space n) :
    den w = 64*((n:ℝ)-1)*(n-2)*sumB w := by
  let a := 16*((n:ℝ)-1)*(n-2)
  have h := ordered_pairs (univ : Edge n)
    (fun i j => a * (center w i j * pair w i j))
    (fun e => applyD w e * w e) (by intro i; simp [center])
    (by intro i j hj; rw [project hn w i j hj,pair,if_neg hj]; unfold a; ring)
  simp only [← mul_sum,ortho hn w,← den_as_sum] at h
  unfold a at h
  linarith only [h]


lemma equals_moment (hn : 3 ≤ n) (hk : 1 ≤ k) (w : Space n) (j : ℕ) :
    Mom.mid k (fun W => form (c k w) (linear k w) (center w) W ^ j) = moment k j w := by
  unfold Mom.mid moment
  apply sum_congr rfl
  intro W hW
  rw [equality hn hk w W (mem_powersetCard.mp hW).2]

end MOmid.Lift
end
end

-- SpinEnd
section
open Finset OMA.S_mo_506044 MOmid MOmid.Mom MOmid.Lift
open scoped Classical

set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_mo_506044_R4_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n k hk hn
  refine ⟨c k, linear k, center, c_lin k, linear_lin k, center_lin, ?_⟩
  intro w
  have h3 : 3 ≤ n := by omega
  have h8 : 8 ≤ n := by omega
  have z := lin_zero_sum h3 (show 1 ≤ k by omega) w
  have g := good_center h3 w
  refine ⟨z, g.row, g.symm, g.diag, ?_, ?_, ?_⟩
  · exact ((contractions n k (c k w) (linear k w) (center w)).1.trans
      (slice_second h8 hk z g (c k w)).symm).trans (equals_moment h3 (by omega) w 2)
  · exact ((contractions n k (c k w) (linear k w) (center w)).2.trans
      (slice_fourth h8 hk z g (c k w)).symm).trans (equals_moment h3 (by omega) w 4)
  · have h := den_formula (by omega) w
    simp only [den, via_pairs] at h
    exact h
end
