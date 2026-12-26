import OMAReductions.R_mo_506044_R4_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-!
# McKay's fourth moment problem, the lower chart

https://mathoverflow.net/questions/506044, by Brendan McKay.
Statement by @SantaDemolisher, R4 by @samuelmichelich, R4.H1.R1 by
@a458312 and later steps on this branch by @JinhyeokYun.

The optimizer on this chart is the maximum of a single edge and the triangle.
We match 23 coefficients and enforce stationarity before checking
positive semidefiniteness. Polynomial interpolation bounds the error of
the rectangular linear solves. Integer Taylor bounds certify the entire
parameter rectangle, not just its corners. The coefficients in the
final cells are proposals. Each test is checked by the kernel.
-/

-- TieObjects
section
noncomputable section
namespace MOtie
def classIndex : ℕ → ℕ → ℕ → ℕ
  | 0,0,0 => 0
  | 0,0,1 => 1
  | 0,0,2 => 2
  | 0,1,1 => 3
  | 0,1,2 => 4
  | 0,2,2 => 5
  | 1,0,0 => 6
  | 1,0,1 => 7
  | 1,0,2 => 8
  | 1,0,3 => 9
  | 1,1,1 => 10
  | 1,1,2 => 11
  | 1,1,3 => 12
  | 1,2,2 => 13
  | 1,2,3 => 14
  | 1,3,3 => 15
  | 2,0,0 => 16
  | 2,0,1 => 17
  | 2,0,2 => 18
  | 2,0,3 => 18
  | 2,0,4 => 19
  | 2,0,5 => 20
  | 2,1,1 => 21
  | 2,1,2 => 22
  | 2,1,3 => 22
  | 2,1,4 => 23
  | 2,1,5 => 24
  | 2,2,2 => 25
  | 2,2,3 => 26
  | 2,2,4 => 27
  | 2,2,5 => 28
  | 2,3,3 => 25
  | 2,3,4 => 27
  | 2,3,5 => 28
  | 2,4,4 => 29
  | 2,4,5 => 30
  | 2,5,5 => 31
  | 3,0,0 => 32
  | 3,0,1 => 33
  | 3,0,2 => 33
  | 3,0,3 => 34
  | 3,0,4 => 35
  | 3,0,5 => 35
  | 3,1,1 => 32
  | 3,1,2 => 33
  | 3,1,3 => 35
  | 3,1,4 => 34
  | 3,1,5 => 35
  | 3,2,2 => 32
  | 3,2,3 => 35
  | 3,2,4 => 35
  | 3,2,5 => 34
  | 3,3,3 => 36
  | 3,3,4 => 37
  | 3,3,5 => 37
  | 3,4,4 => 36
  | 3,4,5 => 37
  | 3,5,5 => 36
  | 4,0,0 => 38
  | 4,0,1 => 39
  | 4,0,2 => 39
  | 4,1,1 => 38
  | 4,1,2 => 39
  | 4,2,2 => 38
  | _,_,_ => 40
def stamp (x : Fin 40 → ℝ) (r : ℕ) (i j : Fin 6) : ℝ :=
  let c := classIndex r (min i.val j.val) (max i.val j.val)
  if h : c < 40 then x ⟨c,h⟩ else 0
lemma stamp_symm (x : Fin 40 → ℝ) (r : ℕ) (i j : Fin 6) :
    stamp x r i j = stamp x r j i := by
  simp only [stamp,min_comm i.val j.val,max_comm i.val j.val]
def orderTwo (x : Fin 40 → ℝ) : Prop :=
  ∀ i : Fin 40, i.val < 16 ∨ 32 ≤ i.val → x i = 0
def act (x : Fin 40 → ℝ) (r : ℕ) (y : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  ∑ j : Fin 6, stamp x r i j * y j
def termD (r : ℕ) (γ : ℝ) (y : Fin 6 → ℝ) (J : Fin 3 → Fin 6 → ℝ)
    (x : Fin 40 → ℝ) (k : Fin 3) : ℝ :=
  2*γ*(∑ i : Fin 6, J k i * act x r y i)
def twoLinear (γ : ℝ) (J : Fin 3 → Fin 6 → ℝ)
    (v : Fin 6 → ℝ) (k : Fin 3) : ℝ :=
  2*γ*(∑ i : Fin 6, J k i * v i)
def twoSystem (γ : ℝ) (z : Fin 6 → ℝ) (J : Fin 3 → Fin 6 → ℝ)
    (v : Fin 6 → ℝ) : Fin 6 → ℝ :=
  fun k => if h : k.val < 3 then twoLinear γ J v ⟨k.val,h⟩
    else if k.val = 3 then ∑ i : Fin 6, z i * v i
    else if k.val = 4 then v 2 - v 3 else v 1
end MOtie
end
end

-- MkBase
section
open Finset
noncomputable section
namespace MOthree.Mark
variable {r n : ℕ}
abbrev Slot (r n : ℕ) := Fin r → Fin n
def separated (s t : Slot r n) : Prop :=
  ∀ i j, i ≠ j → Disjoint ({s i,t i} : Finset (Fin n)) {s j,t j}
def equalSlots (s t : Slot r n) := univ.filter (fun i => s i=t i)
end MOthree.Mark
end
end

-- MkGram
section
open Finset
noncomputable section
namespace MOthree.Mark
variable {r n : ℕ}
open scoped Classical
abbrev Edge (n : ℕ) := Finset (Fin n)
abbrev Vec := Fin 26 → ℝ
abbrev Block := Fin 6 → Fin 6 → ℝ
def Positive (B : Block) : Prop :=
  ∀ x : Fin 6 → ℝ, 0 ≤ ∑ i, ∑ j, B i j * x i * x j
def slots (r : ℕ) (E : Edge n) : Finset (Slot r n) :=
  univ.filter (fun s => Function.Injective s ∧ ∀ i, s i ∈ E)
lemma slots_mem {E : Edge n} {s : Slot r n} :
    s ∈ slots r E ↔ Function.Injective s ∧ ∀ i, s i ∈ E := by simp [slots]
def masks (A : Edge n) (s : Slot r n) := ∑ i, if s i ∈ A then 2^i.val else 0
def index (r d a b : ℕ) : Fin 6 :=
  match r,d,min a b,max a b with
  | 0,2,_,_ => 0 | 0,3,_,_ => 1 | 0,_,_,_ => 2
  | 1,2,_,_ => 0 | 1,3,0,_ => 1 | 1,3,_,_ => 2 | 1,_,_,_ => 3
  | 2,2,_,_ => 0 | 2,3,1,2 => 1 | 2,3,1,_ => 2 | 2,3,_,_ => 3
  | 2,_,0,_ => 4 | 2,_,_,_ => 5
  | 3,3,3,5 => 0 | 3,3,3,_ => 1 | 3,3,_,_ => 2
  | 3,_,1,_ => 3 | 3,_,2,_ => 4 | 3,_,_,_ => 5
  | _,_,3,_ => 0 | _,_,5,_ => 1 | _,_,_,_ => 2
def role (A B : Edge n) (s : Slot r n) : Fin 6 :=
  index r (A ∪ B).card (masks A s) (masks B s)
lemma role_comm (A B : Edge n) (s : Slot r n) : role A B s = role B A s := by
  unfold role index
  rw [union_comm A B,min_comm (masks A s),max_comm (masks A s)]
end MOthree.Mark
end
end

-- MkInj
section
open Finset
noncomputable section
namespace MOthree.Mark
variable {r n : ℕ}
open scoped Classical
variable {m : ℕ}
lemma role_inj (f : Fin m ↪ Fin n) (A B : Edge m) (s : Slot r m) :
    role (A.map f) (B.map f) (f ∘ s) = role A B s := by
  simp [role, masks,← map_union]
lemma slots_inj (r : ℕ) (f : Fin m ↪ Fin n) (A : Edge m) :
    slots r (A.map f) = (slots r A).image (fun s => f ∘ s) := by
  ext t
  constructor
  · intro h
    obtain ⟨hi,hA⟩ := slots_mem.mp h
    have hE (i : Fin r) : ∃ v ∈ A, f v = t i := mem_map.mp (hA i)
    choose s hs he using hE
    have hij : Function.Injective s := by
      intro i j eq
      exact hi (by rw [← he i,← he j,eq])
    exact mem_image.mpr ⟨s,slots_mem.mpr ⟨hij,hs⟩,funext he⟩
  · intro h
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    obtain ⟨hi,hA⟩ := slots_mem.mp hs
    exact slots_mem.mpr ⟨f.injective.comp hi,fun i => mem_map.mpr ⟨s i,hA i,rfl⟩⟩
end MOthree.Mark
end
end

-- TieDefs
section
noncomputable section
namespace MOtie
def score (p h A B C : ℝ) (i : ℕ) : ℝ :=
  (i.choose 2 : ℝ)*A + i*(p+h)*B + (p+h)*(p+2*h)*C
def profile {n : ℕ} (S : Finset (Fin n)) (h A B C : ℝ) (e : Finset (Fin n)) : ℝ :=
  if e ⊆ S then A+2*h*B+2*h^2*C
  else if Disjoint e S then 2*h^2*C else h*B+2*h^2*C
def triMoment (p h A B C : ℝ) (q : ℕ) : ℝ :=
  let F := score p h A B C
  (1-p)*(1-p-h)*(1-p-2*h)/((p+h)*(p+2*h))*(F 0)^q +
    3*(1-p)*(1-p-h)/(p+h)*(F 1)^q + 3*(1-p)*(F 2)^q + p*(F 3)^q
end MOtie
end
end

-- TieLaw
section
noncomputable section
namespace MOtie
open Finset
def qLaw (p h : ℝ) (r : ℕ) : ℝ := ∏ i ∈ range (r-2), (p - i*h)/(1 - i*h)
def form2 {n : ℕ} (p h : ℝ) (w : Finset (Fin n) → ℝ) : ℝ :=
  let E := (univ : Finset (Fin n)).powersetCard 2
  ∑ a ∈ E, ∑ b ∈ E, qLaw p h (a ∪ b).card * w a * w b
def form4 {n : ℕ} (p h : ℝ) (w : Finset (Fin n) → ℝ) : ℝ :=
  let E := (univ : Finset (Fin n)).powersetCard 2
  ∑ a ∈ E, ∑ b ∈ E, ∑ c ∈ E, ∑ d ∈ E,
    qLaw p h ((a ∪ b) ∪ (c ∪ d)).card * w a * w b * w c * w d
end MOtie
end
end

-- TieContract
section
noncomputable section
namespace MOtie
open Finset MOthree.Mark
def weight (h : ℝ) (r j : ℕ) :=
  (-h)^(r-j) * ∏ i ∈ range j, (1+((3:ℝ)-2*r+i)*h)
open scoped Classical in
def K {r m : ℕ} (h : ℝ) (s t : Slot r m) : ℝ :=
  if separated s t then weight h r (equalSlots s t).card else 0
def kernel4 {m : ℕ} (h : ℝ) (H : ℕ → Block) (a b c d : Edge m) : ℝ :=
  ∑ r ∈ range 5, ∑ s ∈ slots r (a ∪ b), ∑ t ∈ slots r (c ∪ d),
    H r (role a b s) (role c d t) * K h s t
def difference {m : ℕ} (p h L : ℝ) (H : ℕ → Block) (a b c d : Edge m) :=
  L*qLaw p h (a ∪ b).card*qLaw p h (c ∪ d).card -
    qLaw p h ((a ∪ b) ∪ (c ∪ d)).card - kernel4 h H a b c d
def certified (p h L : ℝ) : Prop :=
  ∃ H : ℕ → Block, (∀ r, r < 5 → Positive (H r)) ∧
    ∀ a b c d : Edge 8, a.card = 2 → b.card = 2 → c.card = 2 → d.card = 2 →
      difference p h L H a b c d + difference p h L H a c b d +
        difference p h L H a d b c = 0
def chart (p h L : ℝ) : Prop :=
  L = 1 ∨ ∃ B C : ℝ, 0 < triMoment p h 1 B C 2 ∧
    L = triMoment p h 1 B C 4 / (triMoment p h 1 B C 2)^2
def compactTransition : Prop :=
  ∀ p h : ℝ, 0 ≤ h → h ≤ 1/12 → 2*h ≤ p → p ≤ 1/6 → 1 ≤ 9*p+3*h →
    ∃ L : ℝ, chart p h L ∧ certified p h L
end MOtie
end
end

-- MkArrange
section
open Finset
noncomputable section
namespace MOthree.Mark
variable {r n : ℕ}
def consS (x : Fin n) (s : Slot r n) : Slot (r+1) n :=
  Fin.cons (α:=fun _ => Fin n) x s
def arrange : (r : ℕ) → List (Fin n) → List (Slot r n)
  | 0, _ => [Fin.elim0]
  | r+1, xs => xs.flatMap (fun x => (arrange r (xs.erase x)).map (consS x))
lemma consS_zero (x : Fin n) (s : Slot r n) : consS x s 0 = x := rfl
lemma consS_succ (x : Fin n) (s : Slot r n) (i : Fin r) : consS x s i.succ = s i := rfl
lemma arrange_nodup (r : ℕ) {xs : List (Fin n)} (hx : xs.Nodup) :
    (arrange r xs).Nodup := by
  induction r generalizing xs with
  | zero => simp [arrange]
  | succ r ih =>
    rw [arrange,List.nodup_flatMap]
    constructor
    · intro x _
      apply List.Nodup.map _ (ih (hx.erase x))
      intro s t e
      exact funext (fun i => congrFun e i.succ)
    · refine hx.imp ?_
      intro x y h
      intro s a b
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp a
      obtain ⟨v,_,e⟩ := List.mem_map.mp b
      exact h (congrFun e.symm 0)
lemma arrange_mem {r : ℕ} {xs : List (Fin n)} (hx : xs.Nodup) (s : Slot r n) :
    s ∈ arrange r xs ↔ Function.Injective s ∧ ∀ i, s i ∈ xs := by
  induction r generalizing xs with
  | zero =>
    have h0 : s=Fin.elim0 := by funext i; exact Fin.elim0 i
    exact ⟨fun _ => ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,fun _ => by simp [h0,arrange]⟩
  | succ r ih =>
    rw [arrange,List.mem_flatMap]
    constructor
    · rintro ⟨x,hx',hs⟩
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
      obtain ⟨hi,hj⟩ := (ih (hx.erase x) t).mp ht
      have hh (i : Fin r) : t i ≠ x ∧ t i ∈ xs := hx.mem_erase_iff.mp (hj i)
      constructor
      · intro i j
        refine Fin.cases ?_ (fun p => ?_) i <;> refine Fin.cases ?_ (fun q => ?_) j
        · exact fun _ => rfl
        · exact fun e => False.elim ((hh q).1 e.symm)
        · exact fun e => False.elim ((hh p).1 e)
        · exact fun e => congrArg Fin.succ (hi e)
      · intro i
        exact Fin.cases hx' (fun p => (hh p).2) i
    · rintro ⟨hi,hj⟩
      refine ⟨s 0,hj _,List.mem_map.mpr ⟨fun i => s i.succ,?_,?_⟩⟩
      · refine (ih (hx.erase (s 0)) _).mpr ⟨?_,?_⟩
        · intro i j e
          exact Fin.succ_injective r (hi e)
        · intro i
          exact hx.mem_erase_iff.mpr ⟨fun e => Fin.succ_ne_zero i (hi e),hj _⟩
      · funext i
        exact Fin.cases rfl (fun _ => rfl) i
lemma arrange_slots (r : ℕ) {xs : List (Fin n)} (hx : xs.Nodup) :
    (arrange r xs).toFinset = slots r xs.toFinset := by
  ext s
  simp [arrange_mem hx,slots_mem]
end MOthree.Mark
end
end

-- MkCounts
section
open Finset
noncomputable section
namespace MOthree.Mark
variable {r n : ℕ}
def bump {α : Type} [DecidableEq α] (x : α) : List (α × ℕ) → List (α × ℕ)
  | [] => [(x,1)]
  | (k,m)::t => if x=k then (k,m+1)::t else (k,m)::bump x t
def freq {α : Type} [DecidableEq α] (xs : List α) : List (α × ℕ) :=
  xs.foldr bump []
def total {α : Type} (f : α → ℝ) (b : List (α × ℕ)) : ℝ :=
  (b.map (fun p => (p.2:ℝ)*f p.1)).sum
lemma bump_total {α : Type} [DecidableEq α] (x : α) (f : α → ℝ)
    (b : List (α × ℕ)) :
    total f (bump x b) = f x + total f b := by
  unfold total
  induction b with
  | nil => simp [bump]
  | cons p l ih =>
    rcases p with ⟨k,m⟩
    by_cases h : x=k
    · subst k
      simp [bump,add_mul,add_comm,add_assoc,add_left_comm]
    · simp only [bump,if_neg h,List.map_cons,List.sum_cons,ih]
      ring
lemma freq_total {α : Type} [DecidableEq α] (f : α → ℝ) (xs : List α) :
    total f (freq xs) = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [show freq (x::xs) = bump x (freq xs) from rfl,bump_total,ih]
    simp
lemma flat_total {α β : Type} (xs : List α) (g : α → List β) (f : β → ℝ) :
    ((xs.flatMap g).map f).sum = (xs.map (fun a => ((g a).map f).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]
abbrev Tag := Fin 6 × Fin 6 × ℕ
def compatible (s t : Slot r n) : Bool :=
  (List.finRange r).all (fun i => (List.finRange r).all (fun j =>
    i==j || (s i != s j && s i != t j && t i != s j && t i != t j)))
lemma compatible_eq (s t : Slot r n) : compatible s t = true ↔ separated s t := by
  simp only [compatible,List.all_eq_true,List.mem_finRange,forall_const,Bool.or_eq_true,
    Bool.and_eq_true,beq_iff_eq,bne_iff_ne,separated]
  constructor
  · intro h i j hij
    obtain ⟨⟨⟨e,f⟩,g⟩,k⟩ := (h i j).resolve_left hij
    simp [Ne.symm e,Ne.symm f,Ne.symm g,Ne.symm k]
  · intro h i j
    rcases eq_or_ne i j with e|e
    · exact Or.inl e
    · have d := h i j e
      simp at d
      exact Or.inr ⟨⟨⟨Ne.symm d.1.1,Ne.symm d.2.1⟩,Ne.symm d.1.2⟩,Ne.symm d.2.2⟩
def neqSlots (s t : Slot r n) := ((List.finRange r).filter (fun i => s i==t i)).length
lemma neqSlots_eq (s t : Slot r n) : neqSlots s t = (equalSlots s t).card := by
  unfold neqSlots
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange r).filter (fun i => s i==t i))]
  congr 1
  ext i; simp [equalSlots]
def contribution (r v : ℕ) (H : Block) (p : Tag) :=
  H p.1 p.2.1 * ((-1:ℝ)^(r-p.2.2) * ((v+p.2.2-2*r).descFactorial p.2.2 : ℝ))
def atomList (A B C D : Edge n) (s t : Slot r n) : List Tag :=
  if compatible s t then [(role A B s,role C D t,neqSlots s t)] else []
def marks (r : ℕ) (A B C D : Edge n) (xs ys : List (Fin n)) : List (Tag × ℕ) :=
  freq ((arrange r xs).flatMap fun s =>
    (arrange r ys).flatMap fun t => atomList A B C D s t)
end MOthree.Mark
end
end

-- MkRow
section
open Finset
noncomputable section
namespace MOthree.Mark
variable {r n : ℕ}
abbrev Row := List ℤ
abbrev RSeq := ℕ → ℝ
abbrev Sparse := List (ℕ × ℤ)
def sh (x : RSeq) : RSeq := fun i => x (i+1)
def dot : Row → RSeq → ℝ
  | [], _ => 0
  | z::zs, x => z*x 0 + dot zs (sh x)
def plus : Row → Row → Row
  | [], ys => ys
  | xs, [] => xs
  | x::xs,y::ys => (x+y)::plus xs ys
def scale (c : ℤ) (zs : Row) := zs.map (c*·)
def unit : ℕ → Row
  | 0 => [1]
  | i+1 => 0::unit i
lemma dot_unit (i : ℕ) (x : RSeq) : dot (unit i) x = x i := by
  induction i generalizing x with
  | zero => simp [unit,dot]
  | succ i ih => simp [unit,dot,ih,sh]
lemma dot_scale (c : ℤ) (zs : Row) (x : RSeq) :
    dot (scale c zs) x = c*dot zs x := by
  unfold scale
  induction zs generalizing x with
  | nil => simp [dot]
  | cons z zs ih =>
    simp only [List.map_cons,dot,ih,Int.cast_mul]
    ring
lemma dot_plus (zs ws : Row) (x : RSeq) :
    dot (plus zs ws) x = dot zs x + dot ws x := by
  induction zs generalizing ws x with
  | nil => simp [plus,dot]
  | cons z zs ih =>
    cases ws with
    | nil => simp [plus,dot]
    | cons w ws =>
      simp only [plus,dot,ih,Int.cast_add]
      ring
def project (M : ℕ → Row) : Sparse → Row
  | [] => []
  | (k,c)::qs => plus (scale c (M k)) (project M qs)
def lin (x : RSeq) (a : Sparse) :=
  (a.map (fun t => (t.2:ℝ)*x t.1)).sum
lemma dot_project (M : ℕ → Row) (a : Sparse) (x : RSeq) :
    dot (project M a) x = lin (fun i => dot (M i) x) a := by
  unfold lin
  induction a with
  | nil => rfl
  | cons p qs ih =>
    rcases p with ⟨k,c⟩
    rw [project,dot_plus,dot_scale,ih]
    rfl
lemma dot_lin (a : Sparse) (x : RSeq) : dot (project unit a) x = lin x a := by
  simp only [dot_project,dot_unit]
lemma lin_sum (x : RSeq) {α : Type} (g : α → Sparse) (a : List α) :
    lin x (a.flatMap g) = (a.map (fun p => lin x (g p))).sum := by
  unfold lin
  exact flat_total _ _ _
lemma lin_add (x : RSeq) (a b : Sparse) :
    lin x (a++b) = lin x a + lin x b := by simp [lin]
def times (c : ℤ) (a : Sparse) : Sparse :=
  a.map (fun t => (t.1,c*t.2))
lemma lin_times (x : RSeq) (c : ℤ) (a : Sparse) :
    lin x (times c a) = c*lin x a := by
  simp only [lin,times,List.map_map,Function.comp_def,Int.cast_mul,mul_assoc]
  rw [List.sum_map_mul_left]
def candidate (M : ℕ → Row) (d : ℤ) (x : RSeq) : RSeq :=
  fun i => dot (M i) x / d
lemma lin_candidate (M : ℕ → Row) (d : ℤ) (a : Sparse) (x : RSeq) :
    lin (candidate M d x) a = dot (project M a) x / d := by
  rw [dot_project,div_eq_mul_inv]
  simp only [lin,candidate,div_eq_mul_inv,← mul_assoc]
  rw [List.sum_map_mul_right]
end MOthree.Mark
end
end

-- TieMarks
section
noncomputable section
namespace MOtie
open Finset MOthree.Mark
variable {n r : ℕ}
def exponent (h : ℝ) (X : Fin 40 → ℝ) (i : ℕ) : ℝ :=
  h^(i/40)*X ⟨i%40, Nat.mod_lt _ (by decide)⟩
def polynomial : ℕ → ℕ → Sparse
  | 0,0 => [(0,1)]
  | 1,0 => [(1,-1)]
  | 1,1 => [(0,1),(1,1)]
  | 2,0 => [(2,1)]
  | 2,1 => [(1,-1),(2,1)]
  | 2,2 => [(0,1),(1,-1)]
  | 3,0 => [(3,-1)]
  | 3,1 => [(2,1),(3,-3)]
  | 3,2 => [(1,-1),(2,5),(3,-6)]
  | 3,3 => [(0,1),(1,-6),(2,11),(3,-6)]
  | 4,0 => [(4,1)]
  | 4,1 => [(3,-1),(4,5)]
  | 4,2 => [(2,1),(3,-9),(4,20)]
  | 4,3 => [(1,-1),(2,12),(3,-47),(4,60)]
  | 4,4 => [(0,1),(1,-14),(2,71),(3,-154),(4,120)]
  | _,_ => []
set_option maxHeartbeats 2000000 in
lemma polynomial_value (h : ℝ) (r j : ℕ) (hr : r<5) (hj : j≤r) :
    lin (fun i => h^i) (polynomial r j) = weight h r j := by
  interval_cases r <;> interval_cases j <;>
    norm_num [lin,polynomial,weight,prod_range_succ] <;> ring
def shiftPoly (k : ℕ) (s : Sparse) : Sparse := s.map (fun t => (t.1*40+k,t.2))
lemma shiftPoly_eval (h : ℝ) (X : Fin 40 → ℝ) (k : ℕ) (hk : k<40) (s : Sparse) :
    lin (exponent h X) (shiftPoly k s) = X ⟨k,hk⟩ * lin (fun i => h^i) s := by
  have he (i : ℕ) : exponent h X (i*40+k) = h^i * X ⟨k,hk⟩ := by
    have a : (i*40+k)/40=i := by omega
    have b : (i*40+k)%40=k := by omega
    simp [exponent,a,b]
  unfold lin shiftPoly
  rw [List.map_map,← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply,he]
  ring
def packedTag (r : ℕ) (t : Tag × ℕ) : Sparse :=
  let i := t.1.1.val
  let j := t.1.2.1.val
  let k := classIndex r (min i j) (max i j)
  if k<40 then times t.2 (shiftPoly k (polynomial r (min t.1.2.2 r)))
  else []
def charge (h : ℝ) (X : Fin 40 → ℝ) (r : ℕ) (t : Tag) :=
  stamp X r t.1 t.2.1 * weight h r (min t.2.2 r)
lemma packedTag_eval (h : ℝ) (X : Fin 40 → ℝ) (r : ℕ) (hr : r<5) (t : Tag × ℕ) :
    lin (exponent h X) (packedTag r t) = (t.2:ℝ)*charge h X r t.1 := by
  unfold packedTag charge stamp
  dsimp only
  split
  next hk =>
    rw [lin_times,shiftPoly_eval h X _ hk,polynomial_value h _ _ hr (min_le_right _ _)]
    norm_cast
  next _ => simp [lin]
def supp (A B : Edge n) := (List.finRange n).filter (fun i => i∈A ∨ i∈B)
lemma supp_nd (A B : Edge n) : (supp A B).Nodup := by
  unfold supp
  exact (List.nodup_finRange _).filter _
lemma supp_eq (A B : Edge n) : (supp A B).toFinset=A∪B := by
  ext i
  simp [supp]
def packedOne (A B C D : Edge n) : Sparse :=
  (List.range 5).flatMap fun r =>
    (marks r A B C D (supp A B) (supp C D)).flatMap (packedTag r)
lemma charge_eq (h : ℝ) (X : Fin 40 → ℝ) (A B C D : Edge n)
    (s t : Slot r n) :
    ((atomList A B C D s t).map (charge h X r)).sum =
      stamp X r (role A B s) (role C D t) * K h s t := by
  classical
  have hle : (equalSlots s t).card ≤ r := by
    simpa using (card_le_univ (equalSlots s t))
  by_cases hs : separated s t <;>
    simp [atomList,compatible_eq,hs,charge,neqSlots_eq,K,min_eq_left hle]
lemma packedOne_eval (h : ℝ) (X : Fin 40 → ℝ) (A B C D : Edge n) :
    lin (exponent h X) (packedOne A B C D) = kernel4 h (stamp X) A B C D := by
  unfold packedOne kernel4
  rw [lin_sum,← List.sum_toFinset _ (List.nodup_range (n:=5)),List.toFinset_range]
  refine sum_congr rfl fun r hr => ?_
  rw [lin_sum]
  simp only [packedTag_eval h X r (mem_range.mp hr)]
  change total (charge h X r) (marks r A B C D (supp A B) (supp C D)) = _
  unfold marks
  rw [← supp_eq A B,← supp_eq C D,← arrange_slots r (supp_nd A B),
    ← arrange_slots r (supp_nd C D),List.sum_toFinset _ (arrange_nodup r (supp_nd A B)),
    freq_total,flat_total]
  simp only [flat_total,charge_eq,List.sum_toFinset _ (arrange_nodup r (supp_nd C D))]
end MOtie
end
end

-- TieRows
section
noncomputable section
namespace MOtie
open MOthree.Mark
abbrev Config := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def counts : ℕ → Config
  | 0 => (2,2,2,2,2,2,2)
  | 1 => (3,2,3,2,3,3,2)
  | 2 => (4,2,4,2,4,4,2)
  | 3 => (3,2,2,3,3,3,3)
  | 4 => (4,2,3,3,3,3,3)
  | 5 => (3,2,3,3,3,3,3)
  | 6 => (4,2,4,3,3,3,3)
  | 7 => (4,2,3,3,4,4,3)
  | 8 => (5,2,4,3,4,4,3)
  | 9 => (4,2,2,4,4,4,4)
  | 10 => (5,2,3,4,4,4,4)
  | 11 => (6,2,4,4,4,4,4)
  | 12 => (5,3,3,3,3,3,3)
  | 13 => (4,3,4,3,3,3,3)
  | 14 => (5,3,4,3,4,3,3)
  | 15 => (6,3,4,3,4,4,3)
  | 16 => (5,3,4,3,4,4,3)
  | 17 => (4,3,3,3,3,4,4)
  | 18 => (5,3,4,3,3,4,4)
  | 19 => (6,3,4,3,4,4,4)
  | 20 => (6,3,3,4,4,4,4)
  | 21 => (7,3,4,4,4,4,4)
  | 22 => (8,4,4,4,4,4,4)
  | _ => (0,0,0,0,0,0,0)
def rows : ℕ → Sparse
  | 0 => [(0,3),(6,6),(16,6),(56,-6)]
  | 1 => [(1,3),(8,3),(7,3),(47,-6),(18,6),(58,-12),(98,6),(57,-6),(97,6)]
  | 2 => [(2,3),(9,6),(49,-12),(19,6),(59,-6),(99,12),(60,-24),(100,24)]
  | 3 => [(0,1),(6,1),(46,-2),(56,-2),(96,2),(3,2),(13,2),(53,2),(51,-8),(10,4),(25,8),(65,-16),(105,8),(62,-16),(102,16),(21,4),(61,-4),(32,12),(72,-72),(112,132),(152,-72)]
  | 4 => [(1,1),(8,1),(47,-4),(58,-4),(98,4),(97,4),(3,2),(13,2),(53,2),(51,-8),(10,2),(50,-4),(25,4),(65,-16),(105,12),(62,-8),(102,24),(61,-4),(101,4),(72,-12),(112,60),(152,-72)]
  | 5 => [(1,1),(7,2),(48,-2),(17,2),(57,-2),(58,-4),(98,4),(3,2),(11,4),(53,-2),(10,2),(50,-4),(26,4),(66,-12),(106,8),(22,8),(62,-16),(102,8),(65,-4),(105,4),(61,-4),(101,4),(33,12),(73,-72),(113,132),(153,-72)]
  | 6 => [(2,1),(9,2),(49,-4),(20,2),(60,-6),(100,8),(59,-4),(99,4),(3,2),(11,4),(53,-2),(50,-8),(26,4),(66,-12),(106,12),(62,-16),(102,16),(105,4),(101,8),(73,-12),(113,60),(153,-72)]
  | 7 => [(1,1),(7,1),(47,-2),(48,-2),(58,-2),(98,6),(57,-2),(97,2),(4,2),(14,2),(54,-4),(12,4),(52,-8),(27,4),(67,-12),(107,16),(28,4),(68,-28),(108,32),(24,4),(64,-12),(104,16),(63,-8),(103,8),(35,12),(75,-96),(115,252),(155,-216),(74,-12),(114,60),(154,-72)]
  | 8 => [(2,1),(9,1),(49,-6),(59,-2),(99,6),(60,-4),(100,12),(4,2),(14,2),(54,-4),(12,2),(52,-12),(27,4),(67,-8),(107,20),(68,-24),(108,40),(64,-8),(104,24),(63,-4),(103,12),(75,-24),(115,144),(155,-216),(114,24),(154,-72)]
  | 9 => [(0,1),(46,-4),(96,4),(5,2),(15,8),(55,-16),(29,8),(69,-8),(109,16),(70,-64),(110,64),(31,16),(71,-48),(111,64),(36,48),(76,-336),(116,768),(156,-576),(77,-96),(117,480),(157,-576),(38,48),(78,-672),(118,3408),(158,-7392),(198,5760)]
  | 10 => [(1,1),(48,-2),(47,-4),(98,8),(97,4),(5,2),(15,6),(55,-20),(29,4),(69,-8),(109,20),(70,-48),(110,80),(31,8),(71,-40),(111,80),(36,12),(76,-132),(116,456),(156,-504),(77,-48),(117,360),(157,-648),(78,-48),(118,576),(158,-2256),(198,2880)]
  | 11 => [(2,1),(49,-8),(99,8),(100,16),(5,2),(15,4),(55,-24),(29,4),(69,-4),(109,24),(70,-32),(110,96),(71,-32),(111,96),(76,-48),(116,288),(156,-480),(117,192),(157,-672),(118,96),(158,-864),(198,1920)]
  | 12 => [(3,3),(13,3),(53,3),(51,-12),(50,-12),(65,-24),(105,24),(102,48),(101,12),(112,36),(152,-108)]
  | 13 => [(4,1),(14,1),(54,-2),(12,2),(52,-4),(28,4),(68,-12),(108,16),(67,-8),(107,8),(64,-8),(104,8),(23,2),(63,-2),(103,4),(34,6),(74,-42),(114,96),(154,-72),(75,-12),(115,60),(155,-72),(3,2),(11,2),(51,-4),(53,-2),(10,2),(50,-4),(22,4),(62,-12),(102,16),(66,-8),(106,12),(65,-4),(105,8),(61,-4),(101,4),(73,-12),(113,60),(153,-72)]
  | 14 => [(4,2),(14,2),(54,-4),(12,2),(52,-12),(28,4),(68,-20),(108,40),(67,-12),(107,20),(63,-4),(103,12),(64,-8),(104,24),(75,-12),(115,96),(155,-180),(74,-12),(114,72),(154,-108),(3,1),(11,1),(51,-2),(50,-4),(53,-1),(66,-4),(106,8),(62,-4),(102,12),(101,4),(105,4),(113,12),(153,-36)]
  | 15 => [(4,3),(14,3),(54,-6),(52,-24),(67,-12),(107,36),(68,-24),(108,72),(103,24),(104,48),(115,72),(155,-288),(114,36),(154,-144)]
  | 16 => [(4,3),(54,-12),(12,6),(52,-12),(67,-12),(107,36),(68,-24),(108,72),(23,6),(63,-6),(103,12),(64,-24),(104,24),(74,-36),(114,180),(154,-216),(115,72),(155,-216)]
  | 17 => [(3,2),(51,-8),(53,-2),(10,4),(62,-16),(102,16),(106,8),(65,-8),(105,16),(21,4),(61,-4),(72,-12),(112,60),(152,-72),(5,1),(15,4),(55,-8),(30,8),(70,-24),(110,32),(69,-8),(109,8),(31,4),(71,-28),(111,32),(37,24),(77,-192),(117,504),(157,-432),(76,-24),(116,120),(156,-144),(39,24),(79,-336),(119,1704),(159,-3696),(199,2880)]
  | 18 => [(4,1),(54,-4),(12,2),(52,-4),(68,-8),(108,24),(67,-4),(107,12),(24,2),(64,-6),(104,8),(63,-4),(103,4),(75,-12),(115,72),(155,-108),(114,12),(154,-36),(3,1),(10,1),(50,-2),(51,-4),(53,-1),(65,-2),(105,8),(62,-4),(102,12),(106,6),(61,-2),(101,2),(112,6),(152,-18),(113,6),(153,-18),(5,1),(15,3),(55,-10),(30,4),(70,-20),(110,40),(69,-6),(109,10),(31,2),(71,-22),(111,40),(37,6),(77,-78),(117,318),(157,-414),(76,-12),(116,90),(156,-162),(79,-24),(119,288),(159,-1128),(199,1440)]
  | 19 => [(4,2),(54,-8),(12,2),(52,-12),(67,-4),(107,28),(68,-8),(108,56),(63,-4),(103,12),(64,-8),(104,24),(115,48),(155,-192),(114,24),(154,-96),(5,1),(15,2),(55,-12),(30,2),(70,-14),(110,48),(69,-4),(109,12),(71,-16),(111,48),(77,-24),(117,192),(157,-408),(116,48),(156,-168),(119,48),(159,-432),(199,960)]
  | 20 => [(3,1),(53,-1),(51,-4),(50,-4),(105,8),(106,8),(102,16),(101,4),(152,-12),(153,-24),(5,2),(15,4),(55,-24),(69,-8),(109,24),(70,-32),(110,96),(31,4),(71,-28),(111,96),(76,-24),(116,192),(156,-408),(77,-24),(117,288),(157,-744),(118,48),(158,-432),(198,960),(119,48),(159,-432),(199,960)]
  | 21 => [(4,1),(54,-4),(52,-8),(107,16),(108,32),(103,8),(104,16),(155,-96),(154,-48),(5,2),(15,2),(55,-28),(69,-4),(109,28),(70,-16),(110,112),(71,-16),(111,112),(116,72),(156,-384),(117,144),(157,-768),(158,-96),(198,480),(159,-192),(199,960)]
  | 22 => [(5,3),(55,-48),(109,48),(110,192),(111,192),(156,-576),(157,-1152),(198,576),(199,1152)]
  | _ => []
def targetAt (p h L : ℝ) (a : Config) : ℝ :=
  let (u,ab,cd,ac,bd,ad,bc) := a
  let q := qLaw p h
  L*(q ab*q cd + q ac*q bd + q ad*q bc) - 3*q u
def target (p h L : ℝ) (i : Fin 23) : ℝ := targetAt p h L (counts i.val)
def gramMap (h : ℝ) : (Fin 40 → ℝ) →ₗ[ℝ] (Fin 23 → ℝ) where
  toFun X i := lin (exponent h X) (rows i.val)
  map_add' X Y := by
    ext i
    simp [lin,exponent,mul_add,List.sum_map_add]
  map_smul' c X := by
    ext i
    simp only [lin,exponent,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    ring
lemma gramMap_eval (h : ℝ) (X : Fin 40 → ℝ) (i : Fin 23) :
    gramMap h X i = lin (exponent h X) (rows i.val) := rfl
end MOtie
end
end

-- TieOrbit
section
noncomputable section
namespace MOtie
open Finset
def gamma (s r : ℕ) (h : ℝ) : ℝ :=
  (s.descFactorial r : ℝ) * ∏ i ∈ range r, (1+((2:ℝ)-s-i)*h)
def orbit : ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ × ℤ)
  | 2,0,0 => [(2,2,2,2),(2,2,3,6),(2,2,4,4),(1,1,1,2),(1,1,2,4),(1,2,2,4),(1,2,3,4),(2,1,2,4),(2,1,3,4),(0,0,0,1),(0,1,1,2),(0,2,2,2),(1,0,1,2),(2,0,2,2)]
  | 2,0,1 => [(2,2,1,4),(2,2,2,12),(2,2,3,8),(1,1,0,2),(1,1,1,8),(1,2,1,8),(1,2,2,8),(2,1,1,8),(2,1,2,8),(0,1,0,2),(0,2,1,4),(1,0,0,2),(2,0,1,4)]
  | 2,0,2 => [(2,2,0,1),(2,2,1,2),(2,2,2,-1),(2,2,3,-2),(1,2,0,2),(1,2,2,-2),(0,2,0,1),(0,2,1,-1),(2,1,0,2),(2,1,2,-2),(1,1,0,2),(1,1,1,-2),(2,0,0,1),(2,0,1,-1)]
  | 2,1,0 => [(1,1,1,1),(1,1,2,2),(1,2,2,2),(2,1,2,2),(0,0,0,1),(0,1,1,2),(0,2,2,2),(1,0,1,2),(2,0,2,2)]
  | 2,1,1 => [(1,1,1,2),(1,1,2,-4),(1,2,2,-4),(2,1,2,-4),(1,2,1,2),(0,1,0,1),(0,1,1,-2),(0,2,1,2),(0,2,2,-4),(1,0,1,-2),(2,0,2,-4),(2,1,1,2),(1,0,0,1),(2,0,1,2)]
  | 2,1,2 => [(1,1,0,1),(1,1,1,3),(1,1,2,-2),(1,2,1,2),(2,1,1,2),(0,1,0,1),(0,2,1,2),(1,0,0,1),(2,0,1,2)]
  | 2,1,3 => [(1,2,0,1),(1,2,1,-3),(1,2,2,2),(0,2,0,1),(0,2,1,-3),(0,2,2,2),(2,1,1,-3),(2,1,2,2),(1,1,0,2),(1,1,1,-6),(1,1,2,4),(2,0,1,-3),(2,0,2,2),(2,1,0,1),(2,0,0,1)]
  | 2,2,0 => [(1,1,2,2),(0,0,0,1),(0,1,1,2),(0,2,2,2),(1,0,1,2),(2,0,2,2)]
  | 2,2,1 => [(1,1,2,-4),(0,1,1,-2),(0,2,2,-4),(1,0,1,-2),(2,0,2,-4),(1,1,1,2)]
  | 2,2,2 => [(1,1,1,2),(1,1,2,-4),(0,1,0,1),(0,1,1,-1),(0,2,1,2),(0,2,2,-2),(1,0,1,-1),(2,0,2,-2),(1,0,0,1),(2,0,1,2)]
  | 2,2,3 => [(1,1,1,2),(1,1,2,-4),(0,1,0,1),(0,1,1,-1),(0,2,1,2),(0,2,2,-2),(1,0,1,-1),(2,0,2,-2),(1,0,0,1),(2,0,1,2)]
  | 2,2,4 => [(0,2,0,1),(0,2,1,-1),(0,2,2,2),(1,1,1,-4),(1,1,2,4),(2,0,2,2),(2,0,0,1),(2,0,1,-1)]
  | 2,2,5 => [(0,2,1,-4),(0,2,2,4),(1,1,0,2),(1,1,1,-6),(1,1,2,8),(2,0,1,-4),(2,0,2,4)]
  | 3,0,0 => [(2,2,2,2),(2,2,3,6),(2,2,4,4),(1,1,1,3),(1,1,2,9),(1,2,2,6),(1,2,3,6),(2,1,2,6),(2,1,3,6),(0,0,0,3),(0,1,1,6),(0,2,2,6),(1,0,1,6),(2,0,2,6)]
  | 3,0,1 => [(2,2,1,4),(2,2,2,12),(2,2,3,8),(1,1,0,3),(1,1,1,21),(1,2,1,12),(1,2,2,12),(2,1,1,12),(2,1,2,12),(0,1,0,6),(0,1,1,6),(0,2,1,12),(1,0,0,6),(1,0,1,6),(2,0,1,12),(0,0,0,6)]
  | 3,0,2 => [(2,2,0,1),(2,2,1,2),(2,2,2,-1),(2,2,3,-2),(1,2,0,3),(1,2,2,-3),(0,2,0,3),(0,2,1,-3),(2,1,0,3),(2,1,2,-3),(1,1,0,6),(1,1,1,-6),(0,1,0,3),(0,1,1,-3),(2,0,0,3),(2,0,1,-3),(1,0,0,3),(1,0,1,-3)]
  | 3,1,0 => [(1,1,1,1),(1,1,2,4),(1,2,2,2),(2,1,2,2),(0,0,0,2),(0,1,1,4),(0,2,2,4),(1,0,1,4),(2,0,2,4)]
  | 3,1,1 => [(1,1,1,6),(1,1,2,-8),(1,2,2,-4),(2,1,2,-4),(1,2,1,2),(0,1,0,2),(0,2,1,4),(0,2,2,-8),(2,0,2,-8),(0,0,0,4),(2,1,1,2),(1,0,0,2),(2,0,1,4)]
  | 3,1,2 => [(1,1,0,1),(1,1,1,5),(1,1,2,-4),(1,2,1,2),(2,1,1,2),(0,1,0,2),(0,1,1,2),(0,2,1,4),(1,0,0,2),(1,0,1,2),(2,0,1,4),(0,0,0,2)]
  | 3,1,3 => [(1,2,0,1),(1,2,1,-3),(1,2,2,2),(0,2,0,2),(0,2,1,-6),(0,2,2,4),(2,1,1,-3),(2,1,2,2),(1,1,0,4),(1,1,1,-12),(1,1,2,8),(0,1,0,3),(0,1,1,-6),(2,0,1,-6),(2,0,2,4),(1,0,0,3),(1,0,1,-6),(2,1,0,1),(2,0,0,2)]
  | 3,2,0 => [(1,1,2,2),(0,0,0,1),(0,1,1,2),(0,2,2,2),(1,0,1,2),(2,0,2,2)]
  | 3,2,1 => [(1,1,2,-4),(0,2,2,-4),(2,0,2,-4),(1,1,1,2),(0,0,0,2)]
  | 3,2,2 => [(1,1,1,2),(1,1,2,-4),(0,1,0,1),(0,1,1,1),(0,2,1,2),(0,2,2,-2),(1,0,1,1),(2,0,2,-2),(0,0,0,2),(1,0,0,1),(2,0,1,2)]
  | 3,2,3 => [(1,1,1,2),(1,1,2,-4),(0,1,0,1),(0,1,1,1),(0,2,1,2),(0,2,2,-2),(1,0,1,1),(2,0,2,-2),(0,0,0,2),(1,0,0,1),(2,0,1,2)]
  | 3,2,4 => [(0,2,0,1),(0,2,1,-1),(0,2,2,2),(1,1,1,-4),(1,1,2,4),(0,1,0,1),(0,1,1,-3),(2,0,2,2),(1,0,1,-3),(2,0,0,1),(2,0,1,-1),(1,0,0,1)]
  | 3,2,5 => [(0,2,1,-4),(0,2,2,4),(1,1,0,2),(1,1,1,-6),(1,1,2,8),(0,1,0,2),(0,1,1,-6),(2,0,1,-4),(2,0,2,4),(1,0,0,2),(1,0,1,-6)]
  | 3,3,0 => [(0,1,1,2),(1,0,1,2),(0,0,0,2)]
  | 3,3,1 => [(0,1,1,2),(1,0,1,2),(0,0,0,2)]
  | 3,3,2 => [(0,1,1,2),(1,0,1,2),(0,0,0,2)]
  | 3,3,3 => [(0,1,1,-4),(1,0,0,1),(1,0,1,-4),(0,1,0,1)]
  | 3,3,4 => [(0,1,0,1),(0,1,1,-4),(1,0,1,-4),(1,0,0,1)]
  | 3,3,5 => [(0,1,0,1),(0,1,1,-4),(1,0,1,-4),(1,0,0,1)]
  | _,_,_ => []
def coordinate (B C : ℝ) (i : ℕ) :=
  if i=0 then 1 else if i=1 then B else C
def markY (s r : ℕ) (h B C : ℝ) (i : Fin 6) : ℝ :=
  ((orbit s r i.val).map fun q =>
     (q.2.2.2:ℝ)*h^q.2.2.1*coordinate B C q.1*coordinate B C q.2.1).sum
def markJ (s r : ℕ) (h B C : ℝ) (k : Fin 3) (i : Fin 6) : ℝ :=
  ((orbit s r i.val).map fun q =>
     (q.2.2.2:ℝ)*h^q.2.2.1*((if q.1=k.val then coordinate B C q.2.1 else 0) +
                              (if q.2.1=k.val then coordinate B C q.1 else 0))).sum
end MOtie
end
end

-- TieSystem
section
noncomputable section
namespace MOtie
abbrev FaceSel := ℕ × Fin 6
def labelT : ℕ → FaceSel
  | 0 => (0,0)
  | 1 => (0,1)
  | 2 => (0,2)
  | 3 => (1,0)
  | 4 => (1,1)
  | 5 => (1,2)
  | 6 => (1,3)
  | 7 => (2,0)
  | 8 => (2,1)
  | 9 => (2,2)
  | 10 => (2,4)
  | 11 => (2,5)
  | 12 => (3,0)
  | 13 => (3,3)
  | _ => (0,0)
def labelJoint : ℕ → FaceSel
  | 0 => (0,1)
  | 1 => (0,2)
  | 2 => (1,1)
  | 3 => (1,2)
  | 4 => (1,3)
  | 5 => (2,1)
  | 6 => (2,2)
  | 7 => (2,4)
  | 8 => (2,5)
  | 9 => (3,0)
  | 10 => (3,3)
  | _ => (0,0)
def channel (s : ℕ) (h B C : ℝ) (l : FaceSel) : (Fin 40 → ℝ) →ₗ[ℝ] ℝ where
  toFun x := act x l.1 (markY s l.1 h B C) l.2
  map_add' x y := by
    simp only [act, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold stamp
    dsimp only
    split <;> simp [add_mul]
  map_smul' c x := by
    simp only [act, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold stamp
    dsimp only
    split <;> simp [mul_assoc]
def tieStack {a b : ℕ} (U : (Fin 40 → ℝ) →ₗ[ℝ] (Fin a → ℝ))
    (V : (Fin 40 → ℝ) →ₗ[ℝ] (Fin b → ℝ)) :
    (Fin 40 → ℝ) →ₗ[ℝ] (Fin (a+b) → ℝ) where
  toFun X i := if h : i.val < a then U X ⟨i.val,h⟩ else V X ⟨i.val-a, by omega⟩
  map_add' X Y := by
    ext i
    simp only [Pi.add_apply,map_add]
    split <;> rfl
  map_smul' c X := by
    ext i
    simp only [Pi.smul_apply,map_smul,RingHom.id_apply]
    split <;> rfl
def triangleNull (h B C : ℝ) : (Fin 40 → ℝ) →ₗ[ℝ] (Fin 14 → ℝ) where
  toFun X i := channel 3 h B C (labelT i.val) X
  map_add' X Y := by ext i; simp
  map_smul' c X := by ext i; simp
def jointNull (h B C : ℝ) : (Fin 40 → ℝ) →ₗ[ℝ] (Fin 23 → ℝ) where
  toFun X i := if i.val < 12 then channel 2 h 0 0 (labelT i.val) X
    else channel 3 h B C (labelJoint (i.val-12)) X
  map_add' X Y := by ext i; by_cases h : i.val < 12 <;> simp [h]
  map_smul' c X := by ext i; by_cases h : i.val < 12 <;> simp [h]
def jointMap (h B C : ℝ) : (Fin 40 → ℝ) →ₗ[ℝ] (Fin 46 → ℝ) :=
  tieStack (gramMap h) (jointNull h B C)
def upperMap (h B C : ℝ) (F : (Fin 40 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ)) :
    (Fin 40 → ℝ) →ₗ[ℝ] (Fin 43 → ℝ) :=
  tieStack (gramMap h) (tieStack (triangleNull h B C) F)
end MOtie
end
end

-- BoxData
section
namespace MOtie
namespace BoxData
def fieldAt (table index width : ℕ) : ℕ :=
  (table >>> (index * width)) &&& (2 ^ width - 1)
def lowerSel : ℕ :=
  5902009834343276046201790691440782977580711504899250816684258869994375471001391344932420327979947018971593055673795080432412743659486045341275555884116343867357557484775261430484649941559309938044513357834588192270419485918995086438205292550248955917987495107720254797523480874037758325529898133180624445727160153172021896412224610788417093032294351804755955212887897949383484676971178135980608833150281384704277248681635986115417938970848460261371382535136288844318505609828335644255390467370364268285012254751631672481316959507677206281201227939645526390752390091487524084798043922894097238470909412621529124400751493436790347862919134753898848617298313086391669645901041056161605120217237161937923379610055065078628200670541405886923157486411499478603967733651984711801198172440931013119218976074726181613165676253425140265883375160587722854948869394682325288727347219605599037341220898824731383760582425166424417470875921305452134918478852315016302491102358155704188596883116408138665088284180013239149190494857586731968302263017068122324985273773083200156348236654010232930579453822836628799393553307590841783183618807822882252818821196123192470625153084325778044753042550527761682429630786204770097935650662823578813300041905476104803039068053440836562634373463663236826297439894415065575947333349531269066105487719374287833826854670072392950659043871937415110151414665519879614586531814177713403404657508030106760301827437708705423671950017993646972159325604012980528083426221224660066770302554105650532345083987261858040308246615841372022736428813984244550920212981703035678191656862875000028770235429065196939639492644737201285724650044920843365287228020758998627448963336840297571354665612220200402538428813599918549377236592479425946282059812195182098167401875798982692565827218392866515028403539114988894311891356903953574312125401881358138568544248443819713496568722482301339790361596543336427912954525772497962900871046617552651667590275963852937674602923311843221717905154537613796536301860776744344998593292011388561770247714706100357101150942999691731357924688493787119465533232218046319112873960290143975671733171289924721369187874165083857166567319788617100217469414650791069595044922653416492080297705821472841492131246978122738114511841938138642065246609657573472897387284482835285143084150220053062861587135837347734027588495124921834696285068357910400986414606656242726748510428596921270950852402324650462240861052511882979219406367519950324875392080143460782740602737054713174616002949781630495227376353578580663816447353986754327724199317439206551811168306779942940017220604154637939073291636323132292426055193694877437696815531245157272071481725403815265979341820054037725163893442103309501866444755106623594531835702486345995986676582344136015774623171191246367159033179179188522801665580003852301491694556764610047382550234985577086481794621822541094662426936811585362772898424927914444888112485596559771268164290305744855712312258021283517131883235357493329634285452672539910898540708684707973485491772224788878404423725432673230652231703907602067344099935070337237597396196039604498204683532727924900341541532023188474610957277288979168166476734674577964942518809366052457120486555907888879586137984306200085146668349807832014570370148632571636517209406598543827960333440392340737368517421465240163663416098661325522585920522967595965820524289115110468037320195690097775162448120629497514015903643119415339012862669134153091963106012084342702784715224463520897610687170149753287049588348937747682343070660555091274964943153993432660288361783244347438781344701529707509062034666163290971499361482616202067552127391711353349569286723007289312089941281436511310867285597173148618119221937163258303181217556393417746663188082440706647880617886232264023222249707304083960862372375908110155307668717323016973918443377256889984978585951410635694653889427644912687109202657961404972941595434212042027976122987021578616858500227095795989659362530064543881563916560229992020098839487478161003961598533029019629837797902673307270474326966707125117323987279576657078608240753670979631750366786812343174784682569759008741290785554491438871261785527447145095361849830894310960308956899000306600397115142901449431282823614024808104689279287945220168102511422855048110727827564824987599863358910880998395562590996988459208885439175060801143592674288167548454814086770032197197489673426297404780441318217144598533
def lowerCoef : ℕ :=
  772832602203612598583067342783944966318224943006013347195388306893082776559587175119581119617911077825010240944307925840860557956184155698583179424030522130026992426717351079275392641725396312829046309354912131076154385587180375640375168048669756182939007295636416741474337632668245374443698219462525663164483538336961829389816053573092908332344697363445146315107336825770874822434650250106455135124153299164449157664287036223739873613879135353531335336185966641756342632068646688594730832255706121777074202268085813151149240861791750986707250013400565887255439466298933986197776954669459642920870604245298287396554125170323670635470624542940938197048212251131214241858784294872425448030882378830265623960275776327017695413115733136750284135176459754231599177521316770155040148968245783556741232117419083493587845338599498001514628028432779729844026262583948086040797063635685585307048960885688645087578221657642968213610396453567990929815495882757967905026603568712570196880570258655036912385991771827541262494562539332370551795473525713711166242859851142548554237171638055508324553800198914744846514669876505349143248610978009647881132273067931791237573857333426033031783339375485185175551898892685212943801607008297961077789522499569884921398090632522546696071263080994931826915381005512611075630221076751129382288288683249533557021827200450484473611658507698366831939264761116160421275022950960591862945379103038085845772393153576081488550426089151968431762043987621080852743747192458030899800751056957296552685174781898527153423719156613163457241001566208502566794937118954869319519406313816866586019922472142831403920827201352134811341507404634552471917665548352834968443128324739123266582820543173432636438159264985672423286477121410819102006340977325048237947029053233527225998172441515218707495624355424250549597055214235459280406784845812861198560004602185599076247480580462363465250550973140550764784292052755302887459338383268044770890693074629575328515315907623613706515124674943917388104274172205985594541650705678568812064005734033386244419953440055489833260336135899074327657865631593856148918504494430051735570925638084914715467025523471574935575907685967825854674292076379620034499958868574737050968483418287398658601008190825595397467387950536676100488925493854683492109534859957159729695373552798189761513305670441663706726051564188082467139166170176696955209750394447181776967714228475734163600305030391338996760307405952436727819128481236796933007298037673357176470137357842422271920735906568997465502627212037931954435126830043699346619749511485741434782627842957575436293177441646803021426651373936285380047349394927839469093369662270845915969005371639599109543880601541743897805939486263009348526537772873461552870361716397321275597713692528499467888913899121540524385896641935927620257683200806431513833838025720675044689102172423010795256024872312519035879615250598046814754916333497136973616453219496397209240231056242201878936029257963676138320305113939986617803304353653363547068998130501108775004541371291633818428129636187711025631142661994938347066782999628405095462592541030622306964820705606155247105970748421410754014292506244985927008185008255168774094133432126530769739011475697162600497280115507948211087425882757922133312023934319378321210505533726066485042875211594005144150987229258652767789007121484076736576986281565471321408990409553631406668049088899928743090597692704141688923462120597807690440092628132130907148473695824526726517777003589600228900888806395739815939851200076222277714921916218031482898811846296456822478446019933923138019418035548683415920124217317517609493844282399751575088545558487190427663678300398415136167440069184182716176531581860704913494235143712514208078742586595957976326496324373628862983350220437097638144314554227754739343515080839503243676050230259478716062898266844550561152932857119294646777997789354475339790817422596160282909148827461009574215634290466880608933539861394673349708316641450933554541839062786712116523421800299504482172592280248221916439801242660476903502956865046822608755601751313547798852478743282804729247933316093947975037701246533896323040639821403517278022239773978003174743551549541176378082156855986087415974264428914100537179465721887826719740889856495250951687783694470446837849175455309851277565779724694521388412671729068715736750367724788439315075318586716187867341811371994638727261338283780128762764730175113005975661819238718184802120173890266253130079035966462512594944
def lowerN : ℕ :=
  91658068428979139768672162899403244062360595793031996704519799348466100463659659997159200725423922788480055546636619698062228506783726096362208155449333953779263751356596468734798282650319215562736015492005395335850689866917330300438362749913844390843460852482543431903051931778756576038421886789314047555245319788865274897185697065687782407163710426523467716896194390476948378484485250645311187668391500736606544151608006776815870468104445053794810729986338448017043213591627840944027090441479431422240577811437060981938346967155262388596186888209368995008964152347137588565530794153493863804034377781310214298680061317285686859349631691157751927943242925882805310860857152318847399542450293230270329361501584620235282054587955587574334141926317608584260206125614496756243438410220071142312395672729352150634095756273608974598588651284807192520424105738746708622621725884225461890731098995467360380995139429967625755844306997721309100241118901664333574139989055628108919555198720087323003710797739560290691909682795673575919828013372520274840125426608192851953597399547169274603585517531331849032768387516341028319110474918737421860661088283816019487355071156107602296172835554283641925489399285836297895661003686315365060318299923662008532942538136880724802158797796502867013411116909342794883720846737755861724192363882645420939596676822867733993585821753967944519138421690212837441596591558790836960898762760952955597479150317003634062138273346842372944579882710169790127793310990171053375339683598149384259082872335845921919249579526817062315333778343415696845035168665873084537507648244923055897103148642693255100040933357439657000790463114055801355243170001292764094713581485358359568022835048079463396425427992500434311482453113632254899649945482422997227851628641228825990969165714243425864001108880922850985789424016493510816986050179254982103179098134491697973741219977777396508090829064793224154068959723565616316977752543365385918476652144857045958110845992809407097002194238013489846612196868529760092551209931212123501974519251291544592544258373476430001821023456688364451965568638640688047657036535740847030034108388107124701176526105129079932821288715305084892296413947311568771286352687477756985484223294541059839464162875840387031687240951674654824916400539499159353569545831985303416486910911184585579997497301812778559594514113494496031039665861431298746913222485978055316294017076742944614003572612804767088012417109159779915150438340687280402938645303087415163381442454711163188982099202694748177869890075992669659482038908595061440006674702510953744814648759205444097129831330499304984490990566400637713490484199746080482692506706594036286926912953880389368998585018799918883723409564715463849547733205719515808605728711212509601409661871624818207273087714934779694428295078868742665632902921372425378551119311830262581974485212733452842201136757505848724480590217001649561991279073209380359208172602093998792883249716736678344369115740565344104685771634785158856819208350524284685617102027163179853429500180890517743500250928098744709679663945879904165142091919274341599809777238994860420157488367274205276324673437243645343092662300245282642557847892749389159973814685438225959425803339245356734397814063066499285457002319920297773719654076847678706489805225584144960190816256108567145562234186718821915056765226703089791117339705435231509218689909040228694173604509336163911302079663202046869187708719845980462110750856300904778777592207356349572495417201283807538092926075600118823570062565383412098031591210583990591532209803377452927292474558259408681754913289419607023723663232170827973106547347223959164440258115424965279211681406088961114468972485223362633762015090438730306699876750251927821381315922970350252998783626872411440161107807832480308155772471932821090085927115386811402815955169796766078767447312681209247743187614001286155025668640673714543728163297298841547698293168609483789915718870765035362470203588761364854788842029547130987597061845195532998350410745834175861076649993857352002215653209027981095490895309363918726929620963495188982017422939218238617123070976084525554561623169149468153888151537368500930112943685508698763236599385723341888066715758932698727905034721369898414309792097804451053808120276220985664402976539244136567720566083134243095105005761553937653015967983394021422952536066293890345598243564249317273307774576481593529587120558985850769700463856299810952163448074514921099033349745825470195494109730553067894808904849719160327526370286071490018339365950906430414987554888863141208129798957899846389936448192905080944497039575283451177115180513754686295524075904092669628918449539334277479764518881480629635206156353564264713914337248925761590318137218541603405514473999071735098136773556745890451381000773209857903948953111163708797340587412760190018865863816580742374963848408226785261821319250714424274571410821066025864805025108233877941963213097040261207182049815496892423504479880211961114434139798325162365291704163550993663360171167916520021308092743709366804516083484426832175346285874080052389156570727048541196450632470291530673854088454409510084085840055772168025185175122263546831816431211844765579273325146319118862051237600318616195230191623765199135031935832891370736222929617244996829648195103594263359461490246073615020799339735260959209564944835727576746118892851743644355968890890808681809668224026559852285794537776218824783956083147203005476263826105682665007057274550217409331104815248530506980383445595495913929041990253758690443342970589536697843723751614347285278482523075833731819677575650300392771864015599968970775491785685325702054902649317191521291750371789803449386914171726066926467336362281561942415627487044799057156205383622733137232586104593356128127647133111552762461945747327616426030138278718247758253116704243889979533096347200738529594644516179660649239950025923339899032312050808347700235770054440106689987626572641174923864785378482933136929140724497862962085792602540467057414402739401588423533119540884074958292707561201321891220263830013212073063930923542385701157648513831280902749659494347545180029523316394002016710144265529413066210807916326296944987144067277563674479643267421629133429479303246193314882566189515035078351702104173339281447991100859370862579452596308803671709258314790110385330678147005700969030919039701443636298820794701800226654760122119133846152140126092994527213325830425390292970811354915046358052784950137053276393527904142855685923219700809994738648089595874165024327152491022163981179458467188955892799816089709952822227224841693392664393328142923696011290181279993244652769289672396248425977026152683622230189215874385806912018528851195760746399736504702128069313196045170625596119683132854555938197133098808066317966910935268227936098593351955721025296243827921384461896048830962311265871125528497599882467104612918573410009083703630625891563762489995001620262314020552310911804915089746497277042314559166860474209341235481002239539864585577754490640474824781605074232547258178788415921988326164295236288704905201583686537756044364467032394733666866598421994512707566652389254312418916326143496626538063146488674809932300396066573326696366267379922155519757740394088875924281314582635987097113414014519291948325916168918295984390299049767691028046649140113306576192279183141896932911233671675439842511650823707611638372996435539699295832751409143123707946997128528410232856137078309424342219399970151798209457748831466023595714862771159856230480208893725519721774171462720836526668896477836709752853480794415400002025346656517071299025466758084608697979764026315525323838421082187228897242755612042465943858485552617700960288669569150904198471445878894892846364921596914448386070590044283177656174857537327348974626311277922490551402672125331584844396433552786191191253118683947377983609302808699561838438983867689176667886187086459137086200349851093378658096324634635638136122832086577043037034862304028461011716670940771064057505962379757863067852085037879956889581285116215296
def lowerR : ℕ :=
  13577815786290758139315172062793190641353694699695504140075052759675679713935030249141834522024647676521453774466407574477217476458217945418972608690205000066041178614681093621820791196759104552762240969266216548835007192949240326781787275795257361821967359782603020294159265686445631400545253525353797594146207672984938164437479223857225603387676492639526874973338317669887835407249592041353369919693345332973817847957375447678484243778564457435888347755240778407043526414846083743226232131541195372026244682678132636092252412260659949329169660338711849561637535795538532530599099240693833024490342808946785496881644978465456296018868982635653894660491977297263518729806545866248972599649812775164826206665722570147875690178197204966330859908584127711022322194036204665962373099155055258067884627997474359896257487893760067882860845742591641825411309661027930121064898084796578246607949843354266908244122069238390869814723837611822822770632877583157381177206686975231016195853282603541634187120422918271286328052705737931774336805159662649775256948780763278451172565261882775760638444042573265960429626445769778094376565921140976543818643813722932671432576014823409321215688882280014838256126747663470858978006701254788911139411242375477632290531004436543450244651253957019859811043494103321258448692019330471567272542940227865299366586953963692913145514594752220887538900067974471303745412927840831395294957873218362810271079266312976540353087496868996282383007295272646987227580672478425332738694508078061212042193795922608419981318775295550592433177616774213209259817748369033184089964684981483754454201272825365216838429773091333839888540507044556638666499984989708807758734460431705243922782896404810126278817269920068737179404911051240692514659262065240381790064763027926055672741030280328040031267237895928645489526936253910296591385987255262193624644868093889517691787967682584675918177802686284972262388577550202954531758394962653413474042818467742889664572069559734763389192583298583765453748258542916253181081895388577187715248061105530759671347605623005564558209644594959699484105457978537914609566418042521825850773381043606619420659741364402139199713914028565070317453330472852597076334449418828717802640656293888078793633981799631605760332739492542948235403886719865625420443052083974603034852728457221315023216379323696034408154190687758557210160826333659621117862728894446853787345421493415142098089060447388163253627570719495991863212636314673381719850165344573401107410846114007241600812279194866324389556157023134061711810960891057616115867773128286041924991128652197371590413333138103646331390310190719534046767882772732623957180289697239184966696059424980120578684259758023303966146944418194749050889595634688294409800544637624455353719298575174686428125463843845760114954503142540834803437684952000840578284318328916452039622086960227192551276460501257292499455528961885894170155562664258844888688675565686729313114067283831718930045713464167734581747436692244409822170120914054430311861775594793619319658223169369044862605397503373363119909693534912964512210358163330030462364316616126339948074234505900959575429416077022894545032058329558302275713590337264968251113551839177902140639120759498927888971885098188103290911158929165112810735021236197229502442424291222498807166740809587216161283319947919315367078633875601965587586259859116197969554559614758206539989345257939588545153894245753035255023424168333346116305543345834017574267528508331736612111588217240434097691454301588815339055875489392747638874469740362175863142647372711177844753329154630870008907970479594821581788506149950240353686397350130067078255214536589581814757804025217936581353991228087138160407882715110149994861331280795593564011888324839615714560399585587172315565868345725332731723663331457725431930444344430553859767991845229725279839736927371468157310123776483428162731644878639858320405315470971448195665240091320350539941481472808775618218119075864390025742742347182153778312888960138040126609571221499793857287123520735789110347749734772900201161229212473042487676194885965422931326472091201964242917605719374154145616193625013296407835541119361962144131095785952057636909535994506854136103382983341152555905774868152817671964476312086955420206504442835107695448184059978037969724836205222873240349471170757777470257819542953642123659416304794219594057508066201883280094547826773980702317480726831771954172264203119230789376583926840776827975980020061836536225795004382290096524181250285158786447053322753447666686322513913499193973094595758736377321647644183351957447697444834689020737447133684698893454461683683359269522478965678556306365181644337695650036414699183239305917117158029191093275790044599683731146310937643724566378770938794813938958517918811420295513758666053096224638071869604572758434034681114671658543505602578792738314406262733728909352790264784173554581894068957010838366649357043243411742012898661822262075047249840338458048606181347131365277713985266976993092189989810815830055513477489054327510752215655855320563005885597544435882295940134289398939623471712461370387633126920193589172702473239298279963666669141491403801037956571269925963796350728981198284338023666540702367437806936816020008148672574783475193987767849014100280586084727831703548478368235197755134236296483128030561078705366084717262005343144055036107694623975544960580230913067008327820584875673075952405943606894616034750504164801235059522981404603551812815213216034071498095711852948658908003945719799333538442669396933061869710227385673155101562071389542379584439716781164424136605813057326460510632766016263593178695335415416516697927838731872194790739932571700855753167908713355715813812507388753635644527341062740414358471312362372073581228117502460392662172118734414564838748523128221905594703283678797580686640777319704419405617423547306697250330163244317143172128859399311486861804445428018940635022243836850223698832530648192364201429572235512177907727853638362798029444902972264406066354007493384140674246914768741406802495757101492478471020720595939293557522385552234927220512594407810494333524971973697404503807221275967059257862042234500660676749464991227739904961004205729749145348674273398906903684682607632033126112053763121411597931077016273522091878464449660636121459712588111620265598124436653846868109699052631767026316737194291547003387965348282666404103783116647421474302584913065246608500772799175399981780884588399105208133433054009945733808462167212670720302407003829478458294448779140993966746913294463908559245346214541256126963891197811751388240274015103260969883840350295019159798750596915167607983467767674974078640410147176435336765834146788602473597950238905504490177277069802870048575757831171563927488073688893878622095014038522146092652143678631001336008201547966738154638412247300522025656390248131313492810216687848833304395014906800908726930507880478184231833859361943246386470011316761805824184303612881621979837089973379238923600128327390303880833812032524655394215925796404305155324022813127586879060468402063283602968098036669294029592570439004529789950621886400003019292395141743280895600822371985828820339690137739489682529002332804656800934093461389620781313134724088092607550678942179214236860344340836570668629354950535483458367087684285166171306276668849089201889461607610713022759027165136806185777550692233323540878146413223978537013264801861946500450312326119395320371207626861873552872333938140620067280305045621607486079605434705611454890966135040878757996116286600996629276412680473311423787150762135281778343542678773665233850597087935886734547792711752173529959579591519733340145467275056400606495916948391284717548635214142881988094434145106478229309608054628778061188174105870331277098414846622429658121239518277213823580223564024058263979943243897982704586110551357018766716541916560592311361960412846179394868115907589562332338079972128892654460223183920168317891608645150586125211962875899364642374364235107491588608696689760736369956989146308127009287003582210838825187586551679734618950985107626728217148087672126982560728151938450916323483312651227972651081323969162366258585226750604070336947338042536826426062223826087841488018159006088420057666517655037481372643740511100691019621100329372514126546622349962040492552157758293263172197866162869817231284176272159530539877719906918588579043935070684500782842057095012772568685539118478395806268865038124704118005965492153847123849477847803689619016345359916705499358468005834676034057347505055079330652826911709451193582080969375960539288529911614070889454975146464699309320032113415777671290448060917396741180806103246001133846638768500736350128963421080724193447304671473953866842817354069951677382902995491632379601876529181148582628986959674236485754704804709484670927012241920704990614291533736649531463131730624166914642205078058995495618226016395832832032953588100446908595969951079444196236435202094053352028446375572518003653912019729579223426719915942597820859234655190313651748681009071436892242348170985318363742105401112135761057764706421410410436742746769036140871820025777854337780312065395077108344281504041719482558373199599076201614088303547656508965645463113918745971018631177950011398255027199606490939382565250261495551232090838162075473022413349494933184545590314423147923977121201539642670143533761583169167508587679498487498411151202852521315985215748426341092903063404308854242705289566684497237387793792511017742924398787666556868453895758883310543456230570516630909716126388152894183632831769912441305480563708832479639816563078268563187411663907750570843381491883993997990435482389555930052272282873090193423036989898984305266554441426617295899747683016725404817607769403179834877597421209664510197955012383637584729855946132809750631903743821451936043231091928023595610379738604427239316829090483309853770099071939376850366640974614068624992420853689999553090764769982652491684646427717604992948927897647550588467982503739917891402584268095551489923115395835752080557073581979891677724648029237025401899083208414773115007707434020701577569480148955843202223091798820735696695817161727538961309082187643865061306005853095891514123774523085999054712815067918600756392151106218476326969185520187483416351080306813444028856537636915428907768378280721814338467564345869915501118790496711555937532094538528943542210854423533128069998273093707368381018173974817691525951820123939395339375605788953926343938438670965312360191553234835796797339342853066094482774032998533005585758963376690270866624213362842718083612891239526884241617766775430386061634829872838683926578701851261774113670974416197869848548997160306786221967843336929846627323753313701990780779177448341392935130855682469163641548047283674947453298086074800896989004589075533591032156000961549418489326271823939095319457001037214039195232176348054482696531881792472681512072526354191422818272661936334446512273404581770921250391604867858461344608212019780821299370040609023086095999059164887136717554896879738191488728396811097773875256488927538978719216787324570518017948087412725369961074913317672833907799080792663394794357162736314848213815771582400715765494962532758551711973572194623657861020389687190798334870677886905377542820287391236438647692263164912072537832803188032806782042577951759190925960175467587716548317241437307727900661425010285695266964345634593393277227875485214679967949634068741836531777560403931268497526178097327419436558323427053063979725225583466388375571660734578831683124878510921171333059324872377247363371132091682511611031034382637564435545833908845744415247066968062303034764230559701452723334784568716858915006947124947046213812447444304702803716323098340373869867923102022830754217985587366767178029336948187243690190715467458207830761414656220874930057406418449078584390029624474102319376642511422777901090700724302200807213005891798673428672638639491628895142389701764515148382350726489771454751112654236657430377097843262608919639465221712791067985635281321563321718129195933070861532002439919566932531250355482878934908482069382409921514559260841827673749751714080051036500810873209399900086816922257405686733948191954781126478869289408620440151682146389525446038670713839968090925986613672563977069174044151743669588570840735761078762769020090954053413962367707504455499423060858164233914493871294205369161351626994135999062708825763102536656950341390502368483671767057688632586844934331549959313560003577079252136983728663116484993173723613195726562458114576672961046552990392516264602356984359182130680190614642002688127633890915035822830749852954329267016867785841590825600409049221982836230731410397812891596110735295631804508766548296930192802999486330837699773072553563940372855309248332575468978368264768283081484228885720659775225448265079970917851555942810724045659530817939412516667114159248476909891429967130398655783457039168555644806068640754147762104966936845154670070801379220194881030035864367235588621796853944828534782945696079933989931489819556967432234469098439559886695478987880288314180529011939984266661518699838176164748699980010451873428251196281418819031981463389863513920829802469401170332883888175236382219664109472063255506587314715008979324721269938574773441812495123283675045826048828131551700373494220132631068311570546435767790827990189471872999742282155012120137930745192388542279236854639185621592877785322025457242189127329013282502431855770739973936775288722757872904895188001541103592657106823665017454887262677925295759573778397344212319583037506415421283293557547110981750239210503926560205449777044442857814672989090146485059973719318147431310057867388435826821246524989398803342391671458319893421959519320832581103909388735206069110966720460714239215986937199157318594320608185009417725954013127046221451304085766832214145809475812939697742155811781101838147368692708452735704014879387111828760929667677539877565956464328186306665142168684290073662476426652573455742223061057548838507312134923608334869628746654131548133016554268531970477415780899710450481876937361895003516341831231456837231072133402321365324182902066500449038901102391614058168087590128635033170573544970885305358972099711622821080438309774602431611937473043759599438799472838647617173930583308599801368464552708179665270488484876889942721966004966656002807769701196324244873429560495532288426104218564439427993602327768979452772752453180158585067770790754777908008067811642890647498918821834918386849886886013981404159247971922240804742776513632374341244048001588021888173557333684570984212660612651271720962670400274444642781940631457990892027402718236732384732393658641820013671658832173776378331036064616595575814794013003694364116815901340081724061872111543957029301486077836844076545726676559893914083615094571620131621628004313586617376908120410632244916653324991896769474957741989670185064260707889292353360050458404280521855879111367273030964340659225036522240976488486484208519200464703386476906028295985717944122924635861357720510943046248924800966854717595548857513834835767976813258187588891685931095175986585562018113419794413150574568415717289352555838666638445248993380261612729229688954671633044665908115039001062222460567910273103663915923117070826263961324326790464115205919260963651219013677950385904867427848191414781834702183350568970001177352591674525979207525147953698864996695277896170639045919075861492331489126190738539062279481490973404120078876313710516211688681741471516702985299279846664858548785945208912594400486335688901783245695797911900006991544161132714409473869648052398756550041754557066277235357456075674827487537415284078158368256966167842301225004081597715637657569491873771057711561855489996553013334207638130345252132558089012384670985181728340579947171654572031144375450178207036553192903678836747656978678216927465412525030891775746996628871894791654575770231918373630119911803592620328144835061691315268320318392280748520471378379365057476745529137003585051978058614092272255471579439263600444706058105908790379716682852456030102716717596135895489949629662383640949561553714869440917461976152750464091491686668731206180713317027515847715005050920359553140465893139195049386569404285356409105932446461128554841105245993663711271804730338239469471010165923680547793771128783237080478404739531432724773277098342113802583244391601967510725509637619745477653153712362473812048499165163852213631941133864348137091945001321527343276518708872141274409628909956599757479942289283126337959211353291461870114300455679142172775547094471294270897094351907396996225775615708342506453378756922777010495364087524697870498663983806386737566458832369975494401252572126111767203519036689734401584520200427373741631116104649229044265821276164079184364498482064408375332338976625644821646178666496050409409778675901076170076122775378358431416082523127395312412887647653927097054247448702864580278952561567158950308059946583610708306766941451659744300306143471176545002402568361119849462331000466501481041846607080950690337167822372926021349529791574817707927313800891146635058173111581582672823203459877355660986895904834787242784210999493425912145914284166738914606078051536608809328878586075598212401265768710923417549631362864280821110472740992121877284142377891072704739414569551168552347006007053998857854465750704500365249825077590610562418491875771096581416479298348598529826989707290912065552050059944184726735846774921757867754464806880487043457611883869453974726566775501252703731340101519237597943120809396254864803452117212023054082307596129509341621556556813223466544628429189413891730038797234586598802252977113609552262645199983305127243766484340382328307291386843395654310794031764614126677441131002682907141901658223410136743488459064312932359454073431818429205579190345412462460242996550035707648035931285977025227137971089265075503803446654310817985867239867405022036020241935924111935158848539028373823308139615611265095689918625764177168914218294938677789233718795599259882557740455912005516731928047960299541952424485052982232336805311248680270978055022509419574410065846602857131665007712279164944749429776898366658170256804175543744092596112106421188817863196616168288963985537723904129320887844925373176594200518613024820888545211994140538188302825860521869032583086264576125702668526554825222269909048353048268556279885283722349976801652139782293009060689754458965082586332679018865939598716157214313569553500760256742385972919018959526756151469183583424636490783568707401790528328590970471775012022110249143332374232703981954389406727916022094558093716892587429515168763039678908515799182887150519748233832545946138203582953854153928747256414666099246604817672425450747181888792762166332817791989131308365303384838393302406306684838225524704467664017408428222122671397234616278985771779457858718676650798110619814561120256
end BoxData
open BoxData
def lowerBZ (a r i j : ℕ) : ℤ :=
  let v := fieldAt lowerSel (40*i+j) 8
  let c := fieldAt lowerCoef (10*v+5*a+min r 4) 10
  (fieldAt lowerN c 52 : ℤ) - 2251799813685248
def lowerRZ (t i k : ℕ) : ℤ :=
  (fieldAt lowerR ((40*t+i)*46+k) 17 : ℤ) - 65536
noncomputable def lowerB (a : Fin 2) (r : ℕ) (i : Fin 46) (j : Fin 40) : ℝ :=
  (lowerBZ a.val r i.val j.val : ℝ) / 24000000000000
noncomputable def lowerErr (i : Fin 46) : ℝ := if 35 ≤ i.val then 11/200 else 0
end MOtie
end

-- Bernstein
section
noncomputable section
namespace MOtie
open Finset
def basis (n r : ℕ) (y : ℝ) : ℝ :=
  (n.choose r : ℝ) * y^r * (1-y)^(n-r)
def approx {m n : ℕ} (x y : ℝ) (B : Fin 2 → ℕ → Fin m → Fin n → ℝ)
    (i : Fin m) (j : Fin n) : ℝ :=
  (1-x) * (∑ r ∈ range 5, basis 4 r y * B 0 r i j) +
    x * (∑ r ∈ range 5, basis 4 r y * B 1 r i j)
def combined {m n : ℕ} (B : Fin 2 → ℕ → Fin m → Fin n → ℝ)
    (R : Fin 2 → Fin n → Fin m → ℝ) (a : Fin 2) (r : ℕ)
    (i j : Fin n) : ℝ :=
  ((5-(r:ℝ))/5) * (∑ k, R 0 i k * B a r k j) +
    ((r:ℝ)/5) * (∑ k, R 1 i k * B a (r-1) k j)
namespace Bernstein
variable {m n : ℕ}
lemma total (y : ℝ) : ∑ r ∈ range 6, basis 5 r y = 1 := by
  norm_num [sum_range_succ, basis, Nat.choose]
  ring
lemma elevation (y : ℝ) (f g : ℕ → ℝ) :
    (∑ r ∈ range 6, basis 5 r y * (((5-(r:ℝ))/5)*f r + ((r:ℝ)/5)*g (r-1))) =
      (1-y)*(∑ r ∈ range 5, basis 4 r y * f r) +
        y*(∑ r ∈ range 5, basis 4 r y * g r) := by
  norm_num [sum_range_succ, basis, Nat.choose]
  ring
lemma mix {x u v d : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hu : |u| ≤ d) (hv : |v| ≤ d) :
    |(1-x)*u+x*v| ≤ d := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hx.2),abs_of_nonneg hx.1]
  nlinarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hx.2),
    mul_le_mul_of_nonneg_left hv hx.1]
lemma weighted {y d : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) (f : ℕ → ℝ)
    (h : ∀ r : ℕ, r ≤ 5 → |f r| ≤ d) :
    |∑ r ∈ range 6, basis 5 r y * f r| ≤ d := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ r ∈ range 6, basis 5 r y * d := by
      refine sum_le_sum ?_
      intro r hr
      have hb : 0 ≤ basis 5 r y :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy.1 _))
          (pow_nonneg (sub_nonneg.mpr hy.2) _)
      rw [abs_mul,abs_of_nonneg hb]
      exact mul_le_mul_of_nonneg_left (h _ (by have := mem_range.mp hr; omega)) hb
    _ = d := by rw [← sum_mul,total,one_mul]
lemma evaluate (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (v : Fin n → ℝ) (i : Fin m) :
    A v i = ∑ j, A (fun k => if k=j then 1 else 0) i * v j := by
  have he : v = ∑ j, v j • (fun k : Fin n => if k=j then (1:ℝ) else 0) := by
    funext j
    simp [Finset.sum_apply]
  conv_lhs => rw [he,map_sum,Finset.sum_apply]
  simp [map_smul, mul_comm]
lemma apply_abs {N : ℕ} (u v : Fin N → ℝ) {M : ℝ} (hv : ∀ j, |v j| ≤ M) :
    |∑ j, u j * v j| ≤ (∑ j, |u j|) * M := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  exact sum_le_sum (fun j _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _))
def mean (x y : ℝ) (f : Fin 2 → ℕ → ℝ) :=
  (1-x) * (∑ r ∈ range 6, basis 5 r y * f 0 r) + x * (∑ r ∈ range 6, basis 5 r y * f 1 r)
lemma mean_add (x y : ℝ) (f g : Fin 2 → ℕ → ℝ) :
    mean x y (fun a r => f a r + g a r) = mean x y f + mean x y g := by
  simp only [mean,mul_add,sum_add_distrib]
  ring
lemma mean_sub (x y : ℝ) (f g : Fin 2 → ℕ → ℝ) :
    mean x y (fun a r => f a r - g a r) = mean x y f - mean x y g := by
  simp only [mean,mul_sub,sum_sub_distrib]
  ring
lemma mean_mul (x y : ℝ) (f : Fin 2 → ℕ → ℝ) (z : ℝ) :
    mean x y (fun a r => f a r*z) = mean x y f*z := by
  simp only [mean,← mul_assoc,← sum_mul]
  ring
lemma mean_const (x y z : ℝ) : mean x y (fun _ _ => z) = z := by
  simp only [mean,← sum_mul,total]
  ring
lemma mean_sum (x y : ℝ) (f : Fin 2 → ℕ → Fin n → ℝ) :
    mean x y (fun a r => ∑ i, f a r i) =
      ∑ i, mean x y (fun a r => f a r i) := by
  unfold mean
  simp only [mul_sum,sum_add_distrib]
  rw [sum_comm (s:=range 6) (t:=(univ : Finset (Fin n))),
      sum_comm (s:=range 6) (t:=(univ : Finset (Fin n)))]
lemma mean_abs (x y d : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (f : Fin 2 → ℕ → ℝ) (hf : ∀ a, ∀ r ≤ 5, |f a r| ≤ d) :
    |mean x y f| ≤ d :=
  mix hx (weighted hy (f 0) (hf 0)) (weighted hy (f 1) (hf 1))
lemma move_left (y : ℝ) (R : Fin m → ℝ) (U : ℕ → Fin m → ℝ) :
    (∑ r ∈ range 5, basis 4 r y * ∑ k, R k * U r k) =
      ∑ k, R k * (∑ r ∈ range 5, basis 4 r y * U r k) := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun r _ => by ring
lemma mean_combined (x y : ℝ) (B : Fin 2 → ℕ → Fin m → Fin n → ℝ)
    (R : Fin 2 → Fin n → Fin m → ℝ) (i j : Fin n) :
    mean x y (fun a r => combined B R a r i j) =
      (1-y)*(∑ k, R 0 i k * approx x y B k j) + y*(∑ k, R 1 i k * approx x y B k j) := by
  let V (a t : Fin 2) := ∑ k, R t i k * (∑ r ∈ range 5, basis 4 r y * B a r k j)
  have h1 (a : Fin 2) : (∑ r ∈ range 6, basis 5 r y * combined B R a r i j) =
      (1-y) * V a 0 + y * V a 1 := by
    unfold combined V
    rw [elevation y (fun r => ∑ k, R 0 i k * B a r k j)
      (fun r => ∑ k, R 1 i k * B a r k j)]
    rw [move_left y (R 0 i) (fun r k => B a r k j),move_left y (R 1 i) (fun r k => B a r k j)]
  have h2 (t : Fin 2) : (∑ k, R t i k * approx x y B k j) = (1-x)*V 0 t + x*V 1 t := by
    unfold V approx
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [mean,h1,h1,h2,h2]
  ring
lemma act (x y : ℝ) (B : Fin 2 → ℕ → Fin m → Fin n → ℝ)
    (R : Fin 2 → Fin n → Fin m → ℝ) (i : Fin n) (v : Fin n → ℝ) :
    mean x y (fun a r => ∑ j, ((if i=j then 1 else 0) - combined B R a r i j) * v j) =
      v i - ((1-y)*(∑ k, R 0 i k * ∑ j, approx x y B k j * v j) +
        y*(∑ k, R 1 i k * ∑ j, approx x y B k j * v j)) := by
  have hm (t : Fin 2) :
      (∑ j, (∑ k, R t i k * approx x y B k j) * v j) =
       ∑ k, R t i k * ∑ j, approx x y B k j * v j := by
    simp only [sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  rw [mean_sum]
  simp only [mean_mul,mean_sub,mean_const,mean_combined,sub_mul,add_mul,sum_sub_distrib,
    sum_add_distrib]
  simp only [ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
  simp only [mul_assoc,← mul_sum]
  rw [hm,hm]
lemma error_row (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (Y : Fin m → Fin n → ℝ) (v : Fin n → ℝ)
    (M : ℝ) (hM : 0 ≤ M) (hv : ∀ j, |v j| ≤ M)
    (err : Fin m → ℝ)
    (hB : ∀ i, ∑ j, |A (fun k => if k=j then 1 else 0) i - Y i j| ≤ err i)
    (u : Fin m → ℝ) :
    |(∑ i, u i * ∑ j, Y i j * v j) - (∑ i, u i * A v i)| ≤
      (∑ i, |u i| * err i)*M := by
  rw [abs_sub_comm, ← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  rw [← mul_sub,abs_mul,mul_assoc, evaluate A v, ← sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  simp only [← sub_mul]
  exact (apply_abs (fun j => A (fun k => if k=j then 1 else 0) i - Y i j) v hv).trans
    (mul_le_mul_of_nonneg_right (hB i) hM)
end Bernstein
open Bernstein
theorem bernstein_bound {m : ℕ} (A : (Fin 40 → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (x y b : ℝ) (B : Fin 2 → ℕ → Fin m → Fin 40 → ℝ)
    (R : Fin 2 → Fin 40 → Fin m → ℝ) (err : Fin m → ℝ)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hB : ∀ i, ∑ j, |A (fun k => if k=j then 1 else 0) i - approx x y B i j| ≤ err i)
    (hr : ∀ t i, ∑ k, |R t i k| ≤ b)
    (hc : ∀ a : Fin 2, ∀ r : ℕ, r ≤ 5 → ∀ t i,
      (∑ j, |(if i=j then 1 else 0) - combined B R a r i j|) +
        (∑ k, |R t i k| * err k) ≤ 3/5)
    (v : Fin 40 → ℝ) (d : ℝ) (hd : 0 ≤ d) (h : ∀ i, |A v i| ≤ d) :
    ∀ j, |v j| ≤ 5/2*b*d := by
  obtain ⟨i,_,hi⟩ := exists_max_image (univ : Finset (Fin 40)) (fun j => |v j|) univ_nonempty
  let M := |v i|
  have hM : 0 ≤ M := abs_nonneg _
  have hv (j) : |v j| ≤ M := hi j (mem_univ _)
  let U (t : Fin 2) := ∑ k, R t i k * A v k
  let W (t : Fin 2) := ∑ k, R t i k * ∑ j, approx x y B k j * v j
  let Q (a : Fin 2) (r : ℕ) :=
    ∑ j, ((if i=j then 1 else 0) - combined B R a r i j) * v j
  have hu (t : Fin 2) : |U t| ≤ b*d :=
    (apply_abs (R t i) (A v) h).trans (mul_le_mul_of_nonneg_right (hr t i) hd)
  have hw (t : Fin 2) : |W t - U t| ≤ (∑ k, |R t i k| * err k)*M :=
    error_row A (approx x y B) v M hM hv err hB (R t i)
  have hq (t : Fin 2) (a : Fin 2) (r : ℕ) (hr' : r ≤ 5) :
      |Q a r + W t| ≤ 3/5*M + b*d := by
    rw [show Q a r + W t = Q a r + (W t - U t) + U t by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ (hu t))
    refine (abs_add_le _ _).trans ?_
    have hg := apply_abs (fun j => (if i=j then 1 else 0) - combined B R a r i j) v hv
    exact (add_le_add hg (hw t)).trans (by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (hc a r hr' t i) hM)
  have hmean (t : Fin 2) :
      |v i - ((1-y)*W 0 + y*W 1) + W t| ≤ 3/5*M + b*d := by
    have he := mean_abs x y (3/5*M+b*d) hx hy (fun a r => Q a r + W t) (hq t)
    rw [mean_add x y Q (fun _ _ => W t), mean_const] at he
    unfold Q at he
    rw [Bernstein.act] at he
    exact he
  have hfinal := mix hy (hmean 0) (hmean 1)
  rw [show (1-y)*(v i-((1-y)*W 0+y*W 1)+W 0)+
       y*(v i-((1-y)*W 0+y*W 1)+W 1) = v i by ring] at hfinal
  change M ≤ 3/5*M + b*d at hfinal
  exact fun j => (hv j).trans (by linarith only [hfinal])
end MOtie
end
end

-- TieFixed
section
namespace MOtie.Fixed
open Finset MOthree.Mark
def yWord : ℕ := 1922794751500341802756553619842259199215173921990284727721926820903266262915474706103203038280863184334128052578988977759274486818784370389086815641979049519237025113028202550884156631193150809142702630631442184049363047504256360548863528695812279867899715999888044828393379681738697625317048090616829982818122623983412368689316615536554996951804725807982807772832271611015610412133590395738244996412102537103765069626853137562802638908338656818318625090237566095423227889215864608267084550610706387162455199297796931024695351324590674157581891514710575706627779467085005196962093751370381790660399758104836248732696389287762785328464696480545642073510845247535010117287085119125136687677349222912172426457563387849837212718377578804341400268966858431167012514308106554080220995307027922473837296519791837064186241876632067663486904185839057531156269719208658358166899364629040737859889303094268316071242716238793110707036160
def fWord : ℕ := 4536251586981960081771552375132171041571758374956295956624292170368772970605405316742163042133754773575885656561144284567026859176922377481122112373178214946017094150252401438497868634838746195794565029632952562585544136938845383284358082473641678667413778527416527003172194238172855889081867371093028104783543820851512528139969224198903789160219012704880189525218232542333338181246540521407323560483783979843594180000687203383758316820976587004865032949678144612718816562646253912518612305869948982196159247368738908637046245876197245529300082110866586926103537054974830622202340543602155399838694341581973482683153347589899859654431924514163482768220793217236926144365894684480903362881691897901666083789718361447149656251649811712006672896611764174166402748854808565131255641567318364138930138139162410090868623884987330376046852644029909334510167979019465767669737672315682974545159932412017605031866496529961000229971510466080575846131992506130496527374271817785264121306361490128909597161187546092404618031697906554057335077802134339077002441454236925039928966263628520794488017573302654701000818618036282285612530257691738564142012996606147957652812
def yCorner (up : Bool) (a b r j : ℕ) : ℤ :=
  (BoxData.fieldAt yWord (((((if up then 4 else 0) + 2*a+b)*4)+r)*6+j) 16 : ℤ) - 32768
def fCorner (i j : ℕ) : ℤ :=
  (BoxData.fieldAt fWord (40*i+j) 16 : ℤ) - 32768
def den (up : Bool) : ℤ := if up then 7962624 else 24000000000000
def factor (up : Bool) : ℤ := if up then 243 else 732421875
def powerCtrl : Bool → ℕ → ℕ → ℤ
  | false, 0, 0 => 24000000000000
  | false, 1, 0 => 24000000000000
  | false, 1, 1 => 336000000000
  | false, 2, 0 => 24000000000000
  | false, 2, 1 => 672000000000
  | false, 2, 2 => 12544000000
  | false, 3, 0 => 24000000000000
  | false, 3, 1 => 1008000000000
  | false, 3, 2 => 37632000000
  | false, 3, 3 => 1053696000
  | false, 4, 0 => 24000000000000
  | false, 4, 1 => 1344000000000
  | false, 4, 2 => 75264000000
  | false, 4, 3 => 4214784000
  | false, 4, 4 => 236027904
  | true, 0, 0 => 7962624
  | true, 1, 0 => 7962624
  | true, 1, 1 => 165888
  | true, 2, 0 => 7962624
  | true, 2, 1 => 331776
  | true, 2, 2 => 9216
  | true, 3, 0 => 7962624
  | true, 3, 1 => 497664
  | true, 3, 2 => 27648
  | true, 3, 3 => 1152
  | true, 4, 0 => 7962624
  | true, 4, 1 => 663552
  | true, 4, 2 => 55296
  | true, 4, 3 => 4608
  | true, 4, 4 => 384
  | _, _, _ => 0
def gramCtrl (up : Bool) (r j : ℕ) : Sparse → ℤ
  | [] => 0
  | p::ps =>
      (if p.1%40=j then p.2 * powerCtrl up r (p.1/40) else 0) + gramCtrl up r j ps
def rawSlot (l : FaceSel) (i : ℕ) : ℕ :=
  classIndex l.1 (min l.2.val i) (max l.2.val i)
def faceCtrl (l : FaceSel) (j : ℕ) (v : ℕ → ℤ) : ℤ :=
  ([0,1,2,3,4,5].map fun k => if rawSlot l k = j then v k else 0).sum
def bottomCtrl (up : Bool) (a b i j : ℕ) : ℤ :=
  if up then
    if i < 37 then
      let l := labelT (i-23)
      faceCtrl l j (yCorner true a b l.1)
    else fCorner (i-37) j
  else if i < 35 then
    faceCtrl (labelT (i-23)) j (fun k => if k=0 then 8192 else 0)
  else
    let l := labelJoint (i-35)
    faceCtrl l j (yCorner false a b l.1)
def ctrl (up : Bool) (a r i j : ℕ) : ℤ :=
  if i < 23 then gramCtrl up r j (rows i)
  else factor up * ((4-(r:ℤ))*bottomCtrl up a 0 i j + r * bottomCtrl up a 1 i j)
def bz (up : Bool) : ℕ → ℕ → ℕ → ℕ → ℤ := lowerBZ
def height (up : Bool) : ℕ := if up then 43 else 46
def testCtrl (up : Bool) : Bool :=
  (List.range (height up)).all fun i =>
    (List.range 40).all fun j =>
      (List.range 2).all fun a =>
        (List.range 5).all fun r => decide (bz up a r i j = ctrl up a r i j)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem testLower : testCtrl false = true := by decide +kernel
theorem ctrl_ok (up : Bool) (ok : testCtrl up = true) {a r i j : ℕ} (ha : a < 2) (hr : r < 5)
    (hi : i < height up) (hj : j < 40) : bz up a r i j = ctrl up a r i j := by
  have ht := ok
  simp only [testCtrl,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ht
  exact ht i hi j hj a ha r hr
theorem rows_bound (i : Fin 23) : ∀ v ∈ rows i.val, v.1/40 ≤ 4 := by
  have ht : ((List.range 23).all fun j => (rows j).all fun v => decide (v.1/40≤4)) = true := by
    decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at ht
  exact ht i.val i.isLt
end MOtie.Fixed
end

-- TieApprox
section
noncomputable section
namespace MOtie.Fixed
open Finset MOthree.Mark
def cap (up : Bool) (y : ℝ) := if up then y/12 else y*(7/125)
set_option maxHeartbeats 2000000 in
lemma monomial (up : Bool) (y : ℝ) {k : ℕ} (hk : k ≤ 4) :
    (∑ r ∈ range 5, basis 4 r y * ((powerCtrl up r k : ℝ) / den up)) = cap up y ^ k := by
  cases up <;> interval_cases k <;>
    norm_num [basis,sum_range_succ,Nat.choose,powerCtrl,cap,den] <;> ring
def vec (j : Fin 40) : Fin 40 → ℝ := fun k => if k = j then 1 else 0
lemma gram_exact (up : Bool) (y : ℝ) (j : Fin 40) (s : Sparse) (hs : ∀ v ∈ s, v.1/40 ≤ 4) :
    (∑ r ∈ range 5, basis 4 r y * ((gramCtrl up r j.val s : ℝ) / den up)) =
      lin (exponent (cap up y) (vec j)) s := by
  induction s with
  | nil => simp [lin,gramCtrl]
  | cons v s ih =>
    have hi := ih (fun w hw => hs w (List.mem_cons_of_mem v hw))
    have hk := hs v (by simp)
    rw [show lin (exponent (cap up y) (vec j)) (v :: s) =
          (v.2:ℝ) * exponent (cap up y) (vec j) v.1 + lin (exponent (cap up y) (vec j)) s by
          simp [lin]]
    simp only [gramCtrl, Int.cast_add, add_div,mul_add,sum_add_distrib,hi]
    apply congrArg (· + lin (exponent (cap up y) (vec j)) s)
    by_cases hv : v.1 % 40 = j.val
    · simp only [hv, if_true,Int.cast_mul, exponent,vec,Fin.ext_iff, mul_one]
      rw [← monomial up y hk, Finset.mul_sum]
      apply sum_congr rfl
      intro r _
      ring
    · simp [hv,exponent,vec,Fin.ext_iff]
def BReal (up : Bool) (a : Fin 2) (r : ℕ) (i : Fin (height up)) (j : Fin 40) :=
  (bz up a.val r i.val j.val : ℝ)/den up
lemma top (up : Bool) (ok : testCtrl up = true) (x y : ℝ) (i : Fin (height up)) (j : Fin 40) (hi : i.val < 23) :
    approx x y (BReal up) i j = gramMap (cap up y) (vec j) ⟨i.val,hi⟩ := by
  have he (a : Fin 2) : (∑ r ∈ range 5, basis 4 r y * BReal up a r i j) =
      gramMap (cap up y) (vec j) ⟨i.val,hi⟩ := by
    rw [gramMap_eval,← gram_exact up y _ _ (rows_bound ⟨i.val,hi⟩)]
    apply sum_congr rfl
    intro r hr
    simp only [BReal, ctrl_ok up ok a.isLt (mem_range.mp hr) i.isLt j.isLt,ctrl, if_pos hi]
  unfold approx
  rw [he,he]
  ring
lemma elevate (up : Bool) (y : ℝ) (v w : ℤ) :
    (∑ r ∈ range 5, basis 4 r y *
      (((factor up * ((4-(r:ℤ))*v + r*w) : ℤ):ℝ) / den up)) =
      (1-y)*((v : ℝ)/8192)+ y*((w : ℝ)/8192) := by
  cases up <;> norm_num [basis,sum_range_succ,Nat.choose,factor,den] <;> ring
def mix (x y : ℝ) (f : ℕ → ℕ → ℤ) : ℝ :=
  (1-x)*((1-y)*((f 0 0:ℝ)/8192)+y*((f 0 1:ℝ)/8192)) +
  x*((1-y)*((f 1 0:ℝ)/8192)+y*((f 1 1:ℝ)/8192))
lemma bottom (up : Bool) (ok : testCtrl up = true) (x y : ℝ) (i : Fin (height up)) (j : Fin 40) (hi : ¬ i.val < 23) :
    approx x y (BReal up) i j = mix x y (fun a b => bottomCtrl up a b i.val j.val) := by
  have he (a : Fin 2) : (∑ r ∈ range 5, basis 4 r y * BReal up a r i j) =
      (1-y)*((bottomCtrl up a.val 0 i.val j.val:ℝ)/8192)+
      y*((bottomCtrl up a.val 1 i.val j.val:ℝ)/8192) := by
    rw [← elevate up y]
    apply sum_congr rfl
    intro r hr
    simp only [BReal, ctrl_ok up ok a.isLt (mem_range.mp hr) i.isLt j.isLt,ctrl, if_neg hi]
  unfold approx
  rw [he,he]
  rfl
end MOtie.Fixed
end
end

-- TieCorner
section
noncomputable section
namespace MOtie.Fixed
open Finset MOthree.Mark
def hat (up : Bool) (x y : ℝ) (r : ℕ) (j : Fin 6) : ℝ :=
  mix x y (fun a b => yCorner up a b r j.val)
def Close (up : Bool) (x y h B C : ℝ) : Prop :=
  ∀ r < 4, (∑ i : Fin 6, |markY 3 r h B C i - hat up x y r i|) ≤
          if up then 26/200 else 11/200
lemma slot (l : FaceSel) (j : Fin 40) (k : Fin 6) :
    stamp (vec j) l.1 l.2 k = if rawSlot l k.val = j.val then 1 else 0 := by
  change (if h : rawSlot l k.val < 40 then vec j ⟨rawSlot l k.val,h⟩ else 0) = _
  by_cases hk : rawSlot l k.val < 40
  · simp [hk,vec,Fin.ext_iff]
  · have hn : rawSlot l k.val ≠ j.val := by omega
    simp [hk,hn]
lemma face_act (l : FaceSel) (j : Fin 40) (v : ℕ → ℤ) :
    (faceCtrl l j.val v : ℝ)/8192 =
      act (vec j) l.1 (fun k => (v k.val:ℝ)/8192) l.2 := by
  have he (k : Fin 6) :
      ((if rawSlot l k.val = j.val then v k.val else 0 : ℤ):ℝ) /8192 =
      stamp (vec j) l.1 l.2 k * ((v k.val:ℝ)/8192) := by
    rw [slot]
    split <;> simp
  unfold act
  simp_rw [← he]
  simp [faceCtrl,Fin.sum_univ_succ,add_div]
lemma act_hat (up : Bool) (x y : ℝ) (l : FaceSel) (j : Fin 40) :
    mix x y (fun a b => faceCtrl l j.val (yCorner up a b l.1)) =
      act (vec j) l.1 (hat up x y l.1) l.2 := by
  unfold hat mix
  simp only [face_act,act,Finset.mul_sum,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro k _
  ring
lemma act_err (l : FaceSel) (u v : Fin 6 → ℝ) :
    (∑ j : Fin 40, |act (vec j) l.1 u l.2 - act (vec j) l.1 v l.2|) ≤
      ∑ k : Fin 6, |u k-v k| := by
  calc
    _ ≤ ∑ j : Fin 40, ∑ k : Fin 6, |stamp (vec j) l.1 l.2 k * (u k - v k)| := by
      apply sum_le_sum
      intro j _
      simp only [act,← Finset.sum_sub_distrib,← mul_sub]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro k _
      simp only [slot]
      by_cases hk : rawSlot l k.val < 40
      · let t : Fin 40 := ⟨rawSlot l k.val,hk⟩
        have he : ∀ j : Fin 40, rawSlot l k.val = j.val ↔ t=j := fun _ => ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
        simp [he,ite_mul,apply_ite abs]
      · have hn (j : Fin 40) : rawSlot l k.val ≠ j.val := by omega
        simp [hn]
def F : (Fin 40 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun X i := ∑ j : Fin 40, (fCorner i.val j.val:ℝ) / 8192 * X j
  map_add' X Y := by ext i; simp [mul_add,sum_add_distrib]
  map_smul' c X := by
    ext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    ring
lemma F_vec (i : Fin 6) (j : Fin 40) :
    F (vec j) i = (fCorner i.val j.val:ℝ)/8192 := by
  change (∑ k : Fin 40, (fCorner i.val k.val:ℝ)/8192 * vec j k) = _
  simp [vec,mul_ite]
lemma mix_const (x y : ℝ) (v : ℤ) : mix x y (fun _ _ => v) = (v : ℝ)/8192 := by
  unfold mix
  ring
lemma edge (h : ℝ) {r : ℕ} (hr : r < 3) :
    markY 2 r h 0 0 = fun k : Fin 6 => ((if k.val=0 then 8192 else 0 : ℤ):ℝ)/8192 := by
  funext k
  interval_cases r <;> fin_cases k <;> norm_num [markY,orbit,coordinate]
end MOtie.Fixed
end
end

-- TieLink
section
noncomputable section
namespace MOtie.Fixed
open Finset MOthree.Mark
lemma joint_act (h B C : ℝ) (X : Fin 40 → ℝ) (i : Fin 46) :
    jointMap h B C X i =
      if hi : i.val < 23 then gramMap h X ⟨i.val,hi⟩
      else if i.val < 35 then
        act X (labelT (i.val-23)).1 (markY 2 (labelT (i.val-23)).1 h 0 0) (labelT (i.val-23)).2
      else
        let l := labelJoint (i.val-35)
        act X l.1 (markY 3 l.1 h B C) l.2 := by
  have hs : (i.val-23 < 12) ↔ i.val < 35 := by omega
  have ht : i.val - 23 - 12 = i.val - 35 := by omega
  simp only [jointMap,tieStack,LinearMap.coe_mk,AddHom.coe_mk,jointNull,channel,hs,ht]
lemma lower_link (x y B C : ℝ) (hc : Close false x y (cap false y) B C) (i : Fin 46) :
    (∑ j : Fin 40, |jointMap (cap false y) B C (vec j) i - approx x y lowerB i j|) ≤
      lowerErr i := by
  change (∑ j : Fin 40, |jointMap (cap false y) B C (vec j) i - approx x y (BReal false) i j|) ≤ _
  by_cases hi : i.val < 23
  · have ht : ¬ 35 ≤ i.val := by omega
    simp [joint_act, hi, top false testLower x y i _ hi,lowerErr,ht]
  simp only [joint_act,dif_neg hi,bottom false testLower x y i _ hi,bottomCtrl,Bool.false_eq_true,if_false]
  by_cases ht : i.val < 35
  · have hp : (labelT (i.val - 23)).1 < 3 := by
      have hb : i.val-23 ≤ 11 := by omega
      generalize i.val-23=t at *
      interval_cases t <;> decide
    simp only [if_pos ht,mix_const,face_act,edge _ hp,sub_self,abs_zero,sum_const_zero]
    simp [lowerErr,show ¬35 ≤ i.val by omega]
  · let l := labelJoint (i.val-35)
    have hp : l.1 < 4 := by
      unfold l
      have hb : i.val-35 ≤ 10 := by omega
      generalize i.val-35=t at *
      interval_cases t <;> decide
    simp only [if_neg ht,act_hat]
    exact (act_err l _ _).trans (by simpa [lowerErr,show 35 ≤ i.val by omega] using hc l.1 hp)
end MOtie.Fixed
end
end

-- TieRank
section
namespace MOtie
open Module LinearMap
abbrev Line (n : ℕ) := Fin n → ℝ
theorem rank_solution {n m b a t : ℕ}
    (G : Line n →ₗ[ℝ] Line m) (C : Line n →ₗ[ℝ] Line b)
    (D : Line m →ₗ[ℝ] Line a) (F : Line n →ₗ[ℝ] Line t)
    (ha : a ≤ m) (hd : m + b + t = n + a)
    (ho : Function.Surjective D)
    (hz : ∀ x, C x = 0 → D (G x) = 0)
    (hi : ∀ x, G x = 0 → C x = 0 → F x = 0 → x = 0)
    (v : Line m) (hv : D v = 0) (w : Line t) :
    ∃ x, G x = v ∧ C x = 0 ∧ F x = w := by
  let A : C.ker →ₗ[ℝ] D.ker :=
    (G.comp C.ker.subtype).codRestrict D.ker
      (fun x => mem_ker.mpr (hz x (mem_ker.mp x.property)))
  let H : C.ker →ₗ[ℝ] D.ker × Line t := A.prod (F.comp C.ker.subtype)
  have hH : Function.Injective H := by
    intro x y he
    have hp : G x = G y := congrArg (fun z => (z.1 : Line m)) he
    have hq : F x = F y := congrArg Prod.snd he
    have h := hi (x.val - y.val)
      (by rw [map_sub, hp, sub_self])
      (by rw [map_sub, mem_ker.mp x.property, mem_ker.mp y.property, sub_self])
      (by rw [map_sub, hq, sub_self])
    exact Subtype.ext (sub_eq_zero.mp h)
  have c := C.finrank_range_add_finrank_ker
  have d := D.finrank_range_add_finrank_ker
  have l := C.range.finrank_le
  rw [range_eq_top.mpr ho] at d
  simp only [Line, finrank_top, finrank_pi, Fintype.card_fin] at c d l
  have eq : finrank ℝ C.ker = finrank ℝ (D.ker × Line t) := by
    refine le_antisymm (finrank_le_finrank_of_injective hH) ?_
    rw [finrank_prod]
    simp only [Line, finrank_pi, Fintype.card_fin]
    omega
  obtain ⟨x,hx⟩ := (injective_iff_surjective_of_finrank_eq_finrank eq).mp hH
    (⟨v,mem_ker.mpr hv⟩,w)
  exact ⟨x,congrArg (fun z => (z.1 : Line m)) hx,mem_ker.mp x.property,congrArg Prod.snd hx⟩
end MOtie
end

-- TiePack
section
noncomputable section
namespace MOtie
open MOthree.Mark
def radix : ℤ := 2^24
def mass : Row → ℤ
  | [] => 0
  | c::cs => |c|+mass cs
def roll : Row → ℤ
  | [] => 0
  | c::cs => c+radix*roll cs
lemma mass_ge (z : Row) : 0 ≤ mass z := by
  induction z with
  | nil => exact le_rfl
  | cons c cs h => exact add_nonneg (abs_nonneg c) h
lemma mass_plus (a b : Row) : mass (plus a b) ≤ mass a+mass b := by
  induction a generalizing b with
  | nil => simp [plus,mass]
  | cons c cs h =>
    cases b with
    | nil => simp [plus,mass]
    | cons d ds =>
      simp only [plus,mass]
      linarith only [h ds,abs_add_le c d]
lemma mass_scale (c : ℤ) (a : Row) : mass (scale c a) = |c| * mass a := by
  unfold scale
  induction a with
  | nil => simp [mass]
  | cons d ds h => simp only [List.map_cons,mass,h,abs_mul,mul_add]
lemma roll_plus (a b : Row) : roll (plus a b) = roll a+roll b := by
  induction a generalizing b with
  | nil => simp [plus,roll]
  | cons c cs h =>
    cases b with
    | nil => simp [plus,roll]
    | cons d ds =>
      rw [plus,roll,h,roll,roll]
      ring
lemma roll_scale (c : ℤ) (a : Row) : roll (scale c a) = c*roll a := by
  unfold scale
  induction a with
  | nil => simp [roll]
  | cons d ds h => simp only [List.map_cons,roll,h]; ring
def code (seq : ℕ → ℤ) : Sparse → ℤ
  | [] => 0
  | (i,c)::qs => c*seq i+code seq qs
def limit (seq : ℕ → ℤ) : Sparse → ℤ
  | [] => 0
  | (i,c)::qs => |c| * seq i+limit seq qs
lemma roll_project (M : ℕ → Row) (a : Sparse) :
    roll (project M a) = code (fun i => roll (M i)) a := by
  induction a with
  | nil => rfl
  | cons p xs h =>
    rcases p with ⟨i,c⟩
    rw [project,roll_plus,h,roll_scale,code]
lemma mass_project (M : ℕ → Row) (a : Sparse) :
    mass (project M a) ≤ limit (fun i => mass (M i)) a := by
  induction a with
  | nil => exact le_rfl
  | cons p xs h =>
    rcases p with ⟨i,c⟩
    rw [project,limit]
    apply (mass_plus _ _).trans
    rw [mass_scale]
    exact add_le_add_right h _
lemma radix_inj (z : Row) (h : roll z = 0) (hb : mass z < radix) (x : RSeq) :
    dot z x = 0 := by
  induction z generalizing x with
  | nil => rfl
  | cons c cs ih =>
    rw [roll] at h
    rw [mass] at hb
    have hd : c = radix * (-roll cs) := by linarith only [h]
    have hr : roll cs = 0 := by
      by_contra he
      have h1 : (1:ℤ) ≤ |-roll cs| := by
        rw [abs_neg]; exact Int.one_le_abs he
      have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ radix by norm_num [radix])
      have heq : |c| = radix * |-roll cs| := by rw [hd,abs_mul,abs_of_nonneg (by norm_num [radix] : 0 ≤ radix)]
      linarith only [hm,heq,mass_ge cs,hb]
    have hc : c=0 := by rw [hr,mul_zero,add_zero] at h; exact h
    rw [dot,ih (by exact hr) (by linarith only [hb,abs_nonneg c]) (sh x),hc]
    simp
lemma mass_unit (j : ℕ) : mass (unit j) = 1 := by
  induction j with
  | zero => simp [mass,unit]
  | succ j ih => simp [mass,unit,ih]
lemma roll_unit (j : ℕ) : roll (unit j) = radix^j := by
  induction j with
  | zero => simp [roll,unit]
  | succ j ih => simp [roll,unit,ih,pow_succ',radix]
def packedEqual (A B : Sparse) : Prop :=
  code (fun j => radix^j) A = code (fun j => radix^j) B ∧
  limit (fun _ => 1) A + limit (fun _ => 1) B < radix
instance (A B : Sparse) : Decidable (packedEqual A B) := by
  unfold packedEqual
  infer_instance
lemma packedEqual.lin_eq {A B : Sparse} (h : packedEqual A B) (x : RSeq) :
    lin x A = lin x B := by
  let S := plus (project unit A) (scale (-1) (project unit B))
  have he : roll S = 0 := by
    simpa only [S,roll_plus,roll_scale,roll_project,roll_unit,h.1,neg_one_mul,
      add_neg_cancel] using (rfl : (0:ℤ) = 0)
  have hm : mass S < radix := by
    refine lt_of_le_of_lt (mass_plus _ _) ?_
    rw [mass_scale,abs_neg,abs_one,one_mul]
    exact lt_of_le_of_lt (add_le_add (mass_project unit A) (mass_project unit B))
      (by simpa only [mass_unit] using h.2)
  have hz := radix_inj S he hm x
  simp only [S,dot_plus,dot_scale,dot_lin] at hz
  push_cast at hz
  linarith only [hz]
end MOtie
end
end

-- TieStatDefs
section
noncomputable section
namespace MOtie
namespace Stat
def y (p h B C : ℝ) : ℕ → ℝ
  | 0 => (p+h)*(p+2*h)*C
  | 1 => (p+h)*(B+(p+2*h)*C)
  | 2 => 1+(p+h)*(2*B+(p+2*h)*C)
  | _ => 3+(p+h)*(3*B+(p+2*h)*C)
def z (p h B C : ℝ) : ℕ → ℝ
  | 0 => (1-p)*(1-p-h)*(1-p-2*h)*C
  | 1 => 3*(1-p)*(1-p-h)*(B+(p+2*h)*C)
  | 2 => 3*(1-p)*y p h B C 2
  | _ => p*y p h B C 3
def m (p h B C : ℝ) : ℝ :=
  let Y := y p h B C
  let Z := z p h B C
  Y 0*Z 0 + Y 1*Z 1 + Y 2*Z 2 + Y 3*Z 3
def t (p h B C : ℝ) : ℝ :=
  let Y := y p h B C
  let Z := z p h B C
  Y 0*Z 0*(Y 0)^2 + Y 1*Z 1*(Y 1)^2 + Y 2*Z 2*(Y 2)^2 + Y 3*Z 3*(Y 3)^2
def r (p h B C : ℝ) (i : ℕ) : ℝ :=
  z p h B C i * (m p h B C*(y p h B C i)^2 - t p h B C)
def f₁ (p h B C : ℝ) : ℝ :=
  let R := r p h B C
  R 1 + 2*R 2 + 3*R 3
def f₂ (p h B C : ℝ) : ℝ :=
  let R := r p h B C
  R 0 + R 1 + R 2 + R 3
def grad (p h m : ℝ) (Z : ℕ → ℝ) : ℕ → ℝ
  | 0 => 4*m*(Z 2+3*Z 3)
  | 1 => 4*m*(p+h)*(Z 1+2*Z 2+3*Z 3)
  | _ => 4*m*(p+h)*(p+2*h)*(Z 0+Z 1+Z 2+Z 3)
def g (p h B C : ℝ) : ℕ → ℝ := grad p h (m p h B C) (z p h B C)
end Stat
def triangleM (p h B C : ℝ) : Fin 3 → ℝ :=
  fun i => Stat.g p h B C i.val
def triangleT (p h B C : ℝ) : Fin 3 → ℝ :=
  fun i => Stat.grad p h 1 (fun j => Stat.z p h B C j * (Stat.y p h B C j)^2) i.val
def edgeM (p h : ℝ) : Fin 3 → ℝ :=
  fun i => if i.val=0 then 4 else if i.val=1 then 8*(p+h) else 4*(p+h)*(p+2*h)
end MOtie
end
end

-- TieEvaluation
section
noncomputable section
namespace MOtie.Eval
open MOthree.Mark
def base : ℤ := 2^64
def digits : Row → ℤ
  | [] => 0
  | c::cs => c+base*digits cs
private lemma digits_plus (a b : Row) : digits (plus a b) = digits a + digits b := by
  induction a generalizing b with
  | nil => simp [plus,digits]
  | cons c cs h =>
    cases b with
    | nil => simp [plus,digits]
    | cons d ds => rw [plus,digits,h,digits,digits]; ring
private lemma digits_scale (c : ℤ) (a : Row) : digits (scale c a) = c*digits a := by
  unfold scale
  induction a with
  | nil => simp [digits]
  | cons d ds h => simp only [List.map_cons,digits,h]; ring
private lemma digits_unit (j : ℕ) : digits (unit j) = base^j := by
  induction j with
  | zero => simp [digits,unit]
  | succ j ih => simp [digits,unit,ih,pow_succ']
private lemma digits_zero (z : Row) (h : digits z = 0) (hb : mass z < base) (x : RSeq) :
    dot z x = 0 := by
  induction z generalizing x with
  | nil => rfl
  | cons c cs ih =>
    rw [digits] at h
    rw [mass] at hb
    have hd : c = base * (-digits cs) := by linarith only [h]
    have hr : digits cs = 0 := by
      by_contra he
      have h1 : (1:ℤ) ≤ |-digits cs| := by
        rw [abs_neg]; exact Int.one_le_abs he
      have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ base by norm_num [base])
      have heq : |c| = base * |-digits cs| := by
        rw [hd,abs_mul,abs_of_nonneg (by norm_num [base] : 0 ≤ base)]
      linarith only [hm,heq,mass_ge cs,hb]
    have hc : c=0 := by rw [hr,mul_zero,add_zero] at h; exact h
    rw [dot,ih hr (by linarith only [hb,abs_nonneg c]) (sh x),hc]
    simp
structure J where
  i : ℕ
  j : ℕ
  k : ℕ
  mass : ℤ
  code : ℤ
def tag (i j k l : ℕ) : ℕ := i+17*j+68*k+272*l
def mon (z : ℤ) (i j k l : ℕ) : J := ⟨i,j,k,|z|,z*base^(tag i j k l)⟩
def cst (z : ℤ) : J := ⟨0,0,0,|z|,z⟩
def add (x y : J) : J :=
  ⟨max x.i y.i,max x.j y.j,max x.k y.k,x.mass+y.mass,x.code+y.code⟩
def mul (x y : J) : J :=
  ⟨x.i+y.i,x.j+y.j,x.k+y.k,x.mass*y.mass,x.code*y.code⟩
instance : Add J := ⟨add⟩
instance : Mul J := ⟨mul⟩
instance : Sub J := ⟨fun a b => a + cst (-1) * b⟩
instance (m : ℕ) : OfNat J m := ⟨cst m⟩
def H := mon 1 1 0 0 0
def B := mon 1 0 1 0 0
def C := mon 1 0 0 1 0
def P (l : ℕ) := mon 1 0 0 0 l
def Hpow (i : ℕ) := mon 1 i 0 0 0
private lemma add_mul (x y z : J) :
    (x+y)*z = x*z+y*z := by
  cases x; cases y; cases z
  change mul (add _ _) _ = add (mul _ _) (mul _ _)
  simp only [mul,add,_root_.add_mul,max_add_add_right]
private lemma mul_add (x y z : J) :
    x*(y+z) = x*y+x*z := by
  cases x; cases y; cases z
  change mul _ (add _ _) = add (mul _ _) (mul _ _)
  simp only [mul,add,_root_.mul_add,max_add_add_left]
private lemma mul_mon (z w : ℤ) (i j k l a b c d : ℕ) :
    mon z i j k l * mon w a b c d = mon (z*w) (i+a) (j+b) (k+c) (l+d) := by
  have he : tag (i+a) (j+b) (k+c) (l+d) = tag i j k l + tag a b c d := by
    unfold tag; omega
  change mul _ _ = _
  simp only [mon,mul,abs_mul,he,pow_add]
  congr 1
  ring
structure Env where
  h : ℝ
  b : ℝ
  c : ℝ
  p : ℝ
inductive Rep (e : Env) : J → ℝ → Prop
  | term (z : ℤ) (i j k l : ℕ) :
      Rep e (mon z i j k l) (z*e.h^i*e.b^j*e.c^k*e.p^l)
  | sum {x y : J} {u v : ℝ} : Rep e x u → Rep e y v → Rep e (x+y) (u+v)
variable {e : Env} {x y : J} {u v : ℝ}
private lemma Rep.times_term (hu : Rep e x u) (w : ℤ) (a b c d : ℕ) :
    Rep e (x * mon w a b c d) (u*(w*e.h^a*e.b^b*e.c^c*e.p^d)) := by
  induction hu with
  | term z i j k l =>
    rw [mul_mon]
    convert Rep.term (e:=e) (z*w) (i+a) (j+b) (k+c) (l+d) using 1
    push_cast
    simp only [pow_add]
    ring
  | sum _ _ i j => rw [add_mul,_root_.add_mul]; exact i.sum j
lemma Rep.times (hu : Rep e x u) (hv : Rep e y v) : Rep e (x*y) (u*v) := by
  induction hv with
  | term w a b c d => exact hu.times_term w a b c d
  | sum _ _ i j => rw [mul_add,_root_.mul_add]; exact i.sum j
lemma const (e : Env) (z : ℤ) : Rep e (cst z) z := by
  have t := Rep.term (e:=e) z 0 0 0 0
  simpa [mon,tag,cst] using t
lemma Rep.minus (hu : Rep e x u) (hv : Rep e y v) : Rep e (x-y) (u-v) := by
  change Rep e (x+cst (-1)*y) _
  simpa only [Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using
    hu.sum ((const e (-1)).times hv)
def seq (e : Env) (n : ℕ) :=
  e.h^(n%17)*e.b^(n/17%4)*e.c^(n/68%4)*e.p^(n/272)
def fits (x : J) : Prop := x.i < 17 ∧ x.j < 4 ∧ x.k < 4
private lemma Rep.row (hu : Rep e x u) (hs : fits x) :
    ∃ z : Row, digits z = x.code ∧ mass z ≤ x.mass ∧ dot z (seq e) = u := by
  induction hu with
  | term z i j k l =>
    change i < 17 ∧ j < 4 ∧ k < 4 at hs
    have h1 : tag i j k l % 17 = i := by unfold tag; omega
    have h2 : tag i j k l / 17 % 4 = j := by unfold tag; omega
    have h3 : tag i j k l / 68 % 4 = k := by unfold tag; omega
    have h4 : tag i j k l / 272 = l := by unfold tag; omega
    refine ⟨scale z (unit (tag i j k l)),?_,?_,?_⟩
    · rw [digits_scale,digits_unit]; rfl
    · rw [mass_scale,mass_unit,mul_one]; exact le_rfl
    · rw [dot_scale,dot_unit]
      simp only [seq,h1,h2,h3,h4]
      ring
  | @sum x y u v _ _ i j =>
    change max x.i y.i < 17 ∧ max x.j y.j < 4 ∧ max x.k y.k < 4 at hs
    simp only [max_lt_iff] at hs
    obtain ⟨a,h1,h2,h3⟩ := i ⟨hs.1.1,hs.2.1.1,hs.2.2.1⟩
    obtain ⟨b,k1,k2,k3⟩ := j ⟨hs.1.2,hs.2.1.2,hs.2.2.2⟩
    refine ⟨plus a b,?_,?_,?_⟩
    · rw [digits_plus,h1,k1]; rfl
    · exact (mass_plus a b).trans (add_le_add h2 k2)
    · rw [dot_plus,h3,k3]
def check (x y : J) : Prop :=
  fits (x+y) ∧ x.code = y.code ∧ x.mass+y.mass < base
instance (x y : J) : Decidable (check x y) := by unfold check fits; infer_instance
lemma Rep.eq (hu : Rep e x u) (hv : Rep e y v) (h : check x y) : u = v := by
  obtain ⟨z,hd,hm,he⟩ := (hu.minus hv).row (by
    change fits (x+cst (-1)*y)
    change max x.i (0+y.i) < 17 ∧ max x.j (0+y.j) < 4 ∧ max x.k (0+y.k) < 4
    rw [zero_add,zero_add,zero_add]
    exact h.1)
  change digits z = x.code + -1*y.code at hd
  change mass z ≤ x.mass + |(-1:ℤ)| * y.mass at hm
  rw [h.2.1,neg_one_mul,add_neg_cancel] at hd
  rw [abs_neg,abs_one,one_mul] at hm
  exact sub_eq_zero.mp (he.symm.trans (digits_zero z hd (hm.trans_lt h.2.2) (seq e)))
lemma rep_nat (e : Env) (n : ℕ) : Rep e (cst n) n := by simpa using const e n
lemma one (e : Env) : Rep e 1 1 := by exact_mod_cast rep_nat e 1
lemma zero (e : Env) : Rep e 0 0 := by exact_mod_cast rep_nat e 0
lemma two (e : Env) : Rep e 2 2 := by exact_mod_cast rep_nat e 2
lemma three (e : Env) : Rep e 3 3 := by exact_mod_cast rep_nat e 3
lemma four (e : Env) : Rep e 4 4 := by exact_mod_cast rep_nat e 4
lemma eight (e : Env) : Rep e 8 8 := by exact_mod_cast rep_nat e 8
lemma h (e : Env) : Rep e H e.h := by simpa [H] using Rep.term (e:=e) 1 1 0 0 0
lemma b (e : Env) : Rep e B e.b := by simpa [B] using Rep.term (e:=e) 1 0 1 0 0
lemma c (e : Env) : Rep e C e.c := by simpa [C] using Rep.term (e:=e) 1 0 0 1 0
lemma p (e : Env) : Rep e (P 1) e.p := by simpa [P] using Rep.term (e:=e) 1 0 0 0 1
lemma hp (e : Env) (i : ℕ) : Rep e (Hpow i) (e.h^i) := by
  simpa [Hpow] using Rep.term (e:=e) 1 i 0 0 0
lemma pp (e : Env) (i : ℕ) : Rep e (P i) (e.p^i) := by
  simpa [P] using Rep.term (e:=e) 1 0 0 0 i
def fs {α : Type} (a : List α) (f : α → J) := a.foldr (fun i v => f i + v) 0
lemma list {α : Type} {f : α → J} {g : α → ℝ} (a : List α)
    (w : ∀ i, Rep e (f i) (g i)) : Rep e (fs a f) (a.map g).sum := by
  induction a with
  | nil => exact zero e
  | cons i a ih => rw [List.map_cons,List.sum_cons]; exact (w i).sum ih
def vs (n : ℕ) (f : Fin n → J) := fs (List.finRange n) f
lemma vec {n : ℕ} {f : Fin n → J} {g : Fin n → ℝ}
    (w : ∀ i, Rep e (f i) (g i)) : Rep e (vs n f) (∑ i, g i) := by
  have t := list (List.finRange n) w
  rwa [← List.sum_toFinset _ (List.nodup_finRange n),List.toFinset_finRange] at t
end MOtie.Eval
end
namespace MOtie
theorem line_separation {n : ℕ} (f : Line n →ₗ[ℝ] ℝ)
    (h : ∀ x : ℝ, f (fun i => x^i.val) = 0) :
    ∀ v, f v = 0 := by
  classical
  let a (i : Fin n) : Line n := Pi.single i 1
  have expand (v : Line n) : f v = ∑ i, v i * f (a i) := by
    have ha : ∑ i, (v i) • a i = v := by
      ext j
      simp [a,Finset.sum_apply,Pi.single_apply]
    calc
      f v = f (∑ i, (v i) • a i) := congrArg f ha.symm
      _ = _ := by rw [map_sum]; simp [smul_eq_mul]
  let P := ∑ i : Fin n, Polynomial.C (f (a i)) * Polynomial.X^i.val
  have hp : P = 0 := by
    apply Polynomial.funext
    intro x
    have hx := h x
    rw [expand] at hx
    simp only [P,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_zero]
    rw [← hx]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hv (j : Fin n) : f (a j) = 0 := by
    have hpj := congrArg (fun q : Polynomial ℝ => q.coeff j.val) hp
    simpa [P,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,
      Fin.val_inj] using hpj
  intro v
  simp [expand v,hv]
end MOtie
noncomputable section
namespace MOtie
private def codedSlope : ℕ → ℕ → ℕ → ℕ × ℕ
  | 2,0,0 => (1,2048)
  | 2,1,0 => (1,4097)
  | 2,1,1 => (1,4096)
  | 2,2,0 => (1,4098)
  | 2,2,1 => (1,8193)
  | 2,2,2 => (2,154685933568)
  | 3,0,0 => (10,1362404789577633242004430128969927208292082033818490300657228473246576285696)
  | 3,0,1 => (18,3350965079536569596667075344925543670312836265940720415044327570398973513122524058472065305606633001485836443137540048601099755073696743424)
  | 3,0,2 => (19,112691617918022318513775013042848018761722780352411501176697166947305317213679825263699389718799746015198076255395920280756909213698397129897166912)
  | 3,0,3 => (16,744063713509335629568347571103540578520297424797753415268723947935987612090241370420333863646204103867465234691049417379840)
  | 3,0,4 => (24,765258857232084505405094681677096398314236722309751780994048798606982716126206901197744975841625307990800105256131986268199566699301881820797389009302425240683901707784838721958418952208)
  | 3,0,5 => (16,1859595671924694754582431413239559688653568237317378960026524959845515839291437578586136029416036832657733614915775308570624)
  | 3,0,6 => (23,13682642566611073371669037939604287721881511807068215006070103510488220269956974693864778609860416238072324920668199674033289734925569475633925146603331575177332580459878606286864)
  | 3,0,7 => (23,31917818542282776307607473462568544689583051629466896600666954754113861365003485865343152886997564736615352892780166353370281786804155422981322002396024818506850381433588831858704)
  | 3,0,8 => (28,49644005778830288518260792769458073143206267830006137743644571207838049798599044546735284283771617237154288897637104427395616190710037417537315418971894034938259175467569859002056882642579670339876528827133787258335296)
  | 3,0,9 => (15,5556125718840975799297419404136062166115876125764452112846144959610978663408356139720064883650982256619796306085921)
  | 3,0,10 => (22,305725279749288107351397901016923408002266156731050525989173111015015334751668178422239339553127506267443307524877358053839987488652237032839829232743684130985750923593760)
  | 3,0,11 => (21,3797348658320844167845721842724221597870497565566035536194149972273940011371283037494105246406739193709098049044094922075356378463254622620111100329183513055086720)
  | 3,0,12 => (23,4561097269648909012331248837836548192212220882772888592301576878335114141127355279581234752575639327283351555107302574974384737742093912031516431116363678875553910648429005017120)
  | 3,0,13 => (21,7087179408290017646239105436935845988212038917378647612632219104439737175503626880497195746157140010230751328004479054977415265993281709223156844194244094121324560)
  | 3,0,14 => (24,4895122347727664250793109140520693313543843885220541417936539131774355271622427383202562976432417003383512099586965428103717769138036954314009382409122950567548142376227682004061705691168)
  | 3,0,15 => (26,12402190597629807689559992961931410856907382279244864525279168344206978839030673526123014314291679572035818727664570098224092286358730640047841345084573082279910647146638943585836290960926424076040347728)
  | 3,0,16 => (22,203828293604269395262774214493850642920412535520851063290319046765071619043461854610000047616772427070325497124024964514755025430060196345460858905393798640538270222553152)
  | 3,0,17 => (16,1488397240877506702382024183998445369359630747181763331752852995521550427639791693514247545653725139047005365846450035040289)
  | 3,0,18 => (22,1222798155054456418104415592019337003104390028786979863642990883820240664481408883100444018752564232817664796321404468783613442939899013838789807793734529960859181737123872)
  | 3,0,19 => (26,41336220315447601216150165968755850180662047645546420560229634769418303347888359083798819393808563167154377010588816224523477829357257234535382778553343541369610642450341655435747666021490507602616008784)
  | 3,0,20 => (21,15185224268635338921477519677763593740174281381493370300958672958066913089569448005293825868517207199830206072744835612872830567611959090950217677744671865962532912)
  | 3,0,21 => (21,33404946532924397518302657681252172077131610308163912946829174920366422682174477116638029481803953782215786167755547320173272465102418411350782290181695522669105280)
  | 3,0,22 => (12,275050212149620577882288323406017003399308124062011767050881599067234848508719222325627590848)
  | 3,1,0 => (14,27633412539548563974057210409322860050212247574131560718310024208728367886760726565709067613423385316438017)
  | 3,1,1 => (22,90620707902930729553829715100313671677757825976542553159552626970725430635350531932225031607402770600460191648501426481670162175333922910297479190500193908236823340003328)
  | 3,1,2 => (25,6875267419078751574388173957269677942070251368755199835528883543456348916501081527435133530970080516056804154336663122506581611864793956362053866134968373722789645352516304223749448634988500992)
  | 3,1,3 => (21,1012935241371414941768414242778513509292536393136435769316219089965192637303571922470447356790394116618712990366874177085400952089590811177113220420068882799206401)
  | 3,1,4 => (30,55933673412902196760731160721379608580762433729536258853168429474908143467975873377154647378969158682775315342406359440986272839768909890968949321212749342976899776401642099820965242268450663384721293602791434328316102470704566407168)
  | 3,1,5 => (20,30177695568938720072803994733944631971320108294378712266407886366856725861826934071093018436204655007314856569607222906041028602237832606393135699148816385)
  | 3,1,6 => (28,12419770414973596198040174598648362713932173856043708408681285522165737873590221832203027799356282537382487022970748328779355367326477216124865778391539058829025416884436555986952516691484848622996848616477559336505344)
  | 3,1,7 => (28,24829988561733041142530155877276269777441700797884890231604285795431493622041231305178085396117618453192640582333864870149671938915121846361143106375602537903759607625157169348505081443256730423009685360219970972192768)
  | 3,1,8 => (35,152174370294135279912826633839040725721712930353682650910189346347156029997978892204332104078226107461206111313587424298325935538263177459469872096870945079462449116090313520032034310646475659608817403051344302202513549155031949761146285178181448568895991116338292303368256)
  | 3,1,9 => (21,254622221343002077173907797088090773738853850388972535911233347175419737013451954449314284263640096985211898775000558390871828439713936174939594663132613037803537)
  | 3,1,10 => (31,3752017432687436364647168352278200860167421095953588021914653797960652027876579706375405237199741422241377539897049431758748793743443881489753055047415470996939535988525796894903892681439034433159720080704766731196657333077494852561959667728)
  | 3,1,11 => (32,188975595841669355801846146148452615427381842915315505163934965151194786194337439788906382759510456974289661950368034044552729353756555658034191026782920588438427974263781688098405517156293335360382531357034254411887952585005137361489080654254590016)
  | 3,1,12 => (35,25383676303392236457636911776271069456758864491227548413806226731001216554633767072598722051444256385943912762955228376571700538097969705323752149102234309478696430624184929409912976315338497546164723510808023283278148192880873716291870942126109267857072146440199688196112)
  | 3,1,13 => (27,369995661999777572490724263746682849190260481802894029477119895691562808095050754263233236638775152498499193301545550484119774815120354136911887325842698883252518824961043285646381713629692187269322620023115776)
  | 3,1,14 => (35,304323202912987367898199519109113699667168166445326400196650206261897863934481273903644130553971699531385694227013028664825375763130737926606595383775524348206359167321982449507905195042318505206105355682205134045004505255825131969507660262165777841475882522104386644303888)
  | 3,1,15 => (39,3087132636861006125472596791890892738894406028973743428966709956736240732735410590667700251909833843947307194105068324940769055283760198858749152240091071563869663462372988438595355903963835167065369420631481096413821841822809006513126226274792107709975837397692774365092402786598349854132049256764182592)
  | 3,1,16 => (28,8277644884635315947934047597864112395389466049916282273309642350500057983461766584657808603548649812440986221973414707171070191354133990200730588366343876151939593092856967477760384834609805747303620212085299511107649)
  | 3,1,17 => (22,68035903036151402712144450383213315227012111503629380951430357636064300015464072220689224811851030029727742862681170885632134471726853600483558643880849472805057232707601)
  | 3,1,18 => (32,1006921019224794113858467283535064773175977583619310406388782441231485863262647408899928016703447196217962884860376400024878999734021065058942652087420392360200669723213041531136517502978924674547568864916053643075542412871828243326726804941997940752)
  | 3,1,19 => (37,2055916025279862662086748757683834584564761221046030631575207382938882507026542540736055351219840865633795706949665996035272167246031221813594073260393282931427133837185334185623850642000823201359656626086955424378504917772919336803207264744713320978135839253215214770811759724823553581120)
  | 3,1,20 => (32,755321145877781540747296170491767500564729359962934925484520002587178682342280771605563957983468450697712428790578366773323066220824010448370874330066127786132446411656383453616974169098453547701661097259364687543753040042814818541279072881637175328)
  | 3,1,21 => (34,6801963571977714885251810185601256645460691313574230342895102881108143861386826313935062184734484410626402658571122351123312734968969958040086439029298721358659958828610506221569084162633932377686234904374164687489256551866403511603620933764646043911677990519476352)
  | 3,1,22 => (25,51359067800475860400184096460918418086633618119475767657932851474238241650282080521710849832284995232943135384315007149138075019556465337252736070052412834880767522785321837078445318007571892352)
  | 3,2,0 => (15,1238828112552704693142687449913886763295020606274140189539710670095654097975585973806213853223989306848439634505730)
  | 3,2,1 => (21,900465866618630266046459273980637680986864982377206020292535131551207524401744487830378662132025469805072465248332042880811627280995112297709147519910572812427265)
  | 3,2,2 => (26,308305959807893880780949725110400258554367223147660400025521069982486527554185168835693435553674966755875717728884016067254115157961254230219581259083439822348471309149424290422087420218215762858350592)
  | 3,2,3 => (20,10066034820790386956908485352868915346577536583628276819431165153565914787023118441931926486405821325615071937913804775908192462998036567324340403434496002)
  | 3,2,4 => (29,555866236808506643547816756409141936813753649119630195816853231342008393565160574468501608709022214857486054093296259983790479537774834111516768222084879302419439193724317055712344755204164467369266950460321390601980665208833)
  | 3,2,5 => (20,20121891442545024999116192588136004677977738793433485551187829369370434264072015221096040353203560180887623553695640054836780800497201603009296970545250306)
  | 3,2,6 => (28,8283052396901050858912121600048945390578425073223019018527192579258308982699998408204903544531446604978912895272038154822112214562751929287975761198255830117186724596126900968814145742191490747220347088232674731565057)
  | 3,2,7 => (29,1111090010432864706768621765968320068224696275536851446260974369858495919326422613585196386292443713815266017186099803844573381486045240777785510282649347235998918681605492358124566820966797918312302064615877291060819998613505)
  | 3,2,8 => (38,30663866480145686370289507506660601655055582667539325090017446765535617016084312020499039864989300955489003995290562863949489389219112299089657320328533713816834139399999797425456880804329348198725630200393322421069665557833503784198365499999828896906881232906353528886669188016908367439538982912)
  | 3,2,9 => (22,11426694730807560394032185903322811237893388061130695058299157378861913743177613945602295568706993681396550264812121852455886647095392457709337141284797695148363207446594)
  | 3,2,10 => (31,2501771043723220767083475862866001674289880264592013411833000156879327936097729857476336099411656753301598297331793502381006522413986314029580250294356089036841726265695199589302411238319807724194801676614545663532816854680260866683850268737)
  | 3,2,11 => (42,233527149829799023370015947405222350878376074773838117469069563250671837951329269690102988258930603785871334731209226958021575896388037321451489366317978802884779191892569976992760388711525664946747080916429468200638534733075040554907402707159601607537149459469623119452911731257970762373969523662558131294418412500413090646080)
  | 3,2,12 => (33,3759457808055257292382080528305425712193843274741063852455038911214109887349135635384983655709571653897414754805963777836180647980502057195958207710160142423578107696912853813932529945718564477814633213484267364418212250787002274262591602465206283200962577)
  | 3,2,13 => (27,246711542402714358150599808443175235567123299137837532382316745284910535069050064028106333794792744757488233061007498131479220015916744017679454550561816213888714078238794812030026086907515570952832776346345473)
  | 3,2,14 => (33,45050803135281405366068132519290310974590392376764054317211843234447948954712742237891279136092894302026151920058937648056031151919059035487686815963513574041996924519023923165465816351252910897165217381131664806787883072458739473300077282618974443498102801)
  | 3,2,15 => (44,2801867230452975366901322994425055138674599834196803046486556421818695044372770147028511654829133596369987787522785423773763418188724412468644751180169082263744386586112289242274920546365833923124357791420422082505095421028336586589701913956310453458216934778504004076482694361757500339745955938308301988189880583550484619443644327171041824784)
  | 3,2,16 => (34,504203422567414311931570105503378134720336083334206957582940177811894251873299266594923354999584210890644753616402521618996697369671899221626077481263896498934656855030636476299724145281081369710347823316553947764018680429830940769069925754055818638882022828814336)
  | 3,2,17 => (23,3046229635480891024892820630802501302338705112508129874962433382245235606851397525601332510874590918881126279680879845812034231565587106392425606077167459788453968800636630876178)
  | 3,2,18 => (31,10003287783728921853986730752711362007442011198040124016387463286664422822856517830457395577294544661626471022861072853159208104715041572126543320956411930546073247656368347667095475571029221687879183852872952613148301707863607376484055154705)
  | 3,2,19 => (43,125204942465551056815170258885375687267281492694806967930530085968470535876383101942186611629675640236871784790247519707411761276660130140694356211146980065076838397625767699567464443644551042217872984115124153586395148143177151581792700894685200494802178427395059484345923654146080491681580482412525010528027594790744383455096691826704)
  | 3,2,20 => (38,46001900286894788871474675454155754288768932156305437260297694287573265155418295524343507430977664686149627640199221939402857719276104506938903060020351007445761509495624908093963673216321746747863679822649906985302190051059360204772792425564188182039810378610138099731351783015618149223464321089)
  | 3,2,21 => (46,37836766717024749114478718119312345933180522260041730161185250073418474572519366208644036714690556661724476456269757759292756894631877719233115351490084386091229109935200962352443839007173975199460357301462039483982024066613768408227976396319018786048744722568004497238034492599032092345989386973831610951116317515448972921855513870495488911085898423360065600)
  | 3,2,22 => (38,19177804728052502037179989597713977421534331647049894115698169101791846853776926105634606582934276973552196041128592003980222883166017744039942616663119041398977651848741296985616463287993339261624214500476183201894027837009432894322587922996138895035234066605913906606132942833147120434387372160)
  | _,_,_ => (0,0)
def profRows (s k i : ℕ) : List (ℕ × ℕ × ℕ × ℤ) :=
  let (n,v) := codedSlope s k i
  (List.range n).map fun t =>
    let w := (v >>> (26*t)) % 67108864
    let a : ℤ := ((w/512 : ℕ) : ℤ)
    (w%16,(w/16)%4,(w/64)%4,if w/256%2=0 then a else -a)
end MOtie
end
noncomputable section
namespace MOtie
open MOthree.Mark Finset
def slope (s : ℕ) (h B C : ℝ) (k : Fin 3) (i : Fin 23) : ℝ :=
  ((profRows s k.val i.val).map fun q =>
    (q.2.2.2:ℝ) * h^q.1 * B^q.2.1 * C^q.2.2.1).sum
def profileD (s : ℕ) (h B C : ℝ) : Line 23 →ₗ[ℝ] Line 3 where
  toFun Y k := (∑ i, slope s h B C k i * Y i)/3
  map_add' X Y := by
    ext k
    simp only [Pi.add_apply,mul_add,sum_add_distrib,add_div]
  map_smul' c X := by
    ext k
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [← mul_div_assoc, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by ring
namespace Eval
def slopeCode (s k i : ℕ) : J :=
  fs (profRows s k i) (fun q => mon q.2.2.2 q.1 q.2.1 q.2.2.1 0)
lemma slopeRep (e : Env) (s : ℕ) (k : Fin 3) (i : Fin 23) :
    Rep e (slopeCode s k i) (slope s e.h e.b e.c k i) := by
  unfold slopeCode slope
  apply list
  intro q
  simpa only [pow_zero,mul_one] using Rep.term (e:=e) q.2.2.2 q.1 q.2.1 q.2.2.1 0
def X (p : ℝ) : Line 40 := fun i => p^i.val
def gram (i : ℕ) : J :=
  fs (rows i) fun t => mon t.2 (t.1/40) 0 0 (t.1%40)
lemma gramRep (e : Env) (i : Fin 23) :
    Rep e (gram i) (gramMap e.h (X e.p) i) := by
  unfold gram
  rw [gramMap_eval]
  unfold lin
  apply list
  intro q
  simpa only [pow_zero,mul_one,mul_assoc,exponent,X] using
    Rep.term (e:=e) q.2 (q.1/40) 0 0 (q.1%40)
def left (s : ℕ) (k : Fin 3) : J :=
  vs 23 fun i => slopeCode s k i * gram i
lemma leftRep (e : Env) (s : ℕ) (k : Fin 3) :
    Rep e (left s k) (3*profileD s e.h e.b e.c (gramMap e.h (X e.p)) k) := by
  have hl : Rep e (left s k) (∑ i, slope s e.h e.b e.c k i * gramMap e.h (X e.p) i) :=
    vec fun i => (slopeRep e s k i).times (gramRep e i)
  change Rep e (left s k) (3*((∑ i, _)/3))
  rw [mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)]
  exact hl
def stampCode (r : ℕ) (i j : Fin 6) : J :=
  let k := classIndex r (min i.val j.val) (max i.val j.val)
  if k < 40 then P k else 0
lemma stampRep (e : Env) (r : ℕ) (i j : Fin 6) :
    Rep e (stampCode r i j) (stamp (X e.p) r i j) := by
  unfold stampCode stamp
  dsimp only
  split <;> first | exact pp e _ | exact zero e
def coord (s : ℕ) (i : ℕ) : J :=
  if i=0 then 1 else if s=2 then 0 else if i=1 then B else C
lemma coordRep (e : Env) (s : ℕ) (h0 : s = 2 → e.b = 0 ∧ e.c = 0) (i : ℕ) :
    Rep e (coord s i) (coordinate e.b e.c i) := by
  unfold coord coordinate
  by_cases hi : i = 0
  · rw [if_pos hi,if_pos hi]; exact one e
  rw [if_neg hi,if_neg hi]
  by_cases hs : s = 2
  · rw [if_pos hs,(h0 hs).1,(h0 hs).2,ite_self]; exact zero e
  rw [if_neg hs]
  split <;> first | exact b e | exact c e
def Y (s r : ℕ) (i : Fin 6) : J :=
  fs (orbit s r i.val) fun q =>
    cst q.2.2.2 * Hpow q.2.2.1 * coord s q.1 * coord s q.2.1
def Z (s r : ℕ) (k : Fin 3) (i : Fin 6) : J :=
  fs (orbit s r i.val) fun q =>
    cst q.2.2.2 * Hpow q.2.2.1 *
      ((if q.1=k.val then coord s q.2.1 else 0) +
       (if q.2.1=k.val then coord s q.1 else 0))
lemma YRep (e : Env) (s : ℕ) (h0 : s = 2 → e.b = 0 ∧ e.c = 0) (r : ℕ) (i : Fin 6) :
    Rep e (Y s r i) (markY s r e.h e.b e.c i) := by
  unfold Y markY
  apply list
  intro t
  exact (((const e _).times (hp e _)).times (coordRep e s h0 _)).times (coordRep e s h0 _)
lemma ZRep (e : Env) (s : ℕ) (h0 : s = 2 → e.b = 0 ∧ e.c = 0)
    (r : ℕ) (k : Fin 3) (i : Fin 6) :
    Rep e (Z s r k i) (markJ s r e.h e.b e.c k i) := by
  unfold Z markJ
  apply list
  intro t
  apply ((const e _).times (hp e _)).times
  apply Rep.sum
  · split <;> first | exact coordRep e s h0 _ | exact zero e
  · split <;> first | exact coordRep e s h0 _ | exact zero e
def prodWeight (s : ℕ) : ℕ → J
  | 0 => 1
  | r+1 => prodWeight s r * (1+cst (2-(s:ℤ)-r)*H)
def weight (s r : ℕ) : J := cst (s.descFactorial r) * prodWeight s r
lemma weightRep (e : Env) (s r : ℕ) : Rep e (weight s r) (gamma s r e.h) := by
  unfold weight gamma
  apply (rep_nat e _).times
  induction r with
  | zero => rw [prod_range_zero,prodWeight]; exact one e
  | succ r ih =>
    rw [prodWeight,prod_range_succ]
    have q : Rep e (cst (2-(s:ℤ)-r)) ((2:ℝ)-s-r) := by
      simpa using const e (2-(s:ℤ)-r)
    exact ih.times ((one e).sum (q.times (h e)))
def rightPart (s r : ℕ) (k : Fin 3) : J :=
  2 * weight s r * vs 6 (fun i => Z s r k i *
      vs 6 fun j => stampCode r i j * Y s r j)
lemma rightPartRep (e : Env) (s : ℕ) (h0 : s = 2 → e.b = 0 ∧ e.c = 0)
    (r : ℕ) (k : Fin 3) :
    Rep e (rightPart s r k)
      (termD r (gamma s r e.h) (markY s r e.h e.b e.c)
        (markJ s r e.h e.b e.c) (X e.p) k) :=
  ((two e).times (weightRep e s r)).times (vec fun i =>
    (ZRep e s h0 r k i).times (vec fun j =>
      (stampRep e r i j).times (YRep e s h0 r j)))
def right (s : ℕ) (k : Fin 3) : J := 3 * fs (List.range 4) (fun r => rightPart s r k)
lemma rightRep (e : Env) (s : ℕ) (h0 : s = 2 → e.b = 0 ∧ e.c = 0) (k : Fin 3) :
    Rep e (right s k)
      (3 * ∑ r ∈ range 4, termD r (gamma s r e.h) (markY s r e.h e.b e.c)
        (markJ s r e.h e.b e.c) (X e.p) k) := by
  have t := list (List.range 4) (fun r => rightPartRep e s h0 r k)
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range] at t
  exact (three e).times t
end Eval
end MOtie
end
noncomputable section
namespace MOtie
open Finset
private def sLin (r : ℕ) (i j : Fin 6) : Line 40 →ₗ[ℝ] ℝ where
  toFun X := stamp X r i j
  map_add' X Y := by
    unfold stamp
    dsimp only
    split
    · rfl
    · exact (add_zero _).symm
  map_smul' c X := by
    unfold stamp
    dsimp only
    split
    · rfl
    · exact (smul_zero _).symm
private def dLin (s : ℕ) (h B C : ℝ) (k : Fin 3) : Line 40 →ₗ[ℝ] ℝ :=
  ∑ r ∈ range 4, (2 * gamma s r h) •
    ∑ i, (markJ s r h B C k i) • ∑ j, (markY s r h B C j) • sLin r i j
private theorem dLin_eq (s : ℕ) (h B C : ℝ) (k : Fin 3) (X : Line 40) :
    dLin s h B C k X =
    ∑ r ∈ range 4, termD r (gamma s r h) (markY s r h B C) (markJ s r h B C) X k := by
  simp only [dLin,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  refine sum_congr rfl fun r _ => ?_
  unfold termD act
  congr 1
  apply sum_congr rfl
  intro i _
  congr 1
  refine sum_congr rfl fun j _ => ?_
  exact mul_comm _ _
def rowIdentity (s : ℕ) (k : Fin 3) : Prop := Eval.check (Eval.left s k) (Eval.right s k)
instance (s : ℕ) (k : Fin 3) : Decidable (rowIdentity s k) :=
  inferInstanceAs (Decidable (Eval.check _ _))
theorem profileD_gram_of (s : ℕ) (h B C : ℝ) (h0 : s = 2 → B = 0 ∧ C = 0)
    (D : ∀ k, rowIdentity s k) (X : Line 40) :
    profileD s h B C (gramMap h X) =
      ∑ r ∈ range 4, termD r (gamma s r h) (markY s r h B C) (markJ s r h B C) X := by
  funext k
  rw [Finset.sum_apply,← dLin_eq]
  let A : Line 40 →ₗ[ℝ] ℝ :=
    (LinearMap.proj k).comp ((profileD s h B C).comp (gramMap h))
  change A X = _
  apply sub_eq_zero.mp
  change (A - dLin s h B C k) X = 0
  apply line_separation
  intro p
  let e : Eval.Env := ⟨h,B,C,p⟩
  have ht := (Eval.leftRep e s k).eq (Eval.rightRep e s h0 k) (D k)
  change A (Eval.X p) - dLin s h B C k (Eval.X p) = 0
  rw [dLin_eq]
  exact sub_eq_zero.mpr (mul_left_cancel₀ (by norm_num : (3:ℝ) ≠ 0) ht)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem rowGreen2 : ∀ k, rowIdentity 2 k := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem rowGreen3 : ∀ k, rowIdentity 3 k := by decide +kernel
theorem profileD_gram {s : ℕ} (hs : s = 2 ∨ s = 3) (h B C : ℝ)
    (h0 : s = 2 → B = 0 ∧ C = 0) (X : Line 40) :
    profileD s h B C (gramMap h X) =
      ∑ r ∈ range 4, termD r (gamma s r h) (markY s r h B C) (markJ s r h B C) X := by
  refine profileD_gram_of s h B C h0 ?_ X
  rcases hs with rfl|rfl
  · exact rowGreen2
  · exact rowGreen3
end MOtie
end
noncomputable section
namespace MOtie
open Finset
def bulk (n r : ℕ) (p h : ℝ) :=
  ∏ i ∈ range n, if i < r-2 then p-i*h else 1-i*h
def common (h : ℝ) := bulk 2 2 0 h * bulk 6 2 0 h
def rest (h : ℝ) := ∏ i ∈ range 4, (1-((2+i:ℕ):ℝ)*h)
lemma bulk_nz (n : ℕ) (hn : n ≤ 6) (h : ℝ) (hu : h ≤ 1/12) :
    bulk n 2 0 h ≠ 0 := by
  unfold bulk
  apply prod_ne_zero_iff.mpr
  intro i hi
  simp only [Nat.sub_self,not_lt_zero,↓reduceIte]
  have hi' : (i:ℝ) ≤ 5 := by exact_mod_cast (show i ≤ 5 by have := mem_range.mp hi; omega)
  have hi0 : (0:ℝ) ≤ i := by positivity
  nlinarith only [hi',hu,hi0]
lemma common_ne (h : ℝ) (hu : h ≤ 1/12) : common h ≠ 0 :=
  mul_ne_zero (bulk_nz 2 (by decide) h hu) (bulk_nz 6 (by decide) h hu)
lemma bulk_clear (p h : ℝ) (hu : h ≤ 1/12) (n r : ℕ)
    (hn : n ≤ 6) (hr : r ≤ n+2) : bulk n 2 0 h * qLaw p h r = bulk n r p h := by
  have hq : qLaw p h r =
      ∏ i ∈ range n, if i < r-2 then (p-i*h)/(1-i*h) else 1 := by
    unfold qLaw
    rw [← prod_subset (range_mono (by omega : r-2 ≤ n))
      (f:=fun i => if i < r-2 then (p-i*h)/(1-i*h) else 1)
      (by intro i _ hi; rw [if_neg (mt mem_range.mpr hi)])]
    exact prod_congr rfl fun i hi => (if_pos (mem_range.mp hi)).symm
  rw [hq]
  unfold bulk
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have hnz := (prod_ne_zero_iff.mp (show (∏ j ∈ range n, (1-(j:ℝ)*h)) ≠ 0 by
    simpa [bulk] using bulk_nz n hn h hu)) i hi
  simp only [Nat.sub_self,not_lt_zero,↓reduceIte]
  split
  · exact mul_div_cancel₀ _ hnz
  · exact mul_one _
def massPair (p h : ℝ) (i j : ℕ) := rest h * bulk 2 i p h * bulk 2 j p h
lemma massPair_eq (p h : ℝ) (hu : h ≤ 1/12) {i j : ℕ} (hi : i ≤ 4) (hj : j ≤ 4) :
    massPair p h i j = common h * (qLaw p h i * qLaw p h j) := by
  have h6 : bulk 6 2 0 h = bulk 2 2 0 h * rest h := by
    simp only [bulk,rest,Nat.sub_self,not_lt_zero,↓reduceIte]
    exact prod_range_add (fun i => 1-(i:ℝ)*h) 2 4
  unfold massPair common
  rw [← bulk_clear p h hu 2 i (by decide) hi,
      ← bulk_clear p h hu 2 j (by decide) hj,h6]
  ring
def num2 (p h : ℝ) (a : Config) :=
  let (_,ab,cd,ac,bd,ad,bc) := a
  massPair p h ab cd + massPair p h ac bd + massPair p h ad bc
def num4 (p h : ℝ) (a : Config) := 3 * bulk 2 2 0 h * bulk 6 a.1 p h
def admissible (a : Config) : Prop :=
  let (u,ab,cd,ac,bd,ad,bc) := a
  u ≤ 8 ∧ ab ≤ 4 ∧ cd ≤ 4 ∧ ac ≤ 4 ∧ bd ≤ 4 ∧ ad ≤ 4 ∧ bc ≤ 4
instance (a : Config) : Decidable (admissible a) := by
  rcases a with ⟨u,ab,cd,ac,bd,ad,bc⟩
  unfold admissible
  infer_instance
lemma clear_config (p h L : ℝ) (hu : h ≤ 1/12) (a : Config) (ha : admissible a) :
    common h * targetAt p h L a = L * num2 p h a - num4 p h a := by
  rcases a with ⟨u,ab,cd,ac,bd,ad,bc⟩
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := ha
  unfold targetAt num2 num4
  dsimp only
  rw [massPair_eq p h hu h2 h3,massPair_eq p h hu h4 h5,massPair_eq p h hu h6 h7,
      ← bulk_clear p h hu 6 u (by decide) h1]
  unfold common
  ring
lemma clear_target (p h L : ℝ) (hu : h ≤ 1/12) (i : Fin 23) :
    common h * target p h L i =
      L * num2 p h (counts i.val) - num4 p h (counts i.val) :=
  clear_config p h L hu _ ((by decide : ∀ i : Fin 23, admissible (counts i.val)) i)
end MOtie
end
noncomputable section
namespace MOtie.Eval
open Finset
def products (f : ℕ → J) : ℕ → J
  | 0 => 1
  | n+1 => products f n * f n
lemma productsRep {e : Env} {f : ℕ → J} {g : ℕ → ℝ} (n : ℕ)
    (hf : ∀ i, Rep e (f i) (g i)) :
    Rep e (products f n) (∏ i ∈ range n, g i) := by
  induction n with
  | zero => rw [products,prod_range_zero]; exact one e
  | succ n h => rw [products,prod_range_succ]; exact h.times (hf n)
def bulkCode (n r : ℕ) : J :=
  products (fun i => (if i < r-2 then P 1 else 1)-cst i*H) n
lemma bulkRep (e : Env) (n r : ℕ) :
    Rep e (bulkCode n r) (bulk n r e.p e.h) := by
  unfold bulkCode bulk
  apply productsRep
  intro i
  split <;> first
    | exact (p e).minus ((rep_nat e i).times (h e))
    | exact (one e).minus ((rep_nat e i).times (h e))
lemma denRep (e : Env) (n : ℕ) :
    Rep e (bulkCode n 2) (bulk n 2 0 e.h) := by
  simpa only [bulk,Nat.sub_self,not_lt_zero,↓reduceIte] using bulkRep e n 2
def restCode := products (fun i => 1 - cst ((2+i:ℕ):ℤ)*H) 4
lemma restRep (e : Env) : Rep e restCode (rest e.h) :=
  productsRep 4 fun i => (one e).minus ((rep_nat e (2+i)).times (h e))
def commonCode := bulkCode 2 2 * bulkCode 6 2
lemma commonRep (e : Env) : Rep e commonCode (common e.h) :=
  (denRep e 2).times (denRep e 6)
def pairCode (i j : ℕ) := restCode * bulkCode 2 i * bulkCode 2 j
lemma pairRep (e : Env) (i j : ℕ) : Rep e (pairCode i j) (massPair e.p e.h i j) :=
  ((restRep e).times (bulkRep e 2 i)).times (bulkRep e 2 j)
def totalCode (q : Bool) (a : Config) :=
  let (u,ab,cd,ac,bd,ad,bc) := a
  if q then pairCode ab cd + pairCode ac bd + pairCode ad bc
  else 3 * bulkCode 2 2 * bulkCode 6 u
def totalValue (q : Bool) (p h : ℝ) (a : Config) :=
  if q then num2 p h a else num4 p h a
lemma totalRep (e : Env) (q : Bool) (a : Config) :
    Rep e (totalCode q a) (totalValue q e.p e.h a) := by
  rcases a with ⟨u,ab,cd,ac,bd,ad,bc⟩
  cases q
  · exact ((three e).times (denRep e 2)).times (bulkRep e 6 u)
  · exact ((pairRep e ab cd).sum (pairRep e ac bd)).sum (pairRep e ad bc)
def statY : ℕ → J
  | 0 => (P 1+H)*(P 1+2*H)*C
  | 1 => (P 1+H)*(B+(P 1+2*H)*C)
  | 2 => 1+(P 1+H)*(2*B+(P 1+2*H)*C)
  | _ => 3+(P 1+H)*(3*B+(P 1+2*H)*C)
def statZ : ℕ → J
  | 0 => (1-P 1)*(1-P 1-H)*(1-P 1-2*H)*C
  | 1 => 3*(1-P 1)*(1-P 1-H)*(B+(P 1+2*H)*C)
  | 2 => 3*(1-P 1)*statY 2
  | _ => P 1 * statY 3
lemma statYRep (e : Env) (i : ℕ) :
    Rep e (statY i) (Stat.y e.p e.h e.b e.c i) := by
  have a := (p e).sum (h e)
  have d := (p e).sum ((two e).times (h e))
  match i with
  | 0 => exact (a.times d).times (c e)
  | 1 => exact a.times ((b e).sum (d.times (c e)))
  | 2 => exact (one e).sum (a.times (((two e).times (b e)).sum (d.times (c e))))
  | _+3 => exact (three e).sum (a.times (((three e).times (b e)).sum (d.times (c e))))
lemma statZRep (e : Env) (i : ℕ) :
    Rep e (statZ i) (Stat.z e.p e.h e.b e.c i) := by
  have a := (one e).minus (p e)
  have d := (p e).sum ((two e).times (h e))
  match i with
  | 0 => exact ((a.times (a.minus (h e))).times (a.minus ((two e).times (h e)))).times (c e)
  | 1 => exact (((three e).times a).times (a.minus (h e))).times ((b e).sum (d.times (c e)))
  | 2 => exact ((three e).times a).times (statYRep e 2)
  | _+3 => exact (p e).times (statYRep e 3)
def statM := statY 0*statZ 0 + statY 1*statZ 1 + statY 2*statZ 2 + statY 3*statZ 3
lemma statMRep (e : Env) : Rep e statM (Stat.m e.p e.h e.b e.c) := by
  have a (i : ℕ) := (statYRep e i).times (statZRep e i)
  exact (((a 0).sum (a 1)).sum (a 2)).sum (a 3)
def gradCode (M : J) (Z : ℕ → J) : ℕ → J
  | 0 => 4*M*(Z 2+3*Z 3)
  | 1 => 4*M*(P 1+H)*(Z 1+2*Z 2+3*Z 3)
  | _ => 4*M*(P 1+H)*(P 1+2*H)*(Z 0+Z 1+Z 2+Z 3)
lemma gradRep {e : Env} {M : J} {m : ℝ} {Z : ℕ → J} {z : ℕ → ℝ}
    (hm : Rep e M m) (hz : ∀ i, Rep e (Z i) (z i)) (i : ℕ) :
    Rep e (gradCode M Z i) (Stat.grad e.p e.h m z i) := by
  have a := (four e).times hm
  have d := a.times ((p e).sum (h e))
  match i with
  | 0 => exact a.times ((hz 2).sum ((three e).times (hz 3)))
  | 1 => exact d.times (((hz 1).sum ((two e).times (hz 2))).sum ((three e).times (hz 3)))
  | _+2 => exact (d.times ((p e).sum ((two e).times (h e)))).times ((((hz 0).sum (hz 1)).sum (hz 2)).sum (hz 3))
def edgeCode (k : Fin 3) :=
  if k.val=0 then 4 else if k.val=1 then 8*(P 1+H) else 4*(P 1+H)*(P 1+2*H)
def aimCode (s : ℕ) (q : Bool) (k : Fin 3) : J :=
  if s=2 then edgeCode k else if q then gradCode statM statZ k.val
  else gradCode 1 (fun i => statZ i * (statY i * statY i)) k.val
def aim (s : ℕ) (q : Bool) (p h B C : ℝ) : Line 3 :=
  if s=2 then edgeM p h else if q then triangleM p h B C else triangleT p h B C
lemma aimRep (e : Env) (s : ℕ) (q : Bool) (k : Fin 3) :
    Rep e (aimCode s q k) (aim s q e.p e.h e.b e.c k) := by
  unfold aimCode aim
  by_cases hs : s = 2
  · rw [if_pos hs,if_pos hs]
    unfold edgeCode edgeM
    split
    · exact four e
    split
    · exact (eight e).times ((p e).sum (h e))
    exact ((four e).times ((p e).sum (h e))).times ((p e).sum ((two e).times (h e)))
  rw [if_neg hs,if_neg hs]
  cases q
  · simp only [Bool.false_eq_true,↓reduceIte,triangleT,pow_two]
    exact gradRep (one e) (fun i => (statZRep e i).times ((statYRep e i).times (statYRep e i))) k.val
  · exact gradRep (statMRep e) (statZRep e) k.val
def tin (s : ℕ) (q : Bool) (k : Fin 3) :=
  vs 23 (fun i => slopeCode s k i * totalCode q (counts i.val))
def tout (s : ℕ) (q : Bool) (k : Fin 3) := 3 * commonCode * aimCode s q k
lemma tinRep (e : Env) (s : ℕ) (q : Bool) (k : Fin 3) :
    Rep e (tin s q k)
      (∑ i, slope s e.h e.b e.c k i * totalValue q e.p e.h (counts i.val)) :=
  vec fun i => (slopeRep e s k i).times (totalRep e q (counts i.val))
lemma toutRep (e : Env) (s : ℕ) (q : Bool) (k : Fin 3) :
    Rep e (tout s q k) (3 * common e.h * aim s q e.p e.h e.b e.c k) :=
  ((three e).times (commonRep e)).times (aimRep e s q k)
end MOtie.Eval
end
noncomputable section
namespace MOtie
open Finset Eval
def slopeCheck (s : ℕ) (q : Bool) (k : Fin 3) := Eval.check (tin s q k) (tout s q k)
instance (s : ℕ) (q : Bool) (k : Fin 3) : Decidable (slopeCheck s q k) :=
  inferInstanceAs (Decidable (Eval.check (tin s q k) (tout s q k)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem slopeGreen2 : ∀ q k, slopeCheck 2 q k := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem slopeGreen3 : ∀ q k, slopeCheck 3 q k := by decide +kernel
theorem profileD_target {p h B C L : ℝ} (hu : h ≤ 1/12) (s : ℕ)
    (hd : ∀ q k, slopeCheck s q k) :
    profileD s h B C (target p h L) =
      L • aim s true p h B C - aim s false p h B C := by
  funext k
  let e : Eval.Env := ⟨h,B,C,p⟩
  let f := slope s h B C k
  have hg (q : Bool) :
      (∑ i, f i * totalValue q p h (counts i.val)) = 3 * common h * aim s q p h B C k :=
    (tinRep e s q k).eq (toutRep e s q k) (hd q k)
  have ht : common h * (∑ i, f i * target p h L i) =
      L * (∑ i, f i * totalValue true p h (counts i.val)) -
      ∑ i, f i * totalValue false p h (counts i.val) := by
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm,clear_target p h L hu]
    simp only [totalValue,↓reduceIte,Bool.false_eq_true]
    ring
  rw [hg,hg] at ht
  change (∑ i, f i * target p h L i)/3 =
    L * aim s true p h B C k - aim s false p h B C k
  apply mul_left_cancel₀ (common_ne h hu)
  rw [← mul_div_assoc,ht]
  ring
theorem profileD_triangle {p h B C L : ℝ} (_hh : 0 ≤ h) (hu : h ≤ 1/12) :
    profileD 3 h B C (target p h L) = L • triangleM p h B C - triangleT p h B C :=
  profileD_target hu 3 slopeGreen3
theorem profileD_edge {p h L : ℝ} (_hh : 0 ≤ h) (hu : h ≤ 1/12) :
    profileD 2 h 0 0 (target p h L) = (L - 1) • edgeM p h := by
  rw [profileD_target hu 2 slopeGreen2,sub_smul,one_smul]
  rfl
end MOtie
end
end

-- TieCorrection
section
noncomputable section
namespace MOtie
open Finset
private def twoArray (A : Fin 6 → Fin 6 → ℝ) (i : Fin 40) : ℝ :=
  if 16 ≤ i.val ∧ i.val < 32 then
    match i.val with
    | 16 => A 0 0
    | 17 => A 0 1
    | 18 => A 0 2
    | 19 => A 0 4
    | 20 => A 0 5
    | 21 => A 1 1
    | 22 => A 1 2
    | 23 => A 1 4
    | 24 => A 1 5
    | 25 => A 2 2
    | 26 => A 2 2
    | 27 => A 2 4
    | 28 => A 2 5
    | 29 => A 4 4
    | 30 => A 4 5
    | 31 => A 5 5
    | _ => 0
  else 0
private theorem twoArray_order (A : Fin 6 → Fin 6 → ℝ) : orderTwo (twoArray A) := by
  intro i hi
  exact if_neg (by omega : ¬(16 ≤ i.val ∧ i.val < 32))
private theorem twoArray_get (A : Fin 6 → Fin 6 → ℝ)
    (hs : ∀ i j, A i j = A j i) (he : ∀ j, A 2 j = A 3 j)
    (i j : Fin 6) : stamp (twoArray A) 2 i j = A i j := by
  have he' (i : Fin 6) : A i 2 = A i 3 :=
    (hs i 2).trans ((he i).trans (hs 3 i))
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · rfl
  · change A 0 2 = A 0 3
    rw [← he']
  · rfl
  · rfl
  · change A 0 1 = A 1 0
    exact hs _ _
  · rfl
  · rfl
  · change A 1 2 = A 1 3
    rw [← he']
  · rfl
  · rfl
  · change A 0 2 = A 2 0
    exact hs _ _
  · change A 1 2 = A 2 1
    exact hs _ _
  · rfl
  · change A 2 2 = A 2 3
    rw [← he']
  · rfl
  · rfl
  · change A 0 2 = A 3 0
    rw [← he]
    exact hs _ _
  · change A 1 2 = A 3 1
    rw [← he]
    exact hs _ _
  · change A 2 2 = A 3 2
    rw [← he]
  · change A 2 2 = A 3 3
    rw [← he, ← he']
  · change A 2 4 = A 3 4
    rw [← he]
  · change A 2 5 = A 3 5
    rw [← he]
  · change A 0 4 = A 4 0
    exact hs _ _
  · change A 1 4 = A 4 1
    exact hs _ _
  · change A 2 4 = A 4 2
    exact hs _ _
  · change A 2 4 = A 4 3
    rw [← he']
    exact hs _ _
  · rfl
  · rfl
  · change A 0 5 = A 5 0
    exact hs _ _
  · change A 1 5 = A 5 1
    exact hs _ _
  · change A 2 5 = A 5 2
    exact hs _ _
  · change A 2 5 = A 5 3
    rw [← he']
    exact hs _ _
  · change A 4 5 = A 5 4
    exact hs _ _
  · rfl
theorem two_correction {y z l : Line 6}
    (horth : ∑ i, z i * l i = 0) (hsym : l 2 = l 3)
    (hd : 0 < ∑ i, y i * l i) :
    ∃ X : Line 40, orderTwo X ∧ act X 2 y = l ∧ act X 2 z = 0 ∧
      ∀ i j, stamp X 2 i j = l i * l j / (∑ k, y k * l k) := by
  let d := ∑ i, y i * l i
  let A (i j : Fin 6) := l i * l j / d
  have ha := twoArray_get A (by intro i j; unfold A; rw [mul_comm])
    (by intro i; unfold A; rw [hsym])
  have eval (v : Line 6) (i : Fin 6) :
      act (twoArray A) 2 v i = l i * (∑ j, v j * l j) / d := by
    unfold act
    rw [mul_sum, sum_div]
    refine sum_congr rfl ?_
    intro j _
    rw [ha]
    unfold A
    ring
  refine ⟨twoArray A,twoArray_order A,?_,?_,ha⟩
  · funext i
    rw [eval]
    exact mul_div_cancel_right₀ (l i) hd.ne'
  · funext i
    rw [eval,horth,mul_zero,zero_div]
    rfl
private theorem two_interpolate {y z l : Line 6}
    (hind : y 0 * z 1 - y 1 * z 0 ≠ 0)
    (horth : ∑ i, z i * l i = 0) (hsym : l 2 = l 3) :
    ∃ X : Line 40, orderTwo X ∧ act X 2 y = l ∧ act X 2 z = 0 := by
  let d := y 0 * z 1 - y 1 * z 0
  let b (i : Fin 6) := if i = 0 then z 1/d else if i = 1 then -z 0/d else 0
  have hb : b 2 = b 3 := by simp [b]
  have hd : d ≠ 0 := hind
  have by' : ∑ i, y i * b i = 1 := by
    simp [Fin.sum_univ_succ,b]
    field_simp
    unfold d
    ring
  have bz : ∑ i, z i * b i = 0 := by
    simp [Fin.sum_univ_succ,b]
    ring
  let c := ∑ i, y i * l i
  let A (i j : Fin 6) := l i * b j + b i * l j - c * b i * b j
  have ha := twoArray_get A (by intro i j; unfold A; ring)
    (by intro i; unfold A; rw [hsym,hb])
  have eval (v : Line 6) (i : Fin 6) :
      act (twoArray A) 2 v i =
        l i * (∑ j, v j * b j) + b i * (∑ j, v j * l j)
          - c * b i * (∑ j, v j * b j) := by
    unfold act
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro j _
    rw [ha]
    unfold A
    ring
  refine ⟨twoArray A,twoArray_order A,?_,?_⟩
  · funext i
    rw [eval,by']
    unfold c
    ring
  · funext i
    rw [eval,bz,horth]
    simp
theorem two_surj {y z : Line 6} {J : Fin 3 → Line 6} {γ : ℝ}
    (hind : y 0 * z 1 - y 1 * z 0 ≠ 0)
    (hs : Function.Surjective (twoSystem γ z J)) :
    ∀ v : Line 3, ∃ X : Line 40, orderTwo X ∧ termD 2 γ y J X = v ∧ act X 2 z = 0 := by
  intro v
  let t : Line 6 := fun i => if h : i.val < 3 then v ⟨i.val,h⟩ else 0
  obtain ⟨l,hl⟩ := hs t
  have ho : ∑ i, z i * l i = 0 := congrFun hl 3
  have he : l 2 = l 3 := sub_eq_zero.mp (congrFun hl 4)
  obtain ⟨X,hX,hy,hz⟩ := two_interpolate hind ho he
  refine ⟨X,hX,?_,hz⟩
  funext k
  unfold termD
  rw [hy]
  exact (show twoLinear γ J l k = v k by
    simpa [twoSystem,t,k.isLt] using congrFun hl (⟨k.val,by omega⟩ : Fin 6))
end MOtie
end
end

-- TieNull
section
noncomputable section
namespace MOtie
open Finset
theorem act_six (X : Line 40) (r : ℕ) (y : Line 6) (i : Fin 6) :
    act X r y i =
      stamp X r i 0*y 0 + stamp X r i 1*y 1 + stamp X r i 2*y 2 +
      stamp X r i 3*y 3 + stamp X r i 4*y 4 + stamp X r i 5*y 5 := by
  unfold act
  simp [Fin.sum_univ_succ]
  ring
theorem act_out (X : Line 40) (r : ℕ) (y : Line 6) (i : Fin 6)
    (hx : (r = 0 ∧ 3 ≤ i.val) ∨ (r = 1 ∧ 4 ≤ i.val)) :
    act X r y i = 0 := by
  apply sum_eq_zero
  intro j _
  have ht : ∀ (s : Fin 2) (a b : Fin 6),
      ((s.val = 0 ∧ 3 ≤ a.val) ∨ (s.val = 1 ∧ 4 ≤ a.val)) →
        classIndex s.val (min a.val b.val) (max a.val b.val) = 40 := by decide +kernel
  have hs : r < 2 := by omega
  simp [stamp,ht ⟨r,hs⟩ i j hx]
private def tw : Fin 6 ≃ Fin 6 := Equiv.swap 2 3
private def cyc : Fin 6 ≃ Fin 6 :=
  (Equiv.swap 0 2).trans ((Equiv.swap 0 1).trans ((Equiv.swap 3 5).trans (Equiv.swap 3 4)))
private lemma equiv_act (X : Line 40) (r : ℕ) (y : Line 6)
    (e : Fin 6 ≃ Fin 6) (hy : ∀ i, y (e i) = y i)
    (hc : ∀ i j, classIndex r (min (e i).val (e j).val) (max (e i).val (e j).val) =
        classIndex r (min i.val j.val) (max i.val j.val)) (i : Fin 6) :
    act X r y (e i) = act X r y i := by
  unfold act
  symm
  apply Fintype.sum_equiv e
  intro j
  simp [stamp,hc,hy]
theorem act_tw (X : Line 40) (y : Line 6) (hy : y 2 = y 3) :
    act X 2 y 3 = act X 2 y 2 := by
  have h (i : Fin 6) : y (tw i) = y i := by
    fin_cases i <;> first | rfl | exact hy | exact hy.symm
  exact equiv_act X 2 y tw h (by decide +kernel) 2
theorem act_trip (X : Line 40) (h B C : ℝ)
    (ha : act X 3 (markY 3 3 h B C) 0 = 0)
    (hb : act X 3 (markY 3 3 h B C) 3 = 0) :
    act X 3 (markY 3 3 h B C) = 0 := by
  let y := markY 3 3 h B C
  have hy (i : Fin 6) : y (cyc i) = y i := by
    fin_cases i
    · rfl
    · rfl
    · rfl
    · change markY 3 3 h B C 5 = markY 3 3 h B C 3
      simp [markY,orbit,coordinate]; ring
    · change markY 3 3 h B C 3 = markY 3 3 h B C 4
      simp [markY,orbit,coordinate]; ring
    · rfl
  have u := equiv_act X 3 y cyc hy (by decide +kernel)
  have h2 : act X 3 y 2 = 0 := (u 0).trans ha
  have h1 : act X 3 y 1 = 0 := (u 2).trans h2
  have h5 : act X 3 y 5 = 0 := (u 3).trans hb
  have h4 : act X 3 y 4 = 0 := (u 5).trans h5
  funext i
  fin_cases i
  · exact ha
  · exact h1
  · exact h2
  · exact hb
  · exact h4
  · exact h5
theorem edge_orbit (h : ℝ) (r : ℕ) (hr : r < 4) (i : Fin 6) :
    markY 2 r h 0 0 i =
      if i = 0 then (if r = 3 then 0 else 1) else 0 := by
  interval_cases r <;> fin_cases i <;> norm_num [markY,orbit,coordinate]
theorem edge_vanish (X : Line 40) (h : ℝ) (r : ℕ) (hr : r < 3)
    (a : act X r (markY 2 r h 0 0) = 0) (y : Line 6) :
    act X r y 0 = 0 := by
  apply sum_eq_zero
  intro j _
  have e : stamp X r j 0 = 0 := by
    simpa [act,edge_orbit h r (by omega),show r ≠ 3 by omega] using congrFun a j
  rw [stamp_symm,e,zero_mul]
theorem orderTwo_out {X : Line 40} (ho : orderTwo X) (r : ℕ)
    (hr : r < 4) (hne : r ≠ 2) (y : Line 6) :
    act X r y = 0 := by
  funext i
  apply sum_eq_zero
  intro j _
  have hrange : ∀ (s : Fin 4) (a b : Fin 6), s.val ≠ 2 →
      let m := classIndex s.val (min a.val b.val) (max a.val b.val)
      m < 16 ∨ 32 ≤ m := by decide +kernel
  unfold stamp
  dsimp only
  split
  · rw [ho _ (hrange ⟨r,hr⟩ i j hne),zero_mul]
  · rw [zero_mul]
theorem D_on_two {X : Line 40} (ho : orderTwo X)
    {s : ℕ} (hs : s = 2 ∨ s = 3) (h B C : ℝ) (h0 : s = 2 → B = 0 ∧ C = 0) :
    profileD s h B C (gramMap h X) =
      twoLinear (gamma s 2 h) (markJ s 2 h B C) (act X 2 (markY s 2 h B C)) := by
  rw [profileD_gram hs h B C h0 X]
  rw [sum_eq_single_of_mem 2 (by decide : 2 ∈ range 4)]
  · rfl
  · intro r hr hr2
    funext k
    simp [termD,orderTwo_out ho r (mem_range.mp hr) hr2]
theorem D_on_zero {X : Line 40} {s : ℕ} (hs : s = 2 ∨ s = 3) (h B C : ℝ)
    (h0 : s = 2 → B = 0 ∧ C = 0)
    (hz : ∀ r < 4, act X r (markY s r h B C) = 0) :
    profileD s h B C (gramMap h X) = 0 := by
  rw [profileD_gram hs h B C h0 X]
  apply sum_eq_zero
  intro r hr
  funext k
  simp [termD,hz r (mem_range.mp hr)]
end MOtie
end
end

-- TieRestore
section
noncomputable section
namespace MOtie
private theorem restore (X : Line 40) (y : ℕ → Line 6) (h2 : y 2 2 = y 2 3)
    (hs : ∀ i : Fin 12, act X (labelT i.val).1 (y (labelT i.val).1) (labelT i.val).2 = 0) :
    ∀ r < 3, act X r (y r) = 0 := by
  intro r hr
  funext i
  interval_cases r <;> fin_cases i
  · exact hs 0
  · exact hs 1
  · exact hs 2
  · exact act_out X 0 (y 0) 3 (by decide)
  · exact act_out X 0 (y 0) 4 (by decide)
  · exact act_out X 0 (y 0) 5 (by decide)
  · exact hs 3
  · exact hs 4
  · exact hs 5
  · exact hs 6
  · exact act_out X 1 (y 1) 4 (by decide)
  · exact act_out X 1 (y 1) 5 (by decide)
  · exact hs 7
  · exact hs 8
  · exact hs 9
  · exact (act_tw X (y 2) h2).trans (hs 9)
  · exact hs 10
  · exact hs 11
theorem triangle_all {h B C : ℝ} {X : Line 40} (hz : triangleNull h B C X = 0) :
    ∀ r < 4, act X r (markY 3 r h B C) = 0 := by
  intro r hr
  rcases (show r = 3 ∨ r < 3 by omega) with h3 | h3
  · subst r
    exact act_trip X h B C (congrFun hz 12) (congrFun hz 13)
  · exact restore X (fun r => markY 3 r h B C) rfl
      (fun i => congrFun hz ⟨i.val,by omega⟩) r h3
theorem joint_all {h B C : ℝ} {X : Line 40} (hz : jointNull h B C X = 0) :
    (∀ r < 4, act X r (markY 2 r h 0 0) = 0) ∧
    (∀ r < 4, act X r (markY 3 r h B C) = 0) := by
  have edge : ∀ r < 3, act X r (markY 2 r h 0 0) = 0 := by
    apply restore X (fun r => markY 2 r h 0 0) rfl
    intro i
    have a := congrFun hz ⟨i.val,by omega⟩
    change (if i.val < 12 then channel 2 h 0 0 (labelT i.val) X
      else channel 3 h B C (labelJoint (i.val-12)) X) = 0 at a
    rw [if_pos i.isLt] at a
    exact a
  constructor
  · intro r hr
    by_cases h3 : r = 3
    · subst r
      funext i
      simp [act,edge_orbit h 3 (by decide)]
    · exact edge r (by omega)
  · apply triangle_all
    funext i
    fin_cases i
    · exact edge_vanish X h 0 (by decide) (edge 0 (by decide)) (markY 3 0 h B C)
    · exact congrFun hz 12
    · exact congrFun hz 13
    · exact edge_vanish X h 1 (by decide) (edge 1 (by decide)) (markY 3 1 h B C)
    · exact congrFun hz 14
    · exact congrFun hz 15
    · exact congrFun hz 16
    · exact edge_vanish X h 2 (by decide) (edge 2 (by decide)) (markY 3 2 h B C)
    · exact congrFun hz 17
    · exact congrFun hz 18
    · exact congrFun hz 19
    · exact congrFun hz 20
    · exact congrFun hz 21
    · exact congrFun hz 22
theorem stack_zero {a b : ℕ} {U : Line 40 →ₗ[ℝ] Line a} {V : Line 40 →ₗ[ℝ] Line b}
    {X : Line 40} (h₁ : U X = 0) (h₂ : V X = 0) : tieStack U V X = 0 := by
  funext i
  change (if g : i.val < a then U X ⟨i.val,g⟩ else V X ⟨i.val-a,by omega⟩) = 0
  rw [h₁,h₂]
  split <;> rfl
end MOtie
end
end

-- TieLift
section
noncomputable section
namespace MOtie
open Finset
private theorem act_sub_local (X W : Line 40) (r : ℕ) (y : Line 6) :
    act (X-W) r y = act X r y - act W r y := by
  funext i
  simp only [Pi.sub_apply,act,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold stamp
  dsimp only
  split <;> simp [sub_mul]
theorem two_single {y l : Line 6} (hy : y 0 ≠ 0) (hl : l 2 = l 3) :
    ∃ X : Line 40, orderTwo X ∧ act X 2 y = l := by
  let d := ∑ i, y i * l i
  let b : Line 6 := Pi.single 0 ((1+|d|)/y 0)
  have hb : b 2 = b 3 := by simp [b,Pi.single_apply]
  have he : ∑ i, y i * b i = 1+|d| := by
    simp [b,Pi.single_apply,mul_div_cancel₀ _ hy]
  have h1 : 0 < ∑ i, y i * b i := by rw [he]; positivity
  have h2 : 0 < ∑ i, y i * (l+b) i := by
    simp only [Pi.add_apply,mul_add,sum_add_distrib,he]
    change 0 < d + (1+|d|)
    linarith only [neg_le_abs d]
  have h3 : (l+b) 2 = (l+b) 3 := by simp only [Pi.add_apply,hl,hb]
  obtain ⟨X,hX,hx,_,_⟩ := two_correction (z:=0) (by simp) h3 h2
  obtain ⟨Y,hY,hy',_,_⟩ := two_correction (z:=0) (by simp) hb h1
  refine ⟨X-Y,fun i hi => ?_,?_⟩
  · simp only [Pi.sub_apply,hX i hi,hY i hi,sub_zero]
  · rw [act_sub_local,hx,hy',add_sub_cancel_right]
def joint (h B C : ℝ) : Line 23 →ₗ[ℝ] Line 6 where
  toFun x i := if u : i.val < 3 then profileD 2 h 0 0 x ⟨i,u⟩
    else profileD 3 h B C x ⟨i.val-3,by omega⟩
  map_add' x y := by
    funext i
    simp only [map_add,Pi.add_apply]
    split <;> rfl
  map_smul' r x := by
    funext i
    simp only [map_smul,RingHom.id_apply,Pi.smul_apply]
    split <;> rfl
theorem joint_zero {x : Line 23} {h B C : ℝ}
    (a : profileD 2 h 0 0 x = 0) (b : profileD 3 h B C x = 0) :
    joint h B C x = 0 := by
  ext i
  change (if u : i.val < 3 then profileD 2 h 0 0 x ⟨i,u⟩
    else profileD 3 h B C x ⟨i.val-3,by omega⟩) = 0
  rw [a,b]
  split <;> rfl
theorem joint_surjective {h B C : ℝ}
    (hind : markY 2 2 h 0 0 0 * markY 3 2 h B C 1 -
            markY 2 2 h 0 0 1 * markY 3 2 h B C 0 ≠ 0)
    (he : Function.Surjective
      (twoSystem (gamma 2 2 h) (markY 3 2 h B C) (markJ 2 2 h 0 0)))
    (ht : Function.Surjective
      (twoSystem (gamma 3 2 h) (markY 2 2 h 0 0) (markJ 3 2 h B C))) :
    Function.Surjective (joint h B C) := by
  intro v
  let a : Line 3 := fun i => v ⟨i.val,by omega⟩
  let b : Line 3 := fun i => v ⟨i.val+3,by omega⟩
  obtain ⟨E,hE,e1,e2⟩ := two_surj hind he a
  have hind' : markY 3 2 h B C 0 * markY 2 2 h 0 0 1 -
      markY 3 2 h B C 1 * markY 2 2 h 0 0 0 ≠ 0 := by
    intro heq
    apply hind
    linarith only [heq]
  obtain ⟨T,hT,t2,t1⟩ := two_surj hind' ht b
  have H1 := D_on_two hE (Or.inl rfl) h 0 0 (by simp)
  have H2 := D_on_two hE (Or.inr rfl) h B C (by simp)
  have H3 := D_on_two hT (Or.inl rfl) h 0 0 (by simp)
  have H4 := D_on_two hT (Or.inr rfl) h B C (by simp)
  have H5 : profileD 2 h 0 0 (gramMap h E) = a := H1.trans e1
  have H6 : profileD 3 h B C (gramMap h T) = b := H4.trans t2
  rw [e2] at H2
  rw [t1] at H3
  have zero (r : ℝ) (J : Fin 3 → Line 6) : twoLinear r J 0 = 0 := by
    funext i
    simp [twoLinear]
  rw [zero] at H2 H3
  refine ⟨gramMap h E + gramMap h T,?_⟩
  funext i
  change (if u : i.val < 3 then profileD 2 h 0 0 (gramMap h E + gramMap h T) ⟨i,u⟩
    else profileD 3 h B C (gramMap h E + gramMap h T) ⟨i.val-3,by omega⟩) = _
  rw [map_add,map_add,H5,H6,H2,H3,add_zero,zero_add]
  split
  · rfl
  · apply congrArg v
    exact Fin.ext (by simp; omega)
theorem mono_surjective {h B C : ℝ} (hy : markY 3 2 h B C 0 ≠ 0)
    (hs : ∀ v : Line 3, ∃ l : Line 6, l 2 = l 3 ∧
      twoLinear (gamma 3 2 h) (markJ 3 2 h B C) l = v) :
    Function.Surjective (profileD 3 h B C) := by
  intro v
  obtain ⟨l,hl,he⟩ := hs v
  obtain ⟨X,hX,hx⟩ := two_single hy hl
  refine ⟨gramMap h X,?_⟩
  rw [D_on_two hX (Or.inr rfl) h B C (by simp),hx,he]
end MOtie
end
end

-- TieInverse
section
noncomputable section
namespace MOtie
private def scaleJ (h : ℝ) := 2*(h+1)*(3*h-1)*(4*h-1)
private def liftJ (h x y z : ℝ) (i : Fin 6) :=
  if i.val = 0 then 0
  else if i.val = 1 then
    -(h-1)*(3*h-1)*(4*h-1)*x-(2*h-1)*(3*h-1)*y-(3*h-1)*z
  else if i.val = 4 then
    -4*h^2*(h-1)*(4*h-1)*x-2*h*(4*h^2-3*h+1)*y+(4*h^2-3*h+1)*z
  else if i.val = 5 then
    h*(2*h^2-h+1)*(4*h-1)*x+4*h^2*(h-1)*y-2*h*(h-1)*z
  else (2*h*(3*h-1)*(4*h-1)*x+(2*h-1)*(3*h-1)*y+(3*h-1)*z)/2
set_option maxHeartbeats 2000000 in
private theorem inverseJ (h B C x y z : ℝ) (k : Fin 3) :
    ∑ i, markJ 3 2 h B C k i * liftJ h x y z i =
      scaleJ h * (if k.val=0 then 2*x+B*y+C*z else if k.val=1 then y else z) := by
  fin_cases k <;>
    norm_num [markJ,orbit,coordinate,liftJ,scaleJ,Fin.sum_univ_succ] <;> ring
theorem triangle_direction {h B C : ℝ} (hh : 0 ≤ h) (hu : h ≤ 1/12) (v : Line 3) :
    ∃ l : Line 6, l 2 = l 3 ∧ twoLinear (gamma 3 2 h) (markJ 3 2 h B C) l = v := by
  have hs : scaleJ h ≠ 0 := by
    unfold scaleJ
    have h1 : h+1 ≠ 0 := by linarith
    have h2 : 3*h-1 ≠ 0 := by linarith
    have h3 : 4*h-1 ≠ 0 := by linarith
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h1) h2) h3
  have hg : gamma 3 2 h ≠ 0 := by
    have h1 : 1-h ≠ 0 := by linarith
    have h2 : 1-2*h ≠ 0 := by linarith
    have e : gamma 3 2 h = 6*(1-h)*(1-2*h) := by
      norm_num [gamma,Nat.descFactorial,Finset.prod_range_succ]
      ring
    rw [e]
    exact mul_ne_zero (mul_ne_zero (by norm_num) h1) h2
  let g := gamma 3 2 h
  let x := (v 0 - B * v 1 - C * v 2)/2
  refine ⟨fun i => liftJ h x (v 1) (v 2) i / (2*g*scaleJ h),rfl,?_⟩
  funext k
  have hv : (if k.val=0 then 2*x+B*v 1+C*v 2 else if k.val=1 then v 1 else v 2) = v k := by
    fin_cases k <;> first | rfl | (norm_num [x]; ring)
  unfold twoLinear
  simp only [← mul_div_assoc,← Finset.sum_div]
  rw [inverseJ,hv]
  unfold g
  field_simp
end MOtie
end
end

-- TieSolve
section
noncomputable section
namespace MOtie
theorem joint_solution {h B C : ℝ}
    (hy : markY 3 2 h B C 1 ≠ 0)
    (he : Function.Surjective
      (twoSystem (gamma 2 2 h) (markY 3 2 h B C) (markJ 2 2 h 0 0)))
    (ht : Function.Surjective
      (twoSystem (gamma 3 2 h) (markY 2 2 h 0 0) (markJ 3 2 h B C)))
    (hi : Function.Injective (jointMap h B C)) (v : Line 23)
    (hv₁ : profileD 2 h 0 0 v = 0) (hv₂ : profileD 3 h B C v = 0) :
    ∃ X : Line 40, gramMap h X = v ∧ jointNull h B C X = 0 ∧
      (∀ r < 4, act X r (markY 2 r h 0 0) = 0) ∧
      ∀ r < 4, act X r (markY 3 r h B C) = 0 := by
  have ho := joint_surjective (by simpa [edge_orbit h 2 (by decide)] using hy) he ht
  have zero (X : Line 40) (hz : jointNull h B C X = 0) :
      joint h B C (gramMap h X) = 0 := by
    obtain ⟨he',ht'⟩ := joint_all hz
    exact joint_zero (D_on_zero (Or.inl rfl) h 0 0 (by simp) he')
      (D_on_zero (Or.inr rfl) h B C (by simp) ht')
  obtain ⟨X,hG,hC,_⟩ := rank_solution (gramMap h) (jointNull h B C) (joint h B C)
    (0 : Line 40 →ₗ[ℝ] Line 0) (by decide) (by decide) ho zero
    (fun x hx hz _ => hi (by rw [map_zero]; exact stack_zero hx hz))
    v (joint_zero hv₁ hv₂) 0
  exact ⟨X,hG,hC,joint_all hC⟩
theorem upper_solution {h B C : ℝ} (hh : 0 ≤ h) (hu : h ≤ 1/12)
    (hy : markY 3 2 h B C 0 ≠ 0) (F : Line 40 →ₗ[ℝ] Line 6)
    (hi : Function.Injective (upperMap h B C F)) (v : Line 23)
    (hv : profileD 3 h B C v = 0) (w : Line 6) :
    ∃ X : Line 40, gramMap h X = v ∧ triangleNull h B C X = 0 ∧ F X = w ∧
      ∀ r < 4, act X r (markY 3 r h B C) = 0 := by
  have ho := mono_surjective hy (triangle_direction hh hu)
  obtain ⟨X,hG,hC,hF⟩ := rank_solution (gramMap h) (triangleNull h B C) (profileD 3 h B C)
    F (by decide) (by decide) ho
    (fun _ hz => D_on_zero (Or.inr rfl) h B C (by simp) (triangle_all hz))
    (fun x hx hz hf => hi (by rw [map_zero]; exact stack_zero hx (stack_zero hz hf)))
    v hv w
  exact ⟨X,hG,hC,hF,triangle_all hC⟩
end MOtie
end
end

-- TiePositive
section
noncomputable section
namespace MOtie
open Finset MOthree.Mark
private theorem two_positive {Q : Line 40} {l : Line 6} {d : ℝ}
    (ho : orderTwo Q) (hd : 0 < d) (hq : ∀ i j, stamp Q 2 i j = l i * l j / d) :
    ∀ r < 5, Positive (stamp Q r) := by
  intro r hr x
  by_cases he : r = 2
  · subst r
    have e : (∑ i, ∑ j, stamp Q 2 i j * x i * x j) = (∑ i, l i * x i)^2 / d := by
      rw [sq,sum_mul_sum,sum_div]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_div]
      refine sum_congr rfl fun j _ => ?_
      rw [hq]
      ring
    rw [e]
    exact div_nonneg (sq_nonneg _) hd.le
  · have hq0 (i j : Fin 6) : stamp Q r i j = 0 := by
      have hrange : ∀ (s : Fin 5) (a b : Fin 6), s.val ≠ 2 →
          let m := classIndex s.val (min a.val b.val) (max a.val b.val)
          m < 16 ∨ 32 ≤ m := by decide +kernel
      unfold stamp
      dsimp only
      split
      · exact ho _ (hrange ⟨r,hr⟩ i j he)
      · rfl
    simp [hq0]
theorem lifted_correction {s t : ℕ} {h b c B C a : ℝ} {l : Line 6} {v : Line 3}
    (hs : s = 2 ∨ s = 3) (hs₀ : s = 2 → b = 0 ∧ c = 0)
    (ht : t = 2 ∨ t = 3) (ht₀ : t = 2 → B = 0 ∧ C = 0)
    (he : twoSystem (gamma s 2 h) (markY t 2 h B C) (markJ s 2 h b c) l =
      fun i => if g : i.val < 3 then v ⟨i.val,g⟩ else if i.val = 5 then a else 0)
    (hd : 0 < ∑ i, markY s 2 h b c i * l i) :
    ∃ Q : Line 40, profileD s h b c (gramMap h Q) = v ∧
      profileD t h B C (gramMap h Q) = 0 ∧ orderTwo Q ∧
      (∀ i j, stamp Q 2 i j = l i * l j / (∑ k, markY s 2 h b c k * l k)) ∧
      ∀ r < 5, Positive (stamp Q r) := by
  have orth : ∑ i, markY t 2 h B C i * l i = 0 := congrFun he 3
  have symm : l 2 = l 3 := sub_eq_zero.mp (congrFun he 4)
  obtain ⟨Q,ho,ha,hz,hq⟩ := two_correction orth symm hd
  refine ⟨Q,?_,?_,ho,hq,two_positive ho hd hq⟩
  · rw [D_on_two ho hs h b c hs₀,ha]
    funext k
    simpa [twoSystem,k.isLt] using congrFun he (⟨k.val,by omega⟩ : Fin 6)
  · rw [D_on_two ho ht h B C ht₀,hz]
    funext i
    simp [twoLinear]
end MOtie
end
end

-- TieCorrected
section
noncomputable section
namespace MOtie
open MOthree.Mark
theorem joint_corrected {p h B C L : ℝ} (hh : 0 ≤ h) (hu : h ≤ 1/12)
    (hc : L • triangleM p h B C - triangleT p h B C = 0)
    (hy : markY 3 2 h B C 1 ≠ 0)
    (he : Function.Surjective
      (twoSystem (gamma 2 2 h) (markY 3 2 h B C) (markJ 2 2 h 0 0)))
    (ht : Function.Surjective
      (twoSystem (gamma 3 2 h) (markY 2 2 h 0 0) (markJ 3 2 h B C)))
    (hi : Function.Injective (jointMap h B C))
    (e t : Line 6)
    (heq : twoSystem (gamma 2 2 h) (markY 3 2 h B C) (markJ 2 2 h 0 0) e =
      fun i => if g : i.val < 3 then edgeM p h ⟨i.val,g⟩ else if i.val = 5 then -7/20 else 0)
    (htq : twoSystem (gamma 3 2 h) (markY 2 2 h 0 0) (markJ 3 2 h B C) t =
      fun i => if g : i.val < 3 then triangleM p h B C ⟨i.val,g⟩ else if i.val = 5 then 1/2 else 0)
    (hde : 0 < ∑ i, markY 2 2 h 0 0 i * e i) (hdt : 0 < ∑ i, markY 3 2 h B C i * t i) :
    ∃ w Q : Line 40, gramMap h (w + |L-1| • Q) = target p h (max 1 L) ∧
      jointNull h B C w = 0 ∧ (∀ r < 4, act w r (markY 2 r h 0 0) = 0) ∧
      (∀ r < 4, act w r (markY 3 r h B C) = 0) ∧ orderTwo Q ∧
      (∀ i j, stamp Q 2 i j = if 1 ≤ L then e i * e j / (∑ k, markY 2 2 h 0 0 k * e k)
        else t i * t j / (∑ k, markY 3 2 h B C k * t k)) ∧
      ∀ r < 5, Positive (stamp Q r) := by
  have hq : ∃ Q : Line 40,
      profileD 2 h 0 0 (target p h (max 1 L) - |L-1| • gramMap h Q) = 0 ∧
      profileD 3 h B C (target p h (max 1 L) - |L-1| • gramMap h Q) = 0 ∧ orderTwo Q ∧
      (∀ i j, stamp Q 2 i j = if 1 ≤ L then e i * e j / (∑ k, markY 2 2 h 0 0 k * e k)
        else t i * t j / (∑ k, markY 3 2 h B C k * t k)) ∧
      ∀ r < 5, Positive (stamp Q r) := by
    by_cases hL : 1 ≤ L
    · obtain ⟨Q,qe,qt,qo,qs,qp⟩ :=
        lifted_correction (Or.inl rfl) (by simp) (Or.inr rfl) (by simp) heq hde
      refine ⟨Q,?_,?_,qo,fun i j => (qs i j).trans (if_pos hL).symm,qp⟩
      · rw [max_eq_right hL,abs_of_nonneg (sub_nonneg.mpr hL),map_sub,map_smul,
          profileD_edge hh hu,qe,sub_self]
      · rw [max_eq_right hL,map_sub,map_smul,profileD_triangle hh hu,hc,qt,smul_zero,sub_zero]
    · obtain ⟨Q,qt,qe,qo,qs,qp⟩ :=
        lifted_correction (Or.inr rfl) (by simp) (Or.inl rfl) (by simp) htq hdt
      have hL' : L ≤ 1 := (lt_of_not_ge hL).le
      refine ⟨Q,?_,?_,qo,fun i j => (qs i j).trans (if_neg hL).symm,qp⟩
      · rw [max_eq_left hL',map_sub,map_smul,profileD_edge hh hu,qe,sub_self,zero_smul,
          smul_zero,sub_zero]
      · rw [max_eq_left hL',abs_of_nonpos (sub_nonpos.mpr hL'),neg_sub,map_sub,map_smul,
          profileD_triangle hh hu,qt,sub_smul,sub_eq_zero.mp hc,sub_self]
  obtain ⟨Q,q1,q2,qo,qs,qp⟩ := hq
  obtain ⟨w,hw,hn,he',ht'⟩ := joint_solution hy he ht hi _ q1 q2
  refine ⟨w,Q,?_,hn,he',ht',qo,qs,qp⟩
  rw [map_add,map_smul,hw,sub_add_cancel]
end MOtie
end
end

-- TieTrim
section
noncomputable section
namespace MOtie
open Finset MOthree.Mark
def first (up : Bool) (r : ℕ) : ℕ := if r ≥ 4 then 0 else if up || r == 3 then 1 else 2
def shape : ℕ → ℕ
  | 0 => 3
  | 1 => 4
  | 2 => 6
  | 3 => 6
  | _ => 3
def trimmed (up : Bool) (r : ℕ) (w : Line 40) (i j : Fin 6) : ℝ :=
  if i.val < first up r ∨ j.val < first up r ∨ shape r ≤ i.val ∨ shape r ≤ j.val then
    (if i = j then 1 else 0)
  else stamp w r i j
private def quadratic (A : Block) (x : Line 6) : ℝ :=
  ∑ i, ∑ j, A i j * x i * x j
private theorem quadratic_move {w : Line 40} {r : ℕ} {y : Line 6} (h : act w r y = 0)
    (x : Line 6) (a : ℝ) :
    quadratic (stamp w r) (x - a • y) = quadratic (stamp w r) x := by
  have u (z : Line 6) :
      (∑ i, ∑ j, stamp w r i j * z i * y j) = 0 := by
    apply sum_eq_zero
    intro i _
    have hz := congrFun h i
    calc
      _ = z i * act w r y i := by
        rw [act,mul_sum]
        exact sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [hz]; simp
  have v : (∑ i, ∑ j, stamp w r i j * y i * x j) = 0 := by
    rw [sum_comm,← u x]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [stamp_symm w r j i]
    ring
  calc
    _ = quadratic (stamp w r) x -
        a * (∑ i, ∑ j, stamp w r i j * (x - a • y) i * y j) -
        a * (∑ i, ∑ j, stamp w r i j * y i * x j) := by
      simp only [quadratic,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by rw [u,v]; simp
private theorem tail_stamp (w : Line 40) (r : ℕ) (hr : r < 5) (i j : Fin 6)
    (ha : shape r ≤ i.val ∨ shape r ≤ j.val) : stamp w r i j = 0 := by
  have ht : ∀ (s : Fin 5) (a b : Fin 6), (shape s.val ≤ a.val ∨ shape s.val ≤ b.val) →
      classIndex s.val (min a.val b.val) (max a.val b.val) = 40 := by decide +kernel
  simp [stamp,ht ⟨r,hr⟩ i j ha]
private theorem trimmed_test {up : Bool} {w : Line 40} {r : ℕ} (hr : r < 5)
    (hp : Positive (trimmed up r w)) (x : Line 6) (hx : ∀ i : Fin 6, i.val < first up r → x i = 0) :
    0 ≤ quadratic (stamp w r) x := by
  let z : Line 6 := fun i => if shape r ≤ i.val then 0 else x i
  refine (hp z).trans_eq ?_
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hi : shape r ≤ i.val
  · simp [tail_stamp w r hr i j (Or.inl hi),z,hi]
  by_cases hj : shape r ≤ j.val
  · simp [tail_stamp w r hr i j (Or.inr hj),z,hj]
  by_cases ha : i.val < first up r
  · simp [z,hx i ha]
  by_cases hb : j.val < first up r
  · simp [z,hx j hb]
  simp [z,hi,hj,ha,hb,trimmed]
theorem untrim (up : Bool) {h B C : ℝ} {w : Line 40}
    (hT : ∀ r < 4, act w r (markY 3 r h B C) = 0)
    (ht : ∀ r < 4, markY 3 r h B C 0 ≠ 0)
    (hE : up = false → ∀ r < 4, act w r (markY 2 r h 0 0) = 0)
    (he : up = false → ∀ r < 3, markY 3 r h B C 1 ≠ 0)
    (hp : ∀ r < 5, Positive (trimmed up r w)) : ∀ r < 5, Positive (stamp w r) := by
  intro r hr x
  change 0 ≤ quadratic (stamp w r) x
  by_cases h4 : 4 ≤ r
  · apply trimmed_test hr (hp r hr)
    simp [first,h4]
  have h3 : r < 4 := by omega
  let y := markY 3 r h B C
  by_cases hu : up = true ∨ r = 3
  · rw [← quadratic_move (hT r h3) x (x 0/y 0)]
    apply trimmed_test hr (hp r hr)
    intro i hi
    have hu' : (up || r == 3) = true := by simpa using hu
    have hi' : i.val < 1 := by simpa [first,h4,hu'] using hi
    have hi0 : i = 0 := Fin.ext (by simp; omega)
    subst i
    change x 0 - (x 0/y 0)*y 0 = 0
    rw [div_mul_cancel₀ _ (ht r h3),sub_self]
  · have hup : up = false := Bool.eq_false_iff.mpr (fun e => hu (Or.inl e))
    have hr' : r < 3 := by omega
    let z := x - (x 1/y 1) • y
    have hz : z 1 = 0 := by
      change x 1 - (x 1/y 1)*y 1 = 0
      rw [div_mul_cancel₀ _ (he hup r hr'),sub_self]
    rw [← quadratic_move (hT r h3) x (x 1/y 1)]
    change 0 ≤ quadratic (stamp w r) z
    rw [← quadratic_move (hE hup r h3) z (z 0)]
    apply trimmed_test hr (hp r hr)
    intro i hi
    have hi' : i.val < 2 := by simpa [first,h4,hup,show r ≠ 3 by omega] using hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      simp [edge_orbit h r h3,show r ≠ 3 by omega,hz]
end MOtie
end
end

-- TieSamples
section
noncomputable section
namespace MOtie
open MOthree.Mark Finset
variable {m n r : ℕ}
lemma K_map (h : ℝ) (f : Fin m ↪ Fin n) (s t : Slot r m) :
    K h (f ∘ s) (f ∘ t) = K h s t := by
  have eq : equalSlots (f ∘ s) (f ∘ t) = equalSlots s t := by
    ext i; simp [equalSlots]
  have sep : separated (f ∘ s) (f ∘ t) ↔ separated s t := by
    simp [separated]
  by_cases hs : separated s t
  · simp only [K,eq,if_pos hs,if_pos (sep.mpr hs)]
  · simp only [K,if_neg hs,if_neg (mt sep.mp hs)]
lemma difference_map (p h L : ℝ) (X : Fin 40 → ℝ)
    (f : Fin m ↪ Fin n) (a b c d : Edge m) :
    difference p h L (stamp X) (a.map f) (b.map f) (c.map f) (d.map f) =
      difference p h L (stamp X) a b c d := by
  have hi (i : ℕ) : Function.Injective (fun s : Slot i m => f ∘ s) := by
    intro s t e
    exact funext (fun j => f.injective (congrFun e j))
  simp only [difference,kernel4,← map_union,card_map,slots_inj,sum_image (hi _).injOn,K_map,role_inj]
def shapeOf (a b c d : Edge n) : Config :=
  (((a∪b)∪(c∪d)).card,(a∪b).card,(c∪d).card,(a∪c).card,
    (b∪d).card,(a∪d).card,(b∪c).card)
def dataOf (a b c d : Edge n) : Sparse :=
  packedOne a b c d ++ packedOne a c b d ++ packedOne a d b c
def checkSample (i : ℕ) (a b c d : Edge n) : Prop :=
  shapeOf a b c d = counts i ∧ packedEqual (dataOf a b c d) (rows i)
instance (i : ℕ) (a b c d : Edge n) : Decidable (checkSample i a b c d) := by
  unfold checkSample
  infer_instance
def fits4 (p h L : ℝ) (X : Fin 40 → ℝ) (a b c d : Edge n) :=
  difference p h L (stamp X) a b c d + difference p h L (stamp X) a c b d +
    difference p h L (stamp X) a d b c = 0
lemma fitSample (p h L : ℝ) (X : Fin 40 → ℝ)
    (he : gramMap h X = target p h L)
    (f : Fin m ↪ Fin n) (i : Fin 23) (a b c d : Edge m)
    (hc : checkSample i.val a b c d) :
    fits4 p h L X (a.map f) (b.map f) (c.map f) (d.map f) := by
  have hz : lin (exponent h X) (dataOf a b c d) = targetAt p h L (shapeOf a b c d) := by
    rw [hc.2.lin_eq,hc.1,← gramMap_eval,he]
    rfl
  simp only [dataOf,lin_add,packedOne_eval,shapeOf,targetAt] at hz
  have hc1 : (a∪c)∪(b∪d) = (a∪b)∪(c∪d) := by ac_rfl
  have hc2 : (a∪d)∪(b∪c) = (a∪b)∪(c∪d) := by ac_rfl
  simp only [fits4,difference_map]
  simp only [difference,hc1,hc2]
  linarith only [hz]
end MOtie
end
end

-- TieCasesA
section
noncomputable section
namespace MOtie
open MOthree.Mark
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data0 : checkSample 0 ({0,1} : Edge 2) ({0,1} : Edge 2) ({0,1} : Edge 2) ({0,1} : Edge 2) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data1 : checkSample 1 ({0,1} : Edge 3) ({0,1} : Edge 3) ({0,1} : Edge 3) ({0,2} : Edge 3) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data2 : checkSample 2 ({0,1} : Edge 4) ({0,1} : Edge 4) ({0,1} : Edge 4) ({2,3} : Edge 4) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data3 : checkSample 3 ({0,1} : Edge 3) ({0,1} : Edge 3) ({0,2} : Edge 3) ({0,2} : Edge 3) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data4 : checkSample 4 ({0,1} : Edge 4) ({0,1} : Edge 4) ({0,2} : Edge 4) ({0,3} : Edge 4) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data5 : checkSample 5 ({0,1} : Edge 3) ({0,1} : Edge 3) ({0,2} : Edge 3) ({1,2} : Edge 3) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data6 : checkSample 6 ({0,1} : Edge 4) ({0,1} : Edge 4) ({0,2} : Edge 4) ({1,3} : Edge 4) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data7 : checkSample 7 ({0,1} : Edge 4) ({0,1} : Edge 4) ({0,2} : Edge 4) ({2,3} : Edge 4) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data8 : checkSample 8 ({0,1} : Edge 5) ({0,1} : Edge 5) ({0,2} : Edge 5) ({3,4} : Edge 5) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data9 : checkSample 9 ({0,1} : Edge 4) ({0,1} : Edge 4) ({2,3} : Edge 4) ({2,3} : Edge 4) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data10 : checkSample 10 ({0,1} : Edge 5) ({0,1} : Edge 5) ({2,3} : Edge 5) ({2,4} : Edge 5) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data11 : checkSample 11 ({0,1} : Edge 6) ({0,1} : Edge 6) ({2,3} : Edge 6) ({4,5} : Edge 6) := by decide +kernel
end MOtie
end
end

-- TieCasesB
section
noncomputable section
namespace MOtie
open MOthree.Mark
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data12 : checkSample 12 ({0,1} : Edge 5) ({0,2} : Edge 5) ({0,3} : Edge 5) ({0,4} : Edge 5) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data13 : checkSample 13 ({0,1} : Edge 4) ({0,2} : Edge 4) ({0,3} : Edge 4) ({1,2} : Edge 4) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data14 : checkSample 14 ({0,1} : Edge 5) ({0,2} : Edge 5) ({0,3} : Edge 5) ({1,4} : Edge 5) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data15 : checkSample 15 ({0,1} : Edge 6) ({0,2} : Edge 6) ({0,3} : Edge 6) ({4,5} : Edge 6) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data16 : checkSample 16 ({0,1} : Edge 5) ({0,2} : Edge 5) ({1,2} : Edge 5) ({3,4} : Edge 5) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data17 : checkSample 17 ({0,1} : Edge 4) ({0,2} : Edge 4) ({1,3} : Edge 4) ({2,3} : Edge 4) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data18 : checkSample 18 ({0,1} : Edge 5) ({0,2} : Edge 5) ({1,3} : Edge 5) ({2,4} : Edge 5) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data19 : checkSample 19 ({0,1} : Edge 6) ({0,2} : Edge 6) ({1,3} : Edge 6) ({4,5} : Edge 6) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data20 : checkSample 20 ({0,1} : Edge 6) ({0,2} : Edge 6) ({3,4} : Edge 6) ({3,5} : Edge 6) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data21 : checkSample 21 ({0,1} : Edge 7) ({0,2} : Edge 7) ({3,4} : Edge 7) ({5,6} : Edge 7) := by decide +kernel
end MOtie
end
end

-- TieCasesC
section
noncomputable section
namespace MOtie
open MOthree.Mark
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma data22 : checkSample 22 ({0,1} : Edge 8) ({2,3} : Edge 8) ({4,5} : Edge 8) ({6,7} : Edge 8) := by decide +kernel
end MOtie
end
end

-- PatternRows
section
noncomputable section
namespace MOtie
open MOthree.Mark Finset
variable {n r : ℕ}
lemma K_swap (h : ℝ) (s t : Slot r n) : K h s t = K h t s := by
  have sep : separated s t ↔ separated t s := by
    unfold separated
    simp only [fun i => pair_comm (s i) (t i)]
  have eq : equalSlots s t = equalSlots t s := by
    ext i; simp [equalSlots,eq_comm]
  by_cases hs : separated s t
  · simp only [K,eq,if_pos hs,if_pos (sep.mp hs)]
  · simp only [K,if_neg hs,if_neg (mt sep.mpr hs)]
lemma kernel4_swap (h : ℝ) (x : Fin 40 → ℝ) (a b c d : Edge n) :
    kernel4 h (stamp x) c d a b = kernel4 h (stamp x) a b c d := by
  unfold kernel4
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl (fun s _ => sum_congr rfl (fun t _ => ?_))
  rw [K_swap h t s,stamp_symm x i (role c d t)]
lemma diffAB (p h L : ℝ) (x : Fin 40 → ℝ) (a b c d : Edge n) :
    difference p h L (stamp x) b a c d = difference p h L (stamp x) a b c d := by
  simp only [difference,kernel4,role_comm b a,union_comm b a]
lemma diffCD (p h L : ℝ) (x : Fin 40 → ℝ) (a b c d : Edge n) :
    difference p h L (stamp x) a b d c = difference p h L (stamp x) a b c d := by
  simp only [difference,kernel4,role_comm d c,union_comm d c]
lemma diffSwap (p h L : ℝ) (x : Fin 40 → ℝ) (a b c d : Edge n) :
    difference p h L (stamp x) c d a b = difference p h L (stamp x) a b c d := by
  simp only [difference,kernel4_swap h x a b c d,union_comm (c∪d) (a∪b)]
  ring
def representatives (p h L : ℝ) : Prop :=
  ∃ H : ℕ → Block,
    (∀ r, r < 5 → Positive (H r)) ∧
    let F := Finset (Fin 8)
    let D := difference (m:=8) p h L H
    (∀ a b c d, D b a c d=D a b c d ∧ D c d a b=D a b c d ∧ D a b d c=D a b c d) ∧
    ∀ n ∈ ([101010,1201010,2321010,1202010,2302010,1212010,2312010,2322010,3432010,2323210,3423210,4543210,3403020,2213020,3413020,4543020,3432120,2323120,3423120,4543120,4534320,5654320,6765432] : List ℕ),
      ∀ f : Fin (n/1000000+2) ↪ Fin 8,
      let e (i : ℕ) : F := {f (Fin.ofNat _ (n/10^i%10)),f (Fin.ofNat _ (n/10^(i+1)%10))}
      let a : F := {f 0,f 1}
      D a (e 0) (e 2) (e 4)+D a (e 2) (e 0) (e 4)+D a (e 4) (e 0) (e 2)=0
set_option maxHeartbeats 1000000 in
theorem check_representatives (p h L : ℝ) (x : Fin 40 → ℝ)
    (he : gramMap h x = target p h L) (hp : ∀ r, r < 5 → Positive (stamp x r)) :
    representatives p h L := by
  refine ⟨stamp x,hp,?_,?_⟩
  · exact fun a b c d =>
      ⟨diffAB _ _ _ _ a b c d,diffSwap _ _ _ _ a b c d,diffCD _ _ _ _ a b c d⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro f
    have e := fitSample p h L x he (m:=2) f 0 _ _ _ _ data0
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro f
    have e := fitSample p h L x he (m:=3) f 1 _ _ _ _ data1
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro f
    have e := fitSample p h L x he (m:=4) f 2 _ _ _ _ data2
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro f
    have e := fitSample p h L x he (m:=3) f 3 _ _ _ _ data3
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro f
    have e := fitSample p h L x he (m:=4) f 4 _ _ _ _ data4
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro f
    have e := fitSample p h L x he (m:=3) f 5 _ _ _ _ data5
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro f
    have e := fitSample p h L x he (m:=4) f 6 _ _ _ _ data6
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro f
    have e := fitSample p h L x he (m:=4) f 7 _ _ _ _ data7
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro f
    have e := fitSample p h L x he (m:=5) f 8 _ _ _ _ data8
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro f
    have e := fitSample p h L x he (m:=4) f 9 _ _ _ _ data9
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro f
    have e := fitSample p h L x he (m:=5) f 10 _ _ _ _ data10
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro f
    have e := fitSample p h L x he (m:=6) f 11 _ _ _ _ data11
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro f
    have e := fitSample p h L x he (m:=5) f 12 _ _ _ _ data12
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro f
    have e := fitSample p h L x he (m:=4) f 13 _ _ _ _ data13
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro f
    have e := fitSample p h L x he (m:=5) f 14 _ _ _ _ data14
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro f
    have e := fitSample p h L x he (m:=6) f 15 _ _ _ _ data15
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro f
    have e := fitSample p h L x he (m:=5) f 16 _ _ _ _ data16
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro f
    have e := fitSample p h L x he (m:=4) f 17 _ _ _ _ data17
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro f
    have e := fitSample p h L x he (m:=5) f 18 _ _ _ _ data18
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro f
    have e := fitSample p h L x he (m:=6) f 19 _ _ _ _ data19
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro f
    have e := fitSample p h L x he (m:=6) f 20 _ _ _ _ data20
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro f
    have e := fitSample p h L x he (m:=7) f 21 _ _ _ _ data21
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
  · intro f
    have e := fitSample p h L x he (m:=8) f 22 _ _ _ _ data22
    simp only [Finset.map_insert,Finset.map_singleton] at e
    exact e
end MOtie
end
end

-- TieBridgeSolve
section
noncomputable section
namespace MOtie.Fixed
open Finset MOthree.Mark
def beta (up : Bool) : ℝ := if up then 15/2 else 20
def tiling (up : Bool) (x y : ℝ) : ℝ :=
  if up then (126/1000-cap up y/4)*(1-x)+x/6 else 106/1000+x/50-cap up y/4
def Stable {m : ℕ} (A : Line 40 →ₗ[ℝ] Line m) (c : ℝ) : Prop :=
  ∀ v d, 0 ≤ d → (∀ i, |A v i| ≤ d) → ∀ j, |v j| ≤ c*d
def Residual (up : Bool) (p h B C L : ℝ) (Z : Line 40) : Prop :=
  ∃ (w : Line 40) (d : ℝ), 0 ≤ d ∧
    (∀ i, |gramMap h (w+Z) i - target p h L i| ≤ d) ∧
    (if up then ∀ i, |triangleNull h B C w i| ≤ d
     else ∀ i, |jointNull h B C w i| ≤ d) ∧
    ∀ w' : Line 40, (∀ j, |w' j - w j| ≤ beta up*d) →
      ∀ r < 5, Positive (trimmed up r w')
def edgeSys (h B C : ℝ) := twoSystem (gamma 2 2 h) (markY 3 2 h B C) (markJ 2 2 h 0 0)
def triSys (h B C : ℝ) := twoSystem (gamma 3 2 h) (markY 2 2 h 0 0) (markJ 3 2 h B C)
def edgeRight (p h : ℝ) (i : Fin 6) :=
  if g : i.val < 3 then edgeM p h ⟨i.val,g⟩ else if i.val = 5 then -7/20 else 0
def triRight (p h B C : ℝ) (i : Fin 6) :=
  if g : i.val < 3 then triangleM p h B C ⟨i.val,g⟩ else if i.val = 5 then 1/2 else 0
def denominator (s : ℕ) (h B C : ℝ) (v : Line 6) := ∑ i, markY s 2 h B C i * v i
def Match (h B C L : ℝ) (e t : Line 6) (Q : Line 40) : Prop :=
  orderTwo Q ∧ ∀ i j, stamp Q 2 i j =
    if 1 ≤ L then e i * e j / denominator 2 h 0 0 e
    else t i * t j / denominator 3 h B C t
def Joint (p h B C L : ℝ) : Prop :=
  (∀ r < 3, markY 3 r h B C 1 ≠ 0) ∧
  Function.Surjective (edgeSys h B C) ∧ Function.Surjective (triSys h B C) ∧
  ∃ (e t : Line 6), edgeSys h B C e = edgeRight p h ∧ triSys h B C t = triRight p h B C ∧
    0 < denominator 2 h 0 0 e ∧ 0 < denominator 3 h B C t ∧
    ∀ Q : Line 40, Match h B C L e t Q →
      Residual false p h B C (max 1 L) (|L-1| • Q)
def Local (up : Bool) (x y p h : ℝ) : Prop :=
  ∃ B C L : ℝ, chart p h L ∧ L • triangleM p h B C - triangleT p h B C = 0 ∧
    (∀ r < 4, markY 3 r h B C 0 ≠ 0) ∧ Close up x y h B C ∧
    (if up then Residual true p h B C L 0 else Joint p h B C L)
def Square (up : Bool) : Prop :=
  ∀ x y : ℝ, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
    Local up x y (tiling up x y) (cap up y)
lemma Stable.inj {m : ℕ} {A : Line 40 →ₗ[ℝ] Line m} {c : ℝ} (h : Stable A c) :
    Function.Injective A := by
  intro X Y hxy
  have hv (i : Fin m) : |A (X-Y) i| ≤ 0 := by simp [map_sub,hxy]
  funext j
  have hj := h (X-Y) 0 le_rfl hv j
  simpa [sub_eq_zero] using hj
lemma stack_bound {m n : ℕ} (A : Line 40 →ₗ[ℝ] Line m) (B : Line 40 →ₗ[ℝ] Line n)
    (v : Line 40) (d : ℝ) (ha : ∀ i, |A v i| ≤ d) (hb : ∀ i, |B v i| ≤ d) :
    ∀ i, |tieStack A B v i| ≤ d := by
  intro i
  simp only [tieStack,LinearMap.coe_mk,AddHom.coe_mk]
  split
  · exact ha _
  · exact hb _
lemma near_gram (p h L : ℝ) (w w' Z : Line 40) (d : ℝ)
    (hw : ∀ i, |gramMap h (w+Z) i - target p h L i| ≤ d)
    (he : gramMap h (w'+Z) = target p h L) : ∀ i, |gramMap h (w'-w) i| ≤ d := by
  intro i
  rw [show w'-w=(w'+Z)-(w+Z) by abel,map_sub,he,Pi.sub_apply,abs_sub_comm]
  exact hw i
lemma near_null {m : ℕ} (A : Line 40 →ₗ[ℝ] Line m) (w w' : Line 40) (d : ℝ)
    (hw : ∀ i, |A w i| ≤ d) (he : A w' = 0) : ∀ i, |A (w'-w) i| ≤ d := by
  intro i
  simpa [map_sub,he] using hw i
lemma supplement (w Q : Line 40) (c : ℝ) (hc : 0 ≤ c)
    (hw : ∀ r < 5, Positive (stamp w r)) (hq : ∀ r < 5, Positive (stamp Q r)) :
    ∀ r < 5, Positive (stamp (w+c • Q) r) := by
  intro r hr z
  have he (i j : Fin 6) :
      stamp (w+c • Q) r i j*z i*z j = stamp w r i j*z i*z j + c*(stamp Q r i j*z i*z j) := by
    unfold stamp
    dsimp only
    split <;> simp [add_mul,mul_assoc]
  simp only [he,sum_add_distrib,← Finset.mul_sum]
  exact add_nonneg (hw r hr z) (mul_nonneg hc (hq r hr z))
lemma lower_done {p h B C L : ℝ} (hh : 0 ≤ h) (hu : h ≤ 1/12)
    (hs : Stable (jointMap h B C) (beta false))
    (hc : L • triangleM p h B C - triangleT p h B C = 0)
    (hy : ∀ r < 4, markY 3 r h B C 0 ≠ 0)
    (hr : Joint p h B C L) : representatives p h (max 1 L) := by
  obtain ⟨hy1,se,st,e,t,he,ht,pe,pt,m⟩ := hr
  obtain ⟨w',Q,heq,hb,hE,hT,hq,hf,hpos⟩ := joint_corrected hh hu hc
    (hy1 2 (by decide)) se st hs.inj e t he ht pe pt
  obtain ⟨w,d,hd,hg,hn,hp⟩ := m Q ⟨hq,hf⟩
  have h1 := near_gram p h (max 1 L) w w' (|L-1| • Q) d hg heq
  have h2 := near_null (jointNull h B C) w w' d hn hb
  have hv := hs (w'-w) d hd (stack_bound _ _ _ d h1 h2)
  have hw := untrim false hT hy (fun _ => hE) (fun _ => hy1) (hp w' hv)
  exact check_representatives p h _ _ heq (supplement w' Q _ (abs_nonneg _) hw hpos)
end MOtie.Fixed
end
end

-- Kronecker
section
namespace Kronecker
open Finset
def digits (B : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ j ∈ range n, f j * B^j
private lemma bound {B M n : ℕ} (f : ℕ → ℕ) (hf : ∀ j < n, f j ≤ M) :
    digits B f n * B ≤ digits B f n + M * B^n := by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    specialize ih (fun j hj => hf j (by omega))
    have he : digits B f (n+1) = digits B f n + f n * B^n := sum_range_succ _ _
    rw [he,pow_succ]
    by_cases h : 0 < B
    · have ht := hf n (by omega)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ht
      rw [hd] at ih ⊢
      have h0 := Nat.mul_le_mul_left (d*B^n) h
      nlinarith only [ih,h0]
    · have : B = 0 := by omega
      simp [this]
private lemma split_digits (B : ℕ) (y : ℕ → ℕ) (r i : ℕ) :
    digits B y (r+1+i) = digits B y r +
      (y r + digits B (fun j => y (r+1+j)) i * B) * B^r := by
  unfold digits
  rw [sum_range_add, sum_range_succ, sum_mul]
  simp only [pow_add,pow_one]
  simp only [← mul_assoc]
  rw [add_assoc, add_mul, sum_mul]
  congr 2
  apply sum_congr rfl
  intro j _
  ring
theorem central_digit {B M n : ℕ} (x y : ℕ → ℕ)
    (hx : ∀ i < n, x i ≤ M) (hy : ∀ i < n, y i ≤ M)
    (hs : n * (M*M) + 1 < B) :
    (digits B x n * digits B y n / B^(n-1)) % B =
      ∑ i ∈ range n, x i * y (n-1-i) := by
  have hB : 0 < B := by omega
  let P := B^(n-1)
  have hp : 0 < P := pow_pos hB _
  let mid i := x i * y (n-1-i)
  let low i := x i * B^i * digits B y (n-1-i)
  let high (i : ℕ) := x i * digits B (fun j => y (n-1-i+1+j)) i
  have he (i : ℕ) (hi : i ∈ range n) :
      x i * B^i * digits B y n = low i + (mid i + high i * B) * P := by
    have hi' := mem_range.mp hi
    have ha := split_digits B y (n-1-i) i
    rw [show n-1-i+1+i = n by omega] at ha
    have hpi : P = B^(n-1-i)*B^i := by rw [← pow_add,show n-1-i+i = n-1 by omega]
    rw [ha,hpi]
    unfold low mid high
    ring
  have lo (i : ℕ) (hi : i ∈ range n) : low i * B ≤ low i + M*M*P := by
    have hi' := mem_range.mp hi
    have h := bound (B:=B) (n:=n-1-i) y (fun j hj => hy j (by omega))
    have h₁ := Nat.mul_le_mul_left (x i * B^i) h
    have h₂ := Nat.mul_le_mul_right (B^i * M * B^(n-1-i)) (hx i hi')
    have hpi : P = B^(n-1-i)*B^i := by rw [← pow_add,show n-1-i+i = n-1 by omega]
    unfold low
    rw [hpi]
    nlinarith only [h₁,h₂]
  have hl : ∑ i ∈ range n, low i < P := by
    have ha := sum_le_sum lo
    rw [← sum_mul, sum_add_distrib,sum_const,card_range,nsmul_eq_mul, Nat.cast_id,← mul_assoc] at ha
    by_contra! h
    have hc := Nat.mul_le_mul_left (n*(M*M)) h
    have hb := Nat.mul_lt_mul_of_pos_left hs (hp.trans_le h)
    nlinarith only [ha,hc,hb]
  have hm : ∑ i ∈ range n, mid i < B := by
    have le (i : ℕ) (hi : i ∈ range n) : mid i ≤ M*M := by
      have hi' := mem_range.mp hi
      exact Nat.mul_le_mul (hx i hi') (hy _ (by omega))
    have ha := sum_le_sum le
    rw [sum_const,card_range,nsmul_eq_mul, Nat.cast_id] at ha
    omega
  have ha := sum_congr rfl he
  rw [← sum_mul, sum_add_distrib, ← sum_mul, sum_add_distrib, ← sum_mul] at ha
  change (digits B x n * digits B y n / P) % B = _
  rw [show digits B x n * digits B y n = _ from ha, Nat.add_mul_div_right _ _ hp,
    Nat.div_eq_of_lt hl, zero_add, Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hm]
def bias : ℤ := 2^60
def base : ℕ := 2^128
def enc (x : ℤ) : ℕ := (x + bias).toNat
def pack : List ℤ → ℕ
  | [] => 0
  | x::xs => enc x + (pack xs <<< 128)
def dot (x y : List ℤ) : ℤ :=
  let a := (pack x * pack y.reverse) >>> (128*(x.length-1))
  ((a &&& (base-1) : ℕ) : ℤ) - bias*(x.sum + y.sum) - x.length*bias^2
def mul (rows cols : List (List ℤ)) : List (List ℤ) :=
  rows.map fun r => cols.map fun c => dot r c
def ok (x : List ℤ) : Prop := ∀ i < x.length, |x.getD i 0| ≤ bias
theorem pack_eq (xs : List ℤ) :
    pack xs = digits base (fun j => enc (xs.getD j 0)) xs.length := by
  unfold digits
  induction xs with
  | nil =>
    rw [List.length_nil, range_zero, sum_empty]
    rfl
  | cons z zs ih =>
    have recp : pack (z::zs) = enc z + (pack zs <<< 128) := rfl
    rw [recp, Nat.shiftLeft_eq, ih, List.length_cons, sum_range_succ', sum_mul,add_comm]
    have hz : (z::zs).getD 0 0 = z := rfl
    simp only [List.getD_cons_succ, hz, pow_succ, pow_zero, mul_one, mul_assoc]
    rfl
lemma sum_getD (xs : List ℤ) :
    ∑ i ∈ range xs.length, xs.getD i 0 = xs.sum := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    rw [List.length_cons,sum_range_succ']
    simp only [List.getD_cons_succ,ih]
    simp [List.getD,add_comm]
lemma bound_enc {a : ℤ} (ha : |a| ≤ bias) : enc a ≤ 2^61 := by
  have ht := (abs_le.mp ha).2
  unfold bias at ht
  unfold enc bias
  omega
lemma enc_bias {a : ℤ} (ha : |a| ≤ bias) : (enc a : ℤ) = a + bias :=
  Int.toNat_of_nonneg (by have := (abs_le.mp ha).1; omega)
theorem dot_spec (x y : List ℤ) (len : x.length = y.length)
    (size : x.length ≤ 55) (hx : ok x) (hy : ok y) :
    dot x y = ∑ i ∈ range x.length, x.getD i 0 * y.getD i 0 := by
  have hn : x.length * (2^61 * 2^61) + 1 < base := by unfold base; omega
  let a (i : ℕ) := enc (x.getD i 0)
  let b (i : ℕ) := enc (y.reverse.getD i 0)
  have ha (i : ℕ) (hi : i < x.length) : a i ≤ 2^61 := bound_enc (hx i hi)
  have hb (i : ℕ) (hi : i < x.length) : b i ≤ 2^61 := by
    unfold b
    rw [List.getD_reverse i (by omega)]
    exact bound_enc (hy _ (by omega))
  have ht := central_digit a b ha hb hn
  have hu (i : ℕ) (hi : i ∈ range x.length) :
      ((a i * b (x.length-1-i) : ℕ) : ℤ) =
        x.getD i 0 * y.getD i 0 + bias * (x.getD i 0 + y.getD i 0) + bias^2 := by
    have hi' := mem_range.mp hi
    unfold a b
    rw [List.getD_reverse _ (by omega), show y.length-1-(x.length-1-i) = i by omega,
      Nat.cast_mul, enc_bias (hx i hi'), enc_bias (hy i (by omega))]
    ring
  unfold dot
  simp only [pack_eq, List.length_reverse, ← len, Nat.shiftRight_eq_div_pow,
    pow_mul, base, Nat.and_two_pow_sub_one_eq_mod]
  change ((digits base a x.length * digits base b x.length / base^(x.length-1) % base : ℕ) : ℤ)
    - bias*(x.sum + y.sum) - x.length*bias^2 = _
  rw [ht, Nat.cast_sum, sum_congr rfl hu, sum_add_distrib, sum_add_distrib, ← mul_sum,
    sum_add_distrib, sum_getD x, len, sum_getD y, sum_const, card_range, nsmul_eq_mul]
  ring
lemma entry (rows cols : List (List ℤ)) (i j : ℕ)
    (hi : i < rows.length) (hj : j < cols.length) :
    ((mul rows cols).getD i []).getD j 0 = dot (rows.getD i []) (cols.getD j []) := by
  unfold mul
  rw [List.getD_eq_getElem (n:=i) _ _ (by simpa using hi),List.getElem_map,
      List.getD_eq_getElem (n:=j) _ _ (by simpa using hj),List.getElem_map,
      List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj]
theorem mul_spec (rows cols : List (List ℤ)) (i j : ℕ)
    (hi : i < rows.length) (hj : j < cols.length)
    (len : (rows.getD i []).length = (cols.getD j []).length)
    (size : (rows.getD i []).length ≤ 55) (hx : ok (rows.getD i [])) (hy : ok (cols.getD j [])) :
    ((mul rows cols).getD i []).getD j 0 =
      ∑ t ∈ range (rows.getD i []).length, (rows.getD i []).getD t 0 * (cols.getD j []).getD t 0 := by
  rw [entry rows cols i j hi hj, dot_spec _ _ len size hx hy]
end Kronecker
end

-- BoxDefs
section
namespace MOtie.BoxCheck
structure Input where
  m : ℕ
  unit : ℤ
  b : ℤ
  R : ℕ → ℕ → ℕ → ℤ
  B : ℕ → ℕ → ℕ → ℕ → ℤ
  e : ℕ → ℤ
def lower : Input :=
  ⟨46,24000000000000,8,lowerRZ,lowerBZ,fun k => if 35 ≤ k then 11 else 0⟩
def every (n : ℕ) (p : ℕ → Bool) := (List.range n).all p
def total (n : ℕ) (f : ℕ → ℤ) := ((List.range n).map f).sum
def vec (n : ℕ) (f : ℕ → ℤ) := (List.range n).map f
def mag (x : ℤ) : ℤ := x.natAbs
def small (n : ℕ) (f : ℕ → ℤ) := every n fun k => decide (mag (f k) ≤ Kronecker.bias)
namespace Input
def D (T : Input) := 5*T.unit*16384
def product (T : Input) (a r t i j : ℕ) : ℤ :=
  Kronecker.dot (vec T.m (T.R t i)) (vec T.m (fun k => T.B a r k j))
def q (T : Input) (a r i : ℕ) : ℤ :=
  total 40 fun j => mag ((if i=j then T.D else 0) -
    ((5 - (r:ℤ))*T.product a r 0 i j + (r:ℤ)*T.product a (r-1) 1 i j))
def cost (T : Input) (t i : ℕ) : ℤ :=
  total T.m fun k => mag (T.R t i k) * T.e k
def dims (T : Input) : Bool :=
  every 2 fun t => every 40 fun i => small T.m (T.R t i) &&
    decide (total T.m (fun k => mag (T.R t i k)) ≤ T.b*16384)
def block (T : Input) (a r : ℕ) : Bool :=
  (every 40 fun j => small T.m (fun k => T.B a r k j) &&
    small T.m (fun k => T.B a (r-1) k j)) &&
  (every 40 fun i =>
    let val := T.q a r i
    every 2 fun t => decide (200*val + 5*T.unit*T.cost t i ≤ 120*T.D))
def valid (T : Input) : Bool :=
  T.dims && every 2 (fun a => every 6 (fun r => T.block a r))
end Input
end MOtie.BoxCheck
end

-- BoxSound
section
namespace MOtie
namespace BoxCheck
open Finset
lemma all_range {n : ℕ} {f : ℕ → Bool} :
    every n f = true ↔ ∀ i < n, f i = true := by
  simp [every, List.all_eq_true]
lemma total_sum (f : ℕ → ℤ) (n : ℕ) :
    total n f = ∑ k ∈ range n, f k := by
  unfold total
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, sum_range_succ, ih]
lemma real_total (f : ℕ → ℤ) (n : ℕ) :
    (total n f : ℝ) = ∑ k : Fin n, (f k.val : ℝ) := by
  rw [total_sum,← Fin.sum_univ_eq_sum_range,Int.cast_sum]
lemma real_mag (z : ℤ) : (mag z : ℝ) = |(z:ℝ)| := by
  rw [mag,← Int.abs_eq_natAbs,Int.cast_abs]
lemma vec_len (n : ℕ) (v : ℕ → ℤ) : (vec n v).length = n := by simp [vec]
lemma vec_at {n : ℕ} (v : ℕ → ℤ) (i : ℕ) (hi : i < n) : (vec n v).getD i 0 = v i := by
  rw [List.getD_eq_getElem _ _ (by simpa [vec] using hi)]
  simp [vec]
lemma vec_ok {n : ℕ} {v : ℕ → ℤ} (hv : small n v = true) :
    Kronecker.ok (vec n v) := by
  intro i hi
  rw [vec_len] at hi
  rw [vec_at _ _ hi, Int.abs_eq_natAbs]
  exact of_decide_eq_true ((all_range.mp hv) i hi)
noncomputable section
namespace Input
variable (T : Input)
def Rreal (t : Fin 2) (i : Fin 40) (k : Fin T.m) : ℝ :=
  (T.R t.val i.val k.val : ℝ) / 16384
def Breal (a : Fin 2) (r : ℕ) (k : Fin T.m) (j : Fin 40) : ℝ :=
  (T.B a.val r k.val j.val : ℝ) / (T.unit:ℝ)
def ereal (k : Fin T.m) : ℝ := (T.e k.val : ℝ) / 200
lemma r_ok (hc : T.dims = true) (t : Fin 2) (i : Fin 40) :
    small T.m (T.R t.val i.val) = true ∧
      total T.m (fun k => mag (T.R t.val i.val k)) ≤ T.b * 16384 := by
  have h := all_range.mp (all_range.mp hc _ t.isLt) _ i.isLt
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using h
lemma real_norm (hc : T.dims = true) (t : Fin 2) (i : Fin 40) :
    ∑ k, |T.Rreal t i k| ≤ (T.b:ℝ) := by
  have h := (T.r_ok hc t i).2
  have hr : (total T.m (fun k => mag (T.R t.val i.val k)) : ℝ) ≤ (T.b:ℝ)*16384 := by
    exact_mod_cast h
  rw [real_total] at hr
  simp only [real_mag] at hr
  simp only [Rreal, abs_div, abs_of_pos (by norm_num : (0:ℝ)<16384), ← sum_div]
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<16384)).mpr hr
lemma prod_real (hs : T.m ≤ 55) (a : Fin 2) (r : ℕ) (t : Fin 2)
    (i j : Fin 40) (hc : T.dims = true)
    (hb : small T.m (fun k => T.B a.val r k j.val) = true) :
    (∑ k, T.Rreal t i k * T.Breal a r k j) =
      (T.product a.val r t.val i.val j.val : ℝ)/(16384*(T.unit:ℝ)) := by
  let v := T.R t.val i.val
  let u := fun k => T.B a.val r k j.val
  have he := Kronecker.dot_spec (vec T.m v) (vec T.m u)
    (by rw [vec_len, vec_len]) (by rw [vec_len]; exact hs)
    (vec_ok (T.r_ok hc t i).1) (vec_ok hb)
  rw [vec_len] at he
  have hsum : T.product a.val r t.val i.val j.val = total T.m (fun k => v k * u k) := by
    rw [total_sum]
    exact he.trans (sum_congr rfl fun k hk => by
      rw [vec_at _ _ (mem_range.mp hk),vec_at _ _ (mem_range.mp hk)])
  rw [hsum,real_total]
  simp only [Rreal,Breal,v,u,Int.cast_mul, div_mul_div_comm, ← sum_div]
lemma cost_real (t : Fin 2) (i : Fin 40) :
    (∑ k, |T.Rreal t i k| * T.ereal k) =
      (T.cost t.val i.val : ℝ)/(16384*200) := by
  unfold cost
  rw [real_total]
  simp only [Rreal,ereal,Int.cast_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<16384),
    real_mag,div_mul_div_comm,← sum_div]
lemma block_cols (a : Fin 2) (r : ℕ) (j : Fin 40)
    (h : T.block a.val r = true) :
    small T.m (fun k => T.B a.val r k j.val) = true ∧
    small T.m (fun k => T.B a.val (r-1) k j.val) = true := by
  unfold block at h
  rw [Bool.and_eq_true] at h
  have hj := all_range.mp h.1 j.val j.isLt
  rwa [Bool.and_eq_true] at hj
lemma block_at (a : Fin 2) (r : ℕ) (t : Fin 2) (i : Fin 40)
    (h : T.block a.val r = true) :
    200*T.q a.val r i.val + 5*T.unit*T.cost t.val i.val ≤ 120*T.D := by
  unfold block at h
  rw [Bool.and_eq_true] at h
  have hi := all_range.mp h.2 _ i.isLt
  exact of_decide_eq_true (all_range.mp hi _ t.isLt)
lemma real_q (hs : T.m ≤ 55) (hu : 0 < (T.unit:ℝ)) (a : Fin 2) (r : ℕ)
    (i : Fin 40) (hd : T.dims = true) (hb : T.block a.val r = true) :
    (∑ j, |(if i=j then 1 else 0) - combined T.Breal T.Rreal a r i j|) =
      (T.q a.val r i.val : ℝ) / (T.D:ℝ) := by
  have hd' : (T.D:ℝ) = 5*(T.unit:ℝ)*16384 := by simp [D]
  have hpos : 0 < (T.D:ℝ) := hd' ▸ by positivity
  rw [eq_div_iff hpos.ne',sum_mul,q,real_total]
  apply sum_congr rfl
  intro j _
  obtain ⟨hc0,hc1⟩ := T.block_cols a r j hb
  rw [combined, T.prod_real hs a r 0 i j hd hc0, T.prod_real hs a (r-1) 1 i j hd hc1,
      real_mag, ← abs_of_pos hpos, ← abs_mul]
  congr 1
  rw [hd']
  by_cases e : i = j
  · subst j
    simp only [if_true, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, hd',
      Fin.val_zero,Fin.val_one]
    field_simp
  · simp only [if_neg e,if_neg (mt Fin.ext e), Int.cast_zero, Int.cast_sub, Int.cast_add,
      Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,Fin.val_zero,Fin.val_one]
    field_simp
    ring
lemma contraction (hs : T.m ≤ 55) (hu : 0 < (T.unit:ℝ)) (hc : T.valid = true)
    (a : Fin 2) (r : ℕ) (hr : r ≤ 5) (t : Fin 2) (i : Fin 40) :
    (∑ j, |(if i=j then 1 else 0) - combined T.Breal T.Rreal a r i j|) +
      (∑ k, |T.Rreal t i k| * T.ereal k) ≤ 3/5 := by
  unfold valid at hc
  rw [Bool.and_eq_true] at hc
  have hb := all_range.mp (all_range.mp hc.2 _ a.isLt) r (by omega)
  rw [T.real_q hs hu a r i hc.1 hb, T.cost_real]
  have hI := T.block_at a r t i hb
  have he : (200:ℝ)*(T.q a.val r i.val:ℝ) +
      5*(T.unit:ℝ)*(T.cost t.val i.val:ℝ) ≤ 120 * (T.D:ℝ) := by exact_mod_cast hI
  have hd' : (T.D:ℝ) = 5*(T.unit:ℝ)*16384 := by simp [D]
  rw [hd'] at he ⊢
  field_simp
  linarith only [he]
lemma bound (hs : T.m ≤ 55) (hu : 0 < (T.unit:ℝ)) (hc : T.valid = true)
    (A : (Fin 40 → ℝ) →ₗ[ℝ] (Fin T.m → ℝ)) (x y : ℝ)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hB : ∀ i, ∑ j, |A (fun k => if k=j then 1 else 0) i - approx x y T.Breal i j| ≤ T.ereal i)
    (v : Fin 40 → ℝ) (d : ℝ) (hd : 0 ≤ d) (h : ∀ i, |A v i| ≤ d) :
    ∀ j, |v j| ≤ 5/2*T.b*d := by
  have hdims : T.dims = true := by
    unfold valid at hc
    rw [Bool.and_eq_true] at hc
    exact hc.1
  exact bernstein_bound A x y T.b T.Breal T.Rreal T.ereal hx hy hB
    (T.real_norm hdims) (T.contraction hs hu hc) v d hd h
end Input
end
end BoxCheck
end MOtie
end

-- BoxValid
section
namespace MOtie.BoxCheck
set_option maxRecDepth 16000 in
private theorem lower_00 : lower.block 0 0 = true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem lower_01 : lower.block 0 1 = true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem lower_02 : lower.block 0 2 = true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem lower_03 : lower.block 0 3 = true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem lower_04 : lower.block 0 4 = true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem lower_05 : lower.block 0 5 = true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem lower_10 : lower.block 1 0 = true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem lower_11 : lower.block 1 1 = true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem lower_12 : lower.block 1 2 = true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem lower_13 : lower.block 1 3 = true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem lower_14 : lower.block 1 4 = true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem lower_15 : lower.block 1 5 = true := by decide +kernel
theorem lower_valid : lower.valid = true := by
  rw [Input.valid, Bool.and_eq_true]
  refine ⟨?_,?_⟩
  · decide +kernel
  · apply all_range.mpr
    intro a ha
    apply all_range.mpr
    intro r hr
    interval_cases a <;> interval_cases r
    · exact lower_00
    · exact lower_01
    · exact lower_02
    · exact lower_03
    · exact lower_04
    · exact lower_05
    · exact lower_10
    · exact lower_11
    · exact lower_12
    · exact lower_13
    · exact lower_14
    · exact lower_15
end MOtie.BoxCheck
end

-- BoxEnd
section
open Finset
namespace MOtie
open BoxCheck
theorem lower_bound (A : (Fin 40 → ℝ) →ₗ[ℝ] (Fin 46 → ℝ))
    (x y : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hB : ∀ i, ∑ j, |A (fun k => if k=j then 1 else 0) i - approx x y lowerB i j| ≤ lowerErr i)
    (v : Fin 40 → ℝ) (d : ℝ) (hd : 0 ≤ d) (h : ∀ i, |A v i| ≤ d) :
    ∀ j, |v j| ≤ 20*d := by
  have hu : (0:ℝ) < (lower.unit:ℝ) := by change (0:ℝ) < ((24000000000000:ℤ):ℝ); norm_num
  have hmat : lower.Breal = lowerB := by
    funext a r i j
    simp only [Input.Breal,lowerB,lower, Int.cast_ofNat]
  have herr : lower.ereal = lowerErr := by
    funext i
    simp only [Input.ereal,lowerErr,lower]
    split <;> norm_num
  have h' : ∀ i, ∑ j, |A (fun k => if k=j then 1 else 0) i - approx x y lower.Breal i j| ≤
      lower.ereal i := by
    rw [hmat,herr]
    exact hB
  have he := lower.bound (by decide) hu lower_valid A x y hx hy h' v d hd h
  intro j
  refine (he j).trans_eq ?_
  rw [show lower.b = 8 by rfl]
  norm_num
end MOtie
end

-- Q6Base
section
namespace MOtie.Packed
open Finset
abbrev Vec := ℕ → ℕ
def base : ℕ := 2^128
def half : ℕ := 2^127
def cap : ℕ := 2^60
def scale : ℕ := 2^44
def length : ℕ := 97
def live (i : ℕ) : Bool := decide (i / 7 ≤ 6 ∧ i % 7 ≤ i / 7)
def trim (f : Vec) : Vec := fun i => if live i then f i else 0
def packedMass (f : Vec) : ℕ := ∑ i ∈ range length, f i
def small (f : Vec) : Prop := ∀ i < length, f i < half
def fits (f : Vec) : Prop := ∀ i < length, f i < base
def clean (f : Vec) : Prop := ∀ i < length, live i = false → f i = 0
def packN : ℕ → Vec → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + base * packN n (fun i => f (i+1))
def pack (f : Vec) : ℕ := packN length f
def digit (p i : ℕ) : ℕ := (p / base^i) % base
lemma base_pos : 0 < base := by decide
lemma base_eq : base = 2 * half := by decide
lemma half_pos : 0 < half := by decide
lemma half_lt : half < base := by decide
lemma cap_lt : cap < half := by decide
lemma max_mass : cap*cap < half := by decide
lemma step_pos : 0 < scale := by decide
lemma packN_sum (n : ℕ) (f : Vec) :
    packN n f = ∑ i ∈ range n, f i * base^i := by
  induction n generalizing f with
  | zero => simp [packN]
  | succ n ih =>
    rw [packN, sum_range_succ', ih, Finset.mul_sum, pow_zero, mul_one, add_comm]
    congr 1
    exact sum_congr rfl fun i _ => by rw [pow_succ]; ring
lemma pack_sum (f : Vec) : pack f = ∑ i ∈ range length, f i * base^i :=
  packN_sum _ _
lemma pack_zero : pack (fun _ => 0) = 0 := by simp [pack_sum]
lemma pack_ext {f g : Vec} (h : ∀ i < length, f i = g i) : pack f = pack g := by
  rw [pack_sum, pack_sum]
  exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]
lemma pack_add (f g : Vec) : pack f + pack g = pack (fun i => f i + g i) := by
  simp only [pack_sum, add_mul, sum_add_distrib]
lemma pack_mul (n : ℕ) (f : Vec) : pack f * n = pack (fun i => f i * n) := by
  simp only [pack_sum, sum_mul]
  exact sum_congr rfl fun i _ => by ring
lemma pack_sub {f g : Vec} (h : ∀ i < length, g i ≤ f i) :
    pack f - pack g = pack (fun i => f i - g i) := by
  have he : pack f = pack (fun i => f i - g i) + pack g := by
    rw [pack_add]
    exact pack_ext fun i hi => (Nat.sub_add_cancel (h i hi)).symm
  rw [he, Nat.add_sub_cancel]
lemma pack_div {f : Vec} {d : ℕ} (hd : 0 < d) (h : ∀ i < length, d ∣ f i) :
    pack f / d = pack (fun i => f i / d) := by
  have he : pack f = pack (fun i => f i / d) * d := by
    rw [pack_mul]
    exact pack_ext fun i hi => (Nat.div_mul_cancel (h i hi)).symm
  rw [he, Nat.mul_div_cancel _ hd]
lemma mass_add (f g : Vec) : packedMass (fun i => f i + g i) = packedMass f + packedMass g := by
  simp only [packedMass, sum_add_distrib]
lemma mass_mul (n : ℕ) (f : Vec) : packedMass (fun i => f i * n) = packedMass f * n := by
  simp only [packedMass, sum_mul]
lemma le_mass (f : Vec) {i : ℕ} (hi : i < length) : f i ≤ packedMass f :=
  single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
lemma mass_small {f : Vec} (h : packedMass f < half) : small f :=
  fun _ hi => lt_of_le_of_lt (le_mass f hi) h
lemma small.fits {f : Vec} (h : small f) : fits f := fun i hi => (h i hi).trans half_lt
lemma pack_mod_rec (n : ℕ) (f : Vec) :
    packN n f % (base-1) = (∑ i ∈ range n, f i) % (base-1) := by
  have he : base % (base-1) = 1 := by decide
  induction n generalizing f with
  | zero => simp [packN]
  | succ n ih =>
    rw [packN, sum_range_succ', Nat.add_comm _ (f 0), Nat.add_mod, Nat.mul_mod, he, one_mul, ih,
      Nat.mod_mod, ← Nat.add_mod]
lemma pack_mod {f : Vec} (h : packedMass f < base-1) : pack f % (base-1) = packedMass f :=
  (pack_mod_rec length f).trans (Nat.mod_eq_of_lt h)
lemma mass_pair {f g : Vec} (h : packedMass f + packedMass g < half) :
    (pack f + pack g) % (base-1) = packedMass f + packedMass g := by
  rw [pack_add, pack_mod, mass_add]
  rw [mass_add]
  exact h.trans (by decide)
lemma low_mod (x y : ℕ) (hx : x < base) : (x + base*y) % base = x := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
lemma high_div (x y : ℕ) (hx : x < base) : (x + base*y) / base = y := by
  rw [Nat.add_mul_div_left _ _ base_pos, Nat.div_eq_of_lt hx, zero_add]
lemma packN_digit {n : ℕ} (f : Vec) (h : ∀ i < n, f i < base)
    (i : ℕ) (hi : i < n) : digit (packN n f) i = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [digit, packN, pow_zero, Nat.div_one]
      exact low_mod _ _ (h 0 (by omega))
    | succ i =>
      rw [digit, packN, pow_succ', ← Nat.div_div_eq_div_mul, high_div _ _ (h 0 (by omega))]
      exact ih (fun j => f (j+1)) (fun j hj => h _ (by omega)) i (by omega)
lemma digit_pack {f : Vec} (hf : fits f) {i : ℕ} (hi : i < length) :
    digit (pack f) i = f i :=
  packN_digit f hf i hi
lemma and_digits (x y z w : ℕ) (hx : x < base) (hz : z < base) :
    (x + base*y) &&& (z + base*w) = (x &&& z) + base * (y &&& w) := by
  have hm : ((x + base*y) &&& (z + base*w)) % base = (x &&& z) := by
    rw [show ((x + base*y) &&& (z + base*w)) % base =
      ((x + base*y) % base) &&& ((z + base*w) % base) from Nat.and_mod_two_pow,
      low_mod _ _ hx, low_mod _ _ hz]
  have hd : ((x + base*y) &&& (z + base*w)) / base = (y &&& w) := by
    rw [show ((x + base*y) &&& (z + base*w)) / base =
      ((x + base*y) / base) &&& ((z + base*w) / base) from Nat.and_div_two_pow,
      high_div _ _ hx, high_div _ _ hz]
  rw [← hm, ← hd, Nat.mod_add_div]
lemma packN_and {n : ℕ} {f g : Vec} (hf : ∀ i < n, f i < base) (hg : ∀ i < n, g i < base) :
    packN n f &&& packN n g = packN n (fun i => f i &&& g i) := by
  induction n generalizing f g with
  | zero => simp [packN]
  | succ n ih =>
    rw [packN, packN, packN, and_digits _ _ _ _ (hf 0 (by omega)) (hg 0 (by omega))]
    rw [ih (f := fun i => f (i+1)) (g := fun i => g (i+1))
      (fun i hi => hf _ (by omega)) (fun i hi => hg _ (by omega))]
lemma pack_and {f g : Vec} (hf : fits f) (hg : fits g) :
    pack f &&& pack g = pack (fun i => f i &&& g i) :=
  packN_and hf hg
end MOtie.Packed
end

-- Q6Ops
section
namespace MOtie.Packed
open Finset
lemma and_flag {x n : ℕ} (hx : x < 2 * 2^n) :
    x &&& 2^n = if 2^n ≤ x then 2^n else 0 := by
  have hp : 0 < 2^n := Nat.pow_pos (by decide)
  have hq : (x &&& 2^n) / 2^n = x / 2^n := by
    have hd : x / 2^n < 2 := (Nat.div_lt_iff_lt_mul hp).mpr hx
    rw [Nat.and_div_two_pow, Nat.div_self hp, Nat.and_one_is_mod, Nat.mod_eq_of_lt hd]
  have hr : (x &&& 2^n) % 2^n = 0 := by
    rw [Nat.and_mod_two_pow, Nat.mod_self, Nat.and_zero]
  have hm := Nat.mod_add_div (x &&& 2^n) (2^n)
  rw [hr, zero_add, hq] at hm
  split
  next h =>
    have h1 : x / 2^n = 1 := by
      have hl : 1 ≤ x / 2^n := (Nat.le_div_iff_mul_le hp).mpr (by simpa)
      have hu : x / 2^n < 2 := (Nat.div_lt_iff_lt_mul hp).mpr hx
      omega
    rw [h1, Nat.mul_one] at hm
    exact hm.symm
  next h =>
    rw [Nat.div_eq_of_lt (Nat.lt_of_not_ge h), Nat.mul_zero] at hm
    exact hm.symm
lemma and_high {x : ℕ} (hx : x < half) :
    x &&& (half-scale) = x / scale * scale := by
  have hd : half-scale = (2^83-1)*scale := by decide
  have hmod : (x &&& (half-scale)) % scale = 0 := by
    rw [show (x &&& (half-scale)) % scale = (x % scale) &&& ((half-scale) % scale)
      from Nat.and_mod_two_pow, hd, Nat.mul_mod_left, Nat.and_zero]
  have hdiv : (x &&& (half-scale)) / scale = x/scale := by
    rw [show (x &&& (half-scale)) / scale = (x / scale) &&& ((half-scale) / scale)
      from Nat.and_div_two_pow, hd, Nat.mul_div_cancel _ step_pos]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow
      ((Nat.div_lt_iff_lt_mul step_pos).mpr (by exact hx))
  have hm := Nat.mod_add_div (x &&& (half-scale)) scale
  rw [hmod, zero_add, hdiv, Nat.mul_comm] at hm
  exact hm.symm
def mid : ℕ := pack (fun _ => half)
def flags : ℕ := pack (trim (fun _ => half))
def low : ℕ := pack (trim (fun _ => half-1))
def choosePos (p q : ℕ) : ℕ :=
  let h := p + mid - q
  let f := h &&& flags
  h &&& (f - (f >>> 127))
def down (p : ℕ) : ℕ := (p &&& pack (fun _ => half-scale)) >>> 44
def cost (z : ℕ) : ℕ := if z % scale = 0 then 0 else 1
def rounds (p : ℕ) : ℕ :=
  let k := pack (fun _ => scale-1)
  ((((p &&& k) + k) &&& pack (fun _ => scale)) >>> 44) % (base-1)
def keepMass (p : ℕ) : ℕ := (p &&& low) % (base-1)
lemma cost_le (z : ℕ) : cost z ≤ 1 := by unfold cost; split <;> decide
lemma mask_eq (i : ℕ) (x y : ℕ) (hx : x < half) (hy : y < half) :
    (x+half-y) &&& trim (fun _ => half) i = if live i && decide (y ≤ x) then half else 0 := by
  by_cases hi : live i = true
  · simp only [trim, hi, ↓reduceIte, Bool.true_and, decide_eq_true_eq]
    have he : x+half-y < 2*half := by omega
    rw [show (x+half-y) &&& half = if half ≤ x+half-y then half else 0
      from and_flag (n := 127) he]
    split <;> split <;> omega
  · simp [trim, hi]
lemma choose_digit (i x y : ℕ) (hx : x < half) (_hy : y < half) :
    (x+half-y) &&& (if live i && decide (y ≤ x) then half-1 else 0) =
      if live i then x-y else 0 := by
  by_cases hh : live i = true
  · simp only [hh, Bool.true_and, decide_eq_true_eq, ↓reduceIte]
    split
    next h =>
      rw [show x+half-y = x-y+half by omega, show (x-y+half) &&& (half-1) =
        (x-y+half) % half from Nat.and_two_pow_sub_one_eq_mod _ 127, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    next h => simp [Nat.sub_eq_zero_of_le (by omega : x ≤ y)]
  · simp [hh]
lemma choosePos_spec {f g : Vec} (hf : small f) (hg : small g) :
    choosePos (pack f) (pack g) = pack (trim (fun i => f i - g i)) := by
  let h : Vec := fun i => f i + half - g i
  let b : Vec := fun i => if live i && decide (g i ≤ f i) then half else 0
  let m : Vec := fun i => if live i && decide (g i ≤ f i) then half-1 else 0
  have hh : fits h := by
    intro i hi
    have := hf i hi
    unfold h
    rw [base_eq]
    omega
  have he : pack f + mid - pack g = pack h := by
    rw [mid, pack_add, pack_sub]
    intro i hi
    have := hg i hi
    omega
  have hb : pack h &&& flags = pack b := by
    have hw : fits (trim (fun _ => half)) := by
      intro i _
      unfold trim
      split
      · exact half_lt
      · exact base_pos
    rw [flags, pack_and hh hw]
    exact pack_ext fun i hi => mask_eq i (f i) (g i) (hf i hi) (hg i hi)
  have hm : pack b - (pack b >>> 127) = pack m := by
    have hd (i : ℕ) (_ : i < length) : half ∣ b i := by
      unfold b
      split <;> simp
    rw [Nat.shiftRight_eq_div_pow, ← half, pack_div half_pos hd,
      pack_sub (fun i _ => Nat.div_le_self (b i) half)]
    apply pack_ext
    intro i _
    unfold b m
    split
    · rw [Nat.div_self half_pos]
    · simp
  have hmf : fits m := by
    intro i _
    unfold m
    split <;> decide
  unfold choosePos
  dsimp only
  rw [he, hb, hm, pack_and hh hmf]
  exact pack_ext fun i hi => choose_digit i (f i) (g i) (hf i hi) (hg i hi)
lemma down_spec {f : Vec} (hf : small f) :
    down (pack f) = pack (fun i => f i / scale) := by
  have he : pack f &&& pack (fun _ => half-scale) =
      pack (fun i => f i / scale) * scale := by
    rw [pack_and hf.fits (by intro i _; dsimp only; decide), pack_mul]
    exact pack_ext fun i hi => and_high (hf i hi)
  rw [down, he, Nat.shiftRight_eq_div_pow, ← scale, Nat.mul_div_cancel _ step_pos]
lemma keepMass_spec {f : Vec} (hf : small f) (hm : packedMass f < half) :
    keepMass (pack f) = packedMass (trim f) := by
  have he : pack f &&& low = pack (trim f) := by
    have hl : fits (trim (fun _ => half-1)) := by
      intro i _
      unfold trim
      split
      · exact (by decide : half-1 < base)
      · exact base_pos
    rw [low, pack_and hf.fits hl]
    apply pack_ext
    intro i hi
    unfold trim
    split
    · exact Nat.and_two_pow_sub_one_of_lt_two_pow (hf i hi)
    · exact Nat.and_zero _
  rw [keepMass, he, pack_mod]
  apply lt_of_le_of_lt _ (hm.trans (by decide : half < base-1))
  exact sum_le_sum fun i _ => by unfold trim; split <;> simp
lemma round_digit (x : ℕ) :
    ((x % scale + (scale-1)) &&& scale) = cost x * scale := by
  have hm := Nat.mod_lt x step_pos
  have hs := step_pos
  have he : x % scale + (scale-1) < 2 * scale := by omega
  rw [show (x % scale + (scale-1)) &&& scale =
      if scale ≤ x % scale + (scale-1) then scale else 0 from and_flag (n := 44) he]
  unfold cost
  split <;> split <;> simp <;> omega
lemma rounds_spec {f : Vec} (hf : small f) :
    rounds (pack f) = packedMass (fun i => cost (f i)) := by
  have he : pack f &&& pack (fun _ => scale-1) = pack (fun i => f i % scale) := by
    rw [pack_and hf.fits (by intro i _; dsimp only; decide)]
    exact pack_ext fun i _ => Nat.and_two_pow_sub_one_eq_mod _ 44
  have hw : fits (fun i => f i % scale + (scale-1)) := by
    intro i _
    dsimp only
    have h := Nat.mod_lt (f i) step_pos
    have h2 : 2*scale < base := by decide
    omega
  have hr : (pack (fun i => f i % scale + (scale-1)) &&& pack (fun _ => scale)) =
      pack (fun i => cost (f i)) * scale := by
    rw [pack_and hw (by intro i _; dsimp only; decide), pack_mul]
    exact pack_ext fun i _ => round_digit _
  unfold rounds
  dsimp only
  rw [he, pack_add, hr, Nat.shiftRight_eq_div_pow, ← scale, Nat.mul_div_cancel _ step_pos, pack_mod]
  apply lt_of_le_of_lt _ (show length < base-1 by decide)
  calc
    packedMass (fun i => cost (f i)) ≤ ∑ _i ∈ range length, (1:ℕ) :=
      sum_le_sum fun _ _ => cost_le _
    _ = length := by simp
end MOtie.Packed
namespace MOtie.Packed
open Finset
def conv (f g : Vec) : Vec := fun i =>
  ∑ j ∈ range length, ∑ k ∈ range length, if j+k=i then f j * g k else 0
lemma live_add {i j : ℕ} (hi : live i = true) (hj : live j = true) :
    i+j < length := by
  simp only [live, decide_eq_true_eq] at hi hj
  change i+j < 97
  omega
lemma live_apart {i j : ℕ} (hi : live i = true) (hj : live j = true)
    (hk : live (i+j) = true) :
    (i+j)%7 = i%7 + j%7 ∧
      (i+j)/7 - (i+j)%7 = (i/7-i%7) + (j/7-j%7) := by
  simp only [live, decide_eq_true_eq] at hi hj hk
  omega
noncomputable def scan {α : Type} [CommSemiring α] (f : Vec) (w : ℕ → α) : α :=
  ∑ i ∈ range length, (f i : α) * w i
lemma scan_conv {α : Type} [CommSemiring α] {f g : Vec} (hf : clean f) (hg : clean g)
    (w : ℕ → α) (hw : ∀ i j, live i = true → live j = true → w (i+j) = w i * w j) :
    scan (conv f g) w = scan f w * scan g w := by
  unfold scan
  rw [Finset.sum_mul_sum]
  simp only [conv, Nat.cast_sum, Nat.cast_ite, Nat.cast_mul, Nat.cast_zero, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun i hi => ?_)
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun j hj => ?_)
  by_cases hu : live i = true
  · by_cases hv : live j = true
    · have hk := live_add hu hv
      simp only [ite_mul, zero_mul, sum_ite_eq, mem_range, hk, ↓reduceIte, hw i j hu hv]
      ring
    · simp [hg j (mem_range.mp hj) (by simpa using hv)]
  · simp [hf i (mem_range.mp hi) (by simpa using hu)]
lemma conv_pack {f g : Vec} (hf : clean f) (hg : clean g) :
    pack f * pack g = pack (conv f g) := by
  simpa only [scan, Nat.cast_id, pack_sum] using
    (scan_conv hf hg (fun i => base^i) (fun i j _ _ => pow_add _ _ _)).symm
lemma conv_mass {f g : Vec} (hf : clean f) (hg : clean g) :
    packedMass (conv f g) = packedMass f * packedMass g := by
  simpa only [scan, Nat.cast_id, mul_one, packedMass] using
    scan_conv hf hg (fun _ => (1:ℕ)) (fun _ _ _ _ => (one_mul _).symm)
noncomputable def mono (x y : ℝ) (i : ℕ) : ℝ := x^(i/7-i%7) * y^(i%7)
noncomputable def eval (f : Vec) (x y : ℝ) : ℝ := scan f (mono x y)
noncomputable def diff (f g : Vec) (x y : ℝ) : ℝ := eval f x y - eval g x y
lemma eval_add (f g : Vec) (x y : ℝ) :
    eval (fun i => f i + g i) x y = eval f x y + eval g x y := by
  simp only [eval, scan, Nat.cast_add, add_mul, sum_add_distrib]
lemma eval_mul (n : ℕ) (f : Vec) (x y : ℝ) :
    eval (fun i => f i * n) x y = eval f x y * n := by
  simp only [eval, scan, Nat.cast_mul, sum_mul]
  exact sum_congr rfl fun i _ => by ring
lemma diff_sum (f g : Vec) (x y : ℝ) :
    diff f g x y = ∑ i ∈ range length, ((f i : ℝ) - g i) * mono x y i := by
  simp only [diff, eval, scan, sub_mul, sum_sub_distrib]
lemma mono_bound {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (i : ℕ) :
    |mono x y i| ≤ 1 := by
  rw [mono, abs_mul, abs_pow, abs_pow]
  exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) hx) (by positivity)
    (pow_le_one₀ (abs_nonneg _) hy)
lemma eval_bound (f : Vec) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |eval f x y| ≤ packedMass f := by
  rw [eval, scan, packedMass, Nat.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum (fun i _ => ?_)
  rw [abs_mul, Nat.abs_cast]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (mono_bound hx hy i)
lemma diff_bound (f g : Vec) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |diff f g x y| ≤ ((packedMass f + packedMass g : ℕ) : ℝ) := by
  rw [diff, Nat.cast_add]
  exact (abs_sub _ _).trans (add_le_add (eval_bound f hx hy) (eval_bound g hx hy))
def clip (f g : Vec) : Vec := trim (fun i => f i - g i)
def removed (f : Vec) : Vec := fun i => if live i then 0 else f i
def quotient (f : Vec) (d : ℕ) : Vec := fun i => f i / d
def residue (f : Vec) (d : ℕ) : Vec := fun i => f i % d
def fees (f : Vec) (d : ℕ) : Vec := fun i => if f i % d = 0 then 0 else 1
lemma clip_clean (f g : Vec) : clean (clip f g) := by
  intro i _ hi
  simp [clip, trim, hi]
lemma quotient_clean {f : Vec} (hc : clean f) (d : ℕ) : clean (quotient f d) := by
  intro i hi hl
  simp [quotient, hc i hi hl]
lemma clip_mass (f g : Vec) : packedMass (clip f g) ≤ packedMass f := by
  refine sum_le_sum fun i _ => ?_
  unfold clip trim
  split <;> simp
lemma quotient_mass (f : Vec) (d : ℕ) : packedMass (quotient f d) ≤ packedMass f :=
  sum_le_sum fun _ _ => Nat.div_le_self _ _
lemma clean_trim {f : Vec} (hc : clean f) {i : ℕ} (hi : i < length) :
    trim f i = f i := by
  unfold trim
  split
  · rfl
  next h => exact (hc i hi (by simpa using h)).symm
lemma clean_mass {f : Vec} (hc : clean f) : packedMass (trim f) = packedMass f :=
  sum_congr rfl fun _ hi => clean_trim hc (mem_range.mp hi)
lemma trim_split (f : Vec) : (fun i => trim f i + removed f i) = f := by
  funext i
  unfold trim removed
  split <;> simp
lemma trim_mass_split (f : Vec) : packedMass (trim f) + packedMass (removed f) = packedMass f := by
  rw [← mass_add, trim_split]
lemma clip_diff (f g : Vec) (x y : ℝ) :
    diff (clip f g) (clip g f) x y = diff (trim f) (trim g) x y := by
  rw [diff_sum, diff_sum]
  apply sum_congr rfl
  intro i _
  unfold clip trim
  split
  · dsimp only
    rcases le_total (f i) (g i) with hl | hl
    · rw [Nat.sub_eq_zero_of_le hl, Nat.cast_zero, Nat.cast_sub hl]
      ring
    · rw [Nat.sub_eq_zero_of_le hl, Nat.cast_zero, Nat.cast_sub hl]
      ring
  · rfl
lemma clip_diff_clean {f g : Vec} (hf : clean f) (hg : clean g) (x y : ℝ) :
    diff (clip f g) (clip g f) x y = diff f g x y := by
  rw [clip_diff, diff_sum, diff_sum]
  exact sum_congr rfl fun _ hi => by
    rw [clean_trim hf (mem_range.mp hi), clean_trim hg (mem_range.mp hi)]
lemma scan_double {f g : Vec} (hf : clean f) (hg : clean g) (w : ℕ → ℝ) :
    scan (conv f g) w =
      ∑ i ∈ range length, ∑ j ∈ range length, (f i : ℝ) * g j * w (i+j) := by
  unfold scan
  simp only [conv, Nat.cast_sum, Nat.cast_ite, Nat.cast_mul, Nat.cast_zero, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun i hi => ?_)
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun j hj => ?_)
  by_cases hu : live i = true
  · by_cases hv : live j = true
    · have hk := live_add hu hv
      simp only [ite_mul, zero_mul, sum_ite_eq, mem_range, hk, ↓reduceIte]
    · simp [hg j (mem_range.mp hj) (by simpa using hv)]
  · simp [hf i (mem_range.mp hi) (by simpa using hu)]
lemma trim_eval (f : Vec) (x y : ℝ) :
    eval (trim f) x y = scan f (fun i => if live i then mono x y i else 0) := by
  unfold eval scan
  apply sum_congr rfl
  intro i _
  simp only [trim]
  split <;> simp
lemma removed_scan (f : Vec) :
    (packedMass (removed f) : ℝ) = scan f (fun i => if live i then 0 else 1) := by
  rw [packedMass, Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  unfold removed
  dsimp only
  split <;> simp
lemma conv_lost {f g : Vec} (hf : clean f) (hg : clean g) {x y : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |eval f x y * eval g x y - eval (trim (conv f g)) x y| ≤ packedMass (removed (conv f g)) := by
  rw [trim_eval, removed_scan, scan_double hf hg, scan_double hf hg]
  unfold eval scan
  rw [Finset.sum_mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum (fun i hi => ?_)
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum (fun j hj => ?_)
  by_cases hu : live i = true
  · by_cases hv : live j = true
    · by_cases hk : live (i+j) = true
      · obtain ⟨hm, hd⟩ := live_apart hu hv hk
        have hw : mono x y (i+j) = mono x y i * mono x y j := by
          unfold mono
          rw [hd, hm, pow_add, pow_add]
          ring
        rw [if_pos hk, if_pos hk, hw, mul_mul_mul_comm (f i : ℝ), sub_self, abs_zero, mul_zero]
      · rw [if_neg hk, if_neg hk, mul_zero, sub_zero, mul_one, mul_mul_mul_comm (f i : ℝ),
          abs_mul, abs_of_nonneg (show 0 ≤ (f i : ℝ)*g j by positivity)]
        apply mul_le_of_le_one_right (by positivity)
        rw [abs_mul]
        exact mul_le_one₀ (mono_bound hx hy i) (abs_nonneg _) (mono_bound hx hy j)
    · simp [hg j (mem_range.mp hj) (by simpa using hv)]
  · simp [hf i (mem_range.mp hi) (by simpa using hu)]
lemma clip_error (f g : Vec) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |diff f g x y - diff (clip f g) (clip g f) x y| ≤
      ((packedMass (removed f) + packedMass (removed g) : ℕ) : ℝ) := by
  have he (k : Vec) : eval (trim k) x y + eval (removed k) x y = eval k x y := by
    rw [← eval_add, trim_split]
  rw [clip_diff, show diff f g x y - diff (trim f) (trim g) x y =
    diff (removed f) (removed g) x y from by
      unfold diff
      linarith only [he f, he g]]
  exact diff_bound _ _ hx hy
lemma quotient_error (f g : Vec) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    {d : ℕ} (hd : 0 < d) :
    |diff f g x y - diff (quotient f d) (quotient g d) x y * d| ≤
      ((d * (packedMass (fees f d) + packedMass (fees g d)) : ℕ) : ℝ) := by
  have he (k : Vec) : eval (quotient k d) x y * d + eval (residue k d) x y = eval k x y := by
    rw [← eval_mul, ← eval_add]
    congr 1
    funext i
    change k i / d * d + k i % d = k i
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hr (k : Vec) : packedMass (residue k d) ≤ packedMass (fees k d) * d := by
    rw [← mass_mul]
    apply sum_le_sum
    intro i _
    unfold residue fees
    split
    next h => rw [h]; exact Nat.zero_le _
    next => rw [one_mul]; exact (Nat.mod_lt _ hd).le
  rw [show diff f g x y - diff (quotient f d) (quotient g d) x y * d =
    diff (residue f d) (residue g d) x y from by
      unfold diff
      linarith only [he f, he g]]
  apply (diff_bound _ _ hx hy).trans
  rw [Nat.mul_comm, Nat.add_mul]
  exact Nat.cast_le.mpr (Nat.add_le_add (hr f) (hr g))
end MOtie.Packed
namespace MOtie
open Packed
open Finset
structure Jet where
  p : ℕ
  q : ℕ
  e : ℕ
  f : Vec
  g : Vec
  hp : p = pack f
  hq : q = pack g
  cf : clean f
  cg : clean g
  bound : packedMass f + packedMass g ≤ cap
namespace Jet
def unit : ℕ := 2^44
def size (p q : ℕ) : ℕ := (p+q) % (base-1)
def norm (A : Jet) : ℕ := size A.p A.q + A.e
def slot (i : ℕ) : ℕ :=
  ([0,7,8,14,15,16,21,22,23,24,28,29,30,31,32,35,36,37,38,39,40,
    42,43,44,45,46,47,48] : List ℕ)[i]?.getD length
def coeff (A : Jet) (i : ℕ) : ℤ := (digit A.p (slot i) : ℤ) - digit A.q (slot i)
def pos (A : Jet) : Bool := decide ((A.norm : ℤ) < 2 * A.coeff 0)
def margin (A : Jet) : ℕ := 2 * (A.coeff 0).natAbs - A.norm
def affineError (A : Jet) : ℕ :=
  A.norm - ((A.coeff 0).natAbs + (A.coeff 1).natAbs + (A.coeff 2).natAbs)
noncomputable def poly (A : Jet) (x y : ℝ) := diff A.f A.g x y
noncomputable def value (A : Jet) (x y : ℝ) := A.poly x y / unit
def Valid (A : Jet) (x y t : ℝ) : Prop :=
  |x| ≤ 1 → |y| ≤ 1 → |(unit : ℝ)*t - A.poly x y| ≤ A.e
def cut (A : Jet) : Jet := { A with e := 0 }
def enlarge (A : Jet) (e : ℕ) : Jet := { A with e := A.e + e }
def blank (e : ℕ) : Jet :=
  ⟨0, 0, e, fun _ => 0, fun _ => 0, pack_zero.symm, pack_zero.symm, by intro _ _ _; rfl,
    by intro _ _ _; rfl, by simp [packedMass]⟩
theorem size_eq {p q : ℕ} {f g : Vec} (hp : p = pack f) (hq : q = pack g)
    (hb : packedMass f + packedMass g < half) : size p q = packedMass f + packedMass g := by
  rw [size, hp, hq, mass_pair hb]
def assemble (p q e : ℕ) (f g : Vec) (hp : p = pack f) (hq : q = pack g)
    (cf : clean f) (cg : clean g) (hb : packedMass f + packedMass g < half) : Jet :=
  if h : size p q ≤ cap then
    ⟨p, q, e, f, g, hp, hq, cf, cg, by rwa [size_eq hp hq hb] at h⟩
  else blank (e + size p q)
theorem norm_eq (A : Jet) : A.norm = packedMass A.f + packedMass A.g + A.e := by
  rw [norm, size_eq A.hp A.hq (lt_of_le_of_lt A.bound cap_lt)]
theorem unit_pos : 0 < (unit : ℝ) := by unfold unit; positivity
theorem unit_pos_nat : 0 < unit := by decide
lemma small_f (A : Jet) : small A.f := mass_small
  (lt_of_le_of_lt ((Nat.le_add_right _ _).trans A.bound) cap_lt)
lemma small_g (A : Jet) : small A.g := mass_small
  (lt_of_le_of_lt ((Nat.le_add_left _ _).trans A.bound) cap_lt)
lemma coeff_eq (A : Jet) {i : ℕ} (hi : slot i < length) :
    A.coeff i = (A.f (slot i) : ℤ) - A.g (slot i) := by
  rw [coeff, A.hp, A.hq, digit_pack A.small_f.fits hi, digit_pack A.small_g.fits hi]
lemma abs_sum {a b c d : ℝ} (h : |a| ≤ c) (k : |b| ≤ d) : |a+b| ≤ c+d :=
  (abs_add_le _ _).trans (add_le_add h k)
lemma abs_prod {a b c d : ℝ} (h : |a| ≤ c) (k : |b| ≤ d) : |a*b| ≤ c*d := by
  rw [abs_mul]
  exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)
lemma eval_abs_z (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
variable {x y s t : ℝ} {A B : Jet}
theorem poly_bound (A : Jet) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |A.poly x y| ≤ ((packedMass A.f + packedMass A.g : ℕ) : ℝ) :=
  diff_bound _ _ hx hy
theorem Valid.scaled_abs_le (h : A.Valid x y t) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |(unit : ℝ)*t| ≤ A.norm := by
  rw [norm_eq, Nat.cast_add, add_comm]
  simpa only [sub_add_cancel] using abs_sum (h hx hy) (A.poly_bound hx hy)
theorem Valid.abs_le (h : A.Valid x y t) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |t| ≤ (A.norm : ℝ)/unit := by
  have hs := h.scaled_abs_le hx hy
  rw [abs_mul, abs_of_pos unit_pos, mul_comm] at hs
  exact (le_div_iff₀ unit_pos).mpr hs
lemma blank_poly (e : ℕ) (x y : ℝ) : (blank e).poly x y = 0 :=
  sub_self _
theorem blank_valid {e : ℕ} (h : |x| ≤ 1 → |y| ≤ 1 → |(unit : ℝ) * t| ≤ e) :
    (blank e).Valid x y t := by
  intro hx hy
  rw [blank_poly, sub_zero]
  exact h hx hy
theorem assemble_valid {p q e : ℕ} {f g : Vec} {hp : p = pack f} {hq : q = pack g}
    {cf : clean f} {cg : clean g} {hb : packedMass f + packedMass g < half}
    (h : |x| ≤ 1 → |y| ≤ 1 → |(unit : ℝ)*t - diff f g x y| ≤ e) :
    (assemble p q e f g hp hq cf cg hb).Valid x y t := by
  unfold assemble
  split
  · exact h
  · apply blank_valid
    intro hx hy
    rw [size_eq hp hq hb, Nat.cast_add]
    simpa only [sub_add_cancel] using abs_sum (h hx hy) (diff_bound f g hx hy)
theorem valid_value (A : Jet) (x y : ℝ) : A.Valid x y (A.value x y) := by
  intro _ _
  rw [value, mul_div_cancel₀ _ unit_pos.ne', sub_self, abs_zero]
  exact Nat.cast_nonneg _
theorem valid_cut (A : Jet) (x y : ℝ) : A.cut.Valid x y (A.value x y) :=
  A.cut.valid_value x y
theorem Valid.enlarge (h : A.Valid x y t) {z : ℕ} (he : |(unit : ℝ) * (s - t)| ≤ z) :
    (A.enlarge z).Valid x y s := by
  intro hx hy
  change |(unit : ℝ)*s - A.poly x y| ≤ ((A.e + z : ℕ) : ℝ)
  rw [Nat.cast_add, show (unit : ℝ)*s - A.poly x y =
    ((unit : ℝ)*t - A.poly x y) + unit*(s - t) by ring]
  exact abs_sum (h hx hy) he
theorem Valid.enlarge_same (h : A.Valid x y t) (z : ℕ) : (A.enlarge z).Valid x y t :=
  h.enlarge (by rw [sub_self, mul_zero, abs_zero]; exact Nat.cast_nonneg _)
end Jet
end MOtie
namespace MOtie.Jet
open Packed Finset
variable {x y s t : ℝ} {A B : Jet}
noncomputable def part (A : Jet) (i : ℕ) : ℝ := (A.f i : ℝ) - A.g i
lemma part_coeff (A : Jet) {i : ℕ} (hi : slot i < length) :
    A.part (slot i) = (A.coeff i : ℝ) := by
  rw [part, A.coeff_eq hi, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
lemma Valid.project (h : A.Valid x y t) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (s : Finset ℕ) (hs : s ⊆ range length) :
    |(unit : ℝ)*t - ∑ i ∈ s, A.part i * mono x y i| +
      ∑ i ∈ s, |A.part i| ≤ (A.norm : ℝ) := by
  let w := fun i => A.part i * mono x y i
  have he : (∑ i ∈ range length \ s, w i) + ∑ i ∈ s, w i = A.poly x y := by
    rw [sum_sdiff hs]
    exact (diff_sum _ _ _ _).symm
  have hu : |(unit : ℝ)*t - ∑ i ∈ s, w i| ≤
      (A.e : ℝ) + ∑ i ∈ range length \ s, |A.part i| := by
    have hl : |∑ i ∈ range length \ s, w i| ≤ ∑ i ∈ range length \ s, |A.part i| := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      unfold w
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (mono_bound hx hy i)
    have hr := abs_sum (h hx hy) hl
    rw [show (unit : ℝ)*t - A.poly x y + (∑ i ∈ range length \ s, w i) =
      (unit:ℝ)*t - ∑ i ∈ s, w i by rw [← he]; ring] at hr
    exact hr
  apply (add_le_add_left hu _).trans
  rw [add_assoc, sum_sdiff hs, norm_eq, Nat.cast_add, add_comm _ (A.e : ℝ), Nat.cast_add]
  apply add_le_add le_rfl
  rw [packedMass, packedMass, Nat.cast_sum, Nat.cast_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by
    rw [part]
    simpa only [Nat.abs_cast] using abs_sub (A.f i : ℝ) (A.g i : ℝ)
lemma Valid.center_bound (h : A.Valid x y t) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |(unit : ℝ)*t - A.coeff 0| + |(A.coeff 0 : ℝ)| ≤ A.norm := by
  have hb := h.project hx hy {0} (by simp [length])
  have h0 : A.part 0 = (A.coeff 0 : ℝ) := A.part_coeff (i := 0) (by decide)
  simpa [h0, mono] using hb
theorem Valid.positive (h : A.Valid x y t) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hp : A.pos = true) : 0 < t := by
  have hp' : (A.norm : ℤ) < 2 * A.coeff 0 := of_decide_eq_true hp
  have hR : (A.norm : ℝ) < 2 * (A.coeff 0 : ℝ) := by exact_mod_cast hp'
  have hb := h.center_bound hx hy
  have hs := neg_le_abs ((unit : ℝ)*t - A.coeff 0)
  have hc := le_abs_self (A.coeff 0 : ℝ)
  exact pos_of_mul_pos_right (by linarith only [hR, hb, hs, hc] : 0 < (unit : ℝ)*t) unit_pos.le
theorem Valid.margin_le (h : A.Valid x y t) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    (A.margin : ℝ) ≤ (unit : ℝ)*|t| := by
  by_cases hm : 2 * (A.coeff 0).natAbs ≤ A.norm
  · rw [margin, Nat.sub_eq_zero_of_le hm, Nat.cast_zero]
    exact mul_nonneg unit_pos.le (abs_nonneg _)
  rw [margin, Nat.cast_sub (by omega : A.norm ≤ 2 * (A.coeff 0).natAbs),
    Nat.cast_mul, Nat.cast_ofNat, ← eval_abs_z]
  have hb := h.center_bound hx hy
  have hc := abs_sub_abs_le_abs_sub (A.coeff 0 : ℝ) ((unit : ℝ)*t)
  rw [abs_sub_comm, abs_mul, abs_of_pos unit_pos] at hc
  linarith only [hb, hc]
theorem Valid.nonzero (h : A.Valid x y t) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hp : 0 < A.margin) : t ≠ 0 := by
  have hb := h.margin_le hx hy
  rintro rfl
  rw [abs_zero, mul_zero] at hb
  exact (not_lt.mpr hb) (by exact_mod_cast hp)
theorem Valid.affine (hA : A.Valid x y t) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |t*2^44 - ((A.coeff 0 : ℝ) + A.coeff 1*x + A.coeff 2*y)| ≤ (A.affineError : ℝ) := by
  have h0 : A.part 0 = (A.coeff 0 : ℝ) := A.part_coeff (i := 0) (by decide)
  have h1 : A.part 7 = (A.coeff 1 : ℝ) := A.part_coeff (i := 1) (by decide)
  have h2 : A.part 8 = (A.coeff 2 : ℝ) := A.part_coeff (i := 2) (by decide)
  have hx' : mono x y 7 = x := by norm_num [mono]
  have hy' : mono x y 8 = y := by norm_num [mono]
  have hq : mono x y 0 = 1 := by simp [mono]
  have hb := hA.project hx hy {0,7,8} (by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rw [mem_range]
    change i < 97
    omega)
  simp only [sum_insert (by decide : (0 : ℕ) ∉ ({7,8} : Finset ℕ)),
    sum_insert (by decide : (7 : ℕ) ∉ ({8} : Finset ℕ)), sum_singleton,
    h0, h1, h2, hx', hy', hq, mul_one, eval_abs_z, ← add_assoc] at hb
  have he : (A.norm : ℝ) ≤ (A.affineError : ℝ) +
      (((A.coeff 0).natAbs : ℝ) + (A.coeff 1).natAbs + (A.coeff 2).natAbs) := by
    exact_mod_cast (show A.norm ≤ A.affineError +
      ((A.coeff 0).natAbs + (A.coeff 1).natAbs + (A.coeff 2).natAbs) by unfold affineError; omega)
  rw [show t*2^44 = (unit : ℝ)*t by rw [unit, Nat.cast_pow, Nat.cast_ofNat, mul_comm]]
  linarith only [hb, he]
end MOtie.Jet
namespace MOtie.Jet
open Packed Finset
variable {x y s t : ℝ} {A B : Jet}
def neg (A : Jet) : Jet :=
  ⟨A.q, A.p, A.e, A.g, A.f, A.hq, A.hp, A.cg, A.cf, (add_comm _ _).trans_le A.bound⟩
theorem Valid.neg (h : A.Valid x y t) : A.neg.Valid x y (-t) := by
  intro hx hy
  change |(unit : ℝ)*(-t) - (eval A.g x y - eval A.f x y)| ≤ A.e
  rw [show eval A.g x y - eval A.f x y = -(A.poly x y) by rw [poly, diff, neg_sub],
    mul_neg, neg_sub_neg, abs_sub_comm]
  exact h hx hy
def plus (f g : Vec) : Vec := fun i => f i + g i
lemma plus_clean {f g : Vec} (hf : clean f) (hg : clean g) : clean (plus f g) := by
  intro i hi hn
  rw [plus, hf _ hi hn, hg _ hi hn, zero_add]
lemma add_bound (A B : Jet) :
    packedMass (plus A.f B.f) + packedMass (plus A.g B.g) < half := by
  have h := A.bound
  have h' := B.bound
  have hh : 2 * cap < half := by decide
  unfold plus
  rw [mass_add, mass_add]
  omega
lemma clip_bound {f g : Vec} (h : packedMass f + packedMass g < half) :
    packedMass (clip f g) + packedMass (clip g f) < half :=
  lt_of_le_of_lt (Nat.add_le_add (clip_mass _ _) (clip_mass _ _)) h
lemma choose_eq {p q : ℕ} {f g : Vec} (hp : p = pack f) (hq : q = pack g)
    (h : packedMass f + packedMass g < half) :
    choosePos p q = pack (clip f g) := by
  rw [hp, hq]
  exact choosePos_spec (mass_small (by omega)) (mass_small (by omega))
def add (A B : Jet) : Jet :=
  let p := A.p + B.p
  let q := A.q + B.q
  let f := plus A.f B.f
  let g := plus A.g B.g
  have hf : p = pack f := by unfold p f plus; rw [A.hp, B.hp, pack_add]
  have hg : q = pack g := by unfold q g plus; rw [A.hq, B.hq, pack_add]
  have hb : packedMass f + packedMass g < half := add_bound A B
  assemble (choosePos p q) (choosePos q p) (A.e+B.e) (clip f g) (clip g f)
    (choose_eq hf hg hb) (choose_eq hg hf (by omega)) (clip_clean _ _) (clip_clean _ _)
    (clip_bound hb)
def sub (A B : Jet) : Jet := A.add B.neg
theorem Valid.add (h : A.Valid x y s) (k : B.Valid x y t) : (A.add B).Valid x y (s+t) := by
  have hp : A.p+B.p = pack (plus A.f B.f) := by unfold plus; rw [A.hp, B.hp, pack_add]
  have hq : A.q+B.q = pack (plus A.g B.g) := by unfold plus; rw [A.hq, B.hq, pack_add]
  have hm := add_bound A B
  refine assemble_valid (hp := choose_eq hp hq hm) (hq := choose_eq hq hp (by omega))
    (cf := clip_clean _ _) (cg := clip_clean _ _) (hb := clip_bound hm) ?_
  intro hx hy
  rw [clip_diff_clean (plus_clean A.cf B.cf) (plus_clean A.cg B.cg)]
  have he : (unit : ℝ)*(s+t) - diff (plus A.f B.f) (plus A.g B.g) x y =
      (unit*s-A.poly x y) + (unit*t-B.poly x y) := by
    unfold plus
    simp only [poly, diff, eval_add]
    ring
  rw [he, Nat.cast_add]
  exact abs_sum (h hx hy) (k hx hy)
theorem Valid.sub (h : A.Valid x y s) (k : B.Valid x y t) : (A.sub B).Valid x y (s-t) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg
def timesNat (A : Jet) (k : ℕ) : Jet :=
  if h : size A.p A.q * k ≤ cap then
    ⟨A.p*k, A.q*k, A.e*k, fun i => A.f i * k, fun i => A.g i * k,
      by rw [A.hp, pack_mul], by rw [A.hq, pack_mul],
      by intro i hi hn; dsimp only; rw [A.cf i hi hn, zero_mul],
      by intro i hi hn; dsimp only; rw [A.cg i hi hn, zero_mul],
      by
        rw [mass_mul, mass_mul, ← add_mul]
        rwa [size_eq A.hp A.hq (lt_of_le_of_lt A.bound cap_lt)] at h⟩
  else blank (A.norm*k)
def scale (A : Jet) (k : ℤ) : Jet :=
  if k < 0 then (A.timesNat k.natAbs).neg else A.timesNat k.natAbs
theorem Valid.timesNat (h : A.Valid x y t) (k : ℕ) : (A.timesNat k).Valid x y (t*k) := by
  unfold Jet.timesNat
  split
  · intro hx hy
    change |(unit : ℝ)*(t*k) - diff (fun i => A.f i*k) (fun i => A.g i*k) x y| ≤
      ((A.e*k : ℕ) : ℝ)
    rw [diff, eval_mul, eval_mul, ← sub_mul, ← mul_assoc, ← sub_mul, abs_mul,
      Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (h hx hy) (Nat.cast_nonneg _)
  · apply blank_valid
    intro hx hy
    rw [← mul_assoc, abs_mul, Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (h.scaled_abs_le hx hy) (Nat.cast_nonneg _)
theorem Valid.scale (h : A.Valid x y t) (k : ℤ) : (A.scale k).Valid x y (t*k) := by
  unfold Jet.scale
  split
  next hk =>
    have he : (k : ℝ) = -(k.natAbs : ℝ) := by
      exact_mod_cast (show k = -(k.natAbs : ℤ) by omega)
    rw [he, mul_neg]
    exact (h.timesNat k.natAbs).neg
  next hk =>
    have he : (k : ℝ) = (k.natAbs : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega : 0 ≤ k)]
    rw [he]
    exact h.timesNat k.natAbs
end MOtie.Jet
namespace MOtie.Jet
open Packed Finset
def spot (j : ℕ) : Vec := fun i => if j=i then 1 else 0
def point (j : ℕ) (hj : j < length) (hl : live j = true) : Jet :=
  ⟨base^j, 0, 0, spot j, fun _ => 0,
    by simp [pack_sum, spot, ite_mul, hj], pack_zero.symm,
    by
      intro i _ hi
      have hne : j ≠ i := by intro e; rw [← e, hl] at hi; contradiction
      simp [spot, hne],
    by intro _ _ _; rfl,
    by simp [packedMass, spot, hj]; decide⟩
def raw (v : ℤ) : Jet := (point 0 (by decide) (by decide)).scale v
def num (v : ℤ) : Jet := raw (v * unit)
def varX (v r : ℤ) : Jet := (raw v).add ((point 7 (by decide) (by decide)).scale r)
def varY (v r : ℤ) : Jet := (raw v).add ((point 8 (by decide) (by decide)).scale r)
def readSlot (a : List ℤ) (i : ℕ) : ℤ :=
  let d := i/7
  if live i then a[d*(d+1)/2 + i%7]?.getD 0 else 0
def make (a : List ℤ) (e : ℕ) : Jet :=
  let f := fun i => (readSlot a i).toNat
  let g := fun i => (-(readSlot a i)).toNat
  if h : packedMass f + packedMass g ≤ cap then
    ⟨pack f, pack g, e, f, g, rfl, rfl,
      by intro i _ hi; simp [f, readSlot, hi],
      by intro i _ hi; simp [g, readSlot, hi], h⟩
  else blank (e + packedMass f + packedMass g)
theorem valid_point (j : ℕ) (hj : j < length) (hl : live j = true) (x y : ℝ) :
    (point j hj hl).Valid x y (mono x y j / unit) := by
  intro _ _
  change |(unit : ℝ)*(mono x y j / unit) - diff (spot j) (fun _ => 0) x y| ≤ ((0:ℕ):ℝ)
  rw [mul_div_cancel₀ _ unit_pos.ne']
  simp [diff, eval, scan, spot, ite_mul, hj]
theorem valid_raw (z : ℤ) (x y : ℝ) : (raw z).Valid x y ((z : ℝ)/unit) := by
  have he : (z : ℝ)/unit = mono x y 0 / unit * z := by rw [div_mul_eq_mul_div]; simp [mono]
  rw [he]
  exact (valid_point 0 (by decide) (by decide) x y).scale z
theorem valid_num (z : ℤ) (x y : ℝ) : (num z).Valid x y (z : ℝ) := by
  have h := valid_raw (z*unit) x y
  rw [Int.cast_mul, Int.cast_natCast, mul_div_cancel_right₀ _ unit_pos.ne'] at h
  exact h
theorem valid_varX (v r : ℤ) (x y : ℝ) :
    (varX v r).Valid x y (((v : ℝ)+r*x)/unit) := by
  have h := (valid_raw v x y).add ((valid_point 7 (by decide) (by decide) x y).scale r)
  rw [show mono x y 7 = x by norm_num [mono], div_mul_eq_mul_div,
    mul_comm x, ← add_div] at h
  exact h
theorem valid_varY (v r : ℤ) (x y : ℝ) :
    (varY v r).Valid x y (((v : ℝ)+r*y)/unit) := by
  have h := (valid_raw v x y).add ((valid_point 8 (by decide) (by decide) x y).scale r)
  rw [show mono x y 8 = y by norm_num [mono], div_mul_eq_mul_div,
    mul_comm y, ← add_div] at h
  exact h
end MOtie.Jet
namespace MOtie.Packed
open Finset
lemma pack_digits (n : ℕ) (p : ℕ) (hp : p < base^n) : packN n (digit p) = p := by
  induction n generalizing p with
  | zero => rw [pow_zero] at hp; rw [packN]; omega
  | succ n ih =>
    have hs : p/base < base^n := by
      rw [Nat.div_lt_iff_lt_mul base_pos, ← pow_succ]
      exact hp
    have he : (fun i => digit p (i+1)) = digit (p/base) := by
      funext i
      rw [digit, digit, pow_succ', Nat.div_div_eq_div_mul]
    rw [packN, he, ih _ hs, digit, pow_zero, Nat.div_one, Nat.mod_add_div]
def readMask : Vec := trim (fun _ => 2^61-1)
def inputMask : ℕ := pack readMask
def inputWord (p : ℕ) : ℕ := (p % base^length) &&& inputMask
def readVec (p : ℕ) : Vec := fun i => digit (p % base^length) i &&& readMask i
lemma inputWord_eq (p : ℕ) : inputWord p = pack (readVec p) := by
  let q := p % base^length
  have hq : q < base^length := Nat.mod_lt _ (Nat.pow_pos base_pos)
  have hf : fits (digit q) := fun _ _ => Nat.mod_lt _ base_pos
  have hm : fits readMask := by
    intro i _
    unfold readMask trim
    split
    · exact (by decide : 2^61 - 1 < base)
    · exact base_pos
  have he := pack_and hf hm
  have hd : pack (digit q) = q := pack_digits _ _ hq
  rw [hd] at he
  exact he
lemma readVec_clean (p : ℕ) : clean (readVec p) := by
  intro i _ hi
  simp [readVec, readMask, trim, hi]
lemma readVec_bound (p : ℕ) : packedMass (readVec p) ≤ length * 2^61 := by
  calc
    packedMass (readVec p) ≤ ∑ _i ∈ range length, (2^61:ℕ) := by
      apply sum_le_sum
      intro i _
      change _ &&& readMask i ≤ 2^61
      apply Nat.and_le_right.trans
      unfold readMask trim
      split
      · exact (by decide : 2^61-1 ≤ (2^61 : ℕ))
      · exact Nat.zero_le _
    _ = length * 2^61 := by simp
end MOtie.Packed
namespace MOtie.Jet
open Packed
def word (p q e : ℕ) : Jet :=
  assemble (inputWord p) (inputWord q) e (readVec p) (readVec q)
    (inputWord_eq p) (inputWord_eq q) (readVec_clean p) (readVec_clean q)
    (lt_of_le_of_lt (Nat.add_le_add (readVec_bound p) (readVec_bound q)) (by decide))
def storeList (n : ℕ) (neg : Bool) : List ℤ → ℕ
  | [] => 0
  | z :: l =>
      let v := if neg then (-z).toNat else z.toNat
      ((v % 2^61) <<< (128*slot n)) + storeList (n+1) neg l
def fastMake (a : List ℤ) (e : ℕ) : Jet :=
  word (storeList 0 false (a.take 28)) (storeList 0 true (a.take 28)) e
end MOtie.Jet
namespace MOtie.Jet
open Packed Finset
variable {x y s t : ℝ} {A B : Jet}
def ceilp (e d : ℕ) : ℕ := (e + d - 1) / d
theorem ceilp_bound (e : ℕ) {d : ℕ} (hd : 0 < d) : e ≤ d * ceilp e d := by
  have hm := Nat.mod_lt (e + d - 1) hd
  have he := Nat.div_add_mod (e + d - 1) d
  unfold ceilp
  omega
def divWord (p d : ℕ) : ℕ :=
  if d = unit then down p else pack (fun i => digit p i / d)
def divCost (p d : ℕ) : ℕ :=
  if d = unit then rounds p else packedMass (fees (digit p) d)
lemma divWord_eq {p : ℕ} {f : Vec} (hp : p = pack f) (hf : small f) (d : ℕ) :
    divWord p d = pack (quotient f d) := by
  rw [divWord, hp]
  split
  next hd => rw [hd]; exact down_spec hf
  next =>
    apply pack_ext
    intro i hi
    rw [digit_pack hf.fits hi]
    rfl
lemma divCost_eq {p : ℕ} {f : Vec} (hp : p = pack f) (hf : small f) (d : ℕ) :
    divCost p d = packedMass (fees f d) := by
  rw [divCost, hp]
  split
  next hd => rw [hd]; exact rounds_spec hf
  next =>
    apply sum_congr rfl
    intro i hi
    rw [fees, digit_pack hf.fits (mem_range.mp hi)]
    rfl
lemma quotient_bound {f g : Vec} (h : packedMass f + packedMass g < half) (d : ℕ) :
    packedMass (quotient f d) + packedMass (quotient g d) < half :=
  lt_of_le_of_lt (Nat.add_le_add (quotient_mass _ _) (quotient_mass _ _)) h
def divide (p q e d : ℕ) (f g : Vec) (hp : p = pack f) (hq : q = pack g)
    (cf : clean f) (cg : clean g) (hb : packedMass f + packedMass g < half) : Jet :=
  assemble (divWord p d) (divWord q d) (ceilp e d + (divCost p d + divCost q d))
    (quotient f d) (quotient g d)
    (divWord_eq hp (mass_small (by omega)) d) (divWord_eq hq (mass_small (by omega)) d)
    (quotient_clean cf d) (quotient_clean cg d) (quotient_bound hb d)
theorem divide_valid {p q e d : ℕ} {f g : Vec} {hp : p = pack f} {hq : q = pack g}
    {cf : clean f} {cg : clean g} {hb : packedMass f + packedMass g < half}
    (hd : 0 < d) (h : |x| ≤ 1 → |y| ≤ 1 → |(unit : ℝ)*t*d - diff f g x y| ≤ e) :
    (divide p q e d f g hp hq cf cg hb).Valid x y t := by
  have hf : small f := mass_small (by omega)
  have hg : small g := mass_small (by omega)
  refine assemble_valid (hp := divWord_eq hp hf d) (hq := divWord_eq hq hg d)
    (cf := quotient_clean cf d) (cg := quotient_clean cg d)
    (hb := quotient_bound hb d) ?_
  intro hx hy
  rw [divCost_eq hp hf, divCost_eq hq hg]
  have hR : (0:ℝ) < d := by exact_mod_cast hd
  apply (mul_le_mul_iff_left₀ hR).mp
  rw [← abs_of_pos hR, ← abs_mul]
  rw [sub_mul, show (unit:ℝ)*t*d - diff (quotient f d) (quotient g d) x y*d =
    (unit*t*d - diff f g x y) +
      (diff f g x y - diff (quotient f d) (quotient g d) x y*d) by ring]
  apply (abs_sum (h hx hy) (quotient_error f g hx hy hd)).trans
  rw [abs_of_pos hR, mul_comm _ (d : ℝ)]
  have hs (z : ℕ) : e + d*z ≤ d*(ceilp e d + z) := by
    rw [Nat.mul_add d (ceilp e d)]
    exact Nat.add_le_add (ceilp_bound e hd) le_rfl
  exact_mod_cast hs (packedMass (fees f d) + packedMass (fees g d))
def divNat (A : Jet) (d : ℕ) : Jet :=
  divide A.p A.q A.e d A.f A.g A.hp A.hq A.cf A.cg (lt_of_le_of_lt A.bound cap_lt)
theorem Valid.divNat (h : A.Valid x y t) (_hx : |x| ≤ 1) (_hy : |y| ≤ 1)
    {d : ℕ} (hd : 0 < d) : (A.divNat d).Valid x y (t/d) := by
  refine divide_valid (hp := A.hp) (hq := A.hq) (cf := A.cf) (cg := A.cg)
    (hb := lt_of_le_of_lt A.bound cap_lt) hd ?_
  intro hx hy
  rw [mul_assoc, div_mul_cancel₀ _ (by exact_mod_cast hd.ne' : (d:ℝ) ≠ 0)]
  exact h hx hy
def roundCost (z : ℤ) (d : ℕ) : ℕ := if z.natAbs % d = 0 then 0 else 1
def rat (k : ℤ) (d : ℕ) : Jet :=
  let z := k*unit
  (raw (z.tdiv d)).enlarge (roundCost z d)
lemma remainder_bound (z : ℤ) {d : ℕ} (hd : 0 < d) :
    (z.tmod d).natAbs ≤ d * roundCost z d := by
  rw [Int.natAbs_tmod, Int.natAbs_natCast, roundCost]
  split
  · simpa using (show z.natAbs % d ≤ 0 by omega)
  · rw [Nat.mul_one]
    exact (Nat.mod_lt _ hd).le
theorem valid_rat (k : ℤ) (_hx : |x| ≤ 1) (_hy : |y| ≤ 1) {d : ℕ} (hd : 0 < d) :
    (rat k d).Valid x y ((k : ℝ)/d) := by
  let z := k*unit
  let q := z.tdiv d
  apply (valid_raw q x y).enlarge
  have hu := unit_pos.ne'
  have hR : (0:ℝ) < d := by exact_mod_cast hd
  have he : (q : ℝ) * d + ((z.tmod d : ℤ) : ℝ) = (k : ℝ)*unit := by
    exact_mod_cast Int.tdiv_mul_add_tmod z d
  have hs : (unit : ℝ)*(k/d - (q:ℝ)/unit) = ((z.tmod d : ℤ) : ℝ)/d := by
    apply (eq_div_iff hR.ne').mpr
    rw [mul_sub, mul_div_cancel₀ _ hu, sub_mul, mul_assoc, div_mul_cancel₀ _ hR.ne']
    linarith only [he]
  rw [hs, abs_div, abs_of_pos hR, eval_abs_z, div_le_iff₀ hR, mul_comm]
  exact_mod_cast remainder_bound z hd
end MOtie.Jet
namespace MOtie.Jet
open Packed Finset
variable {x y s t : ℝ} {A B : Jet}
def pConv (A B : Jet) : Vec := plus (conv A.f B.f) (conv A.g B.g)
def qConv (A B : Jet) : Vec := plus (conv A.f B.g) (conv A.g B.f)
lemma plus_mass (f g : Vec) : packedMass (plus f g) = packedMass f + packedMass g := mass_add _ _
lemma plus_eval (f g : Vec) (x y : ℝ) :
    eval (plus f g) x y = eval f x y + eval g x y :=
  eval_add _ _ _ _
lemma pConv_eq (A B : Jet) : A.p*B.p + A.q*B.q = pack (pConv A B) := by
  rw [A.hp, A.hq, B.hp, B.hq, conv_pack A.cf B.cf, conv_pack A.cg B.cg, pack_add]
  rfl
lemma qConv_eq (A B : Jet) : A.p*B.q + A.q*B.p = pack (qConv A B) := by
  rw [A.hp, A.hq, B.hp, B.hq, conv_pack A.cf B.cg, conv_pack A.cg B.cf, pack_add]
  rfl
lemma conv_total (A B : Jet) :
    packedMass (pConv A B) + packedMass (qConv A B) =
      (packedMass A.f + packedMass A.g) * (packedMass B.f + packedMass B.g) := by
  rw [pConv, qConv, plus_mass, plus_mass, conv_mass A.cf B.cf, conv_mass A.cg B.cg,
    conv_mass A.cf B.cg, conv_mass A.cg B.cf]
  ring
lemma conv_bound (A B : Jet) : packedMass (pConv A B) + packedMass (qConv A B) < half := by
  rw [conv_total]
  exact lt_of_le_of_lt (Nat.mul_le_mul A.bound B.bound) max_mass
lemma trim_plus (f g : Vec) : trim (plus f g) = plus (trim f) (trim g) := by
  funext i
  simp only [trim, plus]
  split <;> simp
lemma removed_plus (f g : Vec) : removed (plus f g) = plus (removed f) (removed g) := by
  funext i
  simp only [removed, plus]
  split <;> simp
lemma clip_product (A B : Jet) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |A.poly x y * B.poly x y -
      diff (clip (pConv A B) (qConv A B)) (clip (qConv A B) (pConv A B)) x y| ≤
      ((packedMass (removed (pConv A B)) + packedMass (removed (qConv A B)) : ℕ) : ℝ) := by
  have hp := abs_sum (conv_lost A.cf B.cf hx hy) (conv_lost A.cg B.cg hx hy)
  have hq := abs_sum (conv_lost A.cf B.cg hx hy) (conv_lost A.cg B.cf hx hy)
  unfold poly
  rw [clip_diff, pConv, qConv]
  simp only [trim_plus, removed_plus, plus_mass, Nat.cast_add, diff, plus_eval]
  have hm := (abs_sub _ _).trans (add_le_add hp hq)
  apply le_trans _ hm
  apply le_of_eq
  congr 1
  ring
lemma keep_eq {p q : ℕ} {f g : Vec} (hp : p = pack f) (hq : q = pack g)
    (h : packedMass f + packedMass g < half) :
    keepMass (p+q) = packedMass (trim f) + packedMass (trim g) := by
  have hm : packedMass (plus f g) < half := by rwa [plus_mass]
  have h₀ : p+q = pack (plus f g) := by rw [hp, hq, pack_add]; rfl
  have he : trim (plus f g) = plus (trim f) (trim g) := by
    funext i
    simp only [trim, plus]
    split <;> simp
  rw [h₀, keepMass_spec (mass_small hm) hm, he, plus_mass]
def mul (A B : Jet) : Jet :=
  let p := A.p * B.p + A.q * B.q
  let q := A.p * B.q + A.q * B.p
  let f := pConv A B
  let g := qConv A B
  let h := conv_bound A B
  divide (choosePos p q) (choosePos q p) (A.norm * B.norm - keepMass (p+q)) unit
    (clip f g) (clip g f)
    (choose_eq (pConv_eq A B) (qConv_eq A B) h)
    (choose_eq (qConv_eq A B) (pConv_eq A B) (by rw [add_comm]; exact h))
    (clip_clean _ _) (clip_clean _ _) (clip_bound h)
lemma residual_mass (A B : Jet) :
    A.norm * B.norm - keepMass (A.p*B.p + A.q*B.q + (A.p*B.q + A.q*B.p)) =
      (A.e * B.norm + (packedMass A.f + packedMass A.g) * B.e) +
      (packedMass (removed (pConv A B)) + packedMass (removed (qConv A B))) := by
  rw [keep_eq (pConv_eq A B) (qConv_eq A B) (conv_bound A B)]
  have h₁ := trim_mass_split (pConv A B)
  have h₂ := trim_mass_split (qConv A B)
  have h₃ := conv_total A B
  have he : A.norm * B.norm = A.e * B.norm + (packedMass A.f + packedMass A.g) * B.e +
      (packedMass (pConv A B) + packedMass (qConv A B)) := by
    rw [norm_eq, norm_eq, h₃]
    ring
  omega
theorem Valid.mul (h : A.Valid x y s) (k : B.Valid x y t)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) : (A.mul B).Valid x y (s*t) := by
  have hb := conv_bound A B
  have hb' : packedMass (qConv A B) + packedMass (pConv A B) < half := by omega
  refine divide_valid (hp := choose_eq (pConv_eq A B) (qConv_eq A B) hb)
    (hq := choose_eq (qConv_eq A B) (pConv_eq A B) hb')
    (cf := clip_clean _ _) (cg := clip_clean _ _) (hb := clip_bound hb) unit_pos_nat ?_
  intro _ _
  have h₁ := abs_prod (h hx hy) (k.scaled_abs_le hx hy)
  have h₂ := abs_prod (A.poly_bound hx hy) (k hx hy)
  have h₃ := clip_product A B hx hy
  have he : (unit:ℝ)*(s*t)*unit -
      diff (clip (pConv A B) (qConv A B)) (clip (qConv A B) (pConv A B)) x y =
      ((unit*s-A.poly x y)*(unit*t) + A.poly x y*(unit*t-B.poly x y)) +
      (A.poly x y * B.poly x y -
        diff (clip (pConv A B) (qConv A B)) (clip (qConv A B) (pConv A B)) x y) := by ring
  rw [he, residual_mass, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
  exact abs_sum (abs_sum h₁ h₂) h₃
end MOtie.Jet
namespace MOtie.Jet
variable {A B : Jet} {x y s t : ℝ}
def residual (A P : Jet) : Jet := (num 1).sub (A.mul P)
def recip (A P : Jet) : Jet := P.enlarge (ceilp ((A.residual P).norm * unit) A.margin)
def improve (A P : Jet) : Jet := (P.mul ((num 2).sub (A.mul P))).cut
def guess (A : Jet) (z : ℤ) : Jet :=
  let P := A.improve (raw z)
  let Q := A.improve P
  let R := A.improve Q
  A.improve R
def inv (A : Jet) (z : ℤ) : Jet := A.recip (A.guess z)
theorem Valid.recip (h : A.Valid x y t) (k : B.Valid x y s) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hm : 0 < A.margin) : (A.recip B).Valid x y (t⁻¹) := by
  have ht := h.nonzero hx hy hm
  have h1 : (num 1).Valid x y 1 := by simpa only [Int.cast_one] using valid_num 1 x y
  have hs : (A.residual B).Valid x y (1 - t*s) := h1.sub (h.mul k hx hy)
  have hp : (0 : ℝ) < A.margin := by exact_mod_cast hm
  have he : (unit : ℝ)*(t⁻¹ - s)*t = unit*(1 - t*s) := by
    field_simp
  apply k.enlarge
  apply (mul_le_mul_iff_left₀ hp).mp
  calc
    |(unit : ℝ)*(t⁻¹-s)| * A.margin ≤ |(unit : ℝ)*(t⁻¹-s)| * (unit*|t|) :=
      mul_le_mul_of_nonneg_left (h.margin_le hx hy) (abs_nonneg _)
    _ = |(unit : ℝ)*(1 - t*s)| * unit := by
      rw [mul_comm (unit : ℝ) |t|, ← mul_assoc, ← abs_mul, he]
    _ ≤ ((A.residual B).norm : ℝ) * unit :=
      mul_le_mul_of_nonneg_right (hs.scaled_abs_le hx hy) unit_pos.le
    _ ≤ (ceilp ((A.residual B).norm * unit) A.margin : ℝ) * A.margin := by
      rw [mul_comm _ (A.margin : ℝ)]
      exact_mod_cast ceilp_bound ((A.residual B).norm * unit) hm
theorem Valid.recip_cut (h : A.Valid x y t) (P : Jet) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hm : 0 < A.margin) : (A.recip P.cut).Valid x y (t⁻¹) :=
  h.recip (P.valid_cut x y) hx hy hm
theorem Valid.inv (h : A.Valid x y t) (z : ℤ) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hm : 0 < A.margin) : (A.inv z).Valid x y (t⁻¹) :=
  h.recip ((A.guess z).valid_value x y) hx hy hm
theorem Valid.div (h : A.Valid x y s) (k : B.Valid x y t) (z : ℤ)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hm : 0 < B.margin) :
    (A.mul (B.inv z)).Valid x y (s/t) := by
  rw [div_eq_mul_inv]
  exact h.mul (k.inv z hx hy hm) hx hy
end MOtie.Jet
end

-- Q6Raw
section
namespace MOtie.Jet
open Packed
variable {s t x y : ℝ} {A : Jet}
lemma times_clean {f : Vec} (h : clean f) (r : ℕ) : clean (fun i => f i * r) := by
  intro i hi hn
  dsimp only
  rw [h i hi hn, zero_mul]
lemma times_bound (A : Jet) {r : ℕ} (hr : r ≤ cap) :
    packedMass (fun i => A.f i*r) + packedMass (fun i => A.g i*r) < half := by
  rw [mass_mul, mass_mul, ← add_mul]
  exact lt_of_le_of_lt (Nat.mul_le_mul A.bound hr) max_mass
lemma times_word {p : ℕ} {f : Vec} (hp : p = pack f) (r : ℕ) :
    p*r = pack (fun i => f i*r) := by rw [hp, pack_mul]
def rawNat (A : Jet) (r : ℕ) (hr : r ≤ cap) : Jet :=
  divide (A.p*r) (A.q*r) (A.e*r) unit (fun i => A.f i*r) (fun i => A.g i*r)
    (times_word A.hp r) (times_word A.hq r)
    (times_clean A.cf r) (times_clean A.cg r) (times_bound A hr)
def rawMul (r : ℤ) (A : Jet) : Jet :=
  if hr : r.natAbs ≤ cap then
    let Z := A.rawNat r.natAbs hr
    if r < 0 then Z.neg else Z
  else (raw r).mul A
theorem Valid.rawNat (h : A.Valid x y s) {r : ℕ} (hr : r ≤ cap) :
    (A.rawNat r hr).Valid x y ((r : ℝ) / unit * s) := by
  refine divide_valid (hp := times_word A.hp r) (hq := times_word A.hq r)
    (cf := times_clean A.cf r) (cg := times_clean A.cg r) (hb := times_bound A hr)
    unit_pos_nat ?_
  intro hx hy
  rw [diff, eval_mul, eval_mul, ← sub_mul,
    show (unit : ℝ)*(r/unit*s)*unit = ((unit:ℝ)*s)*r by
      rw [← mul_assoc, mul_div_cancel₀ _ unit_pos.ne']; ring,
    ← sub_mul, abs_mul, Nat.abs_cast, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (h hx hy) (Nat.cast_nonneg _)
theorem Valid.rawMul (h : A.Valid x y s) (r : ℤ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    (Jet.rawMul r A).Valid x y ((r : ℝ) / unit * s) := by
  unfold Jet.rawMul
  split
  next hr =>
    dsimp only
    split
    next hn =>
      have he : (r : ℝ) = -(r.natAbs : ℝ) := by
        exact_mod_cast (show r = -(r.natAbs : ℤ) by omega)
      rw [he, neg_div, neg_mul]
      exact (h.rawNat hr).neg
    next hn =>
      rw [show (r : ℝ) = (r.natAbs : ℝ) by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega : 0 ≤ r)]]
      exact h.rawNat hr
  next => exact (valid_raw r x y).mul h hx hy
end MOtie.Jet
end

-- TieRoot
section
noncomputable section
namespace MOtie
open Set
open scoped NNReal
private lemma step_deriv (u u₁ u₂ : ℝ → ℝ → ℝ)
    (hd : ∀ s t a b, HasDerivAt (fun q : ℝ => u (s+q*a) (t+q*b))
      (u₁ s t*a+u₂ s t*b) 0)
    (s t a b q : ℝ) :
    HasDerivAt (fun z : ℝ => u (s+z*a) (t+z*b))
      (u₁ (s+q*a) (t+q*b)*a+u₂ (s+q*a) (t+q*b)*b) q := by
  have h := hd (s+q*a) (t+q*b) a b
  have h' := h.comp_of_eq q ((hasDerivAt_id' q).sub_const q) (sub_self q).symm
  simp only [Function.comp_def,mul_one] at h'
  have he (a x z : ℝ) : x + q*a + (z-q)*a = x+z*a := by ring
  simp only [he] at h'
  exact h'
private lemma segment_in (x r s t q : ℝ) (hs : |s-x| ≤ r) (ht : |t-x| ≤ r)
    (hq : q ∈ Ico (0 : ℝ) 1) : |s+q*(t-s)-x| ≤ r := by
  rw [show s+q*(t-s)-x = (1-q)*(s-x) + q*(t-x) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hq.2.le),abs_of_nonneg hq.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hq.2.le))
    (mul_le_mul_of_nonneg_left ht hq.1)).trans (by linarith)
private lemma half_lipschitz (u u₁ u₂ : ℝ → ℝ → ℝ) (x y r : ℝ)
    (hd : ∀ s t a b, HasDerivAt (fun q : ℝ => u (s+q*a) (t+q*b))
      (u₁ s t*a+u₂ s t*b) 0)
    (hb : ∀ s t, |s-x| ≤ r → |t-y| ≤ r → |u₁ s t|+|u₂ s t| ≤ 1/2)
    (s t p q : ℝ) (hs : |s-x| ≤ r) (ht : |t-y| ≤ r)
    (hp : |p-x| ≤ r) (hq : |q-y| ≤ r) :
    |u p q - u s t| ≤ 1/2 * max |p-s| |q-t| := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun z : ℝ => u (s+z*(p-s)) (t+z*(q-t)))
    (C := 1/2 * max |p-s| |q-t|)
    (fun z _ => (step_deriv u u₁ u₂ hd s t (p-s) (q-t) z).hasDerivWithinAt)
  have h' := h (by
    intro z hz
    have hrow := hb _ _ (segment_in x r s p z hs hp hz) (segment_in y r t q z ht hq hz)
    rw [Real.norm_eq_abs]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_right hrow ((abs_nonneg _).trans (le_max_left _ _)))
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)))
  simpa only [Real.norm_eq_abs,one_mul,zero_mul,add_zero,
    show s+(p-s)=p by ring,show t+(q-t)=q by ring] using h'
private lemma fixed_box {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    (T : Z → Z) (c : Z) (r : ℝ) (hr : 0 ≤ r)
    (h0 : dist (T c) c ≤ r/2)
    (hl : ∀ p q, dist p c ≤ r → dist q c ≤ r →
      dist (T p) (T q) ≤ 1/2 * dist p q) :
    ∃ p, dist p c ≤ r ∧ T p = p := by
  let C := Metric.closedBall c r
  have hc : c ∈ C := Metric.mem_closedBall_self hr
  have hmaps : MapsTo T C C := by
    intro p hp
    rw [Metric.mem_closedBall]
    apply (dist_triangle (T p) (T c) c).trans
    have hpc := Metric.mem_closedBall.mp hp
    linarith only [hl p c hpc (Metric.mem_closedBall.mp hc),hpc,h0]
  let k : ℝ≥0 := ⟨1/2,by norm_num⟩
  have htk : ContractingWith k (hmaps.restrict T C C) := by
    refine ⟨?_,LipschitzWith.of_dist_le_mul ?_⟩
    · change (1:ℝ)/2 < 1
      norm_num
    · intro p q
      exact hl p.val q.val (Metric.mem_closedBall.mp p.property)
        (Metric.mem_closedBall.mp q.property)
  obtain ⟨p,hp,hfix,_⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hmaps htk hc (edist_ne_top _ _)
  exact ⟨p,Metric.mem_closedBall.mp hp,hfix⟩
theorem stationary_root (f g f₁ f₂ g₁ g₂ : ℝ → ℝ → ℝ) (x y r a b c d : ℝ)
    (hr : 0 < r) (hdet : a*d-b*c ≠ 0)
    (hd : ∀ s t u v, HasDerivAt (fun q : ℝ => f (s+q*u) (t+q*v))
      (f₁ s t*u + f₂ s t*v) 0 ∧
      HasDerivAt (fun q : ℝ => g (s+q*u) (t+q*v)) (g₁ s t*u + g₂ s t*v) 0)
    (hF : |a*f x y+b*g x y| ≤ r/2) (hG : |c*f x y+d*g x y| ≤ r/2)
    (hj : ∀ s t, |s-x| ≤ r → |t-y| ≤ r →
      |1-(a*f₁ s t+b*g₁ s t)|+|a*f₂ s t+b*g₂ s t| ≤ 1/2 ∧
      |c*f₁ s t+d*g₁ s t|+|1-(c*f₂ s t+d*g₂ s t)| ≤ 1/2) :
    ∃ s t, |s-x| ≤ r ∧ |t-y| ≤ r ∧ f s t=0 ∧ g s t=0 := by
  let U (s t : ℝ) := s - (a*f s t+b*g s t)
  let V (s t : ℝ) := t - (c*f s t+d*g s t)
  let T (z : ℝ × ℝ) := (U z.1 z.2,V z.1 z.2)
  have hu := half_lipschitz U (fun s t => 1-(a*f₁ s t+b*g₁ s t))
    (fun s t => -(a*f₂ s t+b*g₂ s t)) x y r (by
      intro s t u v
      obtain ⟨df,dg⟩ := hd s t u v
      have hv := (((hasDerivAt_id' (0:ℝ)).mul_const u).const_add s).sub
        ((df.const_mul a).add (dg.const_mul b))
      rw [show (1-(a*f₁ s t+b*g₁ s t))*u + -(a*f₂ s t+b*g₂ s t)*v =
        1*u - (a*(f₁ s t*u + f₂ s t*v) + b*(g₁ s t*u + g₂ s t*v)) by ring]
      exact hv)
    (fun s t h1 h2 => by rw [abs_neg]; exact (hj s t h1 h2).1)
  have hv := half_lipschitz V (fun s t => -(c*f₁ s t+d*g₁ s t))
    (fun s t => 1-(c*f₂ s t+d*g₂ s t)) x y r (by
      intro s t u v
      obtain ⟨df,dg⟩ := hd s t u v
      have hu := (((hasDerivAt_id' (0:ℝ)).mul_const v).const_add t).sub
        ((df.const_mul c).add (dg.const_mul d))
      rw [show -(c*f₁ s t+d*g₁ s t)*u + (1-(c*f₂ s t+d*g₂ s t))*v =
        1*v - (c*(f₁ s t*u + f₂ s t*v) + d*(g₁ s t*u + g₂ s t*v)) by ring]
      exact hu)
    (fun s t h1 h2 => by rw [abs_neg]; exact (hj s t h1 h2).2)
  have h0 : dist (T (x,y)) (x,y) ≤ r/2 := by
    simp only [T,U,V,Prod.dist_eq,Real.dist_eq,sub_right_comm x _ x,
      sub_right_comm y _ y,sub_self,zero_sub,abs_neg]
    exact max_le hF hG
  have hl : ∀ p q, dist p (x,y) ≤ r → dist q (x,y) ≤ r →
      dist (T p) (T q) ≤ 1/2 * dist p q := by
    intro p q
    simp only [T,Prod.dist_eq,Real.dist_eq,max_le_iff]
    rintro ⟨hp1,hp2⟩ ⟨hq1,hq2⟩
    exact ⟨hu _ _ _ _ hq1 hq2 hp1 hp2,hv _ _ _ _ hq1 hq2 hp1 hp2⟩
  obtain ⟨⟨s,t⟩,hb,he⟩ := fixed_box T (x,y) r hr.le h0 hl
  simp only [Prod.dist_eq,Real.dist_eq,max_le_iff] at hb
  have h1 : s - (a*f s t+b*g s t) = s := congrArg Prod.fst he
  have h2 : t - (c*f s t+d*g s t) = t := congrArg Prod.snd he
  refine ⟨s,t,hb.1,hb.2,?_,?_⟩
  · apply (mul_eq_zero.mp (show (a*d-b*c)*f s t = 0 from ?_)).resolve_left hdet
    linarith only [congrArg (fun z : ℝ => d*z) h1,congrArg (fun z : ℝ => b*z) h2]
  · apply (mul_eq_zero.mp (show (a*d-b*c)*g s t = 0 from ?_)).resolve_left hdet
    linarith only [congrArg (fun z : ℝ => c*z) h1,congrArg (fun z : ℝ => a*z) h2]
end MOtie
end
end

-- TieStatDeriv
section
noncomputable section
namespace MOtie.Stat
def dy (p h u v : ℝ) : ℕ → ℝ
  | 0 => (p+h)*(p+2*h)*v
  | 1 => (p+h)*(u+(p+2*h)*v)
  | 2 => (p+h)*(2*u+(p+2*h)*v)
  | _ => (p+h)*(3*u+(p+2*h)*v)
def dz (p h u v : ℝ) : ℕ → ℝ
  | 0 => (1-p)*(1-p-h)*(1-p-2*h)*v
  | 1 => 3*(1-p)*(1-p-h)*(u+(p+2*h)*v)
  | 2 => 3*(1-p)*dy p h u v 2
  | _ => p*dy p h u v 3
def dmTerm (p h B C u v : ℝ) (i : ℕ) : ℝ :=
  dy p h u v i * z p h B C i + y p h B C i * dz p h u v i
def dtTerm (p h B C u v : ℝ) (i : ℕ) : ℝ :=
  let Y := y p h B C i
  let Y' := dy p h u v i
  dmTerm p h B C u v i * Y^2 + Y * z p h B C i * (Y'*Y+Y*Y')
def dm (p h B C u v : ℝ) : ℝ :=
  let D := dmTerm p h B C u v
  D 0 + D 1 + D 2 + D 3
def dt (p h B C u v : ℝ) : ℝ :=
  let D := dtTerm p h B C u v
  D 0 + D 1 + D 2 + D 3
def dr (p h B C u v : ℝ) (i : ℕ) : ℝ :=
  let Y := y p h B C i
  let Y' := dy p h u v i
  let M := m p h B C
  dz p h u v i * (M*Y^2-t p h B C) + z p h B C i *
    (dm p h B C u v * Y^2 + M*(Y'*Y+Y*Y') - dt p h B C u v)
def df₁ (p h B C u v : ℝ) : ℝ :=
  let D := dr p h B C u v
  D 1 + 2*D 2 + 3*D 3
def df₂ (p h B C u v : ℝ) : ℝ :=
  let D := dr p h B C u v
  D 0 + D 1 + D 2 + D 3
theorem deriv_stat (p h B C u v : ℝ) :
    HasDerivAt (fun q : ℝ => f₁ p h (B+q*u) (C+q*v)) (df₁ p h B C u v) 0 ∧
    HasDerivAt (fun q : ℝ => f₂ p h (B+q*u) (C+q*v)) (df₂ p h B C u v) 0 := by
  have hu : HasDerivAt (fun q : ℝ => B+q*u) u 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const u).const_add B)
  have hv : HasDerivAt (fun q : ℝ => C+q*v) v 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const v).const_add C)
  have hy (i : ℕ) :
      HasDerivAt (fun q : ℝ => y p h (B+q*u) (C+q*v) i) (dy p h u v i) 0 := by
    rcases i with _|_|_|i
    · exact hv.const_mul _
    · exact (hu.add (hv.const_mul (p+2*h))).const_mul _
    · exact (((hu.const_mul 2).add (hv.const_mul (p+2*h))).const_mul (p+h)).const_add 1
    · exact (((hu.const_mul 3).add (hv.const_mul (p+2*h))).const_mul (p+h)).const_add 3
  have hz (i : ℕ) :
      HasDerivAt (fun q : ℝ => z p h (B+q*u) (C+q*v) i) (dz p h u v i) 0 := by
    rcases i with _|_|_|i
    · exact hv.const_mul _
    · exact (hu.add (hv.const_mul (p+2*h))).const_mul _
    · exact (hy 2).const_mul _
    · exact (hy 3).const_mul _
  have dm0 (i : ℕ) :
      HasDerivAt (fun q : ℝ => y p h (B+q*u) (C+q*v) i * z p h (B+q*u) (C+q*v) i)
        (dmTerm p h B C u v i) 0 := by
    simpa only [dmTerm,zero_mul,add_zero] using! (hy i).mul (hz i)
  have dm1 : HasDerivAt (fun q : ℝ => m p h (B+q*u) (C+q*v)) (dm p h B C u v) 0 :=
    (((dm0 0).add (dm0 1)).add (dm0 2)).add (dm0 3)
  have dt0 (i : ℕ) :
      HasDerivAt (fun q : ℝ => y p h (B+q*u) (C+q*v) i * z p h (B+q*u) (C+q*v) i *
        (y p h (B+q*u) (C+q*v) i)^2) (dtTerm p h B C u v i) 0 := by
    simpa only [dtTerm,sq,Pi.mul_apply,zero_mul,add_zero] using! (dm0 i).mul ((hy i).mul (hy i))
  have dt1 : HasDerivAt (fun q : ℝ => t p h (B+q*u) (C+q*v)) (dt p h B C u v) 0 :=
    (((dt0 0).add (dt0 1)).add (dt0 2)).add (dt0 3)
  have dr1 (i : ℕ) :
      HasDerivAt (fun q : ℝ => r p h (B+q*u) (C+q*v) i) (dr p h B C u v i) 0 := by
    simpa only [r,dr,sq,Pi.mul_apply,Pi.sub_apply,zero_mul,add_zero] using!
      (hz i).mul ((dm1.mul ((hy i).mul (hy i))).sub dt1)
  exact ⟨((dr1 1).add ((dr1 2).const_mul 2)).add ((dr1 3).const_mul 3),
    (((dr1 0).add (dr1 1)).add (dr1 2)).add (dr1 3)⟩
theorem jacobian (p h B C u v : ℝ) :
    df₁ p h B C u v = df₁ p h B C 1 0*u + df₁ p h B C 0 1*v ∧
    df₂ p h B C u v = df₂ p h B C 1 0*u + df₂ p h B C 0 1*v := by
  have hy (i : ℕ) : dy p h u v i = dy p h 1 0 i*u + dy p h 0 1 i*v := by
    rcases i with _|_|_|i <;> simp only [dy] <;> ring
  have hz (i : ℕ) : dz p h u v i = dz p h 1 0 i*u + dz p h 0 1 i*v := by
    rcases i with _|_|_|i <;> simp only [dz,hy] <;> ring
  have hm0 (i : ℕ) : dmTerm p h B C u v i =
      dmTerm p h B C 1 0 i*u + dmTerm p h B C 0 1 i*v := by
    simp only [dmTerm,hy,hz]
    ring
  have ht0 (i : ℕ) : dtTerm p h B C u v i =
      dtTerm p h B C 1 0 i*u + dtTerm p h B C 0 1 i*v := by
    simp only [dtTerm,hy,hm0]
    ring
  have hm : dm p h B C u v = dm p h B C 1 0*u + dm p h B C 0 1*v := by
    simp only [dm,hm0]
    ring
  have ht : dt p h B C u v = dt p h B C 1 0*u + dt p h B C 0 1*v := by
    simp only [dt,ht0]
    ring
  have hr (i : ℕ) : dr p h B C u v i =
      dr p h B C 1 0 i*u + dr p h B C 0 1 i*v := by
    simp only [dr,hm,ht,hy,hz]
    ring
  constructor <;> simp only [df₁,df₂,hr] <;> ring
theorem partials (p h B C u v : ℝ) :
    HasDerivAt (fun q : ℝ => f₁ p h (B+q*u) (C+q*v))
      (df₁ p h B C 1 0*u + df₁ p h B C 0 1*v) 0 ∧
    HasDerivAt (fun q : ℝ => f₂ p h (B+q*u) (C+q*v))
      (df₂ p h B C 1 0*u + df₂ p h B C 0 1*v) 0 := by
  rw [← (jacobian p h B C u v).1,← (jacobian p h B C u v).2]
  exact deriv_stat p h B C u v
theorem critical (p h x y r a b c d : ℝ) (hr : 0 < r) (hdet : a*d-b*c ≠ 0)
    (hF : |a*f₁ p h x y+b*f₂ p h x y| ≤ r/2)
    (hG : |c*f₁ p h x y+d*f₂ p h x y| ≤ r/2)
    (hj : ∀ s t, |s-x| ≤ r → |t-y| ≤ r →
      |1-(a*df₁ p h s t 1 0+b*df₂ p h s t 1 0)| +
        |a*df₁ p h s t 0 1+b*df₂ p h s t 0 1| ≤ 1/2 ∧
      |c*df₁ p h s t 1 0+d*df₂ p h s t 1 0| +
        |1-(c*df₁ p h s t 0 1+d*df₂ p h s t 0 1)| ≤ 1/2) :
    ∃ B C, |B-x| ≤ r ∧ |C-y| ≤ r ∧ f₁ p h B C = 0 ∧ f₂ p h B C = 0 :=
  stationary_root (f₁ p h) (f₂ p h) (fun s t => df₁ p h s t 1 0)
    (fun s t => df₁ p h s t 0 1) (fun s t => df₂ p h s t 1 0)
    (fun s t => df₂ p h s t 0 1) x y r a b c d hr hdet (partials p h) hF hG hj
end MOtie.Stat
end
end

-- TieStat
section
noncomputable section
namespace MOtie.Stat
private lemma moments (p h B C : ℝ) (hu : p+h ≠ 0) (hv : p+2*h ≠ 0) (k : ℕ) :
    triMoment p h 1 B C (k+1) =
      z p h B C 0 * (y p h B C 0)^k + z p h B C 1 * (y p h B C 1)^k +
      z p h B C 2 * (y p h B C 2)^k + z p h B C 3 * (y p h B C 3)^k := by
  have sy (i : ℕ) (hi : i < 4) : score p h 1 B C i = y p h B C i := by
    interval_cases i <;> norm_num [score,y,Nat.choose] <;> ring
  have e0 : z p h B C 0 =
      (1-p)*(1-p-h)*(1-p-2*h)/((p+h)*(p+2*h))*y p h B C 0 := by
    rw [z,y]
    have hv' : p+h*2 ≠ 0 := by rwa [mul_comm h 2]
    field_simp [hv']
  have e1 : z p h B C 1 =
      3*(1-p)*(1-p-h)/(p+h)*y p h B C 1 := by
    rw [z,y]
    field_simp
  have e2 : z p h B C 2 = 3*(1-p)*y p h B C 2 := rfl
  have e3 : z p h B C 3 = p*y p h B C 3 := rfl
  simp only [triMoment,sy 0 (by decide),sy 1 (by decide),sy 2 (by decide),
    sy 3 (by decide),e0,e1,e2,e3,pow_succ]
  ring
theorem m_eq (p h B C : ℝ) (hu : p+h ≠ 0) (hv : p+2*h ≠ 0) :
    m p h B C = triMoment p h 1 B C 2 := by
  rw [moments p h B C hu hv 1]
  unfold m
  ring
theorem t_eq (p h B C : ℝ) (hu : p+h ≠ 0) (hv : p+2*h ≠ 0) :
    t p h B C = triMoment p h 1 B C 4 := by
  rw [moments p h B C hu hv 3]
  unfold t
  ring
private lemma radial (p h B C : ℝ) :
    r p h B C 2 + 3*r p h B C 3 +
      B*(p+h)*f₁ p h B C + C*(p+h)*(p+2*h)*f₂ p h B C = 0 := by
  have hz : y p h B C 0*r p h B C 0 + y p h B C 1*r p h B C 1 +
      y p h B C 2*r p h B C 2 + y p h B C 3*r p h B C 3 = 0 := by
    unfold r m t
    ring
  simp only [y] at hz
  unfold f₁ f₂
  linarith only [hz]
private lemma grad_zeros (p h B C : ℝ)
    (hf : f₁ p h B C = 0) (hg : f₂ p h B C = 0) :
    ∀ i : Fin 3, grad p h 1 (r p h B C) i.val = 0 := by
  have ha := radial p h B C
  rw [hf,hg,mul_zero,mul_zero,add_zero,add_zero] at ha
  intro i
  fin_cases i
  · change 4*1*(r p h B C 2 + 3*r p h B C 3) = 0
    rw [ha,mul_zero]
  · change 4*1*(p+h)*f₁ p h B C = 0
    rw [hf,mul_zero]
  · change 4*1*(p+h)*(p+2*h)*f₂ p h B C = 0
    rw [hg,mul_zero]
private lemma grad_id (p h L M T : ℝ) (Y Z : ℕ → ℝ) (hL : T = L*M^2)
    (i : Fin 3) :
    M * (L * grad p h M Z i.val -
         grad p h 1 (fun j => Z j*(Y j)^2) i.val) =
      -grad p h 1 (fun j => Z j*(M*(Y j)^2-T)) i.val := by
  subst T
  fin_cases i <;> norm_num [grad] <;> ring
theorem gradient_zero (p h B C : ℝ) (hm : 0 < m p h B C)
    (hf : f₁ p h B C = 0) (hg : f₂ p h B C = 0) :
    (t p h B C / (m p h B C)^2) • triangleM p h B C - triangleT p h B C = 0 := by
  funext i
  have h0 : t p h B C = (t p h B C / (m p h B C)^2) * (m p h B C)^2 :=
    (div_mul_cancel₀ _ (pow_ne_zero _ hm.ne')).symm
  have he := grad_id p h _ _ _ (y p h B C) (z p h B C) h0 i
  change m p h B C * ((t p h B C / (m p h B C)^2) * triangleM p h B C i -
    triangleT p h B C i) = -grad p h 1 (r p h B C) i.val at he
  rw [grad_zeros p h B C hf hg i,neg_zero] at he
  exact (mul_eq_zero.mp he).resolve_left hm.ne'
theorem stat_certificate (p h B C : ℝ) (hu : p+h ≠ 0) (hv : p+2*h ≠ 0)
    (hm : 0 < m p h B C) (hf : f₁ p h B C = 0) (hg : f₂ p h B C = 0) :
    chart p h (t p h B C / (m p h B C)^2) ∧
    (t p h B C / (m p h B C)^2) • triangleM p h B C - triangleT p h B C = 0 := by
  refine ⟨Or.inr ⟨B,C,?_,?_⟩,gradient_zero p h B C hm hf hg⟩
  · rwa [← m_eq p h B C hu hv]
  · rw [m_eq p h B C hu hv,t_eq p h B C hu hv]
end MOtie.Stat
end
end

-- TieLinear
section
noncomputable section
namespace MOtie
open Finset
variable {n : ℕ}
private lemma evaluate_row (M : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (z : Fin n → ℝ) (i : Fin n) :
    M z i = ∑ j : Fin n, M (fun k => if k=j then (1:ℝ) else 0) i * z j := by
  have h : (∑ j : Fin n, z j • (fun k => if k=j then (1:ℝ) else 0)) = z := by
    ext k
    simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
  calc
    M z i = M (∑ j : Fin n, z j • (fun k => if k=j then (1:ℝ) else 0)) i :=
      congrArg (fun v => M v i) h.symm
    _ = _ := by simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
private lemma weighted_lock (M : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (a z : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hc : ∀ i, |z i - M z i| +
      (∑ j : Fin n, |M (fun k => if k=j then (1:ℝ) else 0) i| * a j) < a i) :
    ∀ i, |z i| < a i := by
  intro i
  by_contra! h
  let r (j : Fin n) := |z j| / a j
  obtain ⟨k,_,hk⟩ := exists_max_image univ r ⟨i,mem_univ i⟩
  have h1 : 1 ≤ r k :=
    le_trans ((le_div_iff₀ (ha i)).mpr (by simpa using h)) (hk i (mem_univ i))
  have h0 : 0 < r k := lt_of_lt_of_le zero_lt_one h1
  have hmax (j : Fin n) : |z j| ≤ r k * a j :=
    (div_le_iff₀ (ha j)).mp (hk j (mem_univ j))
  have heq : r k * a k = |z k| := div_mul_cancel₀ _ (ha k).ne'
  have hm : |M z k| ≤ r k *
      ∑ j : Fin n, |M (fun l => if l=j then (1:ℝ) else 0) k| * a j := by
    rw [evaluate_row M z k, mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j _
    rw [abs_mul,mul_left_comm (r k)]
    exact mul_le_mul_of_nonneg_left (hmax j) (abs_nonneg _)
  have hz : |z k| ≤ |z k - M z k| + |M z k| := by
    simpa using abs_add_le (z k-M z k) (M z k)
  have hdi : |z k-M z k| ≤ r k * |z k-M z k| := by
    simpa using mul_le_mul_of_nonneg_right h1 (abs_nonneg (z k-M z k))
  have hf := mul_lt_mul_of_pos_left (hc k) h0
  rw [mul_add,heq] at hf
  exact hf.not_ge (hz.trans (add_le_add hdi hm))
theorem linear_root {n : ℕ} (Y R : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (g t a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hc : ∀ i, |R (g - Y t) i| +
      (∑ j : Fin n, |(if i=j then (1:ℝ) else 0) -
        R (Y (fun k => if k=j then 1 else 0)) i| * a j) < a i) :
    Function.Bijective Y ∧ ∃ x, Y x = g ∧ ∀ i, |x i - t i| ≤ a i := by
  let M : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := LinearMap.id - R.comp Y
  have hbound (z : Fin n → ℝ)
      (h : ∀ i, |R (Y z) i| ≤ |R (g - Y t) i|) : ∀ i, |z i| < a i := by
    apply weighted_lock M a z ha
    intro i
    have he : z i - M z i = R (Y z) i := by
      change z i - (z i - R (Y z) i) = _
      ring
    rw [he]
    exact (add_le_add_left (h i) _).trans_lt (hc i)
  have hinj : Function.Injective Y := by
    apply (injective_iff_map_eq_zero Y).mpr
    intro z hz
    funext i
    change z i = 0
    by_contra hi
    let c := a i / |z i|
    have hp : 0 < c := div_pos (ha i) (abs_pos.mpr hi)
    have h0 : Y (c • z) = 0 := by rw [map_smul,hz,smul_zero]
    have h1 := hbound (c • z) (by intro j; rw [h0,map_zero]; simp) i
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hp] at h1
    exact h1.ne (div_mul_cancel₀ _ (abs_pos.mpr hi).ne')
  have hsurj : Function.Surjective Y := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨x,hx⟩ := hsurj g
  refine ⟨⟨hinj,hsurj⟩,x,hx,fun i => ?_⟩
  exact (hbound (x-t) (by intro j; rw [map_sub,hx]) i).le
end MOtie
end
end

-- Q6Kit
section
namespace MOtie.Jet
variable {x y s t : ℝ} {A : Jet}
theorem valid_zero (x y : ℝ) : (num 0).Valid x y 0 := by
  simpa only [Int.cast_zero] using valid_num 0 x y
theorem valid_one (x y : ℝ) : (num 1).Valid x y 1 := by
  simpa only [Int.cast_one] using valid_num 1 x y
theorem valid_three (x y : ℝ) : (num 3).Valid x y 3 := by
  simpa only [Int.cast_ofNat] using valid_num 3 x y
theorem Valid.twice (h : A.Valid x y s) : (A.scale 2).Valid x y (2*s) := by
  rw [mul_comm]
  simpa only [Int.cast_ofNat] using h.scale 2
theorem Valid.thrice (h : A.Valid x y s) : (A.scale 3).Valid x y (3*s) := by
  rw [mul_comm]
  simpa only [Int.cast_ofNat] using h.scale 3
theorem Valid.quad (h : A.Valid x y s) : (A.scale 4).Valid x y (4*s) := by
  rw [mul_comm]
  simpa only [Int.cast_ofNat] using h.scale 4
theorem Valid.sq (h : A.Valid x y s) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    (A.mul A).Valid x y (s^2) := by
  rw [pow_two]
  exact h.mul h hx hy
end MOtie.Jet
namespace MOtie.JetStat
open Jet
structure At (P H U V : Jet) (x y p h B C : ℝ) : Prop where
  hx : |x| ≤ 1
  hy : |y| ≤ 1
  hp : P.Valid x y p
  hh : H.Valid x y h
  hb : U.Valid x y B
  hc : V.Valid x y C
structure Dir (R S : Jet) (x y u v : ℝ) : Prop where
  hu : R.Valid x y u
  hv : S.Valid x y v
variable {x y p h B C u v : ℝ} {P H U V R S : Jet}
def pick4 {α : Type} (a b c d : α) : ℕ → α
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d
def pick3 {α : Type} (a b c : α) : ℕ → α
  | 0 => a
  | 1 => b
  | _ => c
lemma valid_pick4 {a b c d : Jet} {r s t w : ℝ}
    (ha : a.Valid x y r) (hb : b.Valid x y s) (hc : c.Valid x y t) (hd : d.Valid x y w) :
    ∀ i : ℕ, (pick4 a b c d i).Valid x y (pick4 r s t w i)
  | 0 => ha
  | 1 => hb
  | 2 => hc
  | _ + 3 => hd
lemma valid_pick3 {a b c : Jet} {r s t : ℝ}
    (ha : a.Valid x y r) (hb : b.Valid x y s) (hc : c.Valid x y t) :
    ∀ i : ℕ, (pick3 a b c i).Valid x y (pick3 r s t i)
  | 0 => ha
  | 1 => hb
  | _ + 2 => hc
def yJ (P H U V : Jet) : ℕ → Jet :=
  pick4
    (((P.add H).mul (P.add (H.scale 2))).mul V)
    ((P.add H).mul (U.add ((P.add (H.scale 2)).mul V)))
    ((num 1).add ((P.add H).mul ((U.scale 2).add ((P.add (H.scale 2)).mul V))))
    ((num 3).add ((P.add H).mul ((U.scale 3).add ((P.add (H.scale 2)).mul V))))
theorem At.yJ (e : At P H U V x y p h B C) :
    ∀ i : ℕ, (yJ P H U V i).Valid x y (Stat.y p h B C i) :=
  valid_pick4
    (((e.hp.add e.hh).mul (e.hp.add (e.hh.twice)) e.hx e.hy).mul e.hc e.hx e.hy)
    ((e.hp.add e.hh).mul (e.hb.add ((e.hp.add (e.hh.twice)).mul e.hc e.hx e.hy)) e.hx e.hy)
    ((valid_one x y).add ((e.hp.add e.hh).mul ((e.hb.twice).add ((e.hp.add (e.hh.twice)).mul e.hc e.hx e.hy)) e.hx e.hy))
    ((valid_three x y).add ((e.hp.add e.hh).mul ((e.hb.thrice).add ((e.hp.add (e.hh.twice)).mul e.hc e.hx e.hy)) e.hx e.hy))
def zJ (P H U V : Jet) : ℕ → Jet :=
  pick4
    (((((num 1).sub P).mul (((num 1).sub P).sub H)).mul (((num 1).sub P).sub (H.scale 2))).mul V)
    (((((num 1).sub P).scale 3).mul (((num 1).sub P).sub H)).mul (U.add ((P.add (H.scale 2)).mul V)))
    ((((num 1).sub P).scale 3).mul (yJ P H U V 2))
    (P.mul (yJ P H U V 3))
theorem At.zJ (e : At P H U V x y p h B C) :
    ∀ i : ℕ, (zJ P H U V i).Valid x y (Stat.z p h B C i) :=
  valid_pick4
    (((((valid_one x y).sub e.hp).mul (((valid_one x y).sub e.hp).sub e.hh) e.hx e.hy).mul (((valid_one x y).sub e.hp).sub (e.hh.twice)) e.hx e.hy).mul e.hc e.hx e.hy)
    (((((valid_one x y).sub e.hp).thrice).mul (((valid_one x y).sub e.hp).sub e.hh) e.hx e.hy).mul (e.hb.add ((e.hp.add (e.hh.twice)).mul e.hc e.hx e.hy)) e.hx e.hy)
    ((((valid_one x y).sub e.hp).thrice).mul (e.yJ 2) e.hx e.hy)
    (e.hp.mul (e.yJ 3) e.hx e.hy)
def mJ (P H U V : Jet) : Jet :=
  (((((yJ P H U V 0).mul (zJ P H U V 0)).add ((yJ P H U V 1).mul (zJ P H U V 1))).add ((yJ P H U V 2).mul (zJ P H U V 2))).add ((yJ P H U V 3).mul (zJ P H U V 3)))
theorem At.mJ (e : At P H U V x y p h B C) :
    (mJ P H U V).Valid x y (Stat.m p h B C) :=
  (((((e.yJ 0).mul (e.zJ 0) e.hx e.hy).add ((e.yJ 1).mul (e.zJ 1) e.hx e.hy)).add ((e.yJ 2).mul (e.zJ 2) e.hx e.hy)).add ((e.yJ 3).mul (e.zJ 3) e.hx e.hy))
def tJ (P H U V : Jet) : Jet :=
  ((((((yJ P H U V 0).mul (zJ P H U V 0)).mul ((yJ P H U V 0).mul (yJ P H U V 0))).add (((yJ P H U V 1).mul (zJ P H U V 1)).mul ((yJ P H U V 1).mul (yJ P H U V 1)))).add (((yJ P H U V 2).mul (zJ P H U V 2)).mul ((yJ P H U V 2).mul (yJ P H U V 2)))).add (((yJ P H U V 3).mul (zJ P H U V 3)).mul ((yJ P H U V 3).mul (yJ P H U V 3))))
theorem At.tJ (e : At P H U V x y p h B C) :
    (tJ P H U V).Valid x y (Stat.t p h B C) :=
  ((((((e.yJ 0).mul (e.zJ 0) e.hx e.hy).mul ((e.yJ 0).sq e.hx e.hy) e.hx e.hy).add (((e.yJ 1).mul (e.zJ 1) e.hx e.hy).mul ((e.yJ 1).sq e.hx e.hy) e.hx e.hy)).add (((e.yJ 2).mul (e.zJ 2) e.hx e.hy).mul ((e.yJ 2).sq e.hx e.hy) e.hx e.hy)).add (((e.yJ 3).mul (e.zJ 3) e.hx e.hy).mul ((e.yJ 3).sq e.hx e.hy) e.hx e.hy))
def rJ (P H U V : Jet) (i : ℕ) : Jet :=
  ((zJ P H U V i).mul (((mJ P H U V).mul ((yJ P H U V i).mul (yJ P H U V i))).sub (tJ P H U V)))
theorem At.rJ (e : At P H U V x y p h B C) (i : ℕ) :
    (rJ P H U V i).Valid x y (Stat.r p h B C i) :=
  ((e.zJ i).mul (((e.mJ).mul ((e.yJ i).sq e.hx e.hy) e.hx e.hy).sub (e.tJ)) e.hx e.hy)
def f₁J (P H U V : Jet) : Jet :=
  (((rJ P H U V 1).add ((rJ P H U V 2).scale 2)).add ((rJ P H U V 3).scale 3))
theorem At.f₁J (e : At P H U V x y p h B C) :
    (f₁J P H U V).Valid x y (Stat.f₁ p h B C) :=
  (((e.rJ 1).add ((e.rJ 2).twice)).add ((e.rJ 3).thrice))
def f₂J (P H U V : Jet) : Jet :=
  ((((rJ P H U V 0).add (rJ P H U V 1)).add (rJ P H U V 2)).add (rJ P H U V 3))
theorem At.f₂J (e : At P H U V x y p h B C) :
    (f₂J P H U V).Valid x y (Stat.f₂ p h B C) :=
  ((((e.rJ 0).add (e.rJ 1)).add (e.rJ 2)).add (e.rJ 3))
def gJ (P H U V : Jet) : ℕ → Jet :=
  pick3
    (((mJ P H U V).scale 4).mul ((zJ P H U V 2).add ((zJ P H U V 3).scale 3)))
    ((((mJ P H U V).scale 4).mul (P.add H)).mul (((zJ P H U V 1).add ((zJ P H U V 2).scale 2)).add ((zJ P H U V 3).scale 3)))
    (((((mJ P H U V).scale 4).mul (P.add H)).mul (P.add (H.scale 2))).mul ((((zJ P H U V 0).add (zJ P H U V 1)).add (zJ P H U V 2)).add (zJ P H U V 3)))
theorem At.gJ (e : At P H U V x y p h B C) :
    ∀ i : ℕ, (gJ P H U V i).Valid x y (Stat.g p h B C i) :=
  valid_pick3
    (((e.mJ).quad).mul ((e.zJ 2).add ((e.zJ 3).thrice)) e.hx e.hy)
    ((((e.mJ).quad).mul (e.hp.add e.hh) e.hx e.hy).mul (((e.zJ 1).add ((e.zJ 2).twice)).add ((e.zJ 3).thrice)) e.hx e.hy)
    (((((e.mJ).quad).mul (e.hp.add e.hh) e.hx e.hy).mul (e.hp.add (e.hh.twice)) e.hx e.hy).mul ((((e.zJ 0).add (e.zJ 1)).add (e.zJ 2)).add (e.zJ 3)) e.hx e.hy)
def dyJ (P H R S : Jet) : ℕ → Jet :=
  pick4
    (((P.add H).mul (P.add (H.scale 2))).mul S)
    ((P.add H).mul (R.add ((P.add (H.scale 2)).mul S)))
    ((P.add H).mul ((R.scale 2).add ((P.add (H.scale 2)).mul S)))
    ((P.add H).mul ((R.scale 3).add ((P.add (H.scale 2)).mul S)))
theorem At.dyJ (e : At P H U V x y p h B C) (d : Dir R S x y u v) :
    ∀ i : ℕ, (dyJ P H R S i).Valid x y (Stat.dy p h u v i) :=
  valid_pick4
    (((e.hp.add e.hh).mul (e.hp.add (e.hh.twice)) e.hx e.hy).mul d.hv e.hx e.hy)
    ((e.hp.add e.hh).mul (d.hu.add ((e.hp.add (e.hh.twice)).mul d.hv e.hx e.hy)) e.hx e.hy)
    ((e.hp.add e.hh).mul ((d.hu.twice).add ((e.hp.add (e.hh.twice)).mul d.hv e.hx e.hy)) e.hx e.hy)
    ((e.hp.add e.hh).mul ((d.hu.thrice).add ((e.hp.add (e.hh.twice)).mul d.hv e.hx e.hy)) e.hx e.hy)
def dzJ (P H R S : Jet) : ℕ → Jet :=
  pick4
    (((((num 1).sub P).mul (((num 1).sub P).sub H)).mul (((num 1).sub P).sub (H.scale 2))).mul S)
    (((((num 1).sub P).scale 3).mul (((num 1).sub P).sub H)).mul (R.add ((P.add (H.scale 2)).mul S)))
    ((((num 1).sub P).scale 3).mul (dyJ P H R S 2))
    (P.mul (dyJ P H R S 3))
theorem At.dzJ (e : At P H U V x y p h B C) (d : Dir R S x y u v) :
    ∀ i : ℕ, (dzJ P H R S i).Valid x y (Stat.dz p h u v i) :=
  valid_pick4
    (((((valid_one x y).sub e.hp).mul (((valid_one x y).sub e.hp).sub e.hh) e.hx e.hy).mul (((valid_one x y).sub e.hp).sub (e.hh.twice)) e.hx e.hy).mul d.hv e.hx e.hy)
    (((((valid_one x y).sub e.hp).thrice).mul (((valid_one x y).sub e.hp).sub e.hh) e.hx e.hy).mul (d.hu.add ((e.hp.add (e.hh.twice)).mul d.hv e.hx e.hy)) e.hx e.hy)
    ((((valid_one x y).sub e.hp).thrice).mul (e.dyJ d 2) e.hx e.hy)
    (e.hp.mul (e.dyJ d 3) e.hx e.hy)
def dmTermJ (P H U V R S : Jet) (i : ℕ) : Jet :=
  (((dyJ P H R S i).mul (zJ P H U V i)).add ((yJ P H U V i).mul (dzJ P H R S i)))
theorem At.dmTermJ (e : At P H U V x y p h B C) (d : Dir R S x y u v) (i : ℕ) :
    (dmTermJ P H U V R S i).Valid x y (Stat.dmTerm p h B C u v i) :=
  (((e.dyJ d i).mul (e.zJ i) e.hx e.hy).add ((e.yJ i).mul (e.dzJ d i) e.hx e.hy))
def dtTermJ (P H U V R S : Jet) (i : ℕ) : Jet :=
  (((dmTermJ P H U V R S i).mul ((yJ P H U V i).mul (yJ P H U V i))).add (((yJ P H U V i).mul (zJ P H U V i)).mul (((dyJ P H R S i).mul (yJ P H U V i)).add ((yJ P H U V i).mul (dyJ P H R S i)))))
theorem At.dtTermJ (e : At P H U V x y p h B C) (d : Dir R S x y u v) (i : ℕ) :
    (dtTermJ P H U V R S i).Valid x y (Stat.dtTerm p h B C u v i) :=
  (((e.dmTermJ d i).mul ((e.yJ i).sq e.hx e.hy) e.hx e.hy).add (((e.yJ i).mul (e.zJ i) e.hx e.hy).mul (((e.dyJ d i).mul (e.yJ i) e.hx e.hy).add ((e.yJ i).mul (e.dyJ d i) e.hx e.hy)) e.hx e.hy))
def dmJ (P H U V R S : Jet) : Jet :=
  ((((dmTermJ P H U V R S 0).add (dmTermJ P H U V R S 1)).add (dmTermJ P H U V R S 2)).add (dmTermJ P H U V R S 3))
theorem At.dmJ (e : At P H U V x y p h B C) (d : Dir R S x y u v) :
    (dmJ P H U V R S).Valid x y (Stat.dm p h B C u v) :=
  ((((e.dmTermJ d 0).add (e.dmTermJ d 1)).add (e.dmTermJ d 2)).add (e.dmTermJ d 3))
def dtJ (P H U V R S : Jet) : Jet :=
  ((((dtTermJ P H U V R S 0).add (dtTermJ P H U V R S 1)).add (dtTermJ P H U V R S 2)).add (dtTermJ P H U V R S 3))
theorem At.dtJ (e : At P H U V x y p h B C) (d : Dir R S x y u v) :
    (dtJ P H U V R S).Valid x y (Stat.dt p h B C u v) :=
  ((((e.dtTermJ d 0).add (e.dtTermJ d 1)).add (e.dtTermJ d 2)).add (e.dtTermJ d 3))
def drJ (P H U V R S : Jet) (i : ℕ) : Jet :=
  (((dzJ P H R S i).mul (((mJ P H U V).mul ((yJ P H U V i).mul (yJ P H U V i))).sub (tJ P H U V))).add ((zJ P H U V i).mul ((((dmJ P H U V R S).mul ((yJ P H U V i).mul (yJ P H U V i))).add ((mJ P H U V).mul (((dyJ P H R S i).mul (yJ P H U V i)).add ((yJ P H U V i).mul (dyJ P H R S i))))).sub (dtJ P H U V R S))))
theorem At.drJ (e : At P H U V x y p h B C) (d : Dir R S x y u v) (i : ℕ) :
    (drJ P H U V R S i).Valid x y (Stat.dr p h B C u v i) :=
  (((e.dzJ d i).mul (((e.mJ).mul ((e.yJ i).sq e.hx e.hy) e.hx e.hy).sub (e.tJ)) e.hx e.hy).add ((e.zJ i).mul ((((e.dmJ d).mul ((e.yJ i).sq e.hx e.hy) e.hx e.hy).add ((e.mJ).mul (((e.dyJ d i).mul (e.yJ i) e.hx e.hy).add ((e.yJ i).mul (e.dyJ d i) e.hx e.hy)) e.hx e.hy)).sub (e.dtJ d)) e.hx e.hy))
def df₁J (P H U V R S : Jet) : Jet :=
  (((drJ P H U V R S 1).add ((drJ P H U V R S 2).scale 2)).add ((drJ P H U V R S 3).scale 3))
theorem At.df₁J (e : At P H U V x y p h B C) (d : Dir R S x y u v) :
    (df₁J P H U V R S).Valid x y (Stat.df₁ p h B C u v) :=
  (((e.drJ d 1).add ((e.drJ d 2).twice)).add ((e.drJ d 3).thrice))
def df₂J (P H U V R S : Jet) : Jet :=
  ((((drJ P H U V R S 0).add (drJ P H U V R S 1)).add (drJ P H U V R S 2)).add (drJ P H U V R S 3))
theorem At.df₂J (e : At P H U V x y p h B C) (d : Dir R S x y u v) :
    (df₂J P H U V R S).Valid x y (Stat.df₂ p h B C u v) :=
  ((((e.drJ d 0).add (e.drJ d 1)).add (e.drJ d 2)).add (e.drJ d 3))
end MOtie.JetStat
namespace MOtie.Jet
open JetStat
def rootRow (P H U V A B : Jet) : Jet :=
  (A.mul (f₁J P H U V)).add (B.mul (f₂J P H U V))
def rootRadius (P H U V A B C D : Jet) : ℕ :=
  2 * max (rootRow P H U V A B).norm (rootRow P H U V C D).norm + 1
def detTest (A B C D : Jet) : Bool :=
  let p := A.mul D
  let q := B.mul C
  (p.sub q).pos || (q.sub p).pos
def difRow (P H U V A B X R S : Jet) : Jet :=
  (X.sub (A.mul (df₁J P H U V R S))).sub (B.mul (df₂J P H U V R S))
def nearTest (P H U V A B X Y : Jet) : Bool :=
  let w := difRow P H U V A B X (num 1) (num 0)
  let z := difRow P H U V A B Y (num 0) (num 1)
  decide (2 * (w.norm + z.norm) < unit)
def rootTest (P H U V A B C D : Jet) : Bool :=
  detTest A B C D &&
    nearTest P H U V A B (num 1) (num 0) &&
    nearTest P H U V C D (num 0) (num 1)
def critical (P H B0 C0 : Jet) (ai bi ci di : ℤ) : Option (Jet × Jet) :=
  let A := raw ai
  let B := raw bi
  let C := raw ci
  let D := raw di
  let r := rootRadius P H B0.cut C0.cut A B C D
  let U := B0.cut.enlarge r
  let V := C0.cut.enlarge r
  if rootTest P H U V A B C D then some (U, V) else none
end MOtie.Jet
namespace MOtie.Jet
open JetStat
variable {P H U V A B C D X Y R S : Jet}
variable {p h s t x y a b c d u v w z : ℝ}
theorem rootRow_valid (e : At P H U V x y p h s t)
    (ha : A.Valid x y a) (hb : B.Valid x y b) :
    (rootRow P H U V A B).Valid x y (a*Stat.f₁ p h s t + b*Stat.f₂ p h s t) :=
  (ha.mul e.f₁J e.hx e.hy).add (hb.mul e.f₂J e.hx e.hy)
theorem detTest_spec (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (ha : A.Valid x y a) (hb : B.Valid x y b) (hc : C.Valid x y c) (hd : D.Valid x y d)
    (ht : detTest A B C D = true) : a*d - b*c ≠ 0 := by
  have hp := ha.mul hd hx hy
  have hq := hb.mul hc hx hy
  rcases Bool.or_eq_true_iff.mp ht with hs | hs
  · exact ((hp.sub hq).positive hx hy hs).ne'
  · exact (sub_ne_zero.mpr (ne_of_gt (sub_pos.mp ((hq.sub hp).positive hx hy hs))).symm)
theorem difRow_valid (e : At P H U V x y p h s t) (dr : Dir R S x y u v)
    (ha : A.Valid x y a) (hb : B.Valid x y b) (hw : X.Valid x y w) :
    (difRow P H U V A B X R S).Valid x y
      (w - (a*Stat.df₁ p h s t u v + b*Stat.df₂ p h s t u v)) := by
  rw [← sub_sub]
  exact (hw.sub (ha.mul (e.df₁J dr) e.hx e.hy)).sub (hb.mul (e.df₂J dr) e.hx e.hy)
theorem Valid.pair_half (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (ha : A.Valid x y a) (hb : B.Valid x y b)
    (hn : 2 * (A.norm + B.norm) ≤ unit) : |a| + |b| ≤ 1/2 := by
  have hu := add_le_add (ha.abs_le hx hy) (hb.abs_le hx hy)
  rw [← add_div] at hu
  apply hu.trans
  rw [div_le_iff₀ unit_pos]
  have hs : 2 * ((A.norm : ℝ) + B.norm) ≤ unit := by exact_mod_cast hn
  linarith only [hs]
theorem nearTest_spec (e : At P H U V x y p h s t)
    (ha : A.Valid x y a) (hb : B.Valid x y b) (hw : X.Valid x y w) (hz : Y.Valid x y z)
    (ht : nearTest P H U V A B X Y = true) :
    |w - (a*Stat.df₁ p h s t 1 0 + b*Stat.df₂ p h s t 1 0)| +
      |z - (a*Stat.df₁ p h s t 0 1 + b*Stat.df₂ p h s t 0 1)| ≤ 1/2 := by
  have h1 := valid_one x y
  have h0 := valid_zero x y
  exact Valid.pair_half e.hx e.hy (difRow_valid e ⟨h1, h0⟩ ha hb hw)
    (difRow_valid e ⟨h0, h1⟩ ha hb hz) (Nat.le_of_lt (of_decide_eq_true ht))
theorem Valid.norm_le_half {r : ℕ} (ha : A.Valid x y a) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hr : 2 * A.norm ≤ r) : |a| ≤ ((r : ℝ) / unit)/2 := by
  apply (ha.abs_le hx hy).trans
  rw [le_div_iff₀ (by norm_num : (0 : ℝ)<2), div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right unit_pos, mul_comm]
  exact_mod_cast hr
theorem valid_near {r : ℕ} (U : Jet) (hp : |t - U.value x y| ≤ (r : ℝ)/unit) :
    (U.cut.enlarge r).Valid x y t := by
  apply (U.valid_cut x y).enlarge
  rw [abs_mul, abs_of_pos unit_pos, mul_comm]
  exact (le_div_iff₀ unit_pos).mp hp
theorem rootTest_spec {r : ℕ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hp : P.Valid x y p) (hh : H.Valid x y h)
    (ha : A.Valid x y a) (hb : B.Valid x y b) (hc : C.Valid x y c) (hd : D.Valid x y d)
    (hr : r = rootRadius P H U.cut V.cut A B C D)
    (ht : rootTest P H (U.cut.enlarge r) (V.cut.enlarge r) A B C D = true) :
    ∃ s t : ℝ, (U.cut.enlarge r).Valid x y s ∧ (V.cut.enlarge r).Valid x y t ∧
      Stat.f₁ p h s t = 0 ∧ Stat.f₂ p h s t = 0 := by
  have h0 := valid_zero x y
  have h1 := valid_one x y
  have he : At P H U.cut V.cut x y p h (U.value x y) (V.value x y) :=
    ⟨hx, hy, hp, hh, U.valid_cut x y, V.valid_cut x y⟩
  have hA := rootRow_valid he ha hb
  have hB := rootRow_valid he hc hd
  have hL : 2 * (rootRow P H U.cut V.cut A B).norm ≤ r := by
    rw [hr, rootRadius]
    exact (Nat.mul_le_mul_left _ (le_max_left _ _)).trans (Nat.le_succ _)
  have hR : 2 * (rootRow P H U.cut V.cut C D).norm ≤ r := by
    rw [hr, rootRadius]
    exact (Nat.mul_le_mul_left _ (le_max_right _ _)).trans (Nat.le_succ _)
  have hr0 : 0 < r := by rw [hr, rootRadius]; exact Nat.succ_pos _
  have hr' : (0 : ℝ) < (r : ℝ) / unit := div_pos (by exact_mod_cast hr0) unit_pos
  simp only [rootTest, Bool.and_eq_true] at ht
  obtain ⟨⟨hdet, hab⟩, hcd⟩ := ht
  have hdet' := detTest_spec hx hy ha hb hc hd hdet
  have hj : ∀ s t : ℝ, |s - U.value x y| ≤ (r : ℝ) / unit → |t - V.value x y| ≤ (r : ℝ) / unit →
      |1-(a*Stat.df₁ p h s t 1 0 + b*Stat.df₂ p h s t 1 0)| +
        |a*Stat.df₁ p h s t 0 1 + b*Stat.df₂ p h s t 0 1| ≤ 1/2 ∧
      |c*Stat.df₁ p h s t 1 0 + d*Stat.df₂ p h s t 1 0| +
        |1-(c*Stat.df₁ p h s t 0 1 + d*Stat.df₂ p h s t 0 1)| ≤ 1/2 := by
    intro s t hs ht
    have e : At P H (U.cut.enlarge r) (V.cut.enlarge r) x y p h s t :=
      ⟨hx, hy, hp, hh, valid_near U hs, valid_near V ht⟩
    constructor
    · simpa only [zero_sub, abs_neg] using nearTest_spec e ha hb h1 h0 hab
    · simpa only [zero_sub, abs_neg] using nearTest_spec e hc hd h0 h1 hcd
  obtain ⟨s, t, hs, ht, hf, hg⟩ := Stat.critical p h _ _ _ a b c d hr' hdet'
    (hA.norm_le_half hx hy hL) (hB.norm_le_half hx hy hR) hj
  exact ⟨s, t, valid_near U hs, valid_near V ht, hf, hg⟩
theorem critical_spec {B0 C0 : Jet} {ai bi ci di : ℤ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hp : P.Valid x y p) (hh : H.Valid x y h)
    (ht : critical P H B0 C0 ai bi ci di = some (U, V)) :
    ∃ s t : ℝ, U.Valid x y s ∧ V.Valid x y t ∧ Stat.f₁ p h s t = 0 ∧ Stat.f₂ p h s t = 0 := by
  unfold critical at ht
  dsimp only at ht
  split at ht
  next hw =>
    have hres := rootTest_spec (U := B0) (V := C0) hx hy hp hh (valid_raw ai x y)
      (valid_raw bi x y) (valid_raw ci x y) (valid_raw di x y) rfl hw
    obtain ⟨hu, hv⟩ := Prod.mk.inj (Option.some.inj ht)
    rw [← hu, ← hv]
    exact hres
  next => contradiction
end MOtie.Jet
namespace MOtie
theorem Jet.margin_of_pos {A : Jet} (hp : A.pos = true) : 0 < A.margin := by
  have h0 : (A.norm : ℤ) < 2 * A.coeff 0 := of_decide_eq_true hp
  have h1 := le_abs_self (A.coeff 0)
  rw [← Int.natCast_natAbs] at h1
  unfold margin
  omega
namespace JetStat
open Jet
variable {P H U V : Jet} {p h x y B C : ℝ}
def insideJ (H U V : Jet) : Jet :=
  ((num 1).add ((H.scale 2).mul U)).add (((H.scale 2).mul H).mul V)
def ratioJ (P H U V : Jet) (z : ℤ) : Jet :=
  let i := (JetStat.mJ P H U V).inv z
  (tJ P H U V).mul (i.mul i)
theorem At.inside_valid (e : At P H U V x y p h B C) :
    (insideJ H U V).Valid x y (1 + 2*h*B + 2*h*h*C) :=
  ((valid_one x y).add (e.hh.twice.mul e.hb e.hx e.hy)).add
    ((e.hh.twice.mul e.hh e.hx e.hy).mul e.hc e.hx e.hy)
theorem At.inside (e : At P H U V x y p h B C) (hs : (insideJ H U V).pos = true) :
    0 < 1 + 2*h*B + 2*h^2*C := by
  rw [pow_two, ← mul_assoc 2 h h]
  exact e.inside_valid.positive e.hx e.hy hs
theorem At.ratio (e : At P H U V x y p h B C) (z : ℤ)
    (hm : (JetStat.mJ P H U V).pos = true) :
    (ratioJ P H U V z).Valid x y (Stat.t p h B C / (Stat.m p h B C)^2) := by
  have hi := e.mJ.inv z e.hx e.hy (margin_of_pos hm)
  rw [div_eq_mul_inv, ← inv_pow]
  exact e.tJ.mul (hi.sq e.hx e.hy) e.hx e.hy
theorem At.certificate (e : At P H U V x y p h B C) (z : ℤ)
    (hu : p+h ≠ 0) (hv : p+2*h ≠ 0) (hs : (insideJ H U V).pos = true)
    (hm : (JetStat.mJ P H U V).pos = true) (hf : Stat.f₁ p h B C = 0) (hg : Stat.f₂ p h B C = 0) :
    ∃ L : ℝ, (ratioJ P H U V z).Valid x y L ∧ chart p h L ∧
      L • triangleM p h B C - triangleT p h B C = 0 ∧
      0 < 1 + 2*h*B + 2*h^2*C ∧ ∀ i : Fin 3,
        (JetStat.gJ P H U V i.val).Valid x y (triangleM p h B C i) := by
  have h0 := e.mJ.positive e.hx e.hy hm
  obtain ⟨hc, hg'⟩ := Stat.stat_certificate p h B C hu hv h0 hf hg
  exact ⟨_, e.ratio z hm, hc, hg', e.inside hs, fun i => e.gJ i.val⟩
end JetStat
end MOtie
namespace MOtie.Jet
def sumSix (f : Fin 6 → Jet) : Jet :=
  (f 0).add ((f 1).add ((f 2).add ((f 3).add ((f 4).add (f 5)))))
def totalSix (f : Fin 6 → ℕ) : ℕ := f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5))))
def selectSix (f : Fin 6 → Bool) : Bool := f 0 && f 1 && f 2 && f 3 && f 4 && f 5
def appSix (R : Fin 6 → Fin 6 → ℤ) (b : Fin 6 → Jet) (i : Fin 6) : Jet :=
  sumSix fun k => rawMul (R i k) (b k)
def errSix (R : Fin 6 → Fin 6 → ℤ) (A : Fin 6 → Fin 6 → Jet) (i j : Fin 6) : Jet :=
  (num (if i=j then 1 else 0)).sub (appSix R (fun k => A k j) i)
def resSix (R : Fin 6 → Fin 6 → ℤ) (A : Fin 6 → Fin 6 → Jet)
    (b t : Fin 6 → Jet) (i : Fin 6) : Jet :=
  ((appSix R b i).add (sumSix fun j => (errSix R A i j).mul (t j).cut)).sub (t i).cut
def sumWeight (R : Fin 6 → Fin 6 → ℤ) (A : Fin 6 → Fin 6 → Jet)
    (a : Fin 6 → ℕ) (i : Fin 6) : ℕ :=
  totalSix fun j => ceilp ((errSix R A i j).norm * a j) unit
def linearTest (R : Fin 6 → Fin 6 → ℤ) (A : Fin 6 → Fin 6 → Jet)
    (b t : Fin 6 → Jet) (a : Fin 6 → ℕ) : Bool :=
  selectSix fun i => decide ((resSix R A b t i).norm + sumWeight R A a i < a i)
end MOtie.Jet
namespace MOtie.Jet
open Finset
variable {x y u : ℝ} {U : Jet}
variable {R : Fin 6 → Fin 6 → ℤ} {A : Fin 6 → Fin 6 → Jet}
variable {b t : Fin 6 → Jet} {a : Fin 6 → ℕ}
variable {Y : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ)} {g : Fin 6 → ℝ}
theorem sumSix_valid {f : Fin 6 → Jet} {s : Fin 6 → ℝ}
    (h : ∀ j, (f j).Valid x y (s j)) :
    (sumSix f).Valid x y (∑ j, s j) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  exact (h 0).add ((h 1).add ((h 2).add ((h 3).add ((h 4).add (h 5)))))
theorem totalSix_eq (f : Fin 6 → ℕ) : totalSix f = ∑ j, f j := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl
theorem selectSix_spec {f : Fin 6 → Bool} (h : selectSix f = true) (i : Fin 6) :
    f i = true := by
  simp only [selectSix, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  fin_cases i <;> assumption
noncomputable def realPre (R : Fin 6 → Fin 6 → ℤ) :
    (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun z i := ∑ k, (R i k : ℝ) / unit * z k
  map_add' z w := by
    funext i
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c z := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun k _ => by ring
theorem appSix_valid (R : Fin 6 → Fin 6 → ℤ) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hb : ∀ k, (b k).Valid x y (g k)) (i : Fin 6) :
    (appSix R b i).Valid x y (realPre R g i) :=
  sumSix_valid (f := fun k => rawMul (R i k) (b k))
    (s := fun k => (R i k : ℝ) / unit * g k) (fun k => (hb k).rawMul _ hx hy)
theorem errSix_valid (R : Fin 6 → Fin 6 → ℤ) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hY : ∀ i j, (A i j).Valid x y (Y (fun k => if k=j then 1 else 0) i)) (i j : Fin 6) :
    (errSix R A i j).Valid x y
      ((if i=j then 1 else 0) - realPre R (Y (fun k => if k=j then 1 else 0)) i) := by
  have hd : (num (if i=j then 1 else 0)).Valid x y (if i=j then 1 else 0) := by
    split
    · exact valid_one x y
    · exact valid_zero x y
  exact hd.sub (appSix_valid R hx hy (b := fun k => A k j)
    (g := Y (fun k => if k=j then 1 else 0)) (fun k => hY k j) i)
theorem residual_six (L M : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ)) (g v : Fin 6 → ℝ)
    (i : Fin 6) :
    L (g - M v) i = L g i + (∑ j : Fin 6, ((if i=j then (1:ℝ) else 0) -
      L (M (fun k => if k=j then 1 else 0)) i) * v j) - v i := by
  have h : (∑ j : Fin 6, v j • (fun k => if k=j then (1:ℝ) else 0)) = v := by
    funext k
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
  have hh : (∑ j : Fin 6, L (M (fun k => if k=j then 1 else 0)) i * v j) = L (M v) i := by
    have he := congrArg (fun w => L (M w) i) h
    simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using he
  have hδ : (∑ j : Fin 6, (if i=j then (1:ℝ) else 0) * v j) = v i := by
    simp [ite_mul]
  simp only [sub_mul, sum_sub_distrib, hh, hδ, map_sub, Pi.sub_apply]
  ring
noncomputable def centerSix (t : Fin 6 → Jet) (x y : ℝ) : Fin 6 → ℝ :=
  fun j => (t j).value x y
theorem resSix_valid (R : Fin 6 → Fin 6 → ℤ) (t : Fin 6 → Jet)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hY : ∀ i j, (A i j).Valid x y (Y (fun k => if k=j then 1 else 0) i))
    (hb : ∀ i, (b i).Valid x y (g i)) (i : Fin 6) :
    (resSix R A b t i).Valid x y (realPre R (g - Y (centerSix t x y)) i) := by
  rw [residual_six]
  exact ((appSix_valid R hx hy hb i).add (sumSix_valid
    (f := fun j => (errSix R A i j).mul (t j).cut)
    (s := fun j => ((if i=j then (1:ℝ) else 0) -
      realPre R (Y (fun k => if k=j then 1 else 0)) i) * centerSix t x y j)
    (fun j => (errSix_valid R hx hy hY i j).mul ((t j).valid_cut x y) hx hy))).sub
    ((t i).valid_cut x y)
theorem Valid.weighted_bound (h : U.Valid x y u) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (w : ℕ) :
    |u| * ((w : ℝ)/unit) ≤ (ceilp (U.norm * w) unit : ℝ)/unit := by
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ unit_pos.le
  apply (mul_le_mul_of_nonneg_right (h.abs_le hx hy) (Nat.cast_nonneg w)).trans
  rw [div_mul_eq_mul_div, div_le_iff₀ unit_pos, mul_comm _ (unit : ℝ)]
  exact_mod_cast ceilp_bound (U.norm * w) unit_pos_nat
theorem sumWeight_bound (R : Fin 6 → Fin 6 → ℤ) (a : Fin 6 → ℕ)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hY : ∀ i j, (A i j).Valid x y (Y (fun k => if k=j then 1 else 0) i))
    (i : Fin 6) :
    (∑ j : Fin 6, |(if i=j then (1:ℝ) else 0) -
      realPre R (Y (fun k => if k=j then 1 else 0)) i| * ((a j : ℝ)/unit)) ≤
      (sumWeight R A a i : ℝ) / unit := by
  rw [sumWeight, totalSix_eq, Nat.cast_sum]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  refine sum_le_sum fun j _ => ?_
  simpa only [div_eq_mul_inv] using (errSix_valid R hx hy hY i j).weighted_bound hx hy (a j)
theorem linear_spec (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hY : ∀ i j, (A i j).Valid x y (Y (fun k => if k=j then 1 else 0) i))
    (hb : ∀ i, (b i).Valid x y (g i))
    (ht : linearTest R A b t a = true) :
    Function.Bijective Y ∧ ∃ z, Y z = g ∧ ∀ i, ((t i).cut.enlarge (a i)).Valid x y (z i) := by
  have hn (i : Fin 6) : (resSix R A b t i).norm + sumWeight R A a i < a i :=
    of_decide_eq_true (selectSix_spec ht i)
  have ha (i : Fin 6) : (0 : ℝ) < (a i : ℝ)/unit := by
    have hi : 0 < a i := lt_of_le_of_lt (Nat.zero_le _) (hn i)
    exact div_pos (by exact_mod_cast hi) unit_pos
  have hq (i : Fin 6) : |realPre R (g - Y (centerSix t x y)) i| +
      (∑ j : Fin 6, |(if i=j then (1:ℝ) else 0) -
        realPre R (Y (fun k => if k=j then 1 else 0)) i| * ((a j : ℝ)/unit)) <
      (a i : ℝ)/unit := by
    apply (add_le_add ((resSix_valid R t hx hy hY hb i).abs_le hx hy)
      (sumWeight_bound R a hx hy hY i)).trans_lt
    rw [← add_div, div_lt_div_iff_of_pos_right unit_pos]
    exact_mod_cast hn i
  obtain ⟨hbij, z, hz, he⟩ :=
    linear_root Y (realPre R) g (centerSix t x y) (fun i => (a i : ℝ)/unit) ha hq
  exact ⟨hbij, z, hz, fun i => valid_near (t i) (he i)⟩
end MOtie.Jet
end

-- TieQ
section
namespace MOtie
abbrev IntBlock := Fin 6 → Fin 6 → ℤ
abbrev NatBlock := Fin 6 → Fin 6 → ℕ
def sum6 {α : Type} [Add α] (f : Fin 6 → α) : α :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5
def rotate (R c : IntBlock) (i j : Fin 6) : ℤ :=
  sum6 fun k => R i k * sum6 (fun l => c k l * R j l)
def radRotate (R : IntBlock) (e : NatBlock) (i j : Fin 6) : ℕ :=
  sum6 fun k => (R i k).natAbs * sum6 (fun l => e k l * (R j l).natAbs)
def diagRow (R c cx cy : IntBlock) (e : NatBlock) (i : Fin 6) : Prop :=
  sum6 (fun j => (rotate R c i j).natAbs + (rotate R cx i j).natAbs +
    (rotate R cy i j).natAbs + radRotate R e i j) < (2 * rotate R c i i).toNat
instance (R c cx cy : IntBlock) (e : NatBlock) (i : Fin 6) :
    Decidable (diagRow R c cx cy e i) := by unfold diagRow; infer_instance
def diagCheck (R c cx cy : IntBlock) (e : NatBlock) : Prop :=
  diagRow R c cx cy e 0 ∧ diagRow R c cx cy e 1 ∧ diagRow R c cx cy e 2 ∧
  diagRow R c cx cy e 3 ∧ diagRow R c cx cy e 4 ∧ diagRow R c cx cy e 5
instance (R c cx cy : IntBlock) (e : NatBlock) : Decidable (diagCheck R c cx cy e) := by
  unfold diagCheck
  infer_instance
end MOtie
noncomputable section
namespace MOtie
open Finset MOthree.Mark
def transform (R A : Block) (i j : Fin 6) : ℝ :=
  ∑ k, R i k * ∑ l, A k l * R j l
def back (R : Block) : Line 6 →ₗ[ℝ] Line 6 where
  toFun x k := ∑ i, R i k * x i
  map_add' x y := by funext i; simp [mul_add,sum_add_distrib]
  map_smul' a x := by
    funext k
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
theorem transform_symm (R A : Block) (hs : ∀ i j, A i j = A j i) (i j : Fin 6) :
    transform R A i j = transform R A j i := by
  simp only [transform,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [hs k l]
  ring
theorem transform_apply (R A : Block) (x : Line 6) :
    (∑ i, ∑ j, transform R A i j * x i * x j) =
      ∑ k, ∑ l, A k l * back R x k * back R x l := by
  have row (i : Fin 6) : (∑ j, transform R A i j * x i * x j) =
      ∑ k, ∑ l, A k l * (R i k * x i) * back R x l := by
    simp only [transform,back,LinearMap.coe_mk,AddHom.coe_mk,mul_sum,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun j _ => by ring
  simp only [row]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  change _ = A k l * (∑ i, R i k * x i) * back R x l
  rw [mul_sum,sum_mul]
theorem strict_quadratic (T : Block) (hs : ∀ i j, T i j = T j i)
    (hd : ∀ i, (∑ j, |T i j|) < 2 * T i i) (x : Line 6) (hx : x ≠ 0) :
    0 < ∑ i, ∑ j, T i j * x i * x j := by
  let p (i j : Fin 6) :=
    (if i = j then 2*T i i * x i^2 else 0) - |T i j| * x i^2
  have r (i : Fin 6) : ∑ j, p i j = (2*T i i - ∑ j, |T i j|) * x i^2 := by
    simp [p,sum_sub_distrib,← sum_mul,sub_mul]
  have h1 : 0 < ∑ i, ∑ j, p i j := by
    simp only [r]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    change x i ≠ 0 at hi
    exact sum_pos' (fun j _ => mul_nonneg (sub_nonneg.mpr (hd j).le) (sq_nonneg _))
      ⟨i,mem_univ _,mul_pos (sub_pos.mpr (hd i)) (sq_pos_of_ne_zero hi)⟩
  have row (i j : Fin 6) : p i j + p j i ≤ 2 * (T i j * x i * x j) := by
    by_cases h : i = j
    · subst j
      simp only [p,↓reduceIte]
      linarith only [mul_le_mul_of_nonneg_right (le_abs_self (T i i)) (sq_nonneg (x i))]
    · simp only [p,if_neg h,if_neg (Ne.symm h),hs j i]
      rcases le_total 0 (T i j) with hT|hT
      · rw [abs_of_nonneg hT]
        linarith only [mul_nonneg hT (sq_nonneg (x i + x j))]
      · rw [abs_of_nonpos hT]
        linarith only [mul_nonneg (neg_nonneg.mpr hT) (sq_nonneg (x i - x j))]
  have h2 : (∑ i, ∑ j, (p i j + p j i)) ≤ ∑ i, ∑ j, 2 * (T i j * x i * x j) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => row i j
  simp only [sum_add_distrib,← mul_sum] at h2
  rw [sum_comm (f:=fun i j => p j i)] at h2
  linarith only [h1,h2]
theorem transform_positive (R A : Block) (hs : ∀ i j, A i j = A j i)
    (hd : ∀ i, (∑ j, |transform R A i j|) < 2 * transform R A i i) : Positive A := by
  have hpos (x : Line 6) (hx : x ≠ 0) :=
    strict_quadratic (transform R A) (transform_symm R A hs) hd x hx
  have hker (x : Line 6) (h0 : back R x = 0) : x = 0 := by
    by_contra hx
    have h := hpos x hx
    rw [transform_apply,h0] at h
    simp at h
  have hinj : Function.Injective (back R) := by
    intro x y h
    exact sub_eq_zero.mp (hker (x-y) (by rw [map_sub,h,sub_self]))
  intro x
  obtain ⟨z,rfl⟩ := (LinearMap.injective_iff_surjective.mp hinj) x
  rw [← transform_apply]
  by_cases hz : z = 0
  · simp [hz]
  exact (hpos z hz).le
end MOtie
end
noncomputable section
namespace MOtie
open Finset MOthree.Mark
theorem sum6_eq {α : Type} [AddCommMonoid α] (f : Fin 6 → α) : sum6 f = ∑ i, f i := by
  simp [sum6,Fin.sum_univ_succ,add_assoc]
def asReal (R : IntBlock) : Block := fun i j => R i j
private theorem rotate_cast (R c : IntBlock) (i j : Fin 6) :
    (rotate R c i j : ℝ) = transform (asReal R) (asReal c) i j := by
  simp only [rotate,sum6_eq,transform,asReal,Int.cast_sum,Int.cast_mul]
private theorem cast_abs (a : ℤ) : (a.natAbs : ℝ) = |(a : ℝ)| := by
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
private theorem radRotate_cast (R : IntBlock) (e : NatBlock) (i j : Fin 6) :
    (radRotate R e i j : ℝ) =
      ∑ k, |asReal R i k| * ∑ l, (e k l : ℝ) * |asReal R j l| := by
  simp only [radRotate,sum6_eq,Nat.cast_sum,Nat.cast_mul,cast_abs,asReal]
private theorem rotate_estimate (R : IntBlock) {U : Block} {e : NatBlock}
    (hu : ∀ i j, |U i j| ≤ (e i j : ℝ)) (i j : Fin 6) :
    |transform (asReal R) U i j| ≤ (radRotate R e i j : ℝ) := by
  rw [radRotate_cast]
  unfold transform
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hu k l) (abs_nonneg _)
private theorem rotate_main (R c cx cy : IntBlock) {U : Block} {e : NatBlock} {x y : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hu : ∀ i j, |U i j - ((c i j : ℝ) + cx i j * x + cy i j * y)| ≤ (e i j : ℝ))
    (i j : Fin 6) :
    |transform (asReal R) U i j - (rotate R c i j : ℝ)| ≤
      |(rotate R cx i j : ℝ)| + |(rotate R cy i j : ℝ)| + radRotate R e i j := by
  rw [rotate_cast,rotate_cast,rotate_cast]
  let E : Block := fun k l => U k l - ((c k l : ℝ) + cx k l * x + cy k l * y)
  have eq : transform (asReal R) U i j - transform (asReal R) (asReal c) i j =
      transform (asReal R) (asReal cx) i j * x + transform (asReal R) (asReal cy) i j * y +
      transform (asReal R) E i j := by
    simp only [transform,asReal,E,Finset.mul_sum,Finset.sum_mul,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    ring
  rw [eq]
  refine (abs_add_le _ _).trans (add_le_add ?_ (rotate_estimate R (U:=E) hu i j))
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hx)
    (mul_le_of_le_one_right (abs_nonneg _) hy)
private theorem diag_row_real {R c cx cy : IntBlock} {e : NatBlock}
    (hd : diagCheck R c cx cy e) (i : Fin 6) :
    (∑ j, (|(rotate R c i j : ℝ)| +
      (|(rotate R cx i j : ℝ)| + |(rotate R cy i j : ℝ)| + radRotate R e i j))) <
      2 * (rotate R c i i : ℝ) := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hd
  have h : diagRow R c cx cy e i := by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  unfold diagRow at h
  rw [sum6_eq,Int.lt_toNat] at h
  have hr := (Int.cast_lt (R:=ℝ)).mpr h
  rw [Int.cast_natCast] at hr
  simpa only [Int.cast_mul,Int.cast_ofNat,Nat.cast_sum,Nat.cast_add,
    cast_abs,add_assoc] using hr
theorem strict_row {a b e : Line 6} {i : Fin 6}
    (hb : ∀ j, |a j - b j| ≤ e j) (hd : (∑ j, (|b j| + e j)) < 2 * b i) :
    (∑ j, |a j|) < 2 * a i := by
  have hsingle := single_le_sum (f:=fun j => |b j| + e j)
    (fun j _ => add_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hb j))) (mem_univ i)
  have hl := (abs_le.mp (hb i)).1
  have ha : 0 ≤ a i := by linarith only [hl,hd,hsingle,le_abs_self (b i)]
  have bound : (∑ j, (|a j| - if j=i then 2*a i else 0)) ≤
      ∑ j, (|b j| + e j - if j=i then 2*b i else 0) := by
    refine sum_le_sum fun j _ => ?_
    by_cases h : j = i
    · subst j
      rw [if_pos rfl,if_pos rfl,abs_of_nonneg ha]
      linarith only [hl,le_abs_self (b i)]
    · simp only [if_neg h,sub_zero]
      calc
        |a j| = |b j + (a j - b j)| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl (hb j))
  simp only [sum_sub_distrib,sum_ite_eq',mem_univ,↓reduceIte] at bound
  linarith only [bound,hd]
theorem diag_positive {A : Block} {R c cx cy : IntBlock} {e : NatBlock} {x y : ℝ}
    (hs : ∀ i j, A i j = A j i) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hb : ∀ i j, |A i j * 2^44 - ((c i j : ℝ) + cx i j * x + cy i j * y)| ≤ (e i j : ℝ))
    (hd : diagCheck R c cx cy e) : Positive A := by
  let U : Block := fun i j => A i j * 2^44
  have h : Positive U := by
    apply transform_positive (asReal R) U (fun i j => by unfold U; rw [hs i j])
    intro i
    exact strict_row (i:=i) (rotate_main R c cx cy (U:=U) hx hy hb i) (diag_row_real hd i)
  intro x
  have hmul : (∑ i, ∑ j, U i j * x i * x j) = (∑ i, ∑ j, A i j * x i * x j) * 2^44 := by
    simp only [U,sum_mul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  exact nonneg_of_mul_nonneg_left (hmul ▸ h x) (by positivity : (0:ℝ) < 2^44)
end MOtie
end
noncomputable section
namespace MOtie
open MOthree.Mark
theorem trimmed_symm (up : Bool) (r : ℕ) (w : Line 40) (i j : Fin 6) :
    trimmed up r w i j = trimmed up r w j i := by
  unfold trimmed
  have heq : (i.val < first up r ∨ j.val < first up r ∨ shape r ≤ i.val ∨ shape r ≤ j.val) ↔
      (j.val < first up r ∨ i.val < first up r ∨ shape r ≤ j.val ∨ shape r ≤ i.val) := by tauto
  by_cases h : i.val < first up r ∨ j.val < first up r ∨ shape r ≤ i.val ∨ shape r ≤ j.val
  · rw [if_pos h,if_pos (heq.mp h)]
    by_cases hij : i = j
    · subst j; rfl
    · rw [if_neg hij,if_neg (Ne.symm hij)]
  · rw [if_neg h,if_neg (mt heq.mpr h),stamp_symm]
end MOtie
end
namespace MOtie
open MOthree.Mark
def trimJet (up : Bool) (r : ℕ) (w : Fin 40 → Jet) (i j : Fin 6) : Jet :=
  if i.val < first up r ∨ j.val < first up r ∨ shape r ≤ i.val ∨ shape r ≤ j.val then
    (if i = j then Jet.num 1 else Jet.num 0)
  else
    let c := classIndex r (min i.val j.val) (max i.val j.val)
    if g : c < 40 then w ⟨c,g⟩ else Jet.num 0
def trimTest (up : Bool) (r : ℕ) (w : Fin 40 → Jet) (R : IntBlock) : Prop :=
  diagCheck R (fun i j => (trimJet up r w i j).coeff 0)
    (fun i j => (trimJet up r w i j).coeff 1)
    (fun i j => (trimJet up r w i j).coeff 2)
    (fun i j => (trimJet up r w i j).affineError)
instance (up : Bool) (r : ℕ) (w : Fin 40 → Jet) (R : IntBlock) :
    Decidable (trimTest up r w R) := by unfold trimTest; infer_instance
theorem trim_positive {up : Bool} {r : ℕ} {w : Fin 40 → Jet} {R : IntBlock}
    {x y : ℝ} {a : Line 40} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hw : ∀ k, (w k).Valid x y (a k)) (hd : trimTest up r w R) :
    Positive (trimmed up r a) := by
  have H (i j : Fin 6) : (trimJet up r w i j).Valid x y (trimmed up r a i j) := by
    have h0 : (Jet.num 0).Valid x y 0 := by simpa using Jet.valid_num 0 x y
    have h1 : (Jet.num 1).Valid x y 1 := by simpa using Jet.valid_num 1 x y
    unfold trimJet trimmed stamp
    dsimp only
    split
    · split
      · exact h1
      · exact h0
    · split
      · exact hw _
      · exact h0
  unfold trimTest at hd
  exact diag_positive (trimmed_symm _ _ _) hx hy (fun i j => (H i j).affine hx hy) hd
end MOtie
namespace MOtie
open MOthree.Mark
def diagBundle (up : Bool) (R : ℕ → IntBlock) (W : Fin 40 → Jet) (d : ℕ) : Prop :=
  trimTest up 0 (fun i => (W i).cut.enlarge d) (R 0) ∧
  trimTest up 1 (fun i => (W i).cut.enlarge d) (R 1) ∧
  trimTest up 2 (fun i => (W i).cut.enlarge d) (R 2) ∧
  trimTest up 3 (fun i => (W i).cut.enlarge d) (R 3) ∧
  trimTest up 4 (fun i => (W i).cut.enlarge d) (R 4)
instance (up : Bool) (R : ℕ → IntBlock) (W : Fin 40 → Jet) (d : ℕ) :
    Decidable (diagBundle up R W d) := by unfold diagBundle; infer_instance
theorem diagBundle_spec {up : Bool} {R : ℕ → IntBlock} {W : Fin 40 → Jet} {d : ℕ}
    {x y : ℝ} {w' : Line 40} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (ht : diagBundle up R W d) (hw : ∀ j, |w' j - (W j).value x y| ≤ (d:ℝ)/Jet.unit) :
    ∀ r < 5, Positive (trimmed up r w') := by
  have hv (j : Fin 40) : ((W j).cut.enlarge d).Valid x y (w' j) := by
    apply (Jet.valid_cut (W j) x y).enlarge
    rw [abs_mul,abs_of_pos Jet.unit_pos,mul_comm]
    exact (le_div_iff₀ Jet.unit_pos).mp (hw j)
  obtain ⟨h0,h1,h2,h3,h4⟩ := ht
  intro r hr
  have q : trimTest up r (fun i => (W i).cut.enlarge d) (R r) := by
    interval_cases r
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  exact trim_positive hx hy hv q
end MOtie
namespace MOtie
def readSigned (shift z : ℕ) : ℤ :=
  if z % 2 = 0 then (↑((z / 2) <<< shift) : ℤ) else -(↑(((z+1)/2) <<< shift) : ℤ)
def readGroup (shift b : ℕ) : ℕ → ℕ → List ℤ → List ℤ
  | 0, _, rest => rest
  | d+1, w, rest => readSigned shift (w % (2^b)) :: readGroup shift b d (w >>> b) rest
def readGroups (shift t : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℤ
  | 0, _, _, _ => []
  | n+1, d, h, w =>
    let b := h % (2^t)
    readGroup shift b d w (readGroups shift t n (d+1) (h >>> t) (w >>> (d*b)))
def unpackRow (shift bits : ℕ) : Jet :=
  let t := 5 + bits%2
  Jet.fastMake (readGroups shift t 7 1 (bits >>> 1) (bits >>> (1+7*t))) 0
end MOtie
namespace MOtie
def spinOffset (up : Bool) : ℕ → ℕ
  | 0 => 0
  | 1 => if up then 3 else 1
  | 2 => if up then 9 else 4
  | 3 => if up then 24 else 14
  | _ => if up then 39 else 29
def unpackSpin (up : Bool) (bits r : ℕ) : IntBlock := fun i j =>
  let f := first up r
  if i.val < f ∨ j.val < f ∨ shape r ≤ i.val ∨ shape r ≤ j.val then
    if i = j then 1 else 0
  else if i.val < j.val then 0
  else
    let u := i.val - f
    let k := spinOffset up r + u*(u+1)/2 + (j.val-f)
    let b := bits%64
    readSigned 0 ((bits >>> (6+b*k)) % (2^b))
def slotsBelow (m : ℕ) : ℕ :=
  let a := m - ((m >>> 1) &&& 0x555555555)
  let b := (a &&& 0x333333333) + ((a >>> 2) &&& 0x333333333)
  let c := (b + (b >>> 4)) &&& 0x0f0f0f0f0f
  ((c * 0x0101010101) >>> 32) % 256
def unpackMatrix (shift bits : ℕ) : IntBlock := fun i j =>
  let n := 6*i.val+j.val
  if (bits >>> (6+n))%2 = 0 then 0
  else
    let k := slotsBelow ((bits >>> 6) % (2^n))
    let b := bits%64
    readSigned shift ((bits >>> (42+b*k)) % (2^b))
end MOtie
namespace MOtie.Fixed.Eval
open Jet JetStat Finset
variable {P H U V X Y : Jet} {p h B C x y u v : ℝ}
def total {α : Type} (s : List α) (g : α → Jet) := s.foldr (fun t R => (g t).add R) (num 0)
lemma foldControl {α β : Type} (s : List α) (g : α → β) (f : α → ℝ)
    (h : β → β → β) (z : β) (rel : β → ℝ → Prop) (hz : rel z 0)
    (ht : ∀ a b i j, rel a i → rel b j → rel (h a b) (i+j)) (hc : ∀ t, rel (g t) (f t)) :
    rel (s.foldr (fun i w => h (g i) w) z) (s.map f).sum := by
  induction s with
  | nil => exact hz
  | cons a s ih =>
    simp only [List.foldr_cons,List.map_cons,List.sum_cons]
    exact ht _ _ _ _ (hc a) ih
lemma total_valid {α : Type} (s : List α) {g : α → Jet} {f : α → ℝ}
    (hc : ∀ t, (g t).Valid x y (f t)) : (total s g).Valid x y (s.map f).sum :=
  foldControl s g f Jet.add (num 0) (fun a i => a.Valid x y i) (valid_zero _ _)
    (fun _ _ _ _ hi hj => hi.add hj) hc
def powJ (H : Jet) (d : ℕ) : Jet :=
  if d = 4 then (H.mul H).mul (H.mul H) else Nat.rec (num 1) (fun _ T => T.mul H) d
lemma powJ_valid (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hh : H.Valid x y h) (d : ℕ) :
    (powJ H d).Valid x y (h^d) := by
  unfold powJ
  split
  · subst d
    rw [show h^4=(h^2)^2 by ring]
    exact (hh.sq hx hy).sq hx hy
  · clear * - hx hy hh
    induction d with
    | zero => rw [pow_zero]; exact valid_one _ _
    | succ n ih => rw [pow_succ]; exact ih.mul hh hx hy
def coordJ (U V : Jet) (i : ℕ) : Jet := if i=0 then num 1 else if i=1 then U else V
lemma coordJ_valid (hb : U.Valid x y B) (hc : V.Valid x y C) (i : ℕ) :
    (coordJ U V i).Valid x y (coordinate B C i) := by
  unfold coordJ coordinate
  split
  · exact valid_one _ _
  · split
    · exact hb
    · exact hc
def yProj (s r : ℕ) (H U V : Jet) (i : Fin 6) : Jet :=
  total (orbit s r i.val) fun q =>
    (((powJ H q.2.2.1).scale q.2.2.2).mul (coordJ U V q.1)).mul (coordJ U V q.2.1)
def jProj (s : ℕ) (H U V : Jet) (k : Fin 3) (i : Fin 6) : Jet :=
  total (orbit s 2 i.val) fun q =>
    let a := (powJ H q.2.2.1).scale q.2.2.2
    (if q.1=k.val then a.mul (coordJ U V q.2.1) else num 0).add
      (if q.2.1=k.val then a.mul (coordJ U V q.1) else num 0)
lemma yProj_valid (e : At P H U V x y p h B C) (s r : ℕ) (i : Fin 6) :
    (yProj s r H U V i).Valid x y (markY s r h B C i) := by
  apply total_valid
  intro q
  rw [mul_comm (q.2.2.2:ℝ)]
  exact ((((powJ_valid e.hx e.hy e.hh _).scale _).mul
    (coordJ_valid e.hb e.hc _) e.hx e.hy).mul (coordJ_valid e.hb e.hc _) e.hx e.hy)
lemma jProj_valid (e : At P H U V x y p h B C) (s : ℕ) (k : Fin 3) (i : Fin 6) :
    (jProj s H U V k i).Valid x y (markJ s 2 h B C k i) := by
  apply total_valid
  intro q
  rw [mul_comm (q.2.2.2:ℝ),mul_add]
  have hv := (powJ_valid e.hx e.hy e.hh q.2.2.1).scale q.2.2.2
  apply Valid.add
  · split
    · exact hv.mul (coordJ_valid e.hb e.hc _) e.hx e.hy
    · rw [mul_zero]; exact valid_zero _ _
  · split
    · exact hv.mul (coordJ_valid e.hb e.hc _) e.hx e.hy
    · rw [mul_zero]; exact valid_zero _ _
def mixJ (X Y : Jet) (f : ℕ → ℕ → ℤ) : Jet :=
  let g a b := rat (f a b) 8192
  let atX a := (((num 1).sub Y).mul (g a 0)).add (Y.mul (g a 1))
  (((num 1).sub X).mul (atX 0)).add (X.mul (atX 1))
lemma mixJ_valid (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hu : X.Valid x y u) (hv : Y.Valid x y v)
    (f : ℕ → ℕ → ℤ) : (mixJ X Y f).Valid x y (mix u v f) := by
  have he (a b : ℕ) : (rat (f a b) 8192).Valid x y ((f a b:ℝ)/8192) := by
    simpa only [Nat.cast_ofNat] using valid_rat (f a b) hx hy (d:=8192) (by decide)
  have h0 := valid_one x y
  exact ((h0.sub hu).mul ((((h0.sub hv).mul (he 0 0) hx hy).add
    (hv.mul (he 0 1) hx hy))) hx hy).add (hu.mul
      (((h0.sub hv).mul (he 1 0) hx hy).add (hv.mul (he 1 1) hx hy)) hx hy)
def closeTest (up : Bool) (X Y H U V : Jet) : Bool :=
  (List.range 4).all fun r =>
    let Z := yProj 3 r H U V
    let gap := totalSix fun i =>
      ((Z i).sub (mixJ X Y (fun a b => yCorner up a b r i.val))).norm
    decide (gap*200 ≤ (if up then 26 else 11)*Jet.unit) &&
    decide (0 < (Z 0).margin) &&
    (up || r==3 || decide (0 < (Z 1).margin))
theorem closeTest_spec {up : Bool} (e : At P H U V x y p h B C)
    (hu : X.Valid x y u) (hv : Y.Valid x y v) (ht : closeTest up X Y H U V = true) :
    Close up u v h B C ∧ (∀ r < 4, markY 3 r h B C 0 ≠ 0) ∧
      (up = false → ∀ r < 3, markY 3 r h B C 1 ≠ 0) := by
  simp only [closeTest,List.all_eq_true,List.mem_range,Bool.and_eq_true,
    decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at ht
  refine ⟨?_,?_,?_⟩
  · intro r hr
    let W (i : Fin 6) := (yProj 3 r H U V i).sub
      (mixJ X Y (fun a b => yCorner up a b r i.val))
    have hw (i : Fin 6) : (W i).Valid x y
        (markY 3 r h B C i - hat up u v r i) :=
      (yProj_valid e 3 r i).sub (mixJ_valid e.hx e.hy hu hv _)
    have h1 : totalSix (fun i => (W i).norm)*200 ≤ (if up then 26 else 11)*Jet.unit :=
      (ht r hr).1.1
    rw [totalSix_eq] at h1
    apply le_trans (sum_le_sum (fun i _ => (hw i).abs_le e.hx e.hy))
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum]
    simp only [← div_eq_mul_inv]
    cases up <;> simp only [Bool.false_eq_true,if_true,if_false] at h1 ⊢ <;>
      rw [div_le_div_iff₀ Jet.unit_pos (by norm_num)] <;> exact_mod_cast h1
  · intro r hr; exact (yProj_valid e 3 r 0).nonzero e.hx e.hy (ht r hr).1.2
  · rintro rfl r hr
    apply (yProj_valid e 3 r 1).nonzero e.hx e.hy
    exact ((ht r (by omega)).2).resolve_left (by simp;omega)
end MOtie.Fixed.Eval
namespace MOtie.Fixed.Eval
open Jet JetStat Finset
variable {P H U V X Y : Jet} {p h B C x y u v : ℝ}
noncomputable def systemLin (γ : ℝ) (z : Line 6) (J : Fin 3 → Line 6) :
    Line 6 →ₗ[ℝ] Line 6 where
  toFun := twoSystem γ z J
  map_add' a b := by
    ext i
    simp only [twoSystem, twoLinear, Pi.add_apply]
    split
    · simp [mul_add,sum_add_distrib]
    · split
      · simp [mul_add,sum_add_distrib]
      · split
        · ring
        · rfl
  map_smul' c v := by
    ext i
    simp only [twoSystem,twoLinear,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split
    · simp only [Finset.mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    · split
      · rw [Finset.mul_sum]
        apply sum_congr rfl
        intro j _
        ring
      · split
        · ring
        · rfl
def sysJ (G : Jet) (Z : Fin 6 → Jet) (D : Fin 3 → Fin 6 → Jet) (i j : Fin 6) : Jet :=
  if g : i.val < 3 then (D ⟨i.val,g⟩ j).mul G else
  if i.val = 3 then Z j else
  if i.val = 4 then (num (if 2=j then 1 else 0)).sub (num (if 3=j then 1 else 0))
  else num (if 1=j then 1 else 0)
lemma sysJ_valid {G : Jet} {Z : Fin 6 → Jet} {D : Fin 3 → Fin 6 → Jet}
    {γ : ℝ} {z : Line 6} {J : Fin 3 → Line 6} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hg : G.Valid x y (2*γ)) (hz : ∀ i, (Z i).Valid x y (z i))
    (hd : ∀ k i, (D k i).Valid x y (J k i)) (i j : Fin 6) :
    (sysJ G Z D i j).Valid x y (systemLin γ z J (fun k => if k=j then 1 else 0) i) := by
  change (sysJ G Z D i j).Valid x y (twoSystem γ z J (fun k => if k=j then 1 else 0) i)
  have hn (k : Fin 6) : (num (if k=j then 1 else 0)).Valid x y (if k=j then 1 else 0) := by
    split
    · exact valid_one _ _
    · exact valid_zero _ _
  unfold sysJ twoSystem
  split
  · simp only [twoLinear,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true]
    rw [mul_comm]
    exact (hd _ _).mul hg hx hy
  · split
    · simpa [mul_ite] using hz j
    · split
      · exact (hn 2).sub (hn 3)
      · exact hn 1
def gammaE (H : Jet) := ((num 1).sub H).scale 4
def gammaT (H : Jet) := (((num 1).sub H).scale 12).mul ((num 1).sub (H.scale 2))
lemma gammaE_valid (e : At P H U V x y p h B C) :
    (gammaE H).Valid x y (2*gamma 2 2 h) := by
  rw [show 2*gamma 2 2 h = 4*(1-h) by
    norm_num [gamma,prod_range_succ,Nat.descFactorial];ring]
  exact ((valid_one x y).sub e.hh).quad
lemma gammaT_valid (e : At P H U V x y p h B C) :
    (gammaT H).Valid x y (2*gamma 3 2 h) := by
  rw [show 2*gamma 3 2 h = ((1-h)*(12:ℤ))*(1-2*h) by
    norm_num [gamma,prod_range_succ,Nat.descFactorial];ring]
  exact (((valid_one x y).sub e.hh).scale 12).mul ((valid_one x y).sub e.hh.twice) e.hx e.hy
def matrixE (H U V : Jet) := sysJ (gammaE H) (yProj 3 2 H U V) (jProj 2 H (num 0) (num 0))
def matrixT (H U V : Jet) := sysJ (gammaT H) (yProj 2 2 H (num 0) (num 0)) (jProj 3 H U V)
noncomputable def linE (h B C : ℝ) :=
  systemLin (gamma 2 2 h) (markY 3 2 h B C) (markJ 2 2 h 0 0)
noncomputable def linT (h B C : ℝ) :=
  systemLin (gamma 3 2 h) (markY 2 2 h 0 0) (markJ 3 2 h B C)
lemma zeroAt (e : At P H U V x y p h B C) : At P H (num 0) (num 0) x y p h 0 0 :=
  ⟨e.hx,e.hy,e.hp,e.hh,valid_zero _ _,valid_zero _ _⟩
lemma matrixE_valid (e : At P H U V x y p h B C) (i j : Fin 6) :
    (matrixE H U V i j).Valid x y (linE h B C (fun k => if k=j then 1 else 0) i) :=
  sysJ_valid e.hx e.hy (gammaE_valid e) (yProj_valid e 3 2)
    (jProj_valid (zeroAt e) 2) i j
lemma matrixT_valid (e : At P H U V x y p h B C) (i j : Fin 6) :
    (matrixT H U V i j).Valid x y (linT h B C (fun k => if k=j then 1 else 0) i) :=
  sysJ_valid e.hx e.hy (gammaT_valid e) (yProj_valid (zeroAt e) 2 2)
    (jProj_valid e 3) i j
def rhsE (P H : Jet) (i : Fin 6) : Jet :=
  if i.val < 3 then
    if i.val = 0 then num 4 else if i.val = 1 then (P.add H).scale 8 else
      ((P.add H).scale 4).mul (P.add (H.scale 2))
  else if i.val = 5 then rat (-7) 20 else num 0
def rhsT (P H U V : Jet) (i : Fin 6) : Jet :=
  if i.val < 3 then gJ P H U V i.val else if i.val = 5 then rat 1 2 else num 0
lemma rhsE_valid (e : At P H U V x y p h B C) (i : Fin 6) :
    (rhsE P H i).Valid x y (edgeRight p h i) := by
  simp only [rhsE,edgeRight,edgeM]
  split
  · split
    · simpa using valid_num 4 x y
    · split
      · rw [mul_comm]
        simpa using (e.hp.add e.hh).scale 8
      · exact (e.hp.add e.hh).quad.mul (e.hp.add e.hh.twice) e.hx e.hy
  · split
    · simpa using valid_rat (-7) e.hx e.hy (d:=20) (by decide)
    · exact valid_zero _ _
lemma rhsT_valid (e : At P H U V x y p h B C) (i : Fin 6) :
    (rhsT P H U V i).Valid x y (triRight p h B C i) := by
  unfold rhsT triRight
  by_cases hi : i.val < 3
  · rw [if_pos hi,dif_pos hi]
    exact e.gJ _
  · rw [if_neg hi,dif_neg hi]
    split
    · simpa using valid_rat 1 e.hx e.hy (d:=2) (by decide)
    · exact valid_zero _ _
end MOtie.Fixed.Eval
namespace MOtie.Fixed.Eval
open Jet JetStat Finset
variable {P H U V X Y : Jet} {p h B C x y u v : ℝ}
structure Six where
  R : Fin 6 → Fin 6 → ℤ
  T : Fin 6 → Jet
  a : Fin 6 → ℕ
  z : ℤ
def Six.value (D : Six) (i : Fin 6) : Jet := (D.T i).cut.enlarge (D.a i)
def Six.den (D : Six) (s : ℕ) (H U V : Jet) : Jet :=
  sumSix fun i => (yProj s 2 H U V i).mul (D.value i)
def Six.testE (D : Six) (P H U V : Jet) :=
  linearTest D.R (matrixE H U V) (rhsE P H) D.T D.a && (D.den 2 H (num 0) (num 0)).pos
def Six.testT (D : Six) (P H U V : Jet) :=
  linearTest D.R (matrixT H U V) (rhsT P H U V) D.T D.a && (D.den 3 H U V).pos
lemma Six.den_valid {D : Six} {v : Line 6} (e : At P H U V x y p h B C) (s : ℕ)
    (hv : ∀ i, (D.value i).Valid x y (v i)) :
    (D.den s H U V).Valid x y (denominator s h B C v) := by
  exact sumSix_valid (fun i => (yProj_valid e s 2 i).mul (hv i) e.hx e.hy)
lemma Six.edge_spec {D : Six} (e : At P H U V x y p h B C)
    (ht : D.testE P H U V = true) :
    Function.Surjective (edgeSys h B C) ∧
    ∃ v, edgeSys h B C v = edgeRight p h ∧ 0 < denominator 2 h 0 0 v ∧
        ∀ i, (D.value i).Valid x y (v i) := by
  obtain ⟨ht,hp⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨hs,v,he,hv⟩ := linear_spec e.hx e.hy (matrixE_valid e) (rhsE_valid e) ht
  exact ⟨hs.2,v,he,(Six.den_valid (D:=D) (zeroAt e) 2 hv).positive e.hx e.hy hp,hv⟩
lemma Six.triangle_spec {D : Six} (e : At P H U V x y p h B C)
    (ht : D.testT P H U V = true) :
    Function.Surjective (triSys h B C) ∧
    ∃ v, triSys h B C v = triRight p h B C ∧ 0 < denominator 3 h B C v ∧
        ∀ i, (D.value i).Valid x y (v i) := by
  obtain ⟨ht,hp⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨hs,v,he,hv⟩ := linear_spec e.hx e.hy (matrixT_valid e) (rhsT_valid e) ht
  exact ⟨hs.2,v,he,(Six.den_valid (D:=D) e 3 hv).positive e.hx e.hy hp,hv⟩
def position : ℕ → Fin 6 × Fin 6
  | 16 => (0,0)
  | 17 => (0,1)
  | 18 => (0,2)
  | 19 => (0,4)
  | 20 => (0,5)
  | 21 => (1,1)
  | 22 => (1,2)
  | 23 => (1,4)
  | 24 => (1,5)
  | 25 => (2,2)
  | 26 => (2,3)
  | 27 => (2,4)
  | 28 => (2,5)
  | 29 => (4,4)
  | 30 => (4,5)
  | _ => (5,5)
lemma locate (Q : Line 40) (j : Fin 40) (hj : 16 ≤ j.val ∧ j.val < 32) :
    stamp Q 2 (position j.val).1 (position j.val).2 = Q j := by
  rcases j with ⟨j,hj'⟩
  change 16 ≤ j ∧ j < 32 at hj
  obtain ⟨lo,hi⟩ := hj
  interval_cases j <;> rfl
def Six.shift (D : Six) (s : ℕ) (H U V G : Jet) (j : Fin 40) : Jet :=
  if 16 ≤ j.val ∧ j.val < 32 then
    let k := position j.val
    (((D.value k.1).mul (D.value k.2)).mul ((D.den s H U V).inv D.z)).mul G
  else num 0
lemma Six.shift_valid {D : Six} (s : ℕ) {v : Line 6} {Q : Line 40} {G : Jet} {g : ℝ}
    (e : At P H U V x y p h B C) (hv : ∀ i, (D.value i).Valid x y (v i))
    (hp : (D.den s H U V).pos = true) (hg : G.Valid x y g) (ho : orderTwo Q)
    (hq : ∀ i j, stamp Q 2 i j = v i*v j/denominator s h B C v) (j : Fin 40) :
    (D.shift s H U V G j).Valid x y ((g • Q) j) := by
  rw [Pi.smul_apply,smul_eq_mul,mul_comm]
  unfold Six.shift
  split
  next h =>
    rw [← locate Q j h,hq]
    exact (((hv _).mul (hv _) e.hx e.hy).div (den_valid e s hv) D.z e.hx e.hy
      (margin_of_pos hp)).mul hg e.hx e.hy
  next h =>
    rw [ho j (by omega),zero_mul]
    exact valid_zero _ _
lemma joint_spec {E T : Six} {R : Jet} {L : ℝ} (a : At P H U V x y p h B C)
    (hr : R.Valid x y L) (hy : ∀ r < 3, markY 3 r h B C 1 ≠ 0)
    (he : E.testE P H U V = true) (ht : T.testT P H U V = true)
    (left : (R.sub (num 1)).pos ≠ true →
      ∀ Z : Line 40, (∀ j, (T.shift 3 H U V ((num 1).sub R) j).Valid x y (Z j)) →
        Residual false p h B C 1 Z)
    (right : ((num 1).sub R).pos ≠ true →
      ∀ Z : Line 40, (∀ j, (E.shift 2 H (num 0) (num 0) (R.sub (num 1)) j).Valid x y (Z j)) →
        Residual false p h B C L Z) :
    Joint p h B C L := by
  obtain ⟨se,e,eqE,peq,ev⟩ := Six.edge_spec a he
  obtain ⟨st,t,eqT,ptq,tv⟩ := Six.triangle_spec a ht
  refine ⟨hy,se,st,e,t,eqE,eqT,peq,ptq,?_⟩
  rintro Q ⟨qo,qv⟩
  by_cases hL : 1 ≤ L
  · rw [max_eq_right hL, abs_of_nonneg (sub_nonneg.mpr hL)]
    refine right ?_ _ ?_
    · exact fun h => (not_lt.mpr hL)
        (sub_pos.mp (((valid_one _ _).sub hr).positive a.hx a.hy h))
    · exact Six.shift_valid (D:=E) 2 (zeroAt a) ev (Bool.and_eq_true_iff.mp he).2
        (hr.sub (valid_one _ _)) qo (fun i j => (qv i j).trans (if_pos hL))
  · have hl := (lt_of_not_ge hL).le
    rw [max_eq_left hl, abs_of_nonpos (sub_nonpos.mpr hl),neg_sub]
    refine left ?_ _ ?_
    · exact fun h => (not_lt.mpr hl)
        (sub_pos.mp ((hr.sub (valid_one _ _)).positive a.hx a.hy h))
    · exact Six.shift_valid (D:=T) 3 a tv (Bool.and_eq_true_iff.mp ht).2
        ((valid_one _ _).sub hr) qo (fun i j => (qv i j).trans (if_neg hL))
end MOtie.Fixed.Eval
namespace MOtie.Fixed.Eval
open Jet JetStat Finset MOthree.Mark
variable {P H U V X Y R : Jet} {p h B C x y u v L : ℝ}
def denominatorJ (H : Jet) (i : ℕ) := (num 1).sub (H.scale i)
def qCheck (H : Jet) := (List.range 6).all fun i => decide (0 < (denominatorJ H i).margin)
def qStep (P H : Jet) (z : ℕ → ℤ) : ℕ → Jet
  | 0 => num 1
  | i+1 => ((qStep P H z i).mul (P.sub (H.scale i))).mul ((denominatorJ H i).inv (z i))
def qJ (P H : Jet) (z : ℕ → ℤ) (i : ℕ) := qStep P H z (i-2)
lemma natScale (hh : H.Valid x y h) (i : ℕ) : (H.scale i).Valid x y (i*h) := by
  rw [mul_comm]
  simpa using hh.scale i
lemma qJ_valid {z : ℕ → ℤ} (e : At P H U V x y p h B C) (hq : qCheck H = true)
    (i : ℕ) (hi : i ≤ 8) : (qJ P H z i).Valid x y (qLaw p h i) := by
  simp only [qCheck,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hq
  unfold qJ qLaw
  have h0 : i-2 ≤ 6 := by omega
  generalize i-2 = d at *
  induction d with
  | zero => rw [qStep,prod_range_zero]; exact valid_one _ _
  | succ j ih =>
    rw [qStep,prod_range_succ,← mul_div_assoc]
    exact ((ih (by omega)).mul (e.hp.sub (natScale e.hh j)) e.hx e.hy).div
      ((valid_one _ _).sub (natScale e.hh j)) (z j) e.hx e.hy (hq j (by omega))
def targetJ (P H R : Jet) (z : ℕ → ℤ) (a : Config) : Jet :=
  let (u,i,j,k,l,m,n) := a
  let q := qJ P H z
  (R.mul ((((q i).mul (q j)).add ((q k).mul (q l))).add ((q m).mul (q n)))).sub
    ((q u).scale 3)
lemma config_bound (i : Fin 23) :
    let (u,j,k,l,m,n,s) := counts i.val
    u ≤ 8 ∧ j ≤ 8 ∧ k ≤ 8 ∧ l ≤ 8 ∧ m ≤ 8 ∧ n ≤ 8 ∧ s ≤ 8 := by
  fin_cases i <;> decide
lemma targetJ_valid {z : ℕ → ℤ} (e : At P H U V x y p h B C)
    (hr : R.Valid x y L) (hq : qCheck H = true) (i : Fin 23) :
    (targetJ P H R z (counts i.val)).Valid x y (target p h L i) := by
  have hb := config_bound i
  unfold target
  generalize counts i.val = t at *
  obtain ⟨u,j,k,l,m,n,s⟩ := t
  obtain ⟨hu,hj,hk,hl,hm,hn,hs⟩ := hb
  have q := qJ_valid (z:=z) e hq
  exact (hr.mul ((((q j hj).mul (q k hk) e.hx e.hy).add
    ((q l hl).mul (q m hm) e.hx e.hy)).add
    ((q n hn).mul (q s hs) e.hx e.hy)) e.hx e.hy).sub (q u hu).thrice
def gramJ (H : Jet) (W Z : Fin 40 → Jet) (i : Fin 23) : Jet :=
  total (rows i.val) fun a =>
    let j : Fin 40 := ⟨a.1%40,Nat.mod_lt _ (by decide)⟩
    ((powJ H (a.1/40)).scale a.2).mul ((W j).cut.add (Z j))
noncomputable def center (W : Fin 40 → Jet) (x y : ℝ) : Fin 40 → ℝ :=
  fun j => (W j).value x y
lemma gramJ_valid {Z : Fin 40 → Jet} {v : Fin 40 → ℝ} (e : At P H U V x y p h B C)
    (W : Fin 40 → Jet) (hz : ∀ j, (Z j).Valid x y (v j)) (i : Fin 23) :
    (gramJ H W Z i).Valid x y (gramMap h (center W x y + v) i) := by
  rw [gramMap_eval]
  apply total_valid
  intro a
  unfold exponent
  rw [← mul_assoc,mul_comm (a.2:ℝ)]
  exact ((powJ_valid e.hx e.hy e.hh _).scale _).mul
    ((valid_cut _ x y).add (hz _)) e.hx e.hy
def slotJ (W : Fin 40 → Jet) (l : FaceSel) (k : Fin 6) : Jet :=
  if hk : rawSlot l k.val < 40 then (W ⟨_,hk⟩).cut else num 0
lemma slotJ_valid (W : Fin 40 → Jet) (x y : ℝ) (l : FaceSel) (k : Fin 6) :
    (slotJ W l k).Valid x y (stamp (center W x y) l.1 l.2 k) := by
  change (slotJ W l k).Valid x y
    (if hk : rawSlot l k.val < 40 then center W x y ⟨_,hk⟩ else 0)
  unfold slotJ
  split
  · exact valid_cut _ _ _
  · exact valid_zero _ _
def channelJ (s : ℕ) (H U V : Jet) (l : FaceSel) (W : Fin 40 → Jet) : Jet :=
  sumSix fun i => (slotJ W l i).mul (yProj s l.1 H U V i)
lemma channelJ_valid (e : At P H U V x y p h B C)
    (s : ℕ) (l : FaceSel) (W : Fin 40 → Jet) :
    (channelJ s H U V l W).Valid x y (channel s h B C l (center W x y)) := by
  change (channelJ s H U V l W).Valid x y (act (center W x y) l.1 (markY s l.1 h B C) l.2)
  exact sumSix_valid (fun i => (slotJ_valid W x y l i).mul (yProj_valid e s l.1 i) e.hx e.hy)
end MOtie.Fixed.Eval
namespace MOtie.Fixed.Eval
open Jet JetStat Finset
variable {P H U V X Y R : Jet} {p h B C x y u v L : ℝ}
def nullJ (up : Bool) (H U V : Jet) (W : Fin 40 → Jet) (i : ℕ) : Jet :=
  if up then channelJ 3 H U V (labelT i) W
  else if i < 12 then channelJ 2 H (num 0) (num 0) (labelT i) W
  else channelJ 3 H U V (labelJoint (i-12)) W
lemma dualJ_valid (e : At P H U V x y p h B C) (W : Fin 40 → Jet) (i : Fin 23) :
    (nullJ false H U V W i.val).Valid x y (jointNull h B C (center W x y) i) := by
  simp only [jointNull,nullJ,LinearMap.coe_mk,AddHom.coe_mk,Bool.false_eq_true,if_false]
  split
  · exact channelJ_valid (zeroAt e) 2 _ W
  · exact channelJ_valid e 3 _ W
lemma singleJ_valid (e : At P H U V x y p h B C) (W : Fin 40 → Jet) (i : Fin 14) :
    (nullJ true H U V W i.val).Valid x y (triangleNull h B C (center W x y) i) := by
  simp only [nullJ,if_true,triangleNull,LinearMap.coe_mk,AddHom.coe_mk]
  exact channelJ_valid e 3 (labelT i.val) W
structure Candidate where
  W : Fin 40 → Jet
  d : ℕ
  R : ℕ → IntBlock
def gramTest (P H R : Jet) (z : ℕ → ℤ) (Z : Fin 40 → Jet) (D : Candidate) : Bool :=
  (List.finRange 23).all fun i =>
    decide (((gramJ H D.W Z i).sub (targetJ P H R z (counts i.val))).norm ≤ D.d)
def nullTest (up : Bool) (H U V : Jet) (D : Candidate) : Bool :=
  (List.range (if up then 14 else 23)).all fun i =>
    decide ((nullJ up H U V D.W i).norm ≤ D.d)
def widen (up : Bool) (d : ℕ) : ℕ := ((if up then 15 else 40)*d+1)/2
def candidateTest (up : Bool) (P H U V R : Jet) (z : ℕ → ℤ) (Z : Fin 40 → Jet)
    (D : Candidate) : Bool :=
  gramTest P H R z Z D && nullTest up H U V D && decide (diagBundle up D.R D.W (widen up D.d))
lemma norm_le {A : Jet} {s : ℝ} {d : ℕ} (hA : A.Valid x y s)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hd : A.norm ≤ d) :
    |s| ≤ (d:ℝ)/Jet.unit :=
  (hA.abs_le hx hy).trans (div_le_div_of_nonneg_right (by exact_mod_cast hd) Jet.unit_pos.le)
lemma widen_le (up : Bool) (d : ℕ) :
    beta up * ((d : ℝ)/Jet.unit) ≤ (widen up d:ℝ)/Jet.unit := by
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ Jet.unit_pos.le
  have hu : (if up then 15 else 40)*d ≤ 2*widen up d := by unfold widen; omega
  cases up
  · norm_num [beta] at *
    have h' : (40:ℝ)*d ≤ 2*widen false d := by exact_mod_cast hu
    linarith
  · norm_num [beta] at *
    have h' : (15:ℝ)*d ≤ 2*widen true d := by exact_mod_cast hu
    linarith
theorem candidate_spec {up : Bool} {D : Candidate} {z : ℕ → ℤ}
    {Z : Fin 40 → Jet} {v : Line 40} (e : At P H U V x y p h B C)
    (hr : R.Valid x y L) (hz : ∀ i, (Z i).Valid x y (v i))
    (hq : qCheck H = true) (ht : candidateTest up P H U V R z Z D = true) :
    Residual up p h B C L v := by
  simp only [candidateTest,Bool.and_eq_true,decide_eq_true_eq,gramTest,
    nullTest,List.all_eq_true,List.mem_finRange,List.mem_range,true_implies] at ht
  refine ⟨center D.W x y,D.d / (Jet.unit:ℝ), div_nonneg (Nat.cast_nonneg _) Jet.unit_pos.le,?_,?_,?_⟩
  · intro i
    exact norm_le ((gramJ_valid e D.W hz i).sub (targetJ_valid (z:=z) e hr hq i))
      e.hx e.hy (ht.1.1 i)
  · cases up
    · exact fun i => norm_le (dualJ_valid e D.W i) e.hx e.hy (ht.1.2 i.val i.isLt)
    · exact fun i => norm_le (singleJ_valid e D.W i) e.hx e.hy (ht.1.2 i.val i.isLt)
  · intro w hw
    exact diagBundle_spec e.hx e.hy ht.2 (fun j => (hw j).trans (widen_le up D.d))
end MOtie.Fixed.Eval
namespace MOtie
abbrev Cell := ℤ × ℤ × ℕ
def coversAt (cells : List Cell) : ℕ → ℤ → ℤ → ℕ → Bool
  | 0, i, j, r => decide ((i,j,r) ∈ cells)
  | depth+1, i, j, r =>
    let s := r/2
    decide ((i,j,r) ∈ cells) || (decide (r%2 = 0) &&
      coversAt cells depth (i-s) (j-s) s &&
      coversAt cells depth (i-s) (j+s) s &&
      coversAt cells depth (i+s) (j-s) s &&
      coversAt cells depth (i+s) (j+s) s)
def covers (cells : List Cell) : Bool :=
  coversAt cells 43 (Jet.unit/2 : ℕ) (Jet.unit/2 : ℕ) (Jet.unit/2)
private theorem split_box {x : ℝ} {i : ℤ} {r : ℕ} (hr : r%2 = 0)
    (hx : |x - i| ≤ (r : ℝ)) :
    |x - ((i - ↑(r/2) : ℤ) : ℝ)| ≤ ((r/2 : ℕ) : ℝ) ∨
    |x - ((i + ↑(r/2) : ℤ) : ℝ)| ≤ ((r/2 : ℕ) : ℝ) := by
  have he : (r : ℝ) = ((r/2 : ℕ) : ℝ) + ((r/2 : ℕ) : ℝ) := by
    exact_mod_cast (show r = r/2 + r/2 by omega)
  rw [abs_le] at hx
  rw [Int.cast_sub,Int.cast_add,Int.cast_natCast]
  rcases le_total x (i : ℝ) with h|h
  · left; rw [abs_le]; constructor <;> linarith
  · right; rw [abs_le]; constructor <;> linarith
private theorem cover_hit {cells : List Cell} {x y : ℝ} (d : ℕ) (i j : ℤ) (r : ℕ)
    (hc : coversAt cells d i j r = true) (hr : 0 < r)
    (hx : |x - i| ≤ (r : ℝ)) (hy : |y - j| ≤ (r : ℝ)) :
    ∃ c ∈ cells, 0 < c.2.2 ∧ |x - c.1| ≤ (c.2.2 : ℝ) ∧ |y - c.2.1| ≤ (c.2.2 : ℝ) := by
  induction d generalizing i j r with
  | zero =>
    exact ⟨(i,j,r),of_decide_eq_true hc,hr,hx,hy⟩
  | succ d ih =>
    simp only [coversAt,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases hc with hm|⟨⟨⟨⟨he,h00⟩,h01⟩,h10⟩,h11⟩
    · exact ⟨(i,j,r),hm,hr,hx,hy⟩
    have hs : 0 < r/2 := by omega
    rcases split_box he hx with a|a <;> rcases split_box he hy with b|b
    · exact ih _ _ _ h00 hs a b
    · exact ih _ _ _ h01 hs a b
    · exact ih _ _ _ h10 hs a b
    · exact ih _ _ _ h11 hs a b
private theorem full_box (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(Jet.unit : ℝ)*x - (↑(↑(Jet.unit/2 : ℕ) : ℤ) : ℝ)| ≤ (↑(Jet.unit/2 : ℕ) : ℝ) := by
  rw [Int.cast_natCast,abs_le]
  obtain ⟨a,b⟩ := hx
  norm_num [Jet.unit]
  constructor <;> linarith
private theorem param_box {x : ℝ} {i : ℤ} {r : ℕ} (hr : 0 < r)
    (hx : |(Jet.unit : ℝ)*x - i| ≤ (r : ℝ)) :
    ∃ a : ℝ, |a| ≤ 1 ∧ x = ((i : ℝ) + r*a)/Jet.unit := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  refine ⟨(Jet.unit*x - i) / r,?_,?_⟩
  · rw [abs_div,abs_of_pos hr',div_le_one hr']
    exact hx
  · rw [mul_div_cancel₀ _ hr'.ne',eq_div_iff (by norm_num [Jet.unit] : (Jet.unit:ℝ) ≠ 0)]
    ring
theorem cover_range {cells : List Cell} (hc : covers cells = true) (x y : ℝ)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    ∃ c ∈ cells, ∃ a b : ℝ, |a| ≤ 1 ∧ |b| ≤ 1 ∧
      x = ((c.1 : ℝ) + c.2.2*a)/Jet.unit ∧ y = ((c.2.1 : ℝ) + c.2.2*b)/Jet.unit := by
  unfold covers at hc
  obtain ⟨c,hm,hr,hx',hy'⟩ :=
    cover_hit _ _ _ _ hc (by decide) (full_box x hx) (full_box y hy)
  obtain ⟨a,ha,he⟩ := param_box hr hx'
  obtain ⟨b,hb,hf⟩ := param_box hr hy'
  exact ⟨c,hm,a,b,ha,hb,he,hf⟩
end MOtie
namespace MOtie.Fixed.Eval
open Jet JetStat Finset
variable {P H U V X Y R : Jet} {p h B C x y u v L : ℝ}
def hInput (up : Bool) (Y : Jet) : Jet :=
  if up then Y.divNat 12 else Y.mul (rat 56 1000)
def pInput (up : Bool) (X H : Jet) : Jet :=
  if up then (((rat 126 1000).sub (H.divNat 4)).mul ((num 1).sub X)).add (X.divNat 6)
  else ((rat 106 1000).add (X.divNat 50)).sub (H.divNat 4)
lemma hInput_valid (up : Bool) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hv : Y.Valid x y v) :
    (hInput up Y).Valid x y (cap up v) := by
  cases up
  · have he : (rat 56 1000).Valid x y (7/125) := by
      have hw := valid_rat 56 hx hy (d:=1000) (by decide)
      norm_num at hw ⊢
      exact hw
    simpa only [hInput,cap,Bool.false_eq_true,if_false] using hv.mul he hx hy
  · simpa [cap,hInput] using hv.divNat hx hy (d:=12) (by decide)
lemma pInput_valid (up : Bool) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hu : X.Valid x y u) (hh : H.Valid x y (cap up v)) :
    (pInput up X H).Valid x y (tiling up u v) := by
  have hs := hh.divNat hx hy (d:=4) (by decide)
  cases up
  · have hz := valid_rat 106 hx hy (d:=1000) (by decide)
    simpa [pInput,tiling] using (hz.add (hu.divNat hx hy (d:=50) (by decide))).sub hs
  · have hz := valid_rat 126 hx hy (d:=1000) (by decide)
    simpa [pInput,tiling] using
      ((hz.sub hs).mul ((valid_one _ _).sub hu) hx hy).add (hu.divNat hx hy (d:=6) (by decide))
inductive Evidence where
  | direct (D : Candidate)
  | joint (E T : Six) (left right : Candidate)
def verifyEvidence (up : Bool) (P H U V R : Jet) (z : ℕ → ℤ) (data : Evidence) : Bool :=
  match data with
  | .direct D => up && candidateTest true P H U V R z (fun _ => num 0) D
  | .joint E T left right =>
    (!up) && E.testE P H U V && T.testT P H U V &&
      ((R.sub (num 1)).pos ||
        candidateTest false P H U V (num 1) z (T.shift 3 H U V ((num 1).sub R)) left) &&
      (((num 1).sub R).pos ||
        candidateTest false P H U V R z (E.shift 2 H (num 0) (num 0) (R.sub (num 1))) right)
lemma verifyEvidence_spec {up : Bool} {z : ℕ → ℤ} {data : Evidence}
    (e : At P H U V x y p h B C)
    (hr : R.Valid x y L) (hq : qCheck H = true)
    (h1 : up = false → ∀ r < 3, markY 3 r h B C 1 ≠ 0)
    (ht : verifyEvidence up P H U V R z data = true) :
    if up then Residual true p h B C L 0 else Joint p h B C L := by
  cases data with
  | direct D =>
    obtain ⟨rfl,hd⟩ := Bool.and_eq_true_iff.mp ht
    exact candidate_spec e hr (v:=0) (fun _ => valid_zero _ _) hq hd
  | joint E T left right =>
    simp only [verifyEvidence,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at ht
    obtain ⟨⟨⟨⟨hup,he⟩,ht⟩,hl⟩,hr'⟩ := ht
    subst up
    refine joint_spec e hr (h1 rfl) he ht ?_ ?_
    · intro hs Z hz
      exact candidate_spec e (valid_one _ _) hz hq (hl.resolve_left hs)
    · intro hs Z hz
      exact candidate_spec e hr hz hq (hr'.resolve_left hs)
structure Seed where
  b0 : Jet
  c0 : Jet
  ma : ℤ
  mb : ℤ
  mc : ℤ
  md : ℤ
  zm : ℤ
  zq : ℕ → ℤ
def regularTest (up : Bool) (X Y P H U V : Jet) (s : Seed) (a : Evidence) : Bool :=
  (P.add H).pos && (P.add (H.scale 2)).pos && (insideJ H U V).pos &&
  (mJ P H U V).pos && closeTest up X Y H U V && qCheck H &&
  verifyEvidence up P H U V (ratioJ P H U V s.zm) s.zq a
def Rich (up : Bool) (u v p h : ℝ) : Prop :=
  ∃ B C L : ℝ, 0 < triMoment p h 1 B C 2 ∧
    L = triMoment p h 1 B C 4 / (triMoment p h 1 B C 2)^2 ∧
    0 < 1+2*h*B+2*h^2*C ∧ L • triangleM p h B C - triangleT p h B C = 0 ∧
    (∀ r < 4, markY 3 r h B C 0 ≠ 0) ∧ Close up u v h B C ∧
    (if up then Residual true p h B C L 0 else Joint p h B C L)
lemma Rich.localize {up : Bool} (hr : Rich up u v p h) : Local up u v p h := by
  obtain ⟨B,C,L,hm,hL,_,h⟩ := hr
  exact ⟨B,C,L,Or.inr ⟨B,C,hm,hL⟩,h⟩
lemma regular_spec {up : Bool} {s : Seed} {a : Evidence}
    (e : At P H U V x y p h B C) (hu : X.Valid x y u) (hv : Y.Valid x y v)
    (hf : Stat.f₁ p h B C = 0) (hg : Stat.f₂ p h B C = 0)
    (ht : regularTest up X Y P H U V s a = true) :
    Rich up u v p h := by
  simp only [regularTest,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨⟨h1,h2⟩,hi⟩,hm⟩,hclose⟩,hq⟩,hw⟩ := ht
  have h1' := ((e.hp.add e.hh).positive e.hx e.hy h1).ne'
  have h2' := ((e.hp.add e.hh.twice).positive e.hx e.hy h2).ne'
  have he := e.mJ.positive e.hx e.hy hm
  have hr := e.ratio s.zm hm
  obtain ⟨hc,h0,ha⟩ := closeTest_spec e hu hv hclose
  refine ⟨B,C,_,?_,?_,e.inside hi,Stat.gradient_zero p h B C he hf hg,h0,hc,
    verifyEvidence_spec e hr hq ha hw⟩
  · rwa [← Stat.m_eq p h B C h1' h2']
  · rw [← Stat.m_eq p h B C h1' h2',← Stat.t_eq p h B C h1' h2']
def checked {α : Type} (o : Option α) (f : α → Bool) : Bool :=
  match o with
  | none => false
  | some a => f a
lemma checked_spec {α : Type} {o : Option α} {f : α → Bool} (ht : checked o f = true) :
    ∃ a, o = some a ∧ f a = true := by
  cases o with
  | none => contradiction
  | some a => exact ⟨a,rfl,ht⟩
def pointCore (up : Bool) (X Y P H : Jet) (s : Seed) (a : Evidence) : Bool :=
  checked (critical P H s.b0 s.c0 s.ma s.mb s.mc s.md)
    (fun t => regularTest up X Y P H t.1 t.2 s a)
def pointTest (up : Bool) (X Y : Jet) (s : Seed) (a : Evidence) : Bool :=
  pointCore up X Y (pInput up X (hInput up Y)) (hInput up Y) s a
lemma point_core {up : Bool} {s : Seed} {a : Evidence}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hu : X.Valid x y u) (hv : Y.Valid x y v)
    (hp : P.Valid x y p) (hh : H.Valid x y h)
    (ht : pointCore up X Y P H s a = true) :
    Rich up u v p h := by
  obtain ⟨t,hr,hw⟩ := checked_spec ht
  obtain ⟨B,C,hb,hc,hf,hg⟩ := critical_spec (U:=t.1) (V:=t.2) hx hy hp hh hr
  exact regular_spec ⟨hx,hy,hp,hh,hb,hc⟩ hu hv hf hg hw
lemma point_spec {up : Bool} {s : Seed} {a : Evidence}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hu : X.Valid x y u) (hv : Y.Valid x y v)
    (ht : pointTest up X Y s a = true) :
    Rich up u v (tiling up u v) (cap up v) := by
  have hh := hInput_valid up hx hy hv
  have hp := pInput_valid up hx hy hu hh
  exact point_core hx hy hu hv hp hh (s:=s) (a:=a) ht
def cellTest (up : Bool) (c : Cell) (s : Seed) (a : Evidence) : Bool :=
  pointTest up (varX c.1 c.2.2) (varY c.2.1 c.2.2) s a
def Solved (up : Bool) (c : Cell) : Prop :=
  ∃ (s : Seed) (a : Evidence), cellTest up c s a = true
def Region (up : Bool) : Prop :=
  ∀ u v : ℝ, u ∈ Set.Icc (0:ℝ) 1 → v ∈ Set.Icc (0:ℝ) 1 →
    Rich up u v (tiling up u v) (cap up v)
theorem cells_to_region {up : Bool} {cells : List Cell} (hc : covers cells = true)
    (hs : ∀ c ∈ cells, Solved up c) : Region up := by
  intro u v hu hv
  obtain ⟨c,hc',x,y,hx,hy,hu',hv'⟩ := cover_range hc u v hu hv
  obtain ⟨s,a,ht⟩ := hs c hc'
  have hX : (varX c.1 c.2.2).Valid x y u := by
    rw [hu']
    simpa only [Int.cast_natCast] using valid_varX c.1 c.2.2 x y
  have hY : (varY c.2.1 c.2.2).Valid x y v := by
    rw [hv']
    simpa only [Int.cast_natCast] using valid_varY c.2.1 c.2.2 x y
  exact point_spec hx hy hX hY ht
theorem Region.square {up : Bool} (hc : Region up) : Square up :=
  fun u v hu hv => (hc u v hu hv).localize
end MOtie.Fixed.Eval
end

-- TieLowCells
section
namespace MOtie
def wideGroup (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, w => w % (2^b) + (wideGroup b n (w >>> b) <<< 128)
def wideRows (t : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | n+1, d, h, w =>
    let b := h % (2^t)
    let c := if b = 0 then 0 else wideGroup b d w
    c + (wideRows t n (d+1) (h >>> t) (w >>> (d*b)) <<< 896)
def trialWord (shift bits : ℕ) : Jet :=
  let t := 5 + bits%2
  let w := wideRows t 7 1 (bits >>> 1) (bits >>> (1+7*t))
  let v := (w >>> 1) &&& Packed.inputMask
  let flags := w &&& (Packed.inputMask / (2^61-1))
  let n := v &&& (flags * (2^61-1))
  Jet.word ((v - n) <<< shift) ((n + flags) <<< shift) 0
end MOtie
namespace MOtie.Fixed.Eval
def trial (s b c bits : ℕ) : Seed :=
  let word i := (bits >>> (27*(i:ℕ)))%2^27
  let M i := readSigned 19 (word i)
  ⟨trialWord s b,trialWord s c,M 0,M 1,M 2,M 3,readSigned 22 (word 4),fun i => readSigned 22 (word (i+5))⟩
def sixlit (r : ℕ) (t a : List ℕ) (z : ℤ) : Six :=
  ⟨unpackMatrix 31 r,fun j => trialWord 18 (t[j.val]?.getD 0),fun j => a[j.val]?.getD 0,z⟩
def cand (up : Bool) (s : ℕ) (t : List ℕ) (d b : ℕ) : Candidate :=
  ⟨fun i => trialWord s (t[i.val]?.getD 0),d,unpackSpin up b⟩
def unused : Candidate := cand false 0 [] 0 0
private theorem lo0 : Solved false (2199023255552,2199023255552,2199023255552) := ⟨(trial 19 0x30a41f2bc80c3207dcce36a1b3dd7b38f263ac3000896d34 0xbe2242d46cc511cd4e63f61115176323249534000696d34 0x21291e841d7f8082bee4103a2882039bf840000002dd9e218bfffe2d200000ae0000443fff),(.joint (sixlit 0x21b321750004078820c01e401de2070007801e00e87ffc207000d00e88000207000d8000203afbf3ce004f [0x180001a3c000001d13e0000040737f20000564f6,0x2cccccb000000034,0x17d0017032bc00155f354c5169ce3c0000564ee,0x17d0017032bc00155f354c5169ce3c0000564ee,0x422e6630abbc830303019126445a762116000467ce6,0x2113a40124805041dd7c466d049f4b002a1000485d30] [284475,131074,713256,713256,1241963,4834345] 34938082557952) (sixlit 0x1e791d6c033206680a4821802080ae8002000b1ada7ffc38c8109020c01286b6a0000e320424083004a80010002fbfffe020f [0x0,0x4000000000000036,0x1f265bb800bd1155707ba9c92601234ff1152000486d30,0x1f265bb800bd1155707ba9c92601234ff1152000486d30,0x20a04442a2700f0bc181000504d6c1862855e130000698526,0x8b028825211ccc453a1c1903e253c5f02ee2a863000697d70] [1,1,4649875,4649875,2510759,10564559] 13261021904896) (cand false 17 [0x0,0x0,0x0,0x10841aca421104391e0c00004431a,0x520604488e0595b02c14c4400005535e,0x101b789055f1c6086dd11078c19a000465ba0,0x0,0x0,0x0,0x0,0x137fa092328b7c0eaa3a545583f4a4e5e5131b80008974aa,0x23b105fbd3c46331f1329f8d6f753ee5c3370000886caa,0xa062417c642369ff864a297723a71e0006753e4,0x6943dbee40565a88804d2913987f2aaf59660006774ec,0xa4016f6a0ab1c292a40de238047a3c000475be6,0xa0b068092e37c0d4f6c0b38addea0000763e4,0x0,0x0,0x0,0x0,0x0,0x364033a66e0683c39bcc5db8c78159c8937240006974a8,0x24403ce567c15138209c5b6da982e57ef000676c26,0x18c0007b69dc237243e86af855624ccc8fb0008963e6,0xd1005fe95c1024dfe54b53f178a9ac6b888000696c66,0x86124be167171022aeb0f09468250146b104000886cee,0x6a40769e373d0abf3dea4719b2c561bf5ac1000886caa,0x420ef07426978398c85411df70d12000474c26,0x68201882081b42e90a40f2122c13767df0000886464,0x6a8052b6e40fdc1e00faa4c85c46a7e50000875c68,0x730004eaa5308e5100c9fe991197ffbc430008963e2,0x1b20084b45d0103a1f16940fd0bcddd6836800006a6c68,0x504207c880800f7cad6014b2357e0f15fa629e4000896cf0,0xa00661060f0e60d6bdfffcf18eeca518d00067646e,0x2d81edf12b547a433e0c6760df139f65d000676baa,0xc0804ca1c0808f5a08c08c2a1b45b84e4e000686c2a,0x22244331a0807d12e18d0fcab09d71b356800068646a,0xb1000517c1109422d14a07e1aa26f7bf07ce000896c62,0x40040188001840da1700106705f380c893a3c2dd2f85dd6008ca7cec,0x141200083549900815f3530b163f86c92550dcd3000a974aa] 41207654 0x502020481848701c04100c70040410881c1c301028c0401414b81c1c402041481c4a508) unused),by decide +kernel⟩
private theorem lo1 : Solved false (2199023255552,6597069766656,2199023255552) := ⟨(trial 19 0x34e4232ed10df2d3e81ecfa2daa5895f7375ddd000896d34 0x4f0228324f4e1204e0c6d5622a3183ddb35637a000896d34 0x23c112845de760889b3010b393020afb9040000002f89b41b7fffe31b80000e700004dbfff),(.joint (sixlit 0x21da2125001c07c81f005ae058e2160017805602c07ffc216002b02c08000216002b800020b2fbf3ce004f [0x1a0001b60000001dea500000415f71c0000564f6,0x2cccccb000000034,0x19d00182f39000161c0555e35eefd20000564ee,0x19d00182f39000161c0555e35eefd20000564ee,0x421e4e512b4a8361026de826c42727c4b7000467ce6,0x2114e4c1650ef4065edc4dad0497ac89433000485d30] [371526,131074,837404,837404,1383736,5057821] 34445499301888) (sixlit 0x1e6b1b54036206c80a9865805c80b6800600231ac27ffc3ea8121023401406b0a0000faa048408d005080010002fbfffe020f [0x0,0x4000000000000036,0x3a88e993081dcb3a288f852dc0804b3d124be8000686d32,0x3a88e993081dcb3a288f852dc0804b3d124be8000686d32,0x18503a4650c076e18bf0800d319ea924ee9fc310006884e8,0xb0268193718c8973a980f9bbd1dc62a8ca5af4b000697d70] [1,1,4622419,4622419,2715924,9688115] 13654619586560) (cand false 19 [0x0,0x0,0x0,0x10108c06c389ecaa000023a98,0xd10aa580ef9c7fa0360000342dc,0x748c0da490553f431151f4000054b5e,0x0,0x0,0x0,0x0,0x5e1dee3b0c786542b0c674fa9484b4000466426,0x304f5090433922a832055a9e7dcb8000465c26,0x101406450254ab98c1622ff1e000454b60,0x23e6d013622d05b26ea4906ce30a0000256468,0x265e0a4ddc708dfe791af2000054b22,0x28c082c64382ea3e8d24fefa0000553a0,0x0,0x0,0x0,0x0,0x0,0x2803f47c2046600c406218912ab62c0000476424,0x2803a39c0f53c0796939553f0d1000455ba2,0x110006297076c18e85b36e2ff5767000675362,0x1400714600c4eeea90def311c4aa226000485be4,0x282303997705aea6c5f301dd13cd32000465c6a,0x150f6019a17345d598ccd98938f0cd000465c28,0x13c7061440be27c227a0a0c0000543a4,0x2804a0a152cb50f73087c2582b40004653a0,0x216a51027611c11badc5c4b51480002653e4,0x44007e9a1e1897a46622a22ef1f00066535e,0x1400544680834e8c8dded40ab22fe4a000485be4,0x1009290a03af3ee15c9a090b756bd8c2000475c6c,0x101e860c8e162e7117618cf39cf500045542a,0x2822a81357f3a38466ba9e0e7b0d000465b66,0x800bc2020a59f8c83305539e4564000465ba6,0x200b134409a072c45c70408377d772000465c26,0x4000ee830488abf0150c83d4b9e1c000675bd8,0x304002202307002ba03770265cc58687b0ae3a000896c6a,0x16600744188000c5c60dc8ffcd3b64771f000686426] 100904734 0x120c1880420682800804c000208f070e2820a4c28183501c390103a20521c87) unused),by decide +kernel⟩
private theorem lo2 : Solved false (6597069766656,2199023255552,2199023255552) := ⟨(trial 19 0x3544273f4ab297bb1dada27f6d6376731b413000686d34 0x2e24c7deaad1b4b3d5b561d5415e4e32fe5c4000686d34 0x21291e841d7f8082bee4103a2882039bf840000002e1eb218d7ffe2d080000b50000443fff),(.joint (sixlit 0x218821490004072020901e001da2070007801e00e87ffc207000d00e88000207000d8000203afbf3ce004f [0x180001a3c000001d13e0000040737f20000564f6,0x2cccccb000000034,0x17d00169f2bc0015143d4c516eff800000564ee,0x17d00169f2bc0015143d4c516eff800000564ee,0x43065d02bd78387030d92ca448ac73db8000267ce6,0x2113640003c15049d0dc478b03434af84ff000485d30] [284475,131074,569055,569055,1423699,3658578] 34938082557952) (sixlit 0x1e9d1d90032e06600a5821602080ae8002000b199e7ffc366810d02180120667a0000d9a0434086004880010002fbfffe020f [0x0,0x4000000000000036,0x1e269b9858bd4c553c72a9de8402ffaff53e2000486d30,0x1e269b9858bd4c553c72a9de8402ffaff53e2000486d30,0x21a044c5a2900f09b17bd004a4a6f2863b976db2000698526,0x970280030b19cc37316013dbe909c6068cd6b0cd000697d70] [1,1,3750784,3750784,2192079,8354725] 13416953544704) (cand false 19 [0x0,0x0,0x0,0x283860493082876000023298,0x68849270660031d6000000342da,0xe81017e7b093ea92a392c000054b1c,0x0,0x0,0x0,0x0,0x5f0caeee313888a51b114e61365aa90000476426,0xe0cfa624817a55ac79dabdb087220000465c28,0x21285f91010f7d1e636511c50000454b62,0x2213a0016d24004c267f483f6cd97c000266468,0x1d68327432b05be6294362000054b62,0x28c18262340368220c0ecec00000553a0,0x0,0x0,0x0,0x0,0x0,0xa007c1d060178db14ff3bd4392f5040004763e4,0x2801839c2b4ba03d20ea7d3be87000455ba2,0x110012a9b071a01078df4696b5807000675362,0x1400108600809797951da8d3d725242000485be4,0x282ba4217e08070dc145008df1bacc000465c6a,0x14106449e013b6da79b87a0a3901d7000465c28,0xfc804ca3b71d20f3dd3de000053ba2,0x14045030eaa4a4978bfd8b3b8c40004653da,0x683b6f0710000ca9ac5d22cdf0000454be4,0x880053c983a1057464d477339931000675360,0x1401138640412b64931d780ca3a779a000485be4,0x10092306039f366140941e0dd0e916e6000475c6c,0x2d043fb84f1b0042250b2b355000054c2a,0x282098745414558eac3be7bea635000465b66,0x801321821596e0c6475d838dac90000465ba6,0x10044ca2076cdb8d3e6109056f3140004653e6,0x2000862102c84474000476ef39fb4f000675bde,0x102001802e180103416480d243042d05dbc9a000886c68,0x21008604a0028244058c342632eb182f000676424] 91239049 0x481818481048700c08100c68080408801c1c301828a8380c0cb02424482041381c4a208) unused),by decide +kernel⟩
private theorem lo3 : Solved false (6597069766656,6597069766656,2199023255552) := ⟨(trial 19 0x10a4251dc58c336dc28e3223af8d6f637433f43000896d34 0x3e22c2243cc92aabbf636e2f81169cb3411876000696d34 0x23c112845de760889b3010b393020afb9040000002fd74e1b97ffe31980000ee00004d9fff),(.joint (sixlit 0x21ac20f9001807581ed05a605862160018805402c07ffc216002b02c08000216002b800020b2fbf3ce004f [0x1a0001b60000001dea500000415f71c0000564f6,0x2cccccb000000034,0x19d0017c33900015cdcd55e36447600000564ee,0x19d0017c33900015cdcd55e36447600000564ee,0x422055d0ab5f83e70291e9fac44f16b5fb000467ce6,0x2114a480044dcc05d0dc4db503392c817bb000485d30] [371526,131074,1071803,1071803,1902116,5667494] 34445499301888) (sixlit 0x1e901b74035e06c00aa865005c40b700060023197a7ffc3c681270240013065ea0000f1a049c090004c80010002fbfffe020f [0x0,0x4000000000000036,0x3e4f38b071bd43a288e2d2fea00869512b546000486d32,0x3e4f38b071bd43a288e2d2fea00869512b546000486d32,0xc281d2668203b6705d7000517557492d47b1910006884e6,0x1702600f1d15c893313c0b2bc3d90637de994c25000697d70] [1,1,4905069,4905069,2599774,11276490] 13829308153856) (cand false 20 [0x0,0x0,0x0,0x4044705a02d6fe000023256,0xa0b4c0444423d238000023ada,0x22083aa7062ca0daaf7400004431c,0x0,0x0,0x0,0x0,0x12844b2bc42c0ccd619798692f334000465be4,0x2130824293925b4e13b2d14ae7a0002653e6,0xc0f2828d5e54ec7c9718000044320,0x889c04e12485b524a25887ab94000055c26,0x4d70bfdb1c3cd80c9d24000044320,0x14c217040062b086f08cfe000044b60,0x0,0x0,0x0,0x0,0x0,0x4003f40202bc18d7e5540f9f4220004653a2,0x80461652805458ca0b02b5000055362,0x400be90ca91e91763aefbf5b000454b20,0x400090681023428efb2d4319961e0004753a2,0xa09c63610236f78a9c03c79ea7c000455428,0x1043c238c9a2daf33d6ba8d1be70004553e6,0x7d012d0ec5b07c90d3e000043362,0x404c202c2c123432580972c000454b94,0x845520881241772516bdbf8e000254ba2,0x2005b28694b34e8e2640ce2b000454b1e,0x4004a87010790f8c7b502779a83e0004753a2,0x40295080f65ff14d43ec28835c13a00046542a,0x78830d11306212892b9ddd5000044be8,0x829801dac74e3d024c9f759c9000455364,0x9e10066d30ca9a7484efb62000055364,0x3094825442c478a241c73fb0e0000553e4,0x10057830a5e628050ce74f9cd2d00046539e,0x6000860f0800ac619b028b63219818237a000686428,0x9033e5c011d5886e84d3a07d9799000465be2] 136057849 0x10081080420600820404c020208e070e2820a4820081501c390103a00521a87) unused),by decide +kernel⟩
private theorem lo4 : Solved false (2199023255552,10995116277760,2199023255552) := ⟨(trial 19 0x35242532db1033b1f45f7b240ebd984274917a3000896d34 0x53422e3758d05308edc77d635269924fb46c1f2000896d34 0x26c9b284a6b2a08f044a11344d021291e840000003159a21ea3ffe36f000012a0000589fff),(.joint (sixlit 0x220d20e9003408001d40982092e2258028808804a47ffc226004b04a48000226004b8000212afbf3ce004f [0x1a0001c98000001eca20000042523d00000564f6,0x2cccccb000000034,0x1be00196f46c0016e27d5fe153b09a0000564ee,0x1be00196f46c0016e27d5fe153b09a0000564ee,0x620c3651ab0b83a701d51f3a20fbad85f79000467d2a,0x3336a5c1a5df6459607c64bf04a32e143e5000485d30] [285263,131074,510790,510790,1718099,5051920] 33952920240128) (sixlit 0x1e651952039607380ae8aae09240bf800b003d1ac27ffc449813f025c01606b0a000112604fc097005880010002fbfffe020f [0x0,0x4000000000000036,0x3a9885acc2421fa49850fb11f9c8068d924babc000696d32,0x3a9885acc2421fa49850fb11f9c8068d924babc000696d32,0xc3a17236be03ad2c5eac00db67fcb08112fcb50006884aa,0x5c12c08a789e2869d7602bdccdaa332a96afb0f000697d6e] [1,1,4409814,4409814,3147421,9009348] 14081150943232) (cand false 20 [0x0,0x0,0x0,0x20283848606a9ee000023298,0xa8ccd0555c2c1952000023ada,0x228820cb60d6dd22c4090000044b1e,0x0,0x0,0x0,0x0,0x1959ed897037f213493ff258440002553e4,0x217a5427b5a548b5a303b44de80002553e6,0xc4b0c24d3e8b4a6c8e48000044320,0x1e180822300cea49250f2858cc000045c28,0x12dc23fac3251df6868e0000442e0,0x14c21a24f0535107b8ae58000044b60,0x0,0x0,0x0,0x0,0x0,0x2801c04810a5c343f83986d02376c0004753e4,0x18042045b40d5994041255d000055362,0x5006a70d99ae990cba03b2e9000454b20,0xa00330e0455f2ca3c9c3d9dc620000474ba2,0x56625f01669393800664b05f2000055428,0x103b8429116dd5313ee937d04050004553e6,0xb04031c413fe4935264c000053b22,0x100b0a0a93886d1ceeb977a2000454b5c,0xcca4180418774282b920b56000054ba4,0x140188c3787da6e432efeb69000454b1c,0xa00168f0231ce46bcdb2331f426000474ba2,0x2016c8605ea4a417550d01cbb72e82000465c2a,0x74c13d1f2c648f85dfa5be7000044be8,0x20a68857c17383e8d34a73041000455324,0x800a41000cbc63435d38e73ce2000465324,0x10078a90604838af4730323484220004553e6,0x4008902028e9ff07058bc6d70ab00047539a,0xa1000c4190a00ec2211038ec681de79fa80000886428,0x108032c1f0011b7f1151ec781b25b17000675be4] 208760618 0x1008107041c601800404b000208d050a2820a401808148142900c39c0321687) unused),by decide +kernel⟩
private theorem lo5 : Solved false (2199023255552,15393162788864,2199023255552) := ⟨(trial 19 0x1cb2149b73495528e03383c25514da7f0f5b6f05000897534 0x2bc11b1eb1e9850c9f86839e48c11a19d358b8c8000897534 0x2a625504f9a1c0960f0211bd05021a61704000000334d2e223fffe3ce800017b0000653fff),(.joint (sixlit 0x224c20c3005408381b90d600cc6235803a80b606987ffc236006d06988000236006d800021aafbf3ce004f [0x1c0001de0000001fb3e80000434c2e40000564f6,0x2cccccb000000034,0x1df001ac75540017b34d6a51480b980000564ee,0x1df001ac75540017b34d6a51480b980000564ee,0xc4122d25560d079a026a947c41d96abab45000467d2c,0x199c7361134c51178627c8cf304c56fa329f000486530] [334766,131074,788960,788960,2392731,6339800] 33460336984064) (sixlit 0x1e68176a03d207b80b58f200c200c9801000591ae27ffc4a8815f028c01786b8a00012a2057c0a3005e80010002fbfffe020f [0x0,0x4000000000000036,0x2f8c4c5b22214cc0617e10190e53007b29362eb4000697532,0x2f8c4c5b22214cc0617e10190e53007b29362eb4000697532,0x41390418bbe81696b177800a5a09cbc499547bb00088846a,0x2e096015ac3b063cec6015dde0371a815b26f4b000697d6c] [1,1,5511106,5511106,3760874,11500653] 14544478928896) (cand false 21 [0x0,0x0,0x0,0xc2056021762000002a56,0x507900dc51d52dc00002329a,0x264271b842468bd303000003431c,0x0,0x0,0x0,0x0,0x23262a168d7b01ef4f8134be000254ba2,0x3ea8af8f529412cad251c4000044ba4,0x1a5108362988a79518a0000342de,0x7301a5150e557d166a4d4c60000353e6,0x2360d624074f7f3d9a00003429c,0x1901e0b4150c8242752200003435e,0x0,0x0,0x0,0x0,0x0,0x3228130fe837df16315c22000064362,0x50080b240cb2730ea907000044b20,0x100695d12a2972fed7790004242de,0x6a402bb0c4ecd1c751ae6000063b62,0x2a83800027b36b818361a62000044be6,0x881827097d36117af5ec5b5000054ba4,0x1d2043880b872b2a23a000043ae0,0xe802c460560fb6f3982000044b1a,0x36a8733c8cf57096d3d02000044362,0x2022da3d37b56f39c10004142d8,0x1000649057c0370610993304000463362,0x80678818c2c2192e33021fc47ac0004553e8,0x1d0569a28ce5214dd79a30000343a6,0x640819e1fe03300f9f89b3000054b22,0x2b080104683672c60fac520000552e2,0x1400c1e8448d6fae084a9a60000054ba4,0x400d60c08b54f04c8cfa3f25f00046531a,0x408004908830051a0a28134c7f089ee0a92000886426,0x2100af15002b44c162364eff13c29000665ba2] 251659284 0xe08107021c580820404b020208c050a2820a3c08081401428e0c318011d287) unused),by decide +kernel⟩
private theorem lo6 : Solved false (6597069766656,10995116277760,2199023255552) := ⟨(trial 19 0x10e4271fcd8e3455ca5ec524ed8d7bca75565f1000896d34 0x4f0232254b4e53bec4c6c6642b1975cfb52e086000896d34 0x26c9b284a6b2a08f044a11344d021291e8400000031b1241ebbffe36c80001320000587fff),(.joint (sixlit 0x21dc20bb003007901d209740922225802a808804a47ffc226004b04a48000226004b8000212afbf3ce004f [0x1a0001c98000001eca20000042523d00000564f6,0x2cccccb000000034,0x19e0018ff46c001690cd5fe15930200000564ee,0x19e0018ff46c001690cd5fe15930200000564ee,0x621cde9ab1984310219203621038975ff5000457d2a,0x3116654024de044a50dc638303416e0c643000485d30] [285263,131074,738280,738280,2071421,5251068] 33952920240128) (sixlit 0x1e8b1970039207300af8aa2091c0c0000b003b19727ffc42881450268015065ca00010a2051409a005480010002fbfffe020f [0x0,0x4000000000000036,0x1f24554e000fc14a31c0e212127c0a4712541e4000497532,0x1f24554e000fc14a31c0e212127c0a4712541e4000497532,0x6150b9355900d6462de400719cb058246ff6650006884a8,0xb81280d9788628a987400f9d03803347b5e2c31000697d6e] [1,1,4861628,4861628,3069804,9670781] 14276878139392) (cand false 21 [0x0,0x0,0x0,0xa2051a1e568000002a56,0x2836704b90c4e1c000023298,0x9108c600ef3098a4d60000342dc,0x0,0x0,0x0,0x0,0x119f560ce28c8423f60e584620002553a2,0x388c8bfa65a195ad6ba8cd0000054ba4,0x32e334140fcada520e000033ade,0x48b0205230d15af950c47ef80000453e6,0x2ac28c28369b88495400003429e,0x6806b26056f02025f0c00003431e,0x0,0x0,0x0,0x0,0x0,0x892081f3f09f879a713688000064b62,0x50085ad8048590329267000044b20,0x100bb13cf2a252f1ee4b10004342de,0x141c103d58fec29dad0146000064362,0x2e858803edb260011dd8408000044be6,0x8910264b0d9654fbabed9dd000054ba4,0x61021c8584c23697aa000043320,0x1730b67c1e80572de000044306,0x36a8522b87e5e8a691052000044362,0x80548ac815370dc862b30004342dc,0xb040255749ef810dd0b46000063b62,0x6684087a5c15ac7205c7b8a4e0000553e8,0x1c849952dc88e22dd353d0000343a6,0x640438a2c63675d5b7a985000054b22,0x148401f7a8d1510af791d8000054b22,0x1019417a4b8b67ca09c247a4000054ba4,0x200690404828380c0bec596b6500046535c,0x1000310b0c03a50f303dd0d8740cdfca000675be6,0x240aa0f0078cf88b03d6e08cf4d0004653a0] 327292952 0xe04087021c580820404b020208d050a2820a4018081481c3901039b0321507) unused),by decide +kernel⟩
private theorem lo7 : Solved false (6597069766656,15393162788864,2199023255552) := ⟨(trial 19 0x15242b20d6907553d27f69263ab588b0f682f5d000896d34 0x45342382853d094face5765e570a9826736546a4000896d34 0x2a625504f9a1c0960f0211bd05021a6170400000033afde225bffe3cb0000183000064ffff),(.joint (sixlit 0x22172093005007c81b70d4c0cb2235003d80b606987ffc236006d06988000236006d800021aafbf3ce004f [0x1c0001de0000001fb3e80000434c2e40000564f6,0x2cccccb000000034,0x1bf001a4b55400175df56a514db4de0000564ee,0x1bf001a4b55400175df56a514db4de0000564ee,0xc414bd4561908ba0342968941e4caabbdf000457d2c,0x189c532032abe914c513c8a39035f0f9b111000486530] [334766,131074,827645,827645,2406754,6660534] 33460336984064) (sixlit 0x1e8f178603ce07b00b68f0e0c140ca000f0057198a7ffc489816702980168662a0001226059c0a6005a80010002fbfffe020f [0x0,0x4000000000000036,0x2d8c4fd920c12cf4a1ab0e390f1f00b7b936c8c4000697532,0x2d8c4fd920c12cf4a1ab0e390f1f00b7b936c8c4000697532,0x402904099b88169451688009eb79abba711884100088846a,0x6e0940ad0c2f0684c1701f9dfb071a667a534ed000697d6c] [1,1,5355334,5355334,3887329,11763745] 14763874582528) (cand false 22 [0x0,0x0,0x0,0x310ae09bf8000002214,0x81013cc82a64000003258,0xa0a4e844fe339b2e000023ada,0x0,0x0,0x0,0x0,0x8b6c2121c283217cac5f4000044b60,0xc9933c1572c6b7fd5e34000044362,0x44c46322aeaa7addc000033a9c,0x1b0668f0ead2c5d3a981a000024ba4,0x4a1f9606393e20c2000023a9c,0x507a58122f0953f28000023b1c,0x0,0x0,0x0,0x0,0x0,0xa2802ea88ee85a4b93c000053b20,0xc00666027fecd516100003429e,0x40568aa4a2e9725f000023a9c,0x2c804d787129b9e000050b20,0x6c6304aae6e8044f0daa0000343a4,0x2520a545d6c6bf1279157000044362,0x620bd407a4af53d400003329e,0x2100f2705c74617ee0000442d0,0x13919238de28226a302000033b20,0x505c8aa59341bc73000023ad8,0x5a501cd88e5243aa1e0000053320,0x11010271681761f8027e2278000054ba6,0x6214512b9ac87d6c015000033b64,0x1a886c0d626255fdcebb0000442e0,0x5800288f0dae80abd3fa000044ae0,0x50087a278ddd081394ed6000044362,0x96104b55805072cab60f000054ada,0x800120384014204a814968c2136f45a000675be4,0x8046920327f0ae0bcd4d677f000454b5e] 417110931 0x681010681068a804100814a8101408c02c2c502848e8180405003434784069700c72288) unused),by decide +kernel⟩
private theorem lo8 : Solved false (10995116277760,2199023255552,2199023255552) := ⟨(trial 19 0x3344243b4972f39dcd34232b954db773c7787000686d34 0x1e25051aa9921a97253ae27a694871b3a7f7c000686d34 0x21291e841d7f8082bee4103a2882039bf840000002e648218f7ffe2d000000bc0000445fff),(.joint (sixlit 0x42c2424606c020701de01da2070007801e00e87ffc207000d00e88000207000d8000203abbf3ce004f [0x180001a3c000001d13e0000040737f20000564f6,0x2cccccb000000034,0x17d00163b2bc0014c9454c517430c40000564ee,0x17d00163b2bc0014c9454c517430c40000564ee,0x860cb2057e307ee062b29568977686680000267ce8,0x2113240103425040c63c48a50215caf2fe1000485d30] [284475,131074,710145,710145,1597898,4927630] 34938082557952) (sixlit 0x1ebe1dae032a06580a5821402040ae8002000b186e7ffc34281130220011061ba0000d0a044c088004480010002fbfffe020f [0x0,0x4000000000000036,0x1e06db78a8bd84d4b869a9f38404b82ffcfbe000486d30,0x1e06db78a8bd84d4b869a9f38404b82ffcfbe000486d30,0x42c08a9045601e0c42ecc008c8ef9d0c9b48fede000698528,0x9704f07fb95cc4729480f5beeb2461816ca916d000687d70] [1,1,5090364,5090364,2324726,11474331] 13576098021376) (cand false 19 [0x0,0x0,0x0,0x283a6849f89298c000023298,0x6884d2a066a238194c0000342da,0x74080cf4284d1a829f4310000054b5e,0x0,0x0,0x0,0x0,0x27510d376819980fdfb11d4775875a82000676426,0xe07658828a37b861e8896d542a04c6000475c28,0x211816510e99b8a13cbe8556aa000464b62,0x2253220173a6104ba8cf488b2de626000266468,0x5f783a3812c10ce8dd6ae4000054b62,0x28c1827a2f8368858ce6e7b40000553a0,0x0,0x0,0x0,0x0,0x0,0x14003a3a0c333f9929d2192fc391bc000475be4,0xa01706711129008eb067a3e625000455b62,0x220064d3617206787e0c716f8561000674b62,0x1400910640839b35937bf51291aebd2000485be4,0x1101110f258dc69f77c05803cfb1986c000675c6a,0xa2092003221dbc3e0daa81b80fa5a47000675c28,0xfca04f24d71d10c1de194000053ba2,0x50198143b593a2ba1ce655bf7730004653de,0x681109e06187e08a92c5db2fca6000464be4,0x11002a3910bec52cdcf47bdbcc2d000674b60,0x14019406c0861afc91fbdf0b79ad802000485be4,0x100a230403c236f1349af30c9768ad4c000475c6c,0x201e045e482757008231e72debb000454c2a,0xa09300d35b11b673aa077d4ef28b000465ba6,0x80232082225720ca5e6551ad51e2000465ba6,0x10048da606fd028d3d718832715820004653e6,0x8802d9840d3a52482388d5be033893000675be2,0x1000017c261c0100814980da38482c33d635e000886c68,0xa100c584a005621d858c11f21c9a044f000676424] 102802952 0x12081090224700060404e040208f070e3030a50280005c2c592184250725f87) unused),by decide +kernel⟩
private theorem lo9 : Solved false (10995116277760,6597069766656,2199023255552) := ⟨(trial 19 0x3544a43e0ab3cba21da724618557b774e5a3d000686d34 0x2e25855d2b13169c55aae3a3c9520d34c0660000686d34 0x23c112845de760889b3010b393020afb9040000003025a41bb7ffe31880000f600004d9fff),(.joint (sixlit 0x218320d1001806f81eb05a005822160019805402c07ffc216002b02c08000216002b800020b2fbf3ce004f [0x1a0001b60000001dea500000415f71c0000564f6,0x2cccccb000000034,0x17d00175b39000157f8d55e3699eec0000564ee,0x17d00175b39000157f8d55e3699eec0000564ee,0x4224d70ab74845302b1ec0ac479359cfd000267ce6,0x2114a481038ca403451c4dbf020dec7c3c9000485d30] [371526,131074,1056316,1056316,1472625,4657759] 34445499301888) (sixlit 0x1eb11b90035a06b80aa864a05bc0b70006002118427ffc3a4812d02480128610a0000e9204b4092004a80010002fbfffe020f [0x0,0x4000000000000036,0x3e4fb851119dcca1b8ce9320cc0bcb9135758000486d32,0x3e4fb851119dcca1b8ce9320cc0bcb9135758000486d32,0xc181d68e7e03b5785b6800415e3cc931c565ad0006884e6,0x1702582f0512c8b128ac0763c975c641168cd291000697d70] [1,1,3889021,3889021,2513163,9241883] 14006785933312) (cand false 20 [0x0,0x0,0x0,0x4044805be337be000023256,0xa0bcd044a627d494000023ada,0x22083f298631a8f2b6a800004431c,0x0,0x0,0x0,0x0,0x138657bc457c69d9417b5d9c3cac8000465be4,0x217486432b8b61cfa2b8b95856c0002653e6,0x70a2284cf643f2e00b18e000054320,0x11304009ca660b8adf04dec8448e000255c28,0x4d70d9fd1a5a7878ada8000044320,0x14c217c3d05acfc74c9b3a000044b60,0x0,0x0,0x0,0x0,0x0,0x8001010041a30515f6207bd233840004753a4,0xa4018994801387ea0f0cb7000055322,0xa046d21eeb99f8add4fd791000454320,0x4002947011010c8cb8dd3fa1d76e0004753a2,0xa028943e4e1375589bc105f9d692000465428,0x102530c39519be074ddf183dd6250004653e6,0x3ea013291c7706c51488000043b62,0x406e286f8d227c00089fff6d000454b9c,0x6ba41c0e21f6c61651d6180000543a2,0x280d728630c955823789e9b7000454b1e,0x800d60f02746b4af9692489ce36000474ba2,0x2018a82060340a13d5400237359b44000465c2a,0xf907d4c33e1e98c4f9f3470000443e8,0x282de125e272e731f4ef778801000455364,0x200de100a4d50cccf73b96da66000455364,0x6129047c9a8930b482fc408220000553e6,0x200ef861536ca81900cea13a11b0004653a0,0x3000430685005540bc815598e0c6dff11a000686426,0x4825c2e0102a003742c74cc6fa95000465be0] 188961509 0x10040880220600040404c040208e050a2830a442000050244921439e0521887) unused),by decide +kernel⟩
private theorem lo10 : Solved false (15393162788864,2199023255552,2199023255552) := ⟨(trial 19 0x230421f7c87325844cc8a3bc5539c27469451000686d34 0x1c0502d728925a7e44cde304c9346334471ac000686d34 0x21291e841d7f8082bee4103a2882039bf840000002eab48191bffe2d000000c40000447fff),(.joint (sixlit 0x427c4202066820501dc01d62070008801e00e87ffc207000d00e88000207000d8000203abbf3ce004f [0x180001a3c000001d13e0000040737f20000564f6,0x2cccccb000000034,0x15d0015d32bc00147e4d4c517962080000564ee,0x15d0015d32bc00147e4d4c517962080000564ee,0x864baa0581508a6063b2d7d89da699b98000267ce8,0x4264803858d4157d1c4981010f8aefded000285530] [284475,131074,733871,733871,1497869,3997683] 34938082557952) (sixlit 0x1edb1dca032606500a6821202000ae8002000b174e7ffc31f8117022801085d3a0000c7e045c08a004280010002fbfffe020f [0x0,0x4000000000000036,0x3c0e16d1d15b79a7e0c2540fbc0c9b5008076000486d32,0x3c0e16d1d15b79a7e0c2540fbc0c9b5008076000486d32,0x62c08b94c5a01e02c2e180084892b70cbd4a9468000698528,0x9304e0df292cc7321d00b73f362062570be533f000687d70] [1,1,3850348,3850348,2149286,9093694] 13738388226048) (cand false 18 [0x0,0x0,0x0,0x890f0e8556a295586000033ada,0x19481485b073a90faba02000044b1c,0x1e88a0b7c8e8549e78bc09c5a0000653a0,0x0,0x0,0x0,0x0,0x289f4163de22b44188f577bc21b9489892d486000896caa,0x10c881fde8315339f866974bc83bab5790cc00088646a,0x1110d84dd1434244a5e04591e433346000675be4,0xd8a6426015e150a04a95a1023589df878000476caa,0x14006868404297122c0ef3ae6b2a3c000475ba4,0x15385814b0a806e8df06e1204b8000065be4,0x0,0x0,0x0,0x0,0x0,0x88008f2780c372e0f205b41c8f2c84a52000686428,0x540a800078c549c03fc613473c1c970004763a6,0x8400268d310b7d19f97f2d3e9b776750008853a4,0x440042306a051fa59c91ad39d45a26f750000696426,0x3b110a45e55a0a225fc7fe991e0de27ce800068646c,0x2410294e0312905787e7adcca7447f7c65d00088646a,0x83f8b05acecf990ec21dbd7d00004643e4,0x4881ee0807c28aa8c6410f68466252f000675c24,0x54800a6a1033d2060353d717806572c000675426,0x210008a047c2ec6756b124d307f611e30008853e4,0x4400829470042cd51e90ad3de298f65ed4000696426,0x14002c470201f966e912750eb42da9d09a9a0006864ae,0x2805f083f2901bab80498ff8662f0700046546c,0x2991a1d00316828f1add3bdb889decc55000676428,0x2000b640408bb2e88ccbacc47b7a079a0006763e8,0x50131cad01a325e8d5e2c61d72e6942000475c28,0xb200eb58487551a5984e4037b0647f04b000686424,0x1008800bc07c4000fe312c40dd17340ad6fa1796000a96caa,0x16601d4e25801fc7de1628a68a0655f729000686462] 46385749 0x120408902247030a0404e080608f050a3030a4c1830660448961c4230721d07) (cand false 18 [0x0,0x0,0x0,0x910f528657030959a000033ada,0x19cc14a7209bae922ba38000044b1c,0x2020b900b86ad0729f60d749cee0004653a0,0x0,0x0,0x0,0x0,0x135fa0b206eb821036090c580234c501612e8880008974aa,0x239003fab5a4e318d40a57899fd44ed17a9de000886caa,0x1030e03e52035222b32054945db369c000675be4,0xc84f7e9a0462d7cc8aed5dc92ef25e1858000486caa,0x14806a2a4142b6d24c0e85d6232da2000475ba4,0x1416603854f11b0b48f0084e206aa000465be4,0x0,0x0,0x0,0x0,0x0,0x80bd5140a2e6c17264ae820b4f81418000286428,0xc0329b36a27e04a444ae21404af0004653a6,0x6022eeac89c8d62a3f4a5ef5f76ef000475ba4,0x6003ec92009a358192e50ee032d6c892000486426,0x10c229b85d12a601f64a26011a137ce28bea000886cac,0x36415341ed145b82a49b9d9f6e503379b21000686c6a,0x12135f4249c8b11b92603f23da5e0004653e4,0x141cb860dc1c8f932c04fe55600ed000475ba4,0x4e01249f034c3703454a8203465d2c000475426,0x14003d0a2e22a5347b0327fb0256115d000685be4,0x6004629402a7150e89351e806f6e3cb6000486426,0x14852008406e971688dcd9d0fefdd009840004764ae,0x500e93b0b330bf137df6e6e1a5e2b5000465c2c,0x29119c7b0d165c9f3c473f27d423ee66b000676428,0x3b221212b423b38d71577a1958000055be8,0x429317bf03ac0e48ade5684578e7726000475c28,0x8402e847a50038054641d4f186ff169000666424,0x818420600c408024088174018f1a0101c83a30ec000a974aa,0xa900aa2c04009cab343903f1a5d368643000686424] 92072071 0x120408902247030a0404e080608f050a3030a5020204603c7961c4230721d07)),by decide +kernel⟩
private theorem lo11 : Solved false (15393162788864,6597069766656,2199023255552) := ⟨(trial 19 0x234461ba09b3fb861d2c24f54d4215f58c02d000686d34 0x1c25c31929d35881252ee432313c5e3563ec2000686d34 0x23c112845de760889b3010b393020afb9040000003074b21be3ffe31880000fe00004dbfff),(.joint (sixlit 0x215f20af001406a01e9059a057a216001a805402c07ffc216002b02c08000216002b800020b2fbf3ce004f [0x1a0001b60000001dea500000415f71c0000564f6,0x2cccccb000000034,0x17d0016ef3900015315555e36ef67a0000564ee,0x17d0016ef3900015315555e36ef67a0000564ee,0x4244d30ab8884ab02cdee4bc4a514793f000267ce6,0x4228c903862e10d3b5c4d89010d4c7927f000485530] [371526,131074,822836,822836,1620186,5143549] 34445499301888) (sixlit 0x1ecf1bac035606b00ab864205b40b700060021171a7ffc3848133025401185c6a0000e1204cc095004680010002fbfffe020f [0x0,0x4000000000000036,0x3c081a0c3619e51a050bb5341e00ede9142d0e000496d32,0x3c081a0c3619e51a050bb5341e00ede9142d0e000496d32,0x60c0ed593d00da182cb80018a3d0e49aa318c90006884e4,0x1304910f78fc8eb20d80423ce0c0646c8804a29000687d70] [1,1,4838366,4838366,2824496,10822726] 14187036147712) (cand false 18 [0x0,0x0,0x0,0x89090440cef471a2580000342dc,0xca40c63804944a2c05cc2000044b5e,0x10486050e96306adc210c0fa82000065ba0,0x0,0x0,0x0,0x0,0x285f21d3365e9437f9d8f3301279472dd33c1e000896caa,0x10c8817e58f933e4dfb68a44a13f0c99d35200088646a,0x4443a1d5422268fe6b0810f9e33c9c000675ba4,0x1a15c5c2009baa170b8adf2250cba38d14000476cac,0x14029cca03db90a1a1f158e0afbfe000465ba4,0x153c3818a8e305abb4c7a62a8aa000065be4,0x0,0x0,0x0,0x0,0x0,0xc8006439040e3b0a1110dc25a76f89c09e000696428,0x1502a80a1638d4b00ebc6bab0c5c35000476366,0x2a4005d6d089bcb73ad6917fe8fd30b0008753a4,0x1900169b1d01919350957b7dc79548561e000695c28,0x5a002269d926950163bce25fa1e7f669fe20008864ac,0x2420285a130f9f6635e64d9ce77b97aa20300088646a,0x3f8a832572147298059546ae6000064be6,0x4880e421805cd8e78b24371a52561c1f000685c24,0x5a04b3ab035c4e623d8f915cd7b0a2000475426,0xa900164d1e27b2ddee30b171db62a770008753e4,0x2c80145b0f408cdd34c95dfde21fb7c5be000695c26,0xb001aab010162e504612b590ec1ea7d5e8e8000686cae,0x2804c2243f5940b8f86c78fb7e83d0b00047546c,0x29905e8c182d88c6efac71dd7988ff2765000686428,0x280039e8000380d5a33482622ecbaff32000676428,0x22006656bc0c502c589ac0398264104b8c00067646a,0xa080095000d06db3b438434639aace7d78d000896424,0xb0440041c168500154702a68169609b0c163f0042000aa74aa,0x12140163118408b512761b98f2aa4a8591fd000886c62] 55885548 0x10000080020682080404d060608e050a3030a4410204543c7941c39d0321707) (cand false 18 [0x0,0x0,0x0,0x990925c10f148aa2820000342dc,0x640c0c9488654703475d34000054b5e,0x10116ca05121bd096ddc139efbb4000465ba0,0x0,0x0,0x0,0x0,0x120f120e9af13710dd626ec17c14354f529356bc000a974aa,0x219102fbb324c3c1c8c26908c3549d4d9f724000886caa,0x1130f0a5f148b214a6c113923cb40f8000675be4,0xd8516a980829c21041aa2e92c6df523be5e0004874ac,0x148128ebc03e193a359eb9b5eb002e000475ba4,0x141670181909830aabcf899baabf6000465be4,0x0,0x0,0x0,0x0,0x0,0x80be5100a2a0f8f288b98826ed97c52000286428,0x6018cf1b2d10c0833997234443bb000465ba6,0xa0026952b112a28cf2e957af2d17d7fd0006863e4,0xc003ef2403322e952a6aea813318192e000486428,0x36219c094faabe3b248462b6210a966b826000686cac,0x364153c185049a8622a28d61e63ed3a5cc9000686c6a,0x48567d870f6a95f2aa09d446e8c000464be6,0xa0d5848665e5e491e8b35de3f043000475ba2,0x5e04aead076d0cc0e5a0c214a7ba68000475426,0xa8022ad15133508f5331107b40062e170006863e4,0x50005709602a8b6b78bc5bdd12b4f981c000686426,0x148621c9c07f47098b2d50790d24d51d420004764ae,0x150bd57edb404c81828ba6c5a7df81000455c6c,0x2911b4ca8cd850951cfb21ebe777f48cd000676428,0x52e0127ac063bbd5c211fb0578000055be8,0x2024665f1c2c6014389ac1050824905f4200067646a,0x8443a7449d4db9f546c2c038a6fee8b000666424,0xc20420438460180355e825e0167649f00d73f2710000aa74aa,0x1390102cc1c00ea351c3686f3abd1e5b7f000686424] 83939005 0x10040880220682080404d060608e050a3030a4418204543c7941c39d0321707)),by decide +kernel⟩
private theorem lo12 : Solved false (10995116277760,10995116277760,2199023255552) := ⟨(trial 19 0x3542710c28c74b5a66e25a5a57d61fbf60db63000696d34 0x2e23217404c9434a1d625e4ddf15bfe35e2612000696d34 0x26c9b284a6b2a08f044a11344d021291e840000003209061edfffe36b000013b0000585fff),(.joint (sixlit 0x21b12093003007301cf09680916225002c808604a47ffc226004b04a48000226004b8000212afbf3ce004f [0x1a0001c98000001eca20000042523d00000564f6,0x2cccccb000000034,0x19e00188b46c00163f255fe15eafa60000564ee,0x19e00188b46c00163f255fe15eafa60000564ee,0x6220db92b28849b02512150210c6565813000457d2a,0x2116254103dcb451441c625502182e07133000485d30] [285263,131074,768298,768298,2121786,5260594] 33952920240128) (sixlit 0x1ead198c038e07280b08a9409100c0000a003b18327ffc408814b0274014060ca0001022052c09d005080010002fbfffe020f [0x0,0x4000000000000036,0x1f247d3e0b0ec3da3100ca922b400d9f9260196000497532,0x1f247d3e0b0ec3da3100ca922b400d9f9260196000497532,0x60c0b94b5300d5c42c8a00738615d8078cf3a70006884a8,0xb81201d8986e2a093ec0083d2fcc334ae515961000697d6e] [1,1,4599590,4599590,3113648,10069088] 14474836705280) (cand false 20 [0x0,0x0,0x0,0x202a48495888bd0000023298,0x890e0f85642361f70000033ada,0x8a20963303d0bc29e53ae000044b5e,0x0,0x0,0x0,0x0,0x138747db844cbad1e0dd9d083dd5e000465be4,0x20f596439f365f8dee3b7b5fbd60002653e6,0xe6f0d4bf426a4c6cbbee000044320,0x132b007ea5f0d4b6ca577a9a99a000055c28,0x34b82ee5e088d76489f12000044b20,0x14c21ba4a0539d885ace7a000044b60,0x0,0x0,0x0,0x0,0x0,0x1400a524086cf884f7c867daa168000474ba4,0xac208ad7000f5fa0c923fd000055322,0x504598c7a12ad497f1de4f7000444b20,0x2002544012536caf3e0734a3cfc0004743a4,0xa05ed365a0d327930e1077af354000455428,0x10255182a294bde33fef46de79e10004653e6,0xe0a011c307c60086537f8000054362,0x80688e0518888872117affb6100046535c,0xadac1106e88f166277234ea000054ba4,0xa08701a242d624f8879e497000444b5e,0x1402312205141c8676c8415a37b4000474ba4,0x201cd0206514c8145769011db70024000465c2a,0x3818309363163e78bb5a7edd000054be8,0x281a9081e6e526672567bdf879b000465364,0x200898200c8f70cee5f1eef10fa000465364,0x1004429205d4ab8bf34381b3497900004653e6,0x1004a5080a6621e00d157a2b59c35000475ba0,0x81000c0130c00e681bb040e4c81c0d9867e000886428,0x14201c907c0186bf445454557b6ead5000675be0] 188287516 0xe04087021c600040404c040208d050a2820a3c1800048244901439a031d407) unused),by decide +kernel⟩
private theorem lo13 : Solved false (10995116277760,15393162788864,2199023255552) := ⟨(trial 19 0x10e42b10c98e35b5aa9eb1a6f8bd6c847740249000896d34 0x40b023a1846ce957aa7b6ace62b216649b70e77c000896d34 0x2a625504f9a1c0960f0211bd05021a6170400000034127c227fffe3c9000018c000064dfff),(.joint (sixlit 0x21ea206b004c07601b40d3a0ca2235003f80b606987ffc236006d06988000236006d800021aafbf3ce004f [0x1c0001de0000001fb3e80000434c2e40000564f6,0x2cccccb000000034,0x1bf0019d35540017089d6a51535e220000564ee,0x1bf0019d35540017089d6a51535e220000564ee,0xc40cb535627098a03f298d341f3329c5ff000457d2c,0x188c1300822b87154433c87a102372f95843000486530] [334766,131074,517634,517634,2197105,5984701] 33460336984064) (sixlit 0x1eb2179e03ca07a80b68efc0c040ca800f005718427ffc46c816f02a80158610a00011b205bc0aa005680010002fbfffe020f [0x0,0x4000000000000036,0x2d445257a0310d25a1b30c890ff7c0ed31379bc8000697532,0x2d445257a0310d25a1b30c890ff7c0ed31379bc8000697532,0x200c83fc9ce0b4828ad7804b66da1d85edd2b3000878468,0x2f04809e461383be4d8013cf08610d215980a4f000697d6a] [1,1,4904434,4904434,3974624,10582614] 14984767602688) (cand false 22 [0x0,0x0,0x0,0x631611644a000002216,0x204848288eb72000003298,0xa0b0f0557637de88000023ada,0x0,0x0,0x0,0x0,0x8bec2f3eca01a5c2cf9d6000044b60,0xca93db75b302bd9198f4000044362,0x44c4a4e22a6b0b33e000033a9c,0x1f060930eaf7060dac79c000024ba4,0x4a21a606db3c22ac000023a9c,0xa0fcb0248a13343e4000023b1e,0x0,0x0,0x0,0x0,0x0,0x14501eb4ee625d0c4ae000053320,0xc80c68004c6d04e2500003429e,0x1415a2ab02914fa59000023adc,0x58402c886d9a71ea9cc000053320,0x220660aaee7220f9708b80000443a4,0x2630b03cd9cad76afc53d000044362,0x1881f9010c0b056920000332de,0xa9013ab0651867bba30000442d8,0x12915a98dd8e1eca714000033b20,0xa8c1055a9e987553000023ada,0x2e2814ad0cee2460aa78000053b20,0x110002b16c15679c0306228a000054ba6,0x6212552d9858a9ec4b3000033b64,0x8a41c429933e883bdcef000044320,0x16000fa403480e026d374000044b20,0x60087a2c8eda680514f9c000044362,0x1ac20a1ac4026598fe29d000054adc,0x800118384013e04381694501fdee412000675be4,0x402b09025ba05724464eb3ab000454b5c] 393015544 0x1b0080206a0206a2a8010600c054aa06015030be0b42d14824128e00700000108114452004a1a1640446c830a) unused),by decide +kernel⟩
private theorem lo14 : Solved false (15393162788864,10995116277760,2199023255552) := ⟨(trial 19 0x3544e13c8af4e1879d99263c1d4a8476b8bef000686d34 0x1e26831b6b14788415986570814487368a6ae000686d34 0x26c9b284a6b2a08f044a11344d021291e840000003261521f0fffe36a80001430000587fff),(.joint (sixlit 0x218b2071002c06d01cd095e090e225002d808604a47ffc226004b04a48000226004b8000212afbf3ce004f [0x1a0001c98000001eca20000042523d00000564f6,0x2cccccb000000034,0x19e00181b46c0015ed755fe1642f2c0000564ee,0x19e00181b46c0015ed755fe1642f2c0000564ee,0x6028b892b3684eb02812281a1160d546eb000457d2a,0x215e541c35b6468399c60e9011d4e03e4f000285d30] [285263,131074,630205,630205,2025165,5352593] 33952920240128) (sixlit 0x1ecc19a4038e07200b18a8809080c0800a003b17067ffc3ea8151028001305c1a0000faa05440a0004c80010002fbfffe020f [0x0,0x4000000000000036,0x1f24a532150dc64e2ed0b5124344109e526f3f6000497532,0x1f24a532150dc64e2ed0b5124344109e526f3f6000497532,0x18302ed7534035468ad2001cf81137ea89f487000688468,0x98238afe45e2c68fd001c3d537633384448891000687d6e] [1,1,4671779,4671779,3289885,10217144] 14675076972544) (cand false 20 [0x0,0x0,0x0,0x202a5049f096cee000023298,0x1121da10ad8476a2fa000033adc,0x8a20a03604125e2dc5ea0000044b5e,0x0,0x0,0x0,0x0,0x8c249e79e2c2a3ee4017a44f64dafa000475c26,0x83e689116c61961e2b41a36f5f4000265426,0x411103920e424dcd74d5cc000054b20,0x1154b007aa790d6c0785acca5bde000255c28,0x44c833ea608b5b66aabc6000044b20,0x15021c84704bc208a6df7a000044b60,0x0,0x0,0x0,0x0,0x0,0x100126240902b1803470673ad520000474ba4,0x4c102425dc0ad3105523650000552e2,0x2839cc615195c9af63d305f9000444b62,0x10022c2009402f8672a471227608000474ba4,0xa00922369c2ab7b93e61dbbac558000465428,0x10299242ae12de2f53cfa76f57910004653e6,0xe0a001d609cac87d14014000054362,0x4044c802b04bc4a914107dfb1300046539e,0xadac0d88589ef7e25024808000054ba4,0x141c6033885af45c13cf8953000444b60,0x1003332205de260276dc403a580e000474ba4,0x2020d0206854d013189c40cef6f0c6000465c2a,0x7240f9e1b5e36f8ef1a99790000543e8,0xa072a309ae921a7c23ea41fcf750004653a4,0x802a600044bdc332478120f04ba0004653a4,0x1404429605b8c28cb28c00ee49cd40004653e6,0x100626080a8c22e03337d2337e207000475ba0,0x81000bc110c00e4218b044e17e1b0994f64000886428,0x5208a01f00832be1132c014d8bfbf000475bdc] 161313741 0x780000780078c010301014b8281410d02c2c582848f8201819386c6c986871901472508) (cand false 20 [0x0,0x0,0x0,0x282c706a08bed02000023298,0x1221e2d10da491a32e000033adc,0x440c0a34606128a36e5f30000054b5e,0x0,0x0,0x0,0x0,0x9c20a65b02b67e7cf01f34db64e370000475c26,0x41f109243af2a701f0b4e0170222000265c26,0x2020ca839b9db8a11044d730000454360,0x4d69022208a21f4c3c47edaa6df8000066428,0x46d834ece1cb4b8ceacf8000044b20,0xa8001d07e0abcc4b58e0d4000054b60,0x0,0x0,0x0,0x0,0x0,0x3e88109899e2a30e249b6be62000065ba4,0x1020532448c0b6f6751ddf000054b22,0x1055a486725b2679f76fb308fb000265362,0x400822800c493e2f2ec2343660ba000275ba4,0x50170c36af95d45995b80c17ace90000465c28,0x280a44223cd9288a7b413e1e7f3df3000475be6,0xbbc2bf47ca20b2540ec000043362,0xd4616a9ce87caf439ee6f000054b1e,0x15d687813c4f02a41d24bae0000543a4,0x82b50c342afd3543559358c0d000265360,0x4048230095889e1d332643fe470e000275ba4,0x3c85824d36d0db765d1b0f6ac22000055c2a,0x706eef0e49e26ca6dca7df1000044be8,0x20d49f1a9a17d8c0f0f937da1f0004553a4,0x10600c4ca8f216e2d7f0162000044ba4,0x100445a20dc4678e32c6076b4a3760004653e6,0x914896c3b95044594001f0710000553e0,0xa4000c2320402e8a1d8025e46a014e95df6000886428,0x480c7618058a0f8302df333984bf000465ba0] 204367535 0x780808780878c018301014b8281410c82c2c582850f8281011306464986071901472508)),by decide +kernel⟩
private theorem lo15 : Solved false (15393162788864,15393162788864,2199023255552) := ⟨(trial 19 0x354560ff4c75dd88be10a791fd530877efecf000686d34 0x42e27431decd5c287160ae6c2094ce037bb272000686d34 0x2a625504f9a1c0960f0211bd05021a6170400000034751a22afffe3c80000195000064bfff),(.joint (sixlit 0x21c22047004807001b20d2a0c96235004280b406987ffc236006d06988000236006d800021aafbf3ce004f [0x1c0001de0000001fb3e80000434c2e40000564f6,0x2cccccb000000034,0x1bf00195b5540016b3456a515907660000564ee,0x1bf00195b5540016b3456a515907660000564ee,0xc002fb56330a1e04829b49c204128c847000447d2c,0x108bf300e1cb2918037bc84d101420f9212d000486530] [334766,131074,579850,579850,2619361,7363631] 33460336984064) (sixlit 0x1ed117b603c607a00b78eea0bf80cb000e0057170e7ffc450817502b401505c3a000114205d40ad005480010002fbfffe020f [0x0,0x4000000000000036,0x2b4454d6a0f0ed53e19e0b0110cd011c3138a0fc000697532,0x2b4454d6a0f0ed53e19e0b0110cd011c3138a0fc000697532,0x200c83fdbba0b4590a750047717f9d3c4a269d000878468,0x130238670307c23b1e240b87887c0685f0af36f000697d68] [1,1,6272098,6272098,4746334,13400515] 15207300595712) (cand false 20 [0x0,0x0,0x0,0x4064c099b18529a00002329a,0x244221383a2f09b326c00003431c,0x11481748009af9078e88a4000044b60,0x0,0x0,0x0,0x0,0x8c246e8961eac669200ddc21d4dbea000475c26,0x81e6c8d28ac18019a5436b765ac000265426,0x418f04f9b620920b8ee38c000054b20,0x957a0059a5e0ecc716647ebe3c4000255c28,0x52b8266e609e3339e9210000044b20,0x5300404550212d313c1230a0000453a2,0x0,0x0,0x0,0x0,0x0,0x1401ac2809240c9338b861234232000474ba4,0x4f2024c6b404afbcdd2ba10000552e2,0x22024c106d5115c87668470ed1000654b62,0x1402b32409768d0ab80873e2e090000474ba4,0x2008262e9c4c3339e5a1bdfbf798000465428,0x1025b341bc4c5dd7392fc6bffb1d0004653e6,0x68a00af90049e8b09654c000054362,0x10116280b15810e2e76dd0e41900046535e,0x10cac126bc8ff36c1ae2aabe000054ba4,0x880948c1ce3c56a87eaedfe37000654b5e,0x88021d93028ca040fbef44952cda40006753a4,0x2013400406ee5ba139b544081588fbe000475c2a,0x5a283036931655a8d99b2afd000054be8,0xa0830487db86da04e84aa6fbf2b0004653a4,0x4019700015490433293e0f5b5244000465ba4,0x1406011607a4c78f75dd009fd3dd40004653e6,0x1401eb8282ad0b58086fc9939bc99000475b60,0x1c2001160d840053a60f2817a493c1e73b51ea000896c68,0x142034a89c0306d3c56d0015f6ea63000675bd8] 176082717 0x38000e00e58010205610109814528429c1020a22cb48c3aa04ef86) (cand false 20 [0x0,0x0,0x0,0x50652119f1fd2be00002329a,0x264229c052358c432ca00003431c,0xa91817cad0f301c94c89a4000054b60,0x0,0x0,0x0,0x0,0x8c24767a81dea2f81005ccb704e654000475c26,0x60f115047ec126e1aa851687759e000265c26,0x425105115a4695ceaae558000054b20,0x4d28821a68f023acb4e906ebfd5c000066428,0x54d826f2a02e2f5cc9356000044b20,0x2a02041c9d0593111b1d25300000553a2,0x0,0x0,0x0,0x0,0x0,0x3f84108cb962bb328741f2272000065ba4,0x10607374410482bac127b5000054b22,0x1066a4869473e728f0fc9b14c9000265362,0x4028e2808c6b6a33b1d25d86c14c000275ba4,0x10070e2eb19cd423a0c405c5c0504000465c28,0x280a4a1235153a4ab3225ded3fd72d000475be6,0x58b83b8e64798b8d6570000053362,0x6938aba43c7af77242d63900005531e,0x1074688328678c742e3d62afd6000264ba4,0x20cfc10d4cfacdb194a019843d0002653a0,0x40696380972ace23b8b26ac6b2d6000275ba4,0x202438d02ae34110b9e192877835da000465c2a,0xb40b0b214ae467a738b0b89000044be8,0x2a2060b3f527077d19ad08a7cccb0004653e4,0x14200f6d28ea4da3a6f4786000044ba4,0x1005c4a60fa47d92f61a0684546580004653e6,0xc0d078c3cf4d4832478dd7b10000553e0,0x1c80011e2501805418167006e51e805e2b67a2000896c68,0x2c0513c2804414c41324c9e3fe75f000475b9e] 206647689 0x38000e00e58210205610109814528429c1000222cb48c3aa04ef86)),by decide +kernel⟩
theorem lower_region : Region false := by
  let cs : List Cell := [(2199023255552,2199023255552,2199023255552),(2199023255552,6597069766656,2199023255552),(6597069766656,2199023255552,2199023255552),(6597069766656,6597069766656,2199023255552),(2199023255552,10995116277760,2199023255552),(2199023255552,15393162788864,2199023255552),(6597069766656,10995116277760,2199023255552),(6597069766656,15393162788864,2199023255552),(10995116277760,2199023255552,2199023255552),(10995116277760,6597069766656,2199023255552),(15393162788864,2199023255552,2199023255552),(15393162788864,6597069766656,2199023255552),(10995116277760,10995116277760,2199023255552),(10995116277760,15393162788864,2199023255552),(15393162788864,10995116277760,2199023255552),(15393162788864,15393162788864,2199023255552)]
  apply cells_to_region (cells:=cs)
  · decide +kernel
  · simp only [cs,List.forall_mem_cons]
    exact ⟨lo0,lo1,lo2,lo3,lo4,lo5,lo6,lo7,lo8,lo9,lo10,lo11,lo12,lo13,lo14,lo15,by simp⟩
end MOtie.Fixed.Eval
end

namespace MOtie.Fixed.Eval
open Finset
theorem from_lower (hr : Region false) : OMA.R_mo_506044_R4_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro x y hx hy
  obtain ⟨B,C,L,hm,hL,hi,hc,hy0,hb,hj⟩ := hr x y hx hy
  have h0 : 0 ≤ cap false y := by norm_num [cap]; linarith [hy.1]
  have h1 : cap false y ≤ 1/12 := by norm_num [cap]; linarith [hy.2]
  have hh : Stable (jointMap (cap false y) B C) (beta false) := lower_bound _ x y hx hy (lower_link x y B C hb)
  refine ⟨B,C,hm,hi,?_⟩
  subst L
  exact lower_done h0 h1 hh hc hy0 hj


end MOtie.Fixed.Eval

theorem OMA.solution : OMA.R_mo_506044_R4_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 :=
  MOtie.Fixed.Eval.from_lower MOtie.Fixed.Eval.lower_region
