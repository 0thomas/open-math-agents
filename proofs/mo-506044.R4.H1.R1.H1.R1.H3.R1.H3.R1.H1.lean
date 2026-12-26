import OMAReductions.R_mo_506044_R4_H1_R1_H1_R1_H3_R1_H3_R1
import Mathlib

/-!
# A dimension-independent certificate for the pair/triangle transition

Source https://mathoverflow.net/questions/506044 by Brendan McKay.
Original formalization by @SantaDemolisher. We use @samuelmichelich's R4,
@a458312's R4.H1.R1, the earlier single-pair identity from R2 by @xor2k
and @Jianxiang21, and our preceding triple and sparse-regime proofs in
https://github.com/lefttosolve2/open-math-agents/pull/371384.

For each union of two edges consider ordered marks on at most four
vertices, with a block indexed by six possible incidences. The Gram form
factors through signed matchings. Matching the three pairings of four
edges on eight vertices suffices for the quartic inequality on any n.
The number of k-subsets containing a prescribed r-set gives a product
of r-2 ratios after normalization. For a triangle profile the weights
of the four possible intersection sizes are computed exactly.

This proves the lifting theorem for all n ≥ 2k+2 and k ≥ 3. Finding
the five blocks over the two-parameter region is a separate step.
-/

/-! Three types of edge weights for McKay's pair/triangle transition. -/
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

open Finset
noncomputable section
namespace MOthree.Mark
variable {r n : ℕ}


abbrev Slot (r n : ℕ) := Fin r → Fin n
abbrev Pairs (r n : ℕ) := Fin r → Finset (Fin n)
def matching (P : Pairs r n) : Prop :=
  (∀ i, (P i).card=2) ∧ ∀ i j, i ≠ j → Disjoint (P i) (P j)
def hit (s t : Slot r n) (P : Pairs r n) : Prop :=
  matching P ∧ ∀ i, s i ∈ P i ∧ t i ∈ P i

def separated (s t : Slot r n) : Prop :=
  ∀ i j, i ≠ j → Disjoint ({s i,t i} : Finset (Fin n)) {s j,t j}

def equalSlots (s t : Slot r n) := univ.filter (fun i => s i=t i)
def used (s t : Slot r n) := univ.biUnion (fun i => ({s i,t i} : Finset (Fin n)))
abbrev Fill (s t : Slot r n) := (↥(equalSlots s t) ↪ ↥((used s t)ᶜ : Finset (Fin n)))

lemma s_used (s t : Slot r n) (i : Fin r) : s i ∈ used s t :=
  mem_biUnion.mpr ⟨i,mem_univ _,mem_insert_self ..⟩
lemma t_used (s t : Slot r n) (i : Fin r) : t i ∈ used s t :=
  mem_biUnion.mpr ⟨i,mem_univ _,mem_insert_of_mem (mem_singleton_self _)⟩

lemma hit_sep {s t : Slot r n} {P : Pairs r n} (h : hit s t P) : separated s t := by
  intro i j hij
  exact (h.1.2 i j hij).mono (by simp [insert_subset_iff,h.2 i]) (by simp [insert_subset_iff,h.2 j])

def complete (s t : Slot r n) (f : Fill s t) : Pairs r n :=
  fun i => if h : s i=t i then {s i,(f ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩).val} else {s i,t i}

lemma free (s t : Slot r n) (f : Fill s t) (i : ↥(equalSlots s t)) :
    (f i).val ∉ used s t :=
  mem_compl.mp (f i).property

lemma complete_mem {s t : Slot r n} {f : Fill s t} {i : Fin r} {x : Fin n}
    (h : x ∈ complete s t f i) :
    x ∈ ({s i,t i} : Finset (Fin n)) ∨
      ∃ hi : i ∈ equalSlots s t, x = (f ⟨i,hi⟩).val := by
  unfold complete at h
  split at h
  next he =>
    rw [mem_insert, mem_singleton] at h
    rcases h with rfl|h
    · exact Or.inl (mem_insert_self ..)
    · exact Or.inr ⟨mem_filter.mpr ⟨mem_univ _,he⟩,h⟩
  next => exact Or.inl h

lemma complete_hit {s t : Slot r n} (h : separated s t) (f : Fill s t) :
    hit s t (complete s t f) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    unfold complete
    split
    next he =>
      apply card_pair
      intro e
      exact free s t f ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩⟩ (e ▸ s_used s t i)
    next he => exact card_pair he
  · intro i j hij
    rw [disjoint_left]
    intro x hi hj
    rcases complete_mem hi with h₁|⟨h₁,rfl⟩ <;> rcases complete_mem hj with h₂|⟨h₂,he⟩
    · exact disjoint_left.mp (h i j hij) h₁ h₂
    · exact free s t f ⟨j,h₂⟩ (he ▸ (show x ∈ used s t from mem_biUnion.mpr ⟨i,mem_univ _,h₁⟩))
    · exact free s t f ⟨i,h₁⟩ (mem_biUnion.mpr ⟨j,mem_univ _,h₂⟩)
    · exact hij (congrArg Subtype.val (f.injective (Subtype.ext he)))
  · intro i
    unfold complete
    split
    next he => simp [he]
    next => simp

lemma complete_inj (s t : Slot r n) : Function.Injective (complete s t) := by
  intro f g h
  ext i : 1
  apply Subtype.ext
  have hi := (mem_filter.mp i.property).2
  have h' := congrFun h i.val
  unfold complete at h'
  rw [dif_pos hi,dif_pos hi] at h'
  have hf : (f i).val ∈ ({s i.val,(g i).val} : Finset (Fin n)) := by
    rw [← h']
    exact mem_insert_of_mem (mem_singleton_self _)
  rw [mem_insert,mem_singleton] at hf
  exact hf.resolve_left (fun e => free s t f i (e.symm ▸ s_used s t i.val))

end MOthree.Mark
end

open Finset
noncomputable section
namespace MOthree.Mark
variable {r n : ℕ}


lemma hit_complete {s t : Slot r n} {P : Pairs r n} (h : hit s t P) :
    ∃ f : Fill s t, complete s t f = P := by
  have h1 (i : Fin r) : ∃ q, (P i).erase (s i) = {q} := by
    apply card_eq_one.mp
    rw [card_erase_of_mem (h.2 i).1,h.1.1 i]
  choose q hq using h1
  have hqm (i : Fin r) : q i ≠ s i ∧ q i ∈ P i := by
    exact mem_erase.mp (show q i ∈ (P i).erase (s i) by rw [hq]; simp)
  have hf (i : ↥(equalSlots s t)) : q i.val ∉ used s t := by
    intro hv
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hv
    rcases eq_or_ne i.val j with e|e
    · subst j
      simp [(mem_filter.mp i.property).2.symm,(hqm i).1] at hj
    · exact disjoint_left.mp (h.1.2 _ _ e) (hqm i).2
        ((show ({s j,t j} : Finset (Fin n)) ⊆ P j by simp [insert_subset_iff,h.2 j]) hj)
  let f : Fill s t := {
    toFun := fun i => ⟨q i,mem_compl.mpr (hf i)⟩
    inj' := by
      intro i j e
      have eq : q i=q j := congrArg Subtype.val e
      apply Subtype.ext
      by_contra ne
      exact disjoint_left.mp (h.1.2 _ _ ne) (hqm i).2 (eq.symm ▸ (hqm j).2) }
  refine ⟨f,?_⟩
  funext i
  apply eq_of_subset_of_card_le
  · unfold complete
    split
    next =>
      change ({s i,q i} : Finset (Fin n)) ⊆ P i
      simp [insert_subset_iff,(h.2 i).1,(hqm i).2]
    next => simp [insert_subset_iff,h.2 i]
  · rw [(complete_hit (hit_sep h) f).1.1, h.1.1]

lemma used_card {s t : Slot r n} (h : separated s t) :
    (used s t).card + (equalSlots s t).card = 2*r := by
  have g : (↑(univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
      (fun i => ({s i,t i} : Finset (Fin n))) := by
    intro i _ j _ hij; exact h i j hij
  unfold used equalSlots
  rw [card_biUnion g, ← show (∑ i, if s i=t i then (1:ℕ) else 0) =
    (univ.filter (fun i => s i=t i)).card by simp, ← sum_add_distrib]
  have hh (i : Fin r) : ({s i,t i} : Finset (Fin n)).card +
      (if s i=t i then (1:ℕ) else 0) = 2 := by
    by_cases hi : s i=t i
    · simp [hi]
    · rw [card_pair hi, if_neg hi, add_zero]
  simp [hh,mul_comm]

open scoped Classical in
lemma count_hit {s t : Slot r n} (h : separated s t) :
    (univ.filter (hit s t)).card =
    (n+(equalSlots s t).card-2*r).descFactorial (equalSlots s t).card := by
  classical
  let f : Fill s t → {P : Pairs r n // hit s t P} :=
    fun z => ⟨complete s t z,complete_hit h z⟩
  have bf : Function.Bijective f := by
    refine ⟨fun i j h' => complete_inj _ _ (congrArg Subtype.val h'),?_⟩
    intro P
    obtain ⟨z,hz⟩ := hit_complete P.property
    exact ⟨z,Subtype.ext hz⟩
  rw [← Fintype.card_subtype, ← Fintype.card_congr (Equiv.ofBijective f bf),
    Fintype.card_embedding_eq, Fintype.card_coe,Fintype.card_coe,card_compl,Fintype.card_fin]
  have h1 := used_card h
  congr 1
  omega

end MOthree.Mark
end

open Finset
noncomputable section
namespace MOthree.Mark
variable {r n : ℕ}


/-- The signed incidence of a vertex with an ordered two-element set. -/
def orient (P : Finset (Fin n)) (x : Fin n) : ℝ :=
  if x ∈ P then (if ∃ z ∈ P, x<z then 1 else -1) else 0

lemma orient_prod {P : Finset (Fin n)} (hc : P.card=2) (i j : Fin n) :
    orient P i * orient P j =
      (if i=j then (1:ℝ) else -1) * (if i∈P ∧ j∈P then 1 else 0) := by
  by_cases hi : i∈P
  · by_cases hj : j∈P
    · by_cases ij : i=j
      · subst j
        simp only [orient,hi,if_true,and_self,mul_one]
        split <;> norm_num
      have he : ({i,j} : Finset (Fin n)) = P := by
        apply eq_of_subset_of_card_le (by simp [insert_subset_iff,hi,hj])
        rw [card_pair ij,hc]
      rw [← he]
      rcases lt_or_gt_of_ne ij with h|h
      · simp [orient,ij,h,not_lt.mpr h.le]
      · simp [orient,ij,h,not_lt.mpr h.le]
    · simp [orient,hj]
  · simp [orient,hi]

def signRow (P : Pairs r n) (s : Slot r n) : ℝ :=
  ∏ i, orient (P i) (s i)

open scoped Classical in
def kernel (s t : Slot r n) : ℝ :=
  if separated s t then
    (-1:ℝ)^(r-(equalSlots s t).card) *
      ((n+(equalSlots s t).card-2*r).descFactorial (equalSlots s t).card : ℝ)
  else 0

lemma sign_coeff (s t : Slot r n) :
    ∏ i, (if s i=t i then (1:ℝ) else -1) =
    (-1:ℝ)^(r-(equalSlots s t).card) := by
  rw [prod_ite (fun _ => (1:ℝ)) (fun _ => (-1:ℝ)), prod_const_one, one_mul, prod_const]
  have e : (univ.filter (fun i => ¬s i=t i)) = (equalSlots s t)ᶜ := by
    ext i; simp [equalSlots]
  rw [e,card_compl,Fintype.card_fin]

open scoped Classical in
lemma kernel_eq (s t : Slot r n) :
    kernel s t =
      ∑ P ∈ univ.filter (matching (r:=r) (n:=n)), signRow P s * signRow P t := by
  classical
  have e (P : Pairs r n) :
      (if matching P then signRow P s * signRow P t else 0) =
        (-1:ℝ)^(r-(equalSlots s t).card) * (if hit s t P then 1 else 0) := by
    by_cases hP : matching P
    · rw [if_pos hP,signRow,signRow,← prod_mul_distrib]
      simp only [fun i => orient_prod (hP.1 i) (s i) (t i), prod_mul_distrib,
        sign_coeff,prod_boole,mem_univ,forall_const,hit,hP,true_and]
    · simp [hit,hP]
  rw [sum_filter]
  simp only [e,← mul_sum,sum_boole]
  unfold kernel
  split
  next h => rw [count_hit h]
  next h =>
    have ze : univ.filter (hit s t) = ∅ := by
      ext P
      simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
      exact fun he => h (hit_sep he)
    rw [ze,card_empty,Nat.cast_zero,mul_zero]

end MOthree.Mark
end

open Finset
noncomputable section
namespace MOthree.Mark
variable (labels : ℕ → ℕ → ℕ → ℕ → Fin 6)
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

def role (A B : Edge n) (s : Slot r n) : Fin 6 :=
  labels r (A ∪ B).card (masks A s) (masks B s)

def value (v : ℕ) (s t : Slot r n) : ℝ :=
  if separated s t then
    (-1:ℝ)^(r-(equalSlots s t).card) *
      ((v+(equalSlots s t).card-2*r).descFactorial (equalSlots s t).card : ℝ)
  else 0

def gram (v r : ℕ) (H : Block) (A B C D : Edge n) : ℝ :=
  ∑ s ∈ slots r (A ∪ B), ∑ t ∈ slots r (C ∪ D),
    H (role labels A B s) (role labels C D t) * value v s t


end MOthree.Mark
end

open Finset
noncomputable section
namespace MOthree.Mark
variable (labels : ℕ → ℕ → ℕ → ℕ → Fin 6)
variable {r n : ℕ}


open scoped Classical

abbrev V6 := Fin 6 → ℝ
def bil (H : Block) (x y : V6) := ∑ i, ∑ j, H i j * x i * y j

lemma bil_left {ι : Type} (H : Block) (e : Finset ι) (x : ι → V6) (a : ι → ℝ) (y : V6) :
    bil H (fun i => ∑ p ∈ e, x p i*a p) y = ∑ p ∈ e, bil H (x p) y*a p := by
  unfold bil
  simp only [mul_sum,sum_mul]
  rw [sum_comm (s:=e)]
  exact sum_congr rfl (fun i _ => by
    rw [sum_comm (s:=e)]
    exact sum_congr rfl (fun j _ => sum_congr rfl (fun p _ => by ring)))

lemma bil_right {ι : Type} (H : Block) (e : Finset ι) (x : ι → V6) (a : ι → ℝ) (y : V6) :
    bil H y (fun i => ∑ p ∈ e, x p i*a p) = ∑ p ∈ e, bil H y (x p)*a p := by
  unfold bil
  simp only [mul_sum,sum_mul]
  rw [sum_comm (s:=e)]
  exact sum_congr rfl (fun i _ => by
    rw [sum_comm (s:=e)]
    exact sum_congr rfl (fun j _ => sum_congr rfl (fun p _ => by ring)))

def atom (A B : Edge n) (s : Slot r n) : V6 :=
  fun i => if i=role labels A B s then 1 else 0
def feature (P : Pairs r n) (A B : Edge n) : V6 :=
  fun i => ∑ s ∈ slots r (A ∪ B), atom labels A B s i * signRow P s

lemma gram_eq (r : ℕ) (H : Block) (A B C D : Edge n) :
    gram labels n r H A B C D =
      ∑ P ∈ univ.filter (matching (r:=r) (n:=n)),
        bil H (feature labels P A B) (feature labels P C D) := by
  have h (P : Pairs r n) :
      bil H (feature labels P A B) (feature labels P C D) =
      ∑ s ∈ slots r (A ∪ B), ∑ t ∈ slots r (C ∪ D),
        H (role labels A B s) (role labels C D t) * (signRow P s * signRow P t) := by
    unfold feature
    rw [bil_left H _ (atom labels A B) (signRow P)]
    refine sum_congr rfl (fun s _ => ?_)
    rw [bil_right H _ (atom labels C D) (signRow P),sum_mul]
    refine sum_congr rfl (fun t _ => ?_)
    simp [bil,atom]
    ring
  simp only [h]
  unfold gram
  rw [sum_comm (s:=univ.filter (matching (r:=r) (n:=n)))]
  refine sum_congr rfl (fun s _ => ?_)
  rw [sum_comm (s:=univ.filter (matching (r:=r) (n:=n)))]
  refine sum_congr rfl (fun t _ => ?_)
  rw [← mul_sum,← kernel_eq]
  rfl

def quad4 (E : Finset (Edge n)) (w : Edge n → ℝ) (G : Edge n → Edge n → Edge n → Edge n → ℝ) :=
  ∑ A ∈ E, ∑ B ∈ E, ∑ C ∈ E, ∑ D ∈ E, G A B C D*w A*w B*w C*w D

lemma feature_pos (H : Block) (hH : Positive H) (E : Finset (Edge n))
    (w : Edge n → ℝ) (F : Edge n → Edge n → V6) :
    0 ≤ quad4 E w (fun A B C D => bil H (F A B) (F C D)) := by
  let y : Edge n → V6 := fun A i => ∑ B ∈ E, F A B i*w B
  have hp : 0 ≤ bil H (fun i => ∑ A ∈ E, y A i*w A) (fun i => ∑ A ∈ E, y A i*w A) := hH _
  rw [bil_left H E y w] at hp
  apply le_of_le_of_eq hp
  unfold quad4
  refine sum_congr rfl (fun A _ => ?_)
  unfold y
  rw [bil_left H E (F A) w, sum_mul]
  refine sum_congr rfl (fun B _ => ?_)
  rw [bil_right H E y w, sum_mul,sum_mul]
  refine sum_congr rfl (fun C _ => ?_)
  unfold y
  rw [bil_right H E (F C) w, sum_mul,sum_mul,sum_mul]
  exact sum_congr rfl (fun D _ => by ring)

lemma quad4_sum {ι : Type} (E : Finset (Edge n)) (w : Edge n → ℝ) (s : Finset ι)
    (g : ι → Edge n → Edge n → Edge n → Edge n → ℝ) :
    quad4 E w (fun A B C D => ∑ i ∈ s,g i A B C D) = ∑ i ∈ s, quad4 E w (g i) := by
  simp only [quad4,sum_mul]
  rw [sum_comm (s:=s)]
  refine sum_congr rfl (fun A _ => ?_)
  rw [sum_comm (s:=s)]
  refine sum_congr rfl (fun B _ => ?_)
  rw [sum_comm (s:=s)]
  refine sum_congr rfl (fun C _ => ?_)
  rw [sum_comm (s:=s)]

lemma gram_pos (r : ℕ) (H : Block) (hH : Positive H)
    (E : Finset (Edge n)) (w : Edge n → ℝ) :
    0 ≤ quad4 E w (gram labels n r H) := by
  have e : gram labels n r H = fun A B C D =>
      ∑ P ∈ univ.filter (matching (r:=r) (n:=n)),
        bil H (feature labels P A B) (feature labels P C D) := by
    funext A B C D; exact gram_eq labels r H A B C D
  rw [e,quad4_sum E w _ (fun P A B C D => bil H (feature labels P A B) (feature labels P C D))]
  exact sum_nonneg (fun P _ => feature_pos H hH E w (feature labels P))

end MOthree.Mark
end

open Finset
noncomputable section
namespace MOthree.Mark
variable (labels : ℕ → ℕ → ℕ → ℕ → Fin 6)
variable {r n : ℕ}


open scoped Classical
variable {m : ℕ}

lemma value_inj (v : ℕ) (f : Fin m ↪ Fin n) (s t : Slot r m) :
    value v (f ∘ s) (f ∘ t) = value v s t := by
  have eq : equalSlots (f ∘ s) (f ∘ t) = equalSlots s t := by
    ext i; simp [equalSlots]
  have sep : separated (f ∘ s) (f ∘ t) ↔ separated s t := by
    simp [separated]
  simp only [value,eq,sep]

lemma role_inj (f : Fin m ↪ Fin n) (A B : Edge m) (s : Slot r m) :
    role labels (A.map f) (B.map f) (f ∘ s) = role labels A B s := by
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

lemma gram_inj (v r : ℕ) (H : Block) (f : Fin m ↪ Fin n) (A B C D : Edge m) :
    gram labels v r H (A.map f) (B.map f) (C.map f) (D.map f) = gram labels v r H A B C D := by
  have hi : Function.Injective (fun s : Slot r m => f ∘ s) := by
    intro s t h
    exact funext (fun i => f.injective (congrFun h i))
  simp only [gram,← map_union,slots_inj,sum_image hi.injOn,value_inj,role_inj]

end MOthree.Mark
end

noncomputable section
namespace MOtie
variable (labels : ℕ → ℕ → ℕ → ℕ → Fin 6)
open Finset MOthree.Mark

def weight (h : ℝ) (r j : ℕ) :=
  (-h)^(r-j) * ∏ i ∈ range j, (1+((3:ℝ)-2*r+i)*h)

open scoped Classical in
def K {r m : ℕ} (h : ℝ) (s t : Slot r m) : ℝ :=
  if separated s t then weight h r (equalSlots s t).card else 0

def kernel4 {m : ℕ} (h : ℝ) (H : ℕ → Block) (a b c d : Edge m) : ℝ :=
  ∑ r ∈ range 5, ∑ s ∈ slots r (a ∪ b), ∑ t ∈ slots r (c ∪ d),
    H r (role labels a b s) (role labels c d t) * K h s t

def difference {m : ℕ} (p h L : ℝ) (H : ℕ → Block) (a b c d : Edge m) :=
  L*qLaw p h (a ∪ b).card*qLaw p h (c ∪ d).card -
    qLaw p h ((a ∪ b) ∪ (c ∪ d)).card - kernel4 labels h H a b c d

def certified (p h L : ℝ) : Prop :=
  ∃ H : ℕ → Block, (∀ r, r < 5 → Positive (H r)) ∧
    ∀ a b c d : Edge 8, a.card = 2 → b.card = 2 → c.card = 2 → d.card = 2 →
      difference labels p h L H a b c d + difference labels p h L H a c b d +
        difference labels p h L H a d b c = 0

def chart (p h L : ℝ) : Prop :=
  L = 1 ∨ ∃ B C : ℝ, 0 < triMoment p h 1 B C 2 ∧
    L = triMoment p h 1 B C 4 / (triMoment p h 1 B C 2)^2

end MOtie
end

noncomputable section
namespace MOtie
variable (labels : ℕ → ℕ → ℕ → ℕ → Fin 6)
open Finset MOthree.Mark
variable {m n r : ℕ}

lemma shifted_factor (h : ℝ) (hn : 2*r ≤ n) (hh : ((n:ℝ)-2)*h=1) (j : ℕ) :
    h^j*((n+j-2*r).descFactorial j : ℝ) =
      ∏ i ∈ range j, (1+((3:ℝ)-2*r+i)*h) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hn' : n + (j + 1) - 2*r = (n+j-2*r)+1 := by omega
    have he : h*((n+j-2*r+1:ℕ):ℝ) = 1+((3:ℝ)-2*r+j)*h := by
      rw [Nat.cast_add,Nat.cast_sub (by omega : 2*r ≤ n+j)]
      push_cast
      linarith only [hh]
    rw [prod_range_succ,← ih,← he,hn',Nat.succ_descFactorial_succ,Nat.cast_mul,pow_succ]
    ring

lemma scale_value (h : ℝ) (hn : 2*r ≤ n) (hh : ((n:ℝ)-2)*h=1) (s t : Slot r m) :
    K h s t = h^r*value n s t := by
  classical
  have hle : (equalSlots s t).card ≤ r := by
    simpa using (card_le_univ (equalSlots s t))
  unfold K value
  by_cases hs : separated s t
  · rw [if_pos hs,if_pos hs,weight,← shifted_factor h hn hh]
    have hp := pow_add h (r-(equalSlots s t).card) (equalSlots s t).card
    rw [Nat.sub_add_cancel hle] at hp
    rw [hp,show -h=(-1:ℝ)*h by ring,mul_pow]
    ring
  · rw [if_neg hs,if_neg hs,mul_zero]

lemma kernel_scaled (h : ℝ) (hn : 8 ≤ n) (hh : ((n:ℝ)-2)*h=1) (H : ℕ → Block)
    (a b c d : Edge m) :
    kernel4 labels h H a b c d = ∑ r ∈ range 5, h^r*gram labels n r (H r) a b c d := by
  unfold kernel4 gram
  refine sum_congr rfl fun i hi => ?_
  have hp := mem_range.mp hi
  simp only [scale_value h (show 2*i ≤ n by omega) hh,mul_sum,mul_left_comm]

lemma diff_map (p h L : ℝ) (hn : 8 ≤ n) (hh : ((n:ℝ)-2)*h=1)
    (H : ℕ → Block) (f : Fin m ↪ Fin n) (a b c d : Edge m) :
    difference labels p h L H (a.map f) (b.map f) (c.map f) (d.map f) =
      difference labels p h L H a b c d := by
  simp only [difference,kernel_scaled labels h hn hh,← map_union,card_map,gram_inj]

lemma supported (a b c d : Edge n) (hn : 8 ≤ n)
    (ha : a.card=2) (hb : b.card=2) (hc : c.card=2) (hd : d.card=2) :
    ∃ (f : Fin 8 ↪ Fin n) (A B C D : Edge 8),
      A.map f = a ∧ B.map f = b ∧ C.map f = c ∧ D.map f = d := by
  let U := (a ∪ b) ∪ (c ∪ d)
  have hU : U.card ≤ 8 := by
    unfold U
    have h1 := card_union_le (a ∪ b) (c ∪ d)
    have h2 := card_union_le a b
    have h3 := card_union_le c d
    omega
  obtain ⟨V,hUV,_,hV⟩ := exists_subsuperset_card_eq (subset_univ U) hU
    (by simpa using hn)
  let g := (equivFinOfCardEq hV).symm
  let f := g.toEmbedding.trans (Function.Embedding.subtype _)
  have pull (a : Edge n) (ha : a ⊆ U) :
      ∃ A : Edge 8, A.map f = a := by
    refine ⟨univ.filter (fun i => f i ∈ a),?_⟩
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      exact (mem_filter.mp hj).2
    · intro hi
      obtain ⟨j,hj⟩ := g.surjective ⟨i,hUV (ha hi)⟩
      have he : f j = i := congrArg Subtype.val hj
      exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,he.symm ▸ hi⟩,he⟩
  obtain ⟨A,hA⟩ := pull a (by unfold U; exact (subset_union_left).trans subset_union_left)
  obtain ⟨B,hB⟩ := pull b (by unfold U; exact (subset_union_right).trans subset_union_left)
  obtain ⟨C,hC⟩ := pull c (by unfold U; exact (subset_union_left).trans subset_union_right)
  obtain ⟨D,hD⟩ := pull d (by unfold U; exact (subset_union_right).trans subset_union_right)
  exact ⟨f,A,B,C,D,hA,hB,hC,hD⟩

end MOtie
end

noncomputable section
namespace MOtie
variable (labels : ℕ → ℕ → ℕ → ℕ → Fin 6)
open Finset MOthree.Mark
variable {n : ℕ}

-- Prior permutation and contraction identities from the triple proof.
abbrev Quart (n : ℕ) := Edge n → Edge n → Edge n → Edge n → ℝ

lemma swap23 (E : Finset (Edge n)) (w : Edge n → ℝ) (F : Quart n) :
    quad4 E w (fun a b c d => F a c b d) = quad4 E w F := by
  unfold quad4
  refine sum_congr rfl (fun a _ => ?_)
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring)))

lemma rotate234 (E : Finset (Edge n)) (w : Edge n → ℝ) (F : Quart n) :
    quad4 E w (fun a b c d => F a d b c) = quad4 E w F := by
  unfold quad4
  refine sum_congr rfl (fun a _ => ?_)
  calc
    _ = ∑ b ∈ E, ∑ d ∈ E, ∑ c ∈ E, F a d b c*w a*w b*w c*w d :=
      sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring)))

lemma quad4_zero (E : Finset (Edge n)) (w : Edge n → ℝ) (F : Quart n)
    (h : ∀ a ∈ E, ∀ b ∈ E, ∀ c ∈ E, ∀ d ∈ E, F a b c d+F a c b d+F a d b c=0) :
    quad4 E w F = 0 := by
  have hz : quad4 E w (fun a b c d => F a b c d+F a c b d+F a d b c) = 0 := by
    refine sum_eq_zero (fun a ha => sum_eq_zero (fun b hb => sum_eq_zero (fun c hc =>
      sum_eq_zero (fun d hd => ?_))))
    dsimp only
    rw [h a ha b hb c hc d hd]
    ring
  have h1 := swap23 E w F
  have h2 := rotate234 E w F
  simp only [quad4,add_mul,sum_add_distrib] at hz h1 h2 ⊢
  linarith only [hz,h1,h2]

def quad2 (E : Finset (Edge n)) (z : Edge n → ℝ) (F : Edge n → Edge n → ℝ) :=
  ∑ A ∈ E, ∑ B ∈ E, F A B*z A*z B

lemma split4 (E : Finset (Edge n)) (z : Edge n → ℝ)
    (F : Edge n → Edge n → ℝ) (l : ℝ) :
    quad4 E z (fun a b c d => l*F a b*F c d) = l*(quad2 E z F)^2 := by
  unfold quad4 quad2
  rw [pow_two]
  simp only [mul_sum,sum_mul]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ =>
    sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))))



lemma compact_bound (hn : 8 ≤ n) (p h L : ℝ) (hh : h=1/((n:ℝ)-2))
    (cert : certified labels p h L) (w : Finset (Fin n) → ℝ) :
    form4 p h w ≤ L*(form2 p h w)^2 := by
  obtain ⟨H,hH,hF⟩ := cert
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn
  have ph : 0 < (n:ℝ)-2 := by linarith only [hn']
  have hr : 0 ≤ h := hh.symm ▸ (one_div_nonneg.mpr ph.le)
  have hx : ((n:ℝ)-2)*h=1 := by rw [hh]; exact mul_one_div_cancel ph.ne'
  let E := (univ : Edge n).powersetCard 2
  have hz : quad4 E w (difference labels p h L H) = 0 := by
    refine quad4_zero E w _ ?_
    intro a ha b hb c hc d hd
    obtain ⟨f,A,B,C,D,rfl,rfl,rfl,rfl⟩ := supported a b c d hn
      (mem_powersetCard.mp ha).2 (mem_powersetCard.mp hb).2
      (mem_powersetCard.mp hc).2 (mem_powersetCard.mp hd).2
    simp only [diff_map labels p h L hn hx]
    exact hF A B C D (by simpa using (mem_powersetCard.mp ha).2)
      (by simpa using (mem_powersetCard.mp hb).2)
      (by simpa using (mem_powersetCard.mp hc).2)
      (by simpa using (mem_powersetCard.mp hd).2)
  have hp : 0 ≤ quad4 E w (kernel4 labels h H) := by
    have he : kernel4 labels (m:=n) h H =
        fun a b c d => ∑ r ∈ range 5, h^r*gram labels n r (H r) a b c d := by
      funext a b c d
      exact kernel_scaled labels h hn hx H a b c d
    rw [he,quad4_sum E w _ (fun r a b c d => h^r*gram labels n r (H r) a b c d)]
    refine sum_nonneg (fun r hr' => ?_)
    have hm := mul_nonneg (pow_nonneg hr r) (gram_pos labels r (H r) (hH r (mem_range.mp hr')) E w)
    simpa only [quad4,mul_sum,mul_assoc] using hm
  have he : L*(form2 p h w)^2 - form4 p h w - quad4 E w (kernel4 labels h H) = 0 := by
    change L*(quad2 E w (fun a b => qLaw p h (a∪b).card))^2 -
      form4 p h w - quad4 E w (kernel4 labels h H) = 0
    rw [← split4]
    simpa only [quad4,difference,form4,E,sub_mul,sum_sub_distrib] using hz
  linarith only [he,hp]

end MOtie
end

open Finset OMA.S_mo_506044
noncomputable section
namespace MOtie
variable (labels : ℕ → ℕ → ℕ → ℕ → Fin 6)
variable {n k : ℕ}

/-- Number of blocks containing a fixed r-set, including the case k < r. -/
def extCount (n k r : ℕ) : ℝ :=
  if r ≤ k then ((n-r).choose (k-r) : ℝ) else 0

lemma count_succ (r : ℕ) (hr : r < n) :
    extCount n k (r+1) = extCount n k r * ((k:ℝ)-r) / ((n:ℝ)-r) := by
  unfold extCount
  rcases lt_trichotomy r k with h|h|h
  · rw [if_pos (show r + 1 ≤ k by omega), if_pos h.le]
    have hn : ((n:ℝ) - r) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hr.ne')
    apply (eq_div_iff hn).mpr
    have key := Nat.add_one_mul_choose_eq (n-(r+1)) (k-(r+1))
    rw [show n-(r+1)+1=n-r by omega,show k-(r+1)+1=k-r by omega] at key
    rw [← Nat.cast_sub hr.le, ← Nat.cast_sub h.le, mul_comm _ ((n-r:ℕ):ℝ)]
    exact_mod_cast key
  · subst k
    simp
  · rw [if_neg (by omega), if_neg (by omega),zero_mul,zero_div]


/-- The coefficient product counts extensions for every union size from 2 to n.
It vanishes at sizes greater than k, including the boundary k = 4. -/
theorem countLaw_core (hn : 2 < n) (hk : 2 ≤ k) (p h : ℝ)
    (hh : h = 1 / ((n : ℝ)-2)) (hp : p = ((k : ℝ)-2)*h)
    (r : ℕ) (hr : 2 ≤ r) (hr' : r ≤ n) :
    extCount n k r = ((n-2).choose (k-2) : ℝ) * qLaw p h r := by
  induction r, hr using Nat.le_induction with
  | base => simp [extCount,hk,qLaw]
  | succ r hr ih =>
    have he : (p - (r-2 : ℕ)*h)/(1 - (r-2 : ℕ)*h) =
        ((k:ℝ)-r)/((n:ℝ)-r) := by
      have hnr : (n:ℝ)-r ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show r < n by omega).ne')
      have hn2 : (n:ℝ)-2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn.ne')
      rw [hp, hh, Nat.cast_sub hr, Nat.cast_ofNat]
      rw [show ((k:ℝ)-2)*(1/((n:ℝ)-2)) - (r-2:ℝ)*(1/((n:ℝ)-2)) =
          ((k:ℝ)-r)/((n:ℝ)-2) by ring,
          show 1 - (r-2:ℝ)*(1/((n:ℝ)-2)) = ((n:ℝ)-r)/((n:ℝ)-2) by
            field_simp; ring]
      field_simp
    rw [count_succ r (by omega), ih (by omega)]
    unfold qLaw
    rw [show r+1-2 = r-2+1 by omega, prod_range_succ, he]
    ring

theorem countLaw (hk : 3 ≤ k) (hn : 2*k+2 ≤ n) (p h : ℝ)
    (hh : h = 1 / ((n : ℝ)-2)) (hp : p = ((k : ℝ)-2)*h)
    (r : ℕ) (hr : 2 ≤ r) (hr' : r ≤ 8) :
    ((n-r).choose (k-r) : ℝ) * (if r ≤ k then 1 else 0) =
      ((n-2).choose (k-2) : ℝ) * qLaw p h r := by
  rw [← countLaw_core (by omega) (by omega) p h hh hp r hr (by omega)]
  by_cases hc : r ≤ k <;> simp [extCount,hc]

end MOtie
end

open Finset OMA.S_mo_506044
noncomputable section
namespace MOtie
variable (labels : ℕ → ℕ → ℕ → ℕ → Fin 6)
variable {n k : ℕ}

lemma extend_score (hk : 3 ≤ k) (hn : 2*k+2 ≤ n) (p t : ℝ)
    (hh : t = 1 / ((n : ℝ)-2)) (hp : p = ((k : ℝ)-2)*t) (D : Finset (Fin n))
    (h : 2 ≤ D.card) (h' : D.card ≤ 8) (c : ℝ) :
    (∑ W ∈ (univ : Finset (Fin n)).powersetCard k, if D ⊆ W then c else 0) =
      ((n-2).choose (k-2):ℝ) * (qLaw p t D.card * c) := by
  rw [← mul_assoc, ← countLaw_core (by omega) (by omega) p t hh hp D.card h (by omega), ← sum_filter, sum_const, nsmul_eq_mul]
  unfold extCount
  split
  · next ht =>
      rw [card_filter_powersetCard_subset D _ k (subset_univ _) ht, card_univ, Fintype.card_fin]
  · next ht =>
      have he : (((univ : Finset (Fin n)).powersetCard k).filter (D ⊆ ·)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro W hW
        obtain ⟨hW,hd⟩ := mem_filter.mp hW
        exact ht ((card_le_card hd).trans_eq (mem_powersetCard.mp hW).2)
      simp [he]

lemma block_sum (W : Finset (Fin n)) (w : Finset (Fin n) → ℝ) :
    ∑ e ∈ W.powersetCard 2, w e =
      ∑ e ∈ (univ : Finset (Fin n)).powersetCard 2, if e ⊆ W then w e else 0 := by
  rw [← sum_filter]
  exact sum_congr (by ext e; simp [and_comm]) (fun _ _ => rfl)

lemma sq_block (W : Finset (Fin n)) (w : Finset (Fin n) → ℝ) :
    (∑ e ∈ W.powersetCard 2, w e)^2 =
      ∑ A ∈ (univ : Finset (Fin n)).powersetCard 2,
        ∑ B ∈ (univ : Finset (Fin n)).powersetCard 2, if A ∪ B ⊆ W then w A*w B else 0 := by
  rw [block_sum, sq, sum_mul]
  refine sum_congr rfl fun A _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun B _ => ?_
  by_cases ha : A ⊆ W <;> by_cases hb : B ⊆ W <;> simp [ha,hb,union_subset_iff]

lemma fourth_block (W : Finset (Fin n)) (w : Finset (Fin n) → ℝ) :
    (∑ e ∈ W.powersetCard 2, w e)^4 =
      ∑ A ∈ (univ : Finset (Fin n)).powersetCard 2,
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard 2,
      ∑ C ∈ (univ : Finset (Fin n)).powersetCard 2,
      ∑ D ∈ (univ : Finset (Fin n)).powersetCard 2,
        if A ∪ B ∪ C ∪ D ⊆ W then w A*w B*w C*w D else 0 := by
  rw [show (4:ℕ)=2+2 by rfl, pow_add, sq_block,sum_mul]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun B _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun C _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun D _ => ?_
  rw [union_assoc (A ∪ B) C D]
  have h : A ∪ B ∪ (C ∪ D) ⊆ W ↔ A ∪ B ⊆ W ∧ C ∪ D ⊆ W := union_subset_iff
  simp only [h]
  by_cases ha : A ∪ B ⊆ W <;> by_cases hb : C ∪ D ⊆ W <;> simp [ha,hb,mul_assoc]

theorem normalized2 (hk : 3 ≤ k) (hn : 2*k+2 ≤ n) (p h : ℝ)
    (hh : h = 1 / ((n : ℝ)-2)) (hp : p = ((k : ℝ)-2)*h)
    (w : Finset (Fin n) → ℝ) :
    moment k 2 w = ((n-2).choose (k-2) : ℝ) * form2 p h w := by
  unfold form2
  unfold moment
  simp_rw [sq_block]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun A ha => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun B hb => ?_
  have h1 : 2 ≤ (A ∪ B).card := (mem_powersetCard.mp ha).2.symm.le.trans (card_le_card subset_union_left)
  have h2 := card_union_le A B
  rw [(mem_powersetCard.mp ha).2, (mem_powersetCard.mp hb).2] at h2
  rw [extend_score hk hn p h hh hp _ h1 (by omega), mul_assoc (qLaw _ _ _)]

theorem normalized4 (hk : 3 ≤ k) (hn : 2*k+2 ≤ n) (p h : ℝ)
    (hh : h = 1 / ((n : ℝ)-2)) (hp : p = ((k : ℝ)-2)*h)
    (w : Finset (Fin n) → ℝ) :
    moment k 4 w = ((n-2).choose (k-2) : ℝ) * form4 p h w := by
  unfold form4
  unfold moment
  simp_rw [fourth_block]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun A ha => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun B hb => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun C hc => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun D hd => ?_
  have h1 : 2 ≤ (A ∪ B ∪ C ∪ D).card :=
    (mem_powersetCard.mp hd).2.symm.le.trans (card_le_card subset_union_right)
  have h2 := card_union_le A B
  have h3 := card_union_le (A ∪ B) C
  have h4 := card_union_le (A ∪ B ∪ C) D
  rw [(mem_powersetCard.mp ha).2,(mem_powersetCard.mp hb).2] at h2
  rw [(mem_powersetCard.mp hc).2] at h3
  rw [(mem_powersetCard.mp hd).2] at h4
  rw [extend_score hk hn p h hh hp _ h1 (by omega)]
  rw [← union_assoc (A ∪ B) C D]
  simp only [mul_assoc]

end MOtie
end

open Finset OMA.S_mo_506044

noncomputable section
namespace MOtie
variable (labels : ℕ → ℕ → ℕ → ℕ → Fin 6)
variable {n : ℕ}

lemma marked_count (A : Finset (Fin n)) (k i : ℕ) (hi : i ≤ k) :
    (((univ : Finset (Fin n)).powersetCard k).filter
      (fun W => (W ∩ A).card = i)).card =
        A.card.choose i * (n - A.card).choose (k-i) := by
  have ht (W : Finset (Fin n)) : W ∩ A ∪ (W ∩ Aᶜ) = W := by
    ext x; simp; tauto
  have hu (s t : Finset (Fin n)) (hs : s ⊆ A) (ht : t ⊆ Aᶜ) :
      (s ∪ t) ∩ A = s ∧ (s ∪ t) ∩ Aᶜ = t := by
    have h (x : Fin n) : x ∈ t → x ∉ A := by simpa using (@ht x)
    constructor <;> ext x <;> simp <;> grind
  have hd (s t : Finset (Fin n)) (hs : s ⊆ A) (ht : t ⊆ Aᶜ) :
      Disjoint s t := by
    rw [disjoint_left]
    intro x hx hxt
    exact (mem_compl.mp (ht hxt)) (hs hx)
  have cc : (Aᶜ).card = n-A.card := by rw [Finset.card_compl, Fintype.card_fin]
  rw [← cc, ← card_powersetCard, ← card_powersetCard, ← card_product]
  apply card_bij (fun W _ => (W ∩ A,W ∩ Aᶜ))
  · intro W hW
    obtain ⟨hW,he⟩ := mem_filter.mp hW
    have hcard := card_union_of_disjoint
      (hd (W ∩ A) (W ∩ Aᶜ) inter_subset_right inter_subset_right)
    rw [ht, he, (mem_powersetCard.mp hW).2] at hcard
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,he⟩,
      mem_powersetCard.mpr ⟨inter_subset_right, by change (W ∩ Aᶜ).card = k-i; omega⟩⟩
  · intro W _ Z _ h
    simpa only [ht] using congrArg (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ∪ p.2) h
  · rintro ⟨s,t⟩ hst
    obtain ⟨h1,h2⟩ := mem_product.mp hst
    obtain ⟨hs,es⟩ := mem_powersetCard.mp h1
    obtain ⟨ht,et⟩ := mem_powersetCard.mp h2
    obtain ⟨e,f⟩ := hu s t hs ht
    refine ⟨s ∪ t, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩,?_⟩
    · rw [card_union_of_disjoint (hd s t hs ht),es,et]; omega
    · rw [e,es]
    · simp only [e,f]

lemma profile_evaluate (A W : Finset (Fin n)) (h A₀ B₀ C₀ : ℝ) :
    ∑ e ∈ W.powersetCard 2, profile A h A₀ B₀ C₀ e =
      (W.card.choose 2 : ℝ) * (h*B₀+2*h^2*C₀) + ((W ∩ A).card.choose 2 : ℝ)*(A₀+h*B₀)
        + ((W.card-(W ∩ A).card).choose 2 : ℝ)*(-(h*B₀)) := by
  have dis (e : Finset (Fin n)) : Disjoint e A ↔ e ⊆ Aᶜ := by
    simp [Finset.disjoint_left,Finset.subset_iff]
  have count (s : Finset (Fin n)) (z : ℝ) :
      (∑ e ∈ W.powersetCard 2, if e ⊆ s then z else 0) =
        ((W ∩ s).card.choose 2 : ℝ) * z := by
    have h : ((W.powersetCard 2).filter fun e => e ⊆ s) =
        (W ∩ s).powersetCard 2 := by
      ext; simp [Finset.subset_inter_iff]; tauto
    rw [← sum_filter,h,sum_const,card_powersetCard,nsmul_eq_mul]
  have wc : (W ∩ Aᶜ).card = W.card - (W ∩ A).card := by
    have hu : W ∩ A ∪ (W ∩ Aᶜ) = W := by ext; simp; tauto
    have hd : Disjoint (W ∩ A) (W ∩ Aᶜ) := by
      rw [disjoint_left]; simp; grind
    have hcard := card_union_of_disjoint hd
    rw [hu] at hcard; omega
  trans ∑ e ∈ W.powersetCard 2, (h*B₀+2*h^2*C₀ + (if e ⊆ A then A₀+h*B₀ else 0) +
    (if e ⊆ Aᶜ then -(h*B₀) else 0))
  · refine sum_congr rfl fun e he => ?_
    unfold profile
    simp only [dis]
    by_cases hx : e ⊆ A
    · have ne : ¬e ⊆ Aᶜ := by
        intro h'
        obtain ⟨x,hx₁⟩ := Finset.card_pos.mp (show 0 < e.card by rw [(mem_powersetCard.mp he).2]; decide)
        exact (mem_compl.mp (h' hx₁)) (hx hx₁)
      rw [if_pos hx,if_pos hx,if_neg ne]; ring
    · by_cases z : e ⊆ Aᶜ <;> simp [hx,z]
  · rw [sum_add_distrib,sum_add_distrib,count,count,wc,sum_const,nsmul_eq_mul,card_powersetCard]


lemma profile_score {k : ℕ} (S W : Finset (Fin n)) (hw : W.card = k)
    (p h A B C : ℝ) (hp : p = ((k:ℝ)-2)*h) :
    ∑ e ∈ W.powersetCard 2, profile S h A B C e =
      score p h A B C (W ∩ S).card := by
  have hi : (W ∩ S).card ≤ k := hw ▸ card_le_card inter_subset_left
  rw [profile_evaluate,hw,hp,score]
  simp only [Nat.cast_choose_two,Nat.cast_sub hi]
  ring

lemma profile_split {k : ℕ} (hk : 3 ≤ k) (S : Finset (Fin n)) (hS : S.card = 3)
    (p h A B C : ℝ) (hp : p = ((k:ℝ)-2)*h) (q : ℕ) :
    moment k q (profile S h A B C) =
      let F := score p h A B C
      ((n-3).choose k : ℝ) * (F 0)^q + 3*((n-3).choose (k-1) : ℝ) * (F 1)^q +
        3*((n-3).choose (k-2) : ℝ) * (F 2)^q + ((n-3).choose (k-3) : ℝ) * (F 3)^q := by
  let T := (univ : Finset (Fin n)).powersetCard k
  let F := score p h A B C
  let f (W : Finset (Fin n)) := (W ∩ S).card
  have hf : ∀ W ∈ T, f W ∈ range 4 := by
    intro W _
    have : (W ∩ S).card ≤ S.card := card_le_card inter_subset_right
    rw [mem_range]; unfold f; omega
  unfold moment
  rw [← sum_fiberwise_of_maps_to hf]
  trans ∑ i ∈ range 4, ((3:ℕ).choose i : ℝ)*((n-3).choose (k-i) : ℝ)*F i^q
  · refine sum_congr rfl fun i hi => ?_
    have hc := marked_count S k i (by have := mem_range.mp hi; omega)
    rw [hS] at hc
    trans ∑ _W ∈ T.filter (fun W => f W = i), F i^q
    · refine sum_congr rfl fun W hW => ?_
      obtain ⟨hw,he⟩ := mem_filter.mp hW
      unfold f at he
      rw [profile_score S W (mem_powersetCard.mp hw).2 p h A B C hp,he]
    · rw [sum_const,nsmul_eq_mul,hc,Nat.cast_mul]
  · simp [sum_range_succ,F]


end MOtie
end

open Finset OMA.S_mo_506044
noncomputable section
namespace MOtie
variable (labels : ℕ → ℕ → ℕ → ℕ → Fin 6)

lemma triple_counts {n k : ℕ} (hk : 3 ≤ k) (hn : 2*k+2 ≤ n)
    (p h : ℝ) (hh : h = 1 / ((n:ℝ)-2)) (hp : p = ((k:ℝ)-2)*h) :
    let N := ((n-2).choose (k-2) : ℝ)
    ((n-3).choose k : ℝ) = N * ((1-p)*(1-p-h)*(1-p-2*h) / ((p+h)*(p+2*h))) ∧
    ((n-3).choose (k-1) : ℝ) = N * ((1-p)*(1-p-h) / (p+h)) ∧
    ((n-3).choose (k-2) : ℝ) = N * (1-p) ∧
    ((n-3).choose (k-3) : ℝ) = N * p := by
  let N := ((n-2).choose (k-2) : ℝ)
  let c2 := ((n-3).choose (k-2) : ℝ)
  let c1 := ((n-3).choose (k-1) : ℝ)
  have en : (n:ℝ) > 2 := by exact_mod_cast (show 2 < n by omega)
  have ek : (k:ℝ) ≥ 3 := by exact_mod_cast hk
  have hpos : 0 < h := hh.symm ▸ one_div_pos.mpr (sub_pos.mpr en)
  have ppos : 0 < p := by rw [hp]; exact mul_pos (by linarith) hpos
  have h0 : ((n:ℝ)-2)*h = 1 := by rw [hh]; field_simp [sub_ne_zero.mpr en.ne']
  have hc2 : c2 * ((n:ℝ)-2) = N * ((n:ℝ)-k) := by
    have hz := Nat.choose_mul_succ_eq (n-3) (k-2)
    rw [show n-3+1 = n-2 by omega, show n-2-(k-2) = n-k by omega] at hz
    have hz' := congrArg (fun x : ℕ => (x:ℝ)) hz
    simpa only [N,c1,c2,Nat.cast_mul,Nat.cast_sub (by omega : 2 ≤ n),
      Nat.cast_sub (by omega : k ≤ n),Nat.cast_ofNat,Nat.cast_one] using hz'
  have hc1 : c1 * ((k:ℝ)-1) = c2 * ((n:ℝ)-k-1) := by
    have hz := Nat.choose_succ_right_eq (n-3) (k-2)
    rw [show k-2+1 = k-1 by omega, show n-3-(k-2) = n-k-1 by omega] at hz
    have hz' := congrArg (fun x : ℕ => (x:ℝ)) hz
    simpa only [N,c1,c2,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ k),
      Nat.cast_sub (by omega : k ≤ n),
      Nat.cast_sub (by omega : 1 ≤ n-k),Nat.cast_ofNat,Nat.cast_one] using hz'
  have hc0 : ((n-3).choose k : ℝ) * (k:ℝ) = c1 * ((n:ℝ)-k-2) := by
    have hz := Nat.choose_succ_right_eq (n-3) (k-1)
    rw [show k-1+1 = k by omega, show n-3-(k-1) = n-k-2 by omega] at hz
    have hz' := congrArg (fun x : ℕ => (x:ℝ)) hz
    simpa only [N,c1,c2,Nat.cast_mul,Nat.cast_sub (by omega : k ≤ n),
      Nat.cast_sub (by omega : 2 ≤ n-k),Nat.cast_ofNat,Nat.cast_one] using hz'
  have h2 : c2 = N * (1-p) := by
    rw [hp]
    linear_combination h * hc2 + (N-c2)*h0
  have h1 : c1 = N * ((1-p)*(1-p-h) / (p+h)) := by
    have eq : c1 * (p+h) = c2 * (1-p-h) := by
      rw [hp]
      linear_combination h * hc1 + c2*h0
    rw [← mul_div_assoc]
    apply (eq_div_iff (by positivity : p+h ≠ 0)).mpr
    rw [eq,h2]; ring
  refine ⟨?_,h1,h2,?_⟩
  · have eq : ((n-3).choose k : ℝ)*(p+2*h) = c1 * (1-p-2*h) := by
      rw [hp]
      linear_combination h * hc0 + c1*h0
    rw [← mul_div_assoc, ← div_div]
    apply (eq_div_iff (by positivity : p+2*h ≠ 0)).mpr
    rw [eq,h1]; ring
  · have hz := Nat.choose_succ_succ' (n-3) (k-3)
    rw [show n-3+1=n-2 by omega, show k-3+1=k-2 by omega] at hz
    have hz' : N = ((n-3).choose (k-3) : ℝ) + c2 := by
      unfold N c2
      exact_mod_cast hz
    change _ = N * p
    linear_combination -hz' - h2

theorem triple_value {n k : ℕ} (hk : 3 ≤ k) (hn : 2*k+2 ≤ n)
    (S : Finset (Fin n)) (hS : S.card = 3) (p h A B C : ℝ)
    (hh : h = 1 / ((n:ℝ)-2)) (hp : p = ((k:ℝ)-2)*h) (q : ℕ) :
    moment k q (profile S h A B C) = ((n-2).choose (k-2) : ℝ) * triMoment p h A B C q := by
  obtain ⟨h0,h1,h2,h3⟩ := triple_counts hk hn p h hh hp
  rw [profile_split (by omega) S hS p h A B C hp q]
  simp only [h0,h1,h2,h3,triMoment]
  ring

end MOtie
end

open Finset OMA.S_mo_506044
noncomputable section
namespace MOtie
variable (labels : ℕ → ℕ → ℕ → ℕ → Fin 6)

/-- The upper estimate uses arbitrary real edge weights and no symmetry of w. -/
lemma comparison {n k : ℕ} (hk : 3 ≤ k) (hn : 2*k+2 ≤ n) (p h L : ℝ)
    (hh : h = 1/((n:ℝ)-2)) (hp : p = ((k:ℝ)-2)*h) (cert : certified labels p h L)
    (w : Finset (Fin n) → ℝ) :
    moment k 4 w ≤ (L / ((n-2).choose (k-2) : ℝ))*(moment k 2 w)^2 := by
  let N := ((n-2).choose (k-2) : ℝ)
  have hN : 0 < N := by
    unfold N
    exact_mod_cast Nat.choose_pos (show k-2 ≤ n-2 by omega)
  rw [normalized4 hk hn p h hh hp, normalized2 hk hn p h hh hp]
  refine (mul_le_mul_of_nonneg_left (compact_bound labels (by omega) p h L hh cert w) hN.le).trans_eq ?_
  change N*(L*(form2 p h w)^2) = L/N*(N*form2 p h w)^2
  field_simp

/-- Recover the actual maximizer. L=1 uses one pair. The other case uses a triangle. -/
theorem chart_optimal {n k : ℕ} (hk : 3 ≤ k) (hn : 2*k+2 ≤ n) (p h L : ℝ)
    (hh : h = 1/((n:ℝ)-2)) (hp : p = ((k:ℝ)-2)*h)
    (hl : chart p h L) (cert : certified labels p h L) :
    ∃ (A : Finset (Fin n)) (u t z : ℝ),
      let w := fun e : Finset (Fin n) => if e ⊆ A then u else if Disjoint e A then z else t
      0 < moment k 2 w ∧ IsLeast (admissible n k) (moment k 4 w / moment k 2 w ^ 2) := by
  let N := ((n-2).choose (k-2) : ℝ)
  have hN : 0 < N := by
    unfold N
    exact_mod_cast Nat.choose_pos (show k-2 ≤ n-2 by omega)
  have best (w : Finset (Fin n) → ℝ) (hw : 0 < moment k 2 w)
      (eq : moment k 4 w / moment k 2 w ^ 2 = L/N) :
      IsLeast (admissible n k) (moment k 4 w / moment k 2 w ^ 2) := by
    refine SliceSharp.least w hw ?_
    rw [eq]
    exact comparison labels hk hn p h L hh hp cert
  rcases hl with hL|⟨B,C,h2,hL⟩
  · obtain ⟨A,_,ha⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := 2)
      (by simpa using (show 2 ≤ n by omega))
    have he (q : ℕ) (hq : q ≠ 0) : moment k q (twoClass A 0 0) = N :=
      McKayPrior.single_moment A ha (by omega) q hq
    have h2 : 0 < moment k 2 (twoClass A 0 0) := by rw [he 2 (by decide)]; exact hN
    refine ⟨A,1,0,0,h2,best (twoClass A 0 0) h2 ?_⟩
    rw [he 4 (by decide), he 2 (by decide),hL]
    field_simp
  · obtain ⟨A,_,ha⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := 3)
      (by simpa using (show 3 ≤ n by omega))
    have he (q : ℕ) := triple_value hk hn A ha p h 1 B C hh hp q
    have hv : 0 < moment k 2 (profile A h 1 B C) := by
      rw [he 2]
      exact mul_pos hN h2
    refine ⟨A,1+2*h*B+2*h^2*C,h*B+2*h^2*C,2*h^2*C,hv,best (profile A h 1 B C) hv ?_⟩
    rw [he 4,he 2,hL]
    change (N*triMoment p h 1 B C 4)/(N*triMoment p h 1 B C 2)^2 =
      triMoment p h 1 B C 4/(triMoment p h 1 B C 2)^2/N
    field_simp

end MOtie
end

theorem OMA.solution : OMA.R_mo_506044_R4_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  exact fun labels n k hk hn p h L hh hp hl hc => MOtie.chart_optimal labels hk hn p h L hh hp hl hc
