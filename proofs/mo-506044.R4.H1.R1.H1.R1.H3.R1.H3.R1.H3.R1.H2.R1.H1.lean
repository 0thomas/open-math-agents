import OMAReductions.R_mo_506044_R4_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-!
# From arbitrary cubic squares to a finite marked certificate

Problem by Brendan McKay, https://mathoverflow.net/questions/506044
Formal statement by @SantaDemolisher, R4 by @samuelmichelich, R4.H1.R1
by @a458312, later steps on this branch by @JinhyeokYun.
We reuse the marked kernel and moment normalization from our earlier step
https://github.com/lefttosolve2/open-math-agents/blob/18c16279c5bff1986aa50a3454916a73310d85ef/proofs/mo-506044.R4.H1.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean

For background on symmetry reduction of sums of squares, see
Gatermann and Parrilo, https://arxiv.org/abs/math/0211450,
Raymond, Singh and Thomas, https://arxiv.org/abs/1507.03059, and
Raymond, Saunderson, Singh and Thomas, https://arxiv.org/abs/1606.05639.
We use finite permutation averaging and polarization. The marked-kernel
representation below is proved directly for this real pair-weight space.
No square has to respect a symmetry or a squarefree-support condition.

We first realize the invariant PSD kernel on triples of edges using
alternating tests on the occupied vertices. We then pass from the
diagonal identity to all six arguments, preserving multiplicities,
and obtain exactly the labels and integer factors in the parent test.
-/

-- MkBase
section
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
end

-- MkCount
section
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
    (univ.filter (fun i => s i=t i)).card by simpa using
      (sum_boole (R:=ℕ) (fun i => s i=t i) univ), ← sum_add_distrib]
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
end

-- MkKernel
section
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
end

-- MkGram
section
open Finset
noncomputable section
namespace MOthree.Mark
variable {r n : ℕ}


open scoped Classical

abbrev Edge (n : ℕ) := Finset (Fin n)
def slots (r : ℕ) (E : Edge n) : Finset (Slot r n) :=
  univ.filter (fun s => Function.Injective s ∧ ∀ i, s i ∈ E)

lemma slots_mem {E : Edge n} {s : Slot r n} :
    s ∈ slots r E ↔ Function.Injective s ∧ ∀ i, s i ∈ E := by simp [slots]

def masks (A : Edge n) (s : Slot r n) := ∑ i, if s i ∈ A then 2^i.val else 0

def value (v : ℕ) (s t : Slot r n) : ℝ :=
  if separated s t then
    (-1:ℝ)^(r-(equalSlots s t).card) *
      ((v+(equalSlots s t).card-2*r).descFactorial (equalSlots s t).card : ℝ)
  else 0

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

lemma value_inj (v : ℕ) (f : Fin m ↪ Fin n) (s t : Slot r m) :
    value v (f ∘ s) (f ∘ t) = value v s t := by
  have eq : equalSlots (f ∘ s) (f ∘ t) = equalSlots s t := by
    ext i; simp [equalSlots]
  have sep : separated (f ∘ s) (f ∘ t) ↔ separated s t := by
    simp [separated,disjoint_insert_left,disjoint_singleton_left]
  simp only [value,eq,sep]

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

-- MkPos
section
noncomputable section
namespace MOthree.Mark
open Finset MOthree.Mark
variable {n : ℕ}

def quad4 (E : Finset (Edge n)) (w : Edge n → ℝ) (G : Edge n → Edge n → Edge n → Edge n → ℝ) :=
  ∑ A ∈ E, ∑ B ∈ E, ∑ C ∈ E, ∑ D ∈ E, G A B C D*w A*w B*w C*w D

end MOthree.Mark
end
end

-- TieBound
section
noncomputable section
namespace MOtie
open Finset MOthree.Mark
variable {n : ℕ}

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

-- TieGeneral
section
open Finset OMA.S_mo_506044
noncomputable section
namespace MOtie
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
end

-- DenseMark
section
/-!
A marked square with arbitrary coefficients, shared by the ordinary
two-vertex projection and the six-linear upper bound for McKay's problem.
The counting argument for sign rows is due to the team's triple certificate.
-/
noncomputable section
namespace DenseSix
open Finset MOthree.Mark
variable {m n r : ℕ}

def atom (v : ℕ) (A B : Edge m) (x y : Slot r m → ℝ) : ℝ :=
  ∑ s ∈ slots r A, ∑ t ∈ slots r B, x s * y t * value v s t

def charge (P : Pairs r n) (A : Edge n) (x : Slot r n → ℝ) : ℝ :=
  ∑ s ∈ slots r A, x s * signRow P s

open scoped Classical in
lemma atom_eq (A B : Edge n) (x y : Slot r n → ℝ) :
    atom n A B x y =
    ∑ P ∈ univ.filter (matching (r:=r) (n:=n)), charge P A x * charge P B y := by
  classical
  have he (s t : Slot r n) : value n s t = kernel s t := rfl
  simp only [atom,he,kernel_eq,mul_sum]
  rw [show (∑ s ∈ slots r A, ∑ t ∈ slots r B,
       ∑ P ∈ univ.filter (matching (r:=r) (n:=n)), x s*y t*(signRow P s*signRow P t)) =
       ∑ P ∈ univ.filter (matching (r:=r) (n:=n)), ∑ s ∈ slots r A, ∑ t ∈ slots r B,
         x s*y t*(signRow P s*signRow P t) by
       simp_rw [sum_comm (s:=slots r B)]
       rw [sum_comm]]
  refine sum_congr rfl fun P _ => ?_
  rw [charge,charge,sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun t _ => by ring

lemma atom_map (v : ℕ) (f : Fin m ↪ Fin n) (A B : Edge m)
    (x y : Slot r m → ℝ) (X Y : Slot r n → ℝ)
    (hx : ∀ s, X (f ∘ s) = x s) (hy : ∀ t, Y (f ∘ t) = y t) :
    atom v (A.map f) (B.map f) X Y = atom v A B x y := by
  have hi : Function.Injective (fun s : Slot r m => f ∘ s) := by
    intro s t h
    exact funext (fun i => f.injective (congrFun h i))
  simp only [atom,slots_inj,sum_image hi.injOn,value_inj,hx,hy]

def base (v : ℕ) (A B : Edge m) : ℝ :=
  atom (r:=2) v A B (fun _ => 1) (fun _ => 1)

def den (w : Edge n → ℝ) : ℝ :=
  let E := (univ : Edge n).powersetCard 2
  ∑ A ∈ E, ∑ B ∈ E, base n A B * w A * w B

lemma den_nonneg (w : Edge n → ℝ) : 0 ≤ den w := by
  classical
  let E := (univ : Edge n).powersetCard 2
  let T := univ.filter (matching (r:=2) (n:=n))
  let q (P : Pairs 2 n) (A : Edge n) := charge P A (fun _ => 1) * w A
  have he : den w = ∑ P ∈ T, (∑ A ∈ E, q P A)^2 := by
    unfold den
    simp only [base,atom_eq,sum_mul]
    dsimp only [T,E]
    simp_rw [sum_comm (t:=univ.filter (matching (r:=2) (n:=n))) (s:=(univ : Edge n).powersetCard 2)]
    refine sum_congr rfl fun P _ => ?_
    rw [sq,sum_mul]
    refine sum_congr rfl fun A _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun B _ => by unfold q; ring
  rw [he]
  exact sum_nonneg fun _ _ => sq_nonneg _

open scoped Classical in
lemma base_diag {A : Edge n} (hn : 4 ≤ n) (ha : A.card = 2) : 0 < base n A A := by
  classical
  have same (s t : Slot 2 n) (hs : s ∈ slots 2 A) (ht : t ∈ slots 2 A)
      (h : separated s t) : s=t := by
    obtain ⟨hs',hs''⟩ := slots_mem.mp hs
    have himg : univ.image s = A := by
      apply eq_of_subset_of_card_le (image_subset_iff.mpr (fun i _ => hs'' i))
      rw [card_image_of_injective _ hs',card_univ,Fintype.card_fin,ha]
    funext i
    have hm := (slots_mem.mp ht).2 i
    rw [← himg] at hm
    obtain ⟨j,_,hj⟩ := mem_image.mp hm
    by_cases e : i=j
    · exact e.symm ▸ hj
    · exact False.elim ((disjoint_left.mp (h i j e)) (a:=t i) (by simp) (by simp [hj]))
  have good (s : Slot 2 n) (hs : s ∈ slots 2 A) : 0 < value n s s := by
    have sep : separated s s := by
      intro i j hn'
      simpa using ((slots_mem.mp hs).1.ne hn')
    have he : (equalSlots s s).card=2 := by simp [equalSlots]
    rw [value,if_pos sep,he]
    have hpos : 0 < ((n+2-2*2).descFactorial 2 : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
    simpa using hpos
  have nonneg (s t : Slot 2 n) (hs : s ∈ slots 2 A) (ht : t ∈ slots 2 A) :
      0 ≤ value n s t := by
    by_cases h : separated s t
    · rw [← same s t hs ht h]
      exact (good s hs).le
    · rw [value,if_neg h]
  have hex : (slots 2 A).Nonempty := by
    let f := (equivFinOfCardEq ha).symm
    exact ⟨fun i => (f i).val,slots_mem.mpr
      ⟨fun _ _ h => f.injective (Subtype.ext h),fun i => (f i).property⟩⟩
  simp only [base,atom,one_mul]
  refine sum_pos (fun s hs => ?_) hex
  exact sum_pos' (fun t ht => nonneg s t hs ht) ⟨s,hs,good s hs⟩

lemma den_witness (hn : 4 ≤ n) : ∃ w : Edge n → ℝ, 0 < den w := by
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq (s := (univ : Edge n)) (n := 2)
    (by simpa using (show 2 ≤ n by omega))
  have hm : A ∈ (univ : Edge n).powersetCard 2 := by simp [ha]
  refine ⟨fun B => if B=A then 1 else 0,?_⟩
  simpa [den,mul_ite,hm] using base_diag hn ha

lemma den_add_sub (w v : Edge n → ℝ) (t : ℝ) :
    den (fun i => w i+t*v i) + den (fun i => w i-t*v i) =
      2*den w + 2*t^2*den v := by
  simp only [den,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

open Filter Topology in
theorem remove_den (hn : 4 ≤ n) (P : (Edge n → ℝ) → ℝ) (hc : Continuous P)
    (hf : ∀ w, 0 ≤ P w * den w) (w : Edge n → ℝ) : 0 ≤ P w := by
  by_contra! h
  obtain ⟨v,hv⟩ := den_witness hn
  have hp : ∀ᶠ t : ℝ in 𝓝 0, P (fun i => w i+t*v i) < 0 := by
    have hh : Continuous (fun t : ℝ => P (fun i => w i+t*v i)) := by fun_prop
    exact hh.continuousAt.eventually (gt_mem_nhds (by simpa using h))
  have hm : ∀ᶠ t : ℝ in 𝓝 0, P (fun i => w i-t*v i) < 0 := by
    have hh : Continuous (fun t : ℝ => P (fun i => w i-t*v i)) := by fun_prop
    exact hh.continuousAt.eventually (gt_mem_nhds (by simpa using h))
  obtain ⟨t,ht,hp',hm'⟩ := (hp.and hm).exists_gt
  have hle (z : Edge n → ℝ) (hz : P z < 0) : den z ≤ 0 := by
    by_contra! h'
    exact (hf z).not_gt (mul_neg_of_neg_of_pos hz h')
  have hh := add_nonpos (hle _ hp') (hle _ hm')
  rw [den_add_sub] at hh
  exact hh.not_gt (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (den_nonneg w))
     (by positivity))

end DenseSix
end
end

-- DensePerm
section
/-! The ordering of six factors can be forgotten before contraction. -/
noncomputable section
namespace DenseSix
open Finset

variable {α : Type} {m : ℕ}

def six (E : Finset α) (w : α → ℝ)
    (F : α → α → α → α → α → α → ℝ) : ℝ :=
  ∑ a ∈ E, ∑ b ∈ E, ∑ c ∈ E, ∑ d ∈ E, ∑ e ∈ E, ∑ f ∈ E,
    F a b c d e f * w a * w b * w c * w d * w e * w f

def integrate (E : Finset α) (w : α → ℝ) (F : (Fin m → α) → ℝ) : ℝ :=
  ∑ x : Fin m → ↥E, F (fun i => (x i).val) * ∏ i, w (x i).val

lemma integrate_step (E : Finset α) (w : α → ℝ) (F : (Fin (m+1) → α) → ℝ) :
    integrate E w F =
      ∑ a ∈ E, integrate (m:=m) E w (fun x => F (Fin.cons a x) * w a) := by
  classical
  let e := Fin.consEquiv (n:=m) (fun _ => ↥E)
  unfold integrate
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  rw [Finset.sum_subtype E (p:=fun a => a ∈ E) (fun _ => Iff.rfl)]
  refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => ?_
  have he : (fun i => (e (a,x) i).val) = Fin.cons (α:=fun _ => α) a.val (fun i => (x i).val) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [e,Fin.consEquiv]
  rw [he,Fin.prod_univ_succ]
  simp [e,Fin.consEquiv,mul_assoc]

lemma integrate_nil (E : Finset α) (w : α → ℝ) (F : (Fin 0 → α) → ℝ) :
    integrate E w F = F ![] := by
  let e : Fin 0 → ↥E := Fin.elim0
  have h : ∀ x : Fin 0 → ↥E, x=e := fun x => funext (fun i => i.elim0)
  have he : (fun i => (e i).val) = (![] : Fin 0 → α) := funext (fun i => i.elim0)
  unfold integrate
  rw [sum_eq_single_of_mem e (mem_univ _) (fun j _ hj => (hj (h j)).elim),he]
  simp

lemma six_eq (E : Finset α) (w : α → ℝ)
    (F : α → α → α → α → α → α → ℝ) :
    six E w F = integrate (m:=6) E w (fun x => F (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) := by
  simp only [integrate_step,integrate_nil]
  rfl

lemma integrate_invariant (E : Finset α) (w : α → ℝ) (F : (Fin m → α) → ℝ)
    (p : Equiv.Perm (Fin m)) :
    integrate E w (fun x => F (x ∘ p)) = integrate E w F := by
  unfold integrate
  let e := Equiv.arrowCongr p.symm (Equiv.refl (↥E))
  refine Fintype.sum_equiv e _ _ (fun x => ?_)
  exact congrArg (fun z => F (fun i => (x (p i)).val)*z)
    (Equiv.prod_comp p (fun i => w (x i).val)).symm

lemma integrate_zero (E : Finset α) (w : α → ℝ) (F : (Fin m → α) → ℝ)
    (h : ∀ x : Fin m → α, (∀ i, x i ∈ E) → ∑ p : Equiv.Perm (Fin m), F (x ∘ p) = 0) :
    integrate E w F = 0 := by
  have e : (∑ _ : Equiv.Perm (Fin m),integrate E w F) = 0 := by
    calc
      _ = ∑ p : Equiv.Perm (Fin m), integrate E w (fun x => F (x ∘ p)) :=
        sum_congr rfl fun p _ => (integrate_invariant E w F p).symm
      _ = 0 := by
        unfold integrate
        rw [sum_comm]
        refine sum_eq_zero fun x _ => ?_
        rw [← sum_mul,h (fun i => (x i).val) (fun i => (x i).property),zero_mul]
  rw [sum_const,card_univ,nsmul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (by positivity)

lemma six_zero (E : Finset α) (w : α → ℝ) (F : α → α → α → α → α → α → ℝ)
    (h : ∀ x : Fin 6 → α, (∀ i, x i ∈ E) → ∑ p : Equiv.Perm (Fin 6),
        F (x (p 0)) (x (p 1)) (x (p 2)) (x (p 3)) (x (p 4)) (x (p 5)) = 0) :
    six E w F = 0 := by
  rw [six_eq]
  exact integrate_zero E w _ h

end DenseSix
end
end

-- DenseShape
section
/-! Finite roles of three unordered pairs and their signed-slot squares. -/
noncomputable section
namespace DenseSix
open Finset MOthree.Mark

variable {m n r d : ℕ}

abbrev Coeff (d : ℕ) := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Fin d → ℝ

def flag (H : Coeff d) (j : Fin d) (A B C : Edge m) (s : Slot r m) : ℝ :=
  H r (A ∪ B).card (A ∪ C).card (B ∪ C).card ((A ∪ B) ∪ C).card
    (masks A s) (masks B s) (masks C s) j

def tensor (v : ℕ) (H : Coeff d) (A B C D E F : Edge m) : ℝ :=
  ∑ r ∈ range 7, ∑ j : Fin d, DenseSix.atom (r:=r) v ((A ∪ B) ∪ C) ((D ∪ E) ∪ F)
    (flag H j A B C) (flag H j D E F)

def gap (v : ℕ) (p h L : ℝ) (H : Coeff d) (A B C D E F : Edge m) : ℝ :=
  (L * MOtie.qLaw p h (A ∪ B).card * MOtie.qLaw p h (C ∪ D).card -
   MOtie.qLaw p h ((A ∪ B) ∪ (C ∪ D)).card) * base v E F -
   tensor v H A B C D E F

def reduced (v : ℕ) (p h L : ℝ) : Prop :=
  ∃ (d : ℕ) (H : Coeff d),
  ∀ x : Fin 6 → Edge 12, (∀ i, (x i).card=2) →
    ∑ π : Equiv.Perm (Fin 6),
      gap v p h L H (x (π 0)) (x (π 1)) (x (π 2)) (x (π 3)) (x (π 4)) (x (π 5)) = 0

def certified (n k : ℕ) (L : ℝ) : Prop :=
  let h := 1/((n:ℝ)-2)
  reduced n (((k:ℝ)-2)*h) h L

lemma flag_map (H : Coeff d) (j : Fin d) (A B C : Edge m) (f : Fin m ↪ Fin n)
    (s : Slot r m) :
    flag H j (A.map f) (B.map f) (C.map f) (f ∘ s) = flag H j A B C s := by
  simp [flag,masks,← map_union]

lemma tensor_map (v : ℕ) (H : Coeff d) (f : Fin m ↪ Fin n) (A B C D E F : Edge m) :
    tensor v H (A.map f) (B.map f) (C.map f) (D.map f) (E.map f) (F.map f) =
      tensor v H A B C D E F := by
  simp only [tensor,← map_union]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  exact atom_map v f _ _ _ _ _ _ (flag_map H j A B C f) (flag_map H j D E F f)

lemma gap_map (v : ℕ) (p h L : ℝ) (H : Coeff d) (f : Fin m ↪ Fin n)
    (A B C D E F : Edge m) :
    gap v p h L H (A.map f) (B.map f) (C.map f) (D.map f) (E.map f) (F.map f) =
      gap v p h L H A B C D E F := by
  have hd : base v (E.map f) (F.map f) = base v E F :=
    atom_map v f _ _ _ _ _ _ (fun _ => rfl) (fun _ => rfl)
  simp only [gap,hd,tensor_map,← map_union,card_map]

lemma supported (x : Fin 6 → Edge n) (hn : 12 ≤ n)
    (hx : ∀ i, (x i).card=2) :
    ∃ (f : Fin 12 ↪ Fin n) (y : Fin 6 → Edge 12), ∀ i, (y i).map f = x i := by
  let U := univ.biUnion x
  have hU : U.card ≤ 12 := by
    refine card_biUnion_le.trans ?_
    simp [hx]
  obtain ⟨V,hUV,_,hV⟩ := exists_subsuperset_card_eq (subset_univ U) hU
    (by simpa using hn)
  let g := (equivFinOfCardEq hV).symm
  let f := g.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨f,fun i => univ.filter (fun j => f j ∈ x i),?_⟩
  intro i
  ext a
  constructor
  · intro ha
    obtain ⟨j,hj,rfl⟩ := mem_map.mp ha
    exact (mem_filter.mp hj).2
  · intro ha
    obtain ⟨j,hj⟩ := g.surjective ⟨a,hUV (mem_biUnion.mpr ⟨i,mem_univ _,ha⟩)⟩
    have he : f j = a := congrArg Subtype.val hj
    exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,he.symm ▸ ha⟩,he⟩

lemma transferred (hn : 12 ≤ n) {p h L : ℝ} (hr : reduced n p h L) :
    ∃ (d : ℕ) (H : Coeff d), ∀ w : Edge n → ℝ,
      six ((univ : Edge n).powersetCard 2) w (gap n p h L H) = 0 := by
  obtain ⟨d,H,hH⟩ := hr
  refine ⟨d,H,fun w => six_zero _ _ _ ?_⟩
  intro x hx
  have hcard (i : Fin 6) := (mem_powersetCard.mp (hx i)).2
  obtain ⟨f,y,hy⟩ := supported x hn hcard
  have hc (i : Fin 6) : (y i).card = 2 := by simpa [← hy i] using hcard i
  simp only [← hy,gap_map]
  exact hH y hc

end DenseSix
end
end

-- DensePositive
section
/-! Three cubic linear forms pair to a square after contraction. -/
noncomputable section
namespace DenseSix
open Finset MOthree.Mark
variable {n d : ℕ}

lemma six_sum {ι : Type} (E : Finset (Edge n)) (w : Edge n → ℝ) (s : Finset ι)
    (F : ι → Edge n → Edge n → Edge n → Edge n → Edge n → Edge n → ℝ) :
    six E w (fun a b c d e f => ∑ i ∈ s, F i a b c d e f) =
      ∑ i ∈ s, six E w (F i) := by
  simp only [six,sum_mul]
  simp_rw [sum_comm (s:=E) (t:=s)]

lemma six_square (E : Finset (Edge n)) (w : Edge n → ℝ) (F : Edge n → Edge n → Edge n → ℝ) :
    0 ≤ six E w (fun a b c d e f => F a b c*F d e f) := by
  let R := ∑ a ∈ E, ∑ b ∈ E, ∑ c ∈ E, F a b c*w a*w b*w c
  refine le_of_le_of_eq (sq_nonneg R) ?_
  unfold R six
  rw [sq]
  simp only [sum_mul,mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

lemma tensor_nonneg (H : Coeff d) (E : Finset (Edge n)) (w : Edge n → ℝ) :
    0 ≤ six E w (tensor n H) := by
  classical
  unfold tensor
  rw [six_sum E w _ (fun r a b c u v z => ∑ j : Fin d,
    DenseSix.atom (r:=r) n ((a ∪ b) ∪ c) ((u ∪ v) ∪ z)
      (flag H j a b c) (flag H j u v z))]
  refine sum_nonneg fun r _ => ?_
  rw [six_sum E w _ (fun j a b c u v z =>
    DenseSix.atom (r:=r) n ((a ∪ b) ∪ c) ((u ∪ v) ∪ z)
      (flag H j a b c) (flag H j u v z))]
  refine sum_nonneg fun j _ => ?_
  let g (P : Pairs r n) (a b c : Edge n) := charge P ((a ∪ b) ∪ c) (flag H j a b c)
  simp only [atom_eq]
  rw [six_sum E w _ (fun P a b c u v z => g P a b c * g P u v z)]
  exact sum_nonneg fun P _ => six_square E w (g P)

lemma six_split (E : Finset (Edge n)) (w : Edge n → ℝ)
    (F : Edge n → Edge n → Edge n → Edge n → ℝ) (G : Edge n → Edge n → ℝ) :
    six E w (fun a b c d e f => F a b c d * G e f) =
      quad4 E w F * MOtie.quad2 E w G := by
  simp only [six,quad4,MOtie.quad2,sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

lemma weighted (hn : 12 ≤ n) {p h L : ℝ} (hr : reduced n p h L) (w : Edge n → ℝ) :
    0 ≤ (L*(MOtie.form2 p h w)^2 - MOtie.form4 p h w) * den w := by
  obtain ⟨d,H,hH⟩ := transferred hn hr
  let E := (univ : Edge n).powersetCard 2
  let G (a b : Edge n) := MOtie.qLaw p h (a ∪ b).card
  let R (a b c d : Edge n) := L * G a b * G c d -
      MOtie.qLaw p h ((a ∪ b) ∪ (c ∪ d)).card
  have hs : quad4 E w R = L*(MOtie.form2 p h w)^2 - MOtie.form4 p h w := by
    change quad4 E w R = L*(MOtie.quad2 E w G)^2 - MOtie.form4 p h w
    rw [← MOtie.split4]
    simp only [R,G,quad4,MOtie.form4,E,sub_mul,sum_sub_distrib]
  change 0 ≤ _ * MOtie.quad2 E w (base n)
  rw [← hs,← six_split]
  refine le_of_le_of_eq (tensor_nonneg H E w) ?_
  apply Eq.symm
  apply sub_eq_zero.mp
  simpa only [E,R,G,six,gap,sub_mul,sum_sub_distrib] using hH w

theorem real_bound (hn : 12 ≤ n) {p h L : ℝ} (hr : reduced n p h L) (w : Edge n → ℝ) :
    MOtie.form4 p h w ≤ L*(MOtie.form2 p h w)^2 := by
  apply sub_nonneg.mp
  apply remove_den (by omega) (fun v => L*(MOtie.form2 p h v)^2-MOtie.form4 p h v)
      _ (weighted hn hr) w
  unfold MOtie.form2 MOtie.form4
  fun_prop

end DenseSix
end
end

-- DenseInvMerged
section
/-!
Invariant Gram forms on ordered triples of pairs
==============================================

For n ≥ 12 every invariant positive semidefinite form on triple-edge coordinates
is a sum of supported signed marking forms. This is the converse to the marked
positivity argument for the twelve-vertex test. The proof first uses all invariant
slot indicators to build a strictly positive frame, then changes basis by real
matrix square roots and localizes each coefficient by inclusion-exclusion.

The signed kernel and counting identities come from the earlier @JinhyeokYun
submission on MO 506044. This proof uses the original statement by
@SantaDemolisher, the R4 reduction by @samuelmichelich, and the R4.H1.R1
formulation by @a458312. The original question is due to Brendan McKay.
-/

/-! Triple-pair index set for the invariant sextic kernel.
The action relabels all vertices simultaneously.
-/
noncomputable section
namespace DenseSix
open MOthree.Mark Finset

abbrev CardEdge (n : ℕ) := {A : Edge n // A.card = 2}
abbrev Tri (n : ℕ) := CardEdge n × CardEdge n × CardEdge n

variable {n : ℕ}

def ren (σ : Equiv.Perm (Fin n)) (A : CardEdge n) : CardEdge n :=
  ⟨A.val.map σ.toEmbedding, by rw [card_map,A.property]⟩

def relabel (σ : Equiv.Perm (Fin n)) (x : Tri n) : Tri n :=
  (ren σ x.1,ren σ x.2.1,ren σ x.2.2)

lemma ren_inv (σ : Equiv.Perm (Fin n)) (A : CardEdge n) :
    ren σ.symm (ren σ A) = A := by
  apply Subtype.ext
  ext i
  simp [ren]

lemma relabel_inv (σ : Equiv.Perm (Fin n)) (x : Tri n) :
    relabel σ.symm (relabel σ x) = x := by
  simp [relabel,ren_inv]

def relabelEquiv (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Tri n) where
  toFun := relabel σ
  invFun := relabel σ.symm
  left_inv := relabel_inv σ
  right_inv := relabel_inv σ.symm

def depth (x : Tri n) : Edge n := (x.1.val ∪ x.2.1.val) ∪ x.2.2.val

lemma depth_bound (x : Tri n) : (depth x).card ≤ 6 := by
  exact (card_union_le ..).trans (Nat.add_le_add
    ((card_union_le ..).trans (Nat.add_le_add x.1.property.le x.2.1.property.le))
    x.2.2.property.le)

end DenseSix
end

/-! Signed sums over independent replacements of labels. -/
noncomputable section
namespace DenseSix
open MOthree.Mark Finset
open scoped Classical

variable {n r : ℕ}


def swapSlot (i : Fin r) : Equiv.Perm (Slot r n × Fin n) :=
  Function.Involutive.toPerm
    (fun a => (Function.update a.1 i a.2,a.1 i)) (by
      rintro ⟨s,z⟩
      simp [Function.update_idem])

lemma zero_fiber (hn : 0 < n) (g f : Slot r n → ℝ) (i : Fin r)
    (hg : ∀ s, ∑ k : Fin n, g (Function.update s i k) = 0)
    (hf : ∀ s k, f (Function.update s i k) = f s) : ∑ s, f s * g s = 0 := by
  have eq : (∑ s, ∑ _k : Fin n, f s * g s) =
      (∑ s, ∑ k : Fin n, f s * g (Function.update s i k)) := by
    rw [← Fintype.sum_prod_type' (f:=fun s (_ : Fin n) => f s*g s),
        ← Fintype.sum_prod_type' (f:=fun s k => f s*g (Function.update s i k))]
    refine Fintype.sum_equiv (swapSlot i) _ _ ?_
    rintro ⟨s,k⟩
    change f s*g s =
      f (Function.update s i k) * g (Function.update (Function.update s i k) i (s i))
    rw [hf,Function.update_idem, Function.update_eq_self]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,hg,mul_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_left (by positivity)

def mixed (s : Slot r n) (J I : Finset (Fin r)) (t : Slot r n) : Prop :=
  ∀ k, if k ∈ J then (t k ∈ univ.image s ↔ k ∈ I) else t k = s k

def filterSum (g : Slot r n → ℝ) (s : Slot r n) (J I : Finset (Fin r)) : ℝ :=
  ∑ t, (if mixed s J I t then (1:ℝ) else 0)*g t

lemma both_sides (g : Slot r n → ℝ) (s : Slot r n)
    (J I : Finset (Fin r)) (i : Fin r) (hi : i ∈ J) (hn : i ∉ I)
    (hn' : 0 < n) (hg : ∀ t, ∑ k : Fin n, g (Function.update t i k) = 0) :
    filterSum g s J (insert i I) + filterSum g s J I = 0 := by
  let f (t : Slot r n) := (if mixed s J (insert i I) t then (1:ℝ) else 0) +
    (if mixed s J I t then (1:ℝ) else 0)
  let p (t : Slot r n) := ∀ k, k ≠ i →
    if k ∈ J then (t k ∈ univ.image s ↔ k ∈ I) else t k = s k
  have eq (t : Slot r n) : f t = if p t then 1 else 0 := by
    have a : mixed s J (insert i I) t ↔ p t ∧ t i ∈ univ.image s := by
      constructor
      · intro h
        refine ⟨fun k hk => ?_,?_⟩
        · simpa [hk] using h k
        · simpa [hi] using h i
      · rintro ⟨h,ht⟩ k
        by_cases hk : k=i
        · subst k; simp [hi,ht]
        · simpa [hk] using h k hk
    have b : mixed s J I t ↔ p t ∧ t i ∉ univ.image s := by
      constructor
      · intro h
        exact ⟨fun k _ => h k,by simpa [hi,hn] using h i⟩
      · rintro ⟨h,ht⟩ k
        by_cases hk : k=i
        · subst k; simp [hi,ht,hn]
        · exact h k hk
    by_cases ht : t i ∈ univ.image s <;> simp [f,a,b,ht]
  unfold filterSum
  rw [← sum_add_distrib]
  simp_rw [← add_mul]
  apply zero_fiber hn' g f i hg
  intro t k
  rw [eq,eq]
  have hp : p (Function.update t i k) ↔ p t := by
    unfold p
    exact forall_congr' fun j => forall_congr' fun hj => by rw [Function.update_of_ne hj]
  simp only [hp]

lemma alternate (g : Slot r n → ℝ) (s : Slot r n)
    (J I : Finset (Fin r)) (hij : I ⊆ J)
    (hn : 0 < n) (hg : ∀ i t, ∑ k : Fin n, g (Function.update t i k) = 0) :
    filterSum g s J I = (-1:ℝ)^I.card * filterSum g s J ∅ := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have h := both_sides g s J I i (hij (mem_insert_self ..)) hi hn (hg i)
    rw [card_insert_of_notMem hi,pow_succ,mul_right_comm,← ih (fun _ hk => hij (mem_insert_of_mem hk))]
    linarith

end DenseSix
end

/-! The alternating expansion at two injections. -/
noncomputable section
namespace DenseSix
open MOthree.Mark Finset
open scoped Classical

variable {n r : ℕ}


lemma sep_mix {s t : Slot r n} (hs : Function.Injective s)
    (ht : Function.Injective t) (J : Finset (Fin r)) :
    mixed s J ∅ t ↔ separated s t ∧ J = (equalSlots s t)ᶜ := by
  have test : mixed s J ∅ t ↔ ∀ i, if i ∈ J then t i ∉ univ.image s else t i = s i := by
    simp [mixed]
  rw [test]
  constructor
  · intro h
    have hne (i j : Fin r) (hij : i ≠ j) : s i ≠ t j := by
      intro e
      specialize h j
      split at h
      · exact h (mem_image.mpr ⟨i,mem_univ _,e⟩)
      · exact hij (hs (e.trans h))
    refine ⟨fun i j hij => ?_,?_⟩
    · simp [hs.ne hij.symm,ht.ne hij.symm,hne j i hij.symm,(hne i j hij).symm]
    · ext i
      simp only [mem_compl,equalSlots,mem_filter,mem_univ,true_and]
      specialize h i
      split at h
      next hi => exact iff_of_true hi (fun e => h (mem_image.mpr ⟨i,mem_univ _,e⟩))
      next hi => simp [hi,h]
  · rintro ⟨h,rfl⟩ i
    simp only [mem_compl,equalSlots,mem_filter,mem_univ,true_and]
    split
    next hi =>
      intro hi'
      obtain ⟨j,_,he⟩ := mem_image.mp hi'
      have hji : j ≠ i := by rintro rfl; exact hi he
      exact (disjoint_left.mp (h j i hji)) (a:=t i) (by simp [he]) (by simp)
    next hi => exact (not_not.mp hi).symm

def weight (n r j : ℕ) : ℝ := ((n+(r-j)-2*r).descFactorial (r-j) : ℝ)

lemma value_expand {s t : Slot r n} (hs : Function.Injective s)
    (ht : Function.Injective t) :
    value n s t = ∑ J : Finset (Fin r),
       weight n r J.card * ((-1:ℝ)^J.card *
        (if mixed s J ∅ t then (1:ℝ) else 0)) := by
  simp only [fun J => sep_mix hs ht J]
  by_cases h : separated s t
  · rw [sum_eq_single ((equalSlots s t)ᶜ)]
    · have hc := card_le_univ (equalSlots s t)
      rw [Fintype.card_fin] at hc
      simp only [value,and_self,h,if_true,mul_one,card_compl,
        Fintype.card_fin,weight,Nat.sub_sub_self hc]
      ring
    · intro J _ hj
      simp [hj]
    · simp
  · simp [value,h]

def key (J : Finset (Fin r)) (s : Slot r n) :=
  (univ.image s,fun i => if i∈J then none else some (s i))

lemma mix_key {s t : Slot r n} (hs : Function.Injective s)
    (ht : Function.Injective t) (J : Finset (Fin r)) :
    mixed s J J t ↔ key J s = key J t := by
  constructor
  · intro h
    refine Prod.ext ?_ ?_
    · change univ.image s = univ.image t
      symm
      apply eq_of_subset_of_card_le
      · refine image_subset_iff.mpr (fun i _ => ?_)
        specialize h i
        split at h
        next hi => exact h.mpr hi
        · exact mem_image.mpr ⟨i,mem_univ _,h.symm⟩
      · rw [card_image_of_injective _ hs,card_image_of_injective _ ht]
    · funext i
      specialize h i
      by_cases hi : i∈J
      · simp [key,hi]
      · rw [if_neg hi] at h
        simp [key,h]
  · intro h i
    split
    next hi =>
      have e : univ.image s = univ.image t := congrArg Prod.fst h
      exact iff_of_true (by rw [e]; exact mem_image_of_mem t (mem_univ i)) hi
    next hi =>
      have e := congrFun (congrArg Prod.snd h) i
      simpa [key,hi] using e.symm
end DenseSix
end

/-! Injectivity of the matching analysis on functions with zero marginals. -/
noncomputable section
namespace DenseSix
open MOthree.Mark Finset
open scoped Classical

variable {n r : ℕ}


def sumKey (g : Slot r n → ℝ) (s : Slot r n) (J : Finset (Fin r)) :=
   ∑ t, (if key J s = key J t then (1:ℝ) else 0)*g t

lemma harmonic_row (g : Slot r n → ℝ) (s : Slot r n)
    (h0 : ∀ t, ¬ Function.Injective t → g t = 0)
    (hn : 0 < n) (hg : ∀ i t, ∑ k : Fin n, g (Function.update t i k) = 0) :
    g s * (∑ t, value n s t * g t) =
      ∑ J : Finset (Fin r), weight n r J.card * (g s * sumKey g s J) := by
  by_cases hs : Function.Injective s
  swap
  · simp [h0 s hs]
  have row (t : Slot r n) : value n s t * g t = ∑ J : Finset (Fin r),
       weight n r J.card * ((-1:ℝ)^J.card *
        ((if mixed s J ∅ t then (1:ℝ) else 0)*g t)) := by
    by_cases ht : Function.Injective t
    · simp only [value_expand hs ht,sum_mul,mul_assoc]
    · simp [h0 t ht]
  simp_rw [row]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun J _ => ?_
  have eq : sumKey g s J = (-1:ℝ)^J.card * filterSum g s J ∅ := by
    rw [← alternate g s J J (Subset.refl J) hn hg]
    refine sum_congr rfl fun t _ => ?_
    by_cases ht : Function.Injective t
    · simp only [mix_key hs ht J]
    · simp [h0 t ht]
  rw [eq]
  unfold filterSum
  simp only [← mul_sum]
  ring

lemma sum_key_nonneg (g : Slot r n → ℝ) (J : Finset (Fin r)) :
    0 ≤ ∑ s, g s * sumKey g s J := by
  let h (z : Edge n × (Fin r → Option (Fin n))) (s : Slot r n) :=
    (if z = key J s then (1:ℝ) else 0) * g s
  have eq (s t : Slot r n) : g s * ((if key J s=key J t then (1:ℝ) else 0)*g t) =
      ∑ z, h z s * h z t := by simp [h,ite_mul,eq_comm]
  simp only [sumKey,mul_sum,eq]
  simp_rw [sum_comm (s:=(univ : Finset (Slot r n))) (t:=(univ :
    Finset (Edge n × (Fin r → Option (Fin n)))))]
  refine sum_nonneg fun z _ => ?_
  simp only [← mul_sum,← sum_mul]
  exact mul_self_nonneg _

lemma sum_key_zero (g : Slot r n → ℝ) (s : Slot r n) :
    sumKey g s ∅ = g s := by
  have eq (t : Slot r n) : key ∅ s = key ∅ t ↔ s=t := by
    refine ⟨fun h => funext fun i => ?_,by rintro rfl; rfl⟩
    simpa [key] using congrFun (congrArg Prod.snd h) i
  simp [sumKey,eq,ite_mul]

lemma harmonic_strict (g : Slot r n → ℝ) (h0 : ∀ t, ¬ Function.Injective t → g t = 0)
    (hn : 0 < n) (hr : 2*r ≤ n)
    (hg : ∀ i t, ∑ k : Fin n, g (Function.update t i k) = 0)
    (hne : ∃ s, g s ≠ 0) :
    0 < ∑ s, g s * (∑ t, value n s t * g t) := by
  simp_rw [harmonic_row g _ h0 hn hg]
  rw [sum_comm]
  simp only [← mul_sum]
  refine sum_pos' (fun J _ => mul_nonneg (by unfold weight; positivity)
    (sum_key_nonneg g J)) ⟨∅,mem_univ _,?_⟩
  refine mul_pos ?_ ?_
  · simp only [weight,card_empty,tsub_zero]
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
  · simp only [sum_key_zero]
    obtain ⟨s,hs⟩ := hne
    exact sum_pos' (fun t _ => mul_self_nonneg _) ⟨s,mem_univ _,mul_self_pos.mpr hs⟩

end DenseSix
end

/-! Sending one invariant Gram form to any other by invariant congruence. -/
noncomputable section
namespace DenseSix
open Matrix
open scoped MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def congruence (H K : Matrix ι ι ℝ) := CFC.sqrt K * (CFC.sqrt H)⁻¹

lemma root_fixed (K : Matrix ι ι ℝ) (hk : K.PosSemidef)
    (σ : Equiv.Perm ι) (he : K.submatrix σ σ = K) :
    (CFC.sqrt K).submatrix σ σ = CFC.sqrt K := by
  have hn : 0 ≤ (CFC.sqrt K).submatrix σ σ :=
    ((nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)).submatrix σ).nonneg
  have hh := CFC.sqrt_mul_self _ hn
  rw [submatrix_mul_equiv,CFC.sqrt_mul_sqrt_self _ hk.nonneg,he] at hh
  exact hh.symm

lemma congruence_fixed {H K : Matrix ι ι ℝ} (hh : H.PosDef) (hk : K.PosSemidef)
    (σ : Equiv.Perm ι) (he : H.submatrix σ σ = H) (hk' : K.submatrix σ σ = K) :
    (congruence H K).submatrix σ σ = congruence H K := by
  unfold congruence
  rw [← submatrix_mul_equiv _ _ _ σ,← inv_submatrix_equiv,root_fixed _ hk σ hk',
    root_fixed _ hh.posSemidef σ he]

lemma congruence_form {H K : Matrix ι ι ℝ} (hh : H.PosDef) (hk : K.PosSemidef) :
    congruence H K * H * (congruence H K)ᵀ = K := by
  have hi : IsUnit (CFC.sqrt H).det :=
    (isUnit_iff_isUnit_det _).mp ((CFC.isUnit_sqrt_iff H hh.posSemidef.nonneg).mpr hh.isUnit)
  have sym (M : Matrix ι ι ℝ) : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  unfold congruence
  rw [transpose_mul,transpose_nonsing_inv,sym,sym]
  conv_lhs => lhs; rhs; rw [← CFC.sqrt_mul_sqrt_self H hh.posSemidef.nonneg]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.nonsing_inv_mul_cancel_right _ _ hi,
    Matrix.mul_nonsing_inv_cancel_right _ _ hi,CFC.sqrt_mul_sqrt_self _ hk.nonneg]

end DenseSix
end

/-! Lowering a simultaneous tensor by one slot. -/
noncomputable section
namespace DenseSix
open MOthree.Mark Finset
open scoped Classical

variable {n r : ℕ}


def equivariant (f : Tri n → Slot r n → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Tri n) (s : Slot r n),
    f (relabel σ x) (σ ∘ s) = f x s

def onInjections (f : Tri n → Slot r n → ℝ) : Prop :=
  ∀ x s, ¬ Function.Injective s → f x s = 0

def readRow (v : Tri n → ℝ) (f : Tri n → Slot r n → ℝ) (s : Slot r n) : ℝ :=
  ∑ x, v x * f x s

def lower (f : Tri n → Slot (r+1) n → ℝ) (i : Fin (r+1)) (x : Tri n)
    (s : Slot r n) : ℝ := ∑ k : Fin n, f x (i.insertNth k s)

lemma lower_equiv {f : Tri n → Slot (r+1) n → ℝ} (i : Fin (r+1)) (hf : equivariant f) :
    equivariant (lower f i) := by
  intro σ x s
  unfold lower
  symm
  refine Fintype.sum_equiv σ _ _ (fun k => ?_)
  have e : i.insertNth (σ k) (σ ∘ s) = σ ∘ (i.insertNth k s : Slot (r+1) n) := by
    rw [Fin.insertNth_eq_iff]
    refine ⟨by simp,?_⟩
    funext j
    simp [Fin.removeNth]
  rw [e,hf]

lemma lower_onInjections {f : Tri n → Slot (r+1) n → ℝ} (i : Fin (r+1)) (hf : onInjections f) :
    onInjections (lower f i) := by
  intro x s hs
  unfold lower
  refine sum_eq_zero fun k _ => hf _ _ (fun h => hs ?_)
  have hi := h.comp (show Function.Injective i.succAbove from Fin.succAbove_right_injective)
  rwa [Fin.insertNth_comp_succAbove] at hi

lemma lower_read (f : Tri n → Slot (r+1) n → ℝ) (i : Fin (r+1))
    (v : Tri n → ℝ) (s : Slot (r+1) n) :
    ∑ k : Fin n, readRow v f (Function.update s i k) =
    readRow v (lower f i) (i.removeNth s) := by
  simp only [readRow,lower,mul_sum,Fin.insertNth_removeNth]
  rw [sum_comm]

def tests (n : ℕ) := ∀ j : Fin 7, Finset (Tri n × Slot j.val n)

instance finite_tests (n : ℕ) : Fintype (tests n) := by unfold tests; infer_instance

def indicator (u : Finset (Tri n × Slot r n)) (x : Tri n) (s : Slot r n) : ℝ :=
  if (x,s)∈u then 1 else 0

def observe (a : tests n) (r : ℕ) (x : Tri n) (s : Slot r n) : ℝ :=
  if h : r<7 then
    let f := indicator (a ⟨r,h⟩)
    if equivariant f ∧ onInjections f then f x s else 0
  else 0

lemma observe_equiv (a : tests n) (r : ℕ) : equivariant (observe a r) := by
  intro σ x s
  by_cases hr : r<7
  · simp only [observe,dif_pos hr]
    split
    next h => exact h.1 σ x s
    · rfl
  · simp [observe,hr]

lemma observe_onInjections (a : tests n) (r : ℕ) : onInjections (observe a r) := by
  intro x s hs
  by_cases hr : r<7
  · simp only [observe,dif_pos hr]
    split
    next h => exact h.2 x s hs
    · rfl
  · simp [observe,hr]

lemma level_decomp (v : Tri n → ℝ) (f : Tri n → Slot r n → ℝ) (hr : r < 7)
    (hf : equivariant f) (hs : onInjections f) (s : Slot r n)
    (ht : ∀ a, readRow v (observe a r) s = 0) :
    readRow v f s = 0 := by
  let a (c : ℝ) : tests n :=
    Function.update (fun j : Fin 7 => (∅ : Finset (Tri n × Slot j.val n)))
      ⟨r,hr⟩ (univ.filter (fun u => f u.1 u.2 = c))
  have one (c : ℝ) (hc : c ≠ 0) (x : Tri n) (t : Slot r n) :
      observe (a c) r x t = if f x t = c then 1 else 0 := by
    let b : Finset (Tri n × Slot r n) := univ.filter (fun u => f u.1 u.2 = c)
    have he : equivariant (indicator b) := by
      intro σ z u
      simp [indicator,b,hf σ z u]
    have h0 : onInjections (indicator b) := by
      intro z u hu
      simp [indicator,b,hs z u hu,Ne.symm hc]
    have ha : a c ⟨r,hr⟩ = b := Function.update_self ..
    simp only [observe,dif_pos hr,ha,he,h0,and_self,if_true]
    simp [indicator,b]
  let S := univ.image fun x => f x s
  have eq (x : Tri n) : v x * f x s =
      ∑ c ∈ S, c * (v x * observe (a c) r x s) := by
    rw [sum_eq_single (f x s)]
    · by_cases h : f x s = 0
      · simp [h]
      · rw [one _ h, if_pos rfl,mul_one,mul_comm]
    · intro c _ h
      by_cases h' : c=0
      · simp [h']
      · simp [one c h',Ne.symm h]
    · intro h
      exact False.elim (h (mem_image_of_mem _ (mem_univ x)))
  unfold readRow
  simp_rw [eq]
  rw [sum_comm]
  refine sum_eq_zero fun c _ => ?_
  rw [← mul_sum,show (∑ x, v x * observe (a c) r x s) = 0 from ht _,mul_zero]

end DenseSix
end

/-! For each triple one tuple of at most six distinct labels singles it out. -/
noncomputable section
namespace DenseSix
open MOthree.Mark Finset
open scoped Classical

variable {n r : ℕ}


def probe (a b c : Finset (Fin r)) (x : Tri n) (t : Slot r n) : ℝ :=
  if Function.Injective t ∧ x.1.val = a.image t ∧ x.2.1.val = b.image t ∧
      x.2.2.val = c.image t then 1 else 0

lemma probe_equiv (a b c : Finset (Fin r)) :
    equivariant (n:=n) (probe a b c) := by
  intro σ x t
  have eq (a : Finset (Fin r)) : a.image (σ ∘ t) = (a.image t).map σ.toEmbedding := by
    rw [← image_image,Finset.map_eq_image]
    rfl
  have he : Function.Injective (σ ∘ t) ↔ Function.Injective t :=
    ⟨fun h i j e => h (congrArg σ e),fun h => σ.injective.comp h⟩
  simp only [probe,he,eq,relabel,ren,map_inj]

lemma singleton_rows {v : Tri n → ℝ}
    (hh : ∀ r, r < 7 → ∀ (f : Tri n → Slot r n → ℝ), equivariant f →
           onInjections f → ∀ s, readRow v f s = 0) : v = 0 := by
  funext x
  let S := depth x
  let e := (equivFinOfCardEq (show S.card = S.card from rfl)).symm
  let t : Slot S.card n := fun i => (e i).val
  have ht : Function.Injective t := fun _ _ h => e.injective (Subtype.ext h)
  let a (A : Edge n) := univ.filter (fun i => t i ∈ A)
  have cover (A : Edge n) (hA : A ⊆ S) : (a A).image t = A := by
    ext z
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hi).2
    · intro hz
      obtain ⟨i,hi⟩ := e.surjective ⟨z,hA hz⟩
      have he : t i = z := congrArg Subtype.val hi
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,he.symm ▸ hz⟩,he⟩
  let f : Tri n → Slot S.card n → ℝ :=
     probe (a x.1.val) (a x.2.1.val) (a x.2.2.val)
  have hi : onInjections f := by
    intro y t' ht'
    simp [f,probe,ht']
  have eq (y : Tri n) : f y t = if y = x then 1 else 0 := by
    have hA : x.1.val ⊆ S := fun _ h => mem_union_left _ (mem_union_left _ h)
    have hB : x.2.1.val ⊆ S := fun _ h => mem_union_left _ (mem_union_right _ h)
    have hC : x.2.2.val ⊆ S := fun _ h => mem_union_right _ h
    simp only [f,probe,ht,true_and,cover _ hA,cover _ hB,cover _ hC,Subtype.val_inj]
    by_cases hy : y=x
    · simp [hy]
    · rw [if_neg hy,if_neg]
      rintro ⟨a',b',c'⟩
      exact hy (Prod.ext a' (Prod.ext b' c'))
  have hr : S.card<7 := Nat.lt_succ_of_le (depth_bound x)
  have h := hh S.card hr f (probe_equiv _ _ _) hi t
  simpa [readRow,eq,mul_ite] using h

end DenseSix
end

/-! The signed matching forms are positive and jointly separate all triple coordinates. -/
noncomputable section
namespace DenseSix
open MOthree.Mark Finset
open scoped Classical

variable {n r : ℕ}


def squareMatrix (f : Tri n → Slot r n → ℝ) (x y : Tri n) : ℝ :=
  ∑ s, f x s * (∑ t, value n s t * f y t)

def testEnergy (v : Tri n → ℝ) (f : Tri n → Slot r n → ℝ) : ℝ :=
  ∑ s, readRow v f s * (∑ t, value n s t * readRow v f t)

lemma square_sym (f : Tri n → Slot r n → ℝ) (x y : Tri n) :
    squareMatrix f x y = squareMatrix f y x := by
  have eq (s t : Slot r n) : value n s t = value n t s := by
    change kernel s t = kernel t s
    rw [kernel_eq,kernel_eq]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  simp only [squareMatrix,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by rw [eq t s]; ring

lemma square_equiv {f : Tri n → Slot r n → ℝ} (hf : equivariant f)
    (σ : Equiv.Perm (Fin n)) (x y : Tri n) :
    squareMatrix f (relabel σ x) (relabel σ y) = squareMatrix f x y := by
  let e : Equiv.Perm (Slot r n) := Equiv.arrowCongr (Equiv.refl (Fin r)) σ
  have e' (s : Slot r n) : e s = σ ∘ s := rfl
  symm
  refine Fintype.sum_equiv e _ _ (fun s => ?_)
  rw [e',hf]
  congr 1
  refine Fintype.sum_equiv e _ _ (fun t => ?_)
  rw [e',hf,show value n (σ ∘ s) (σ ∘ t) = value n s t from value_inj n σ.toEmbedding s t]

lemma square_energy (f : Tri n → Slot r n → ℝ) (v : Tri n → ℝ) :
    (∑ x, v x * (∑ y, squareMatrix f x y * v y)) = testEnergy v f := by
  simp only [testEnergy,readRow,squareMatrix,mul_sum,sum_mul]
  simp_rw [sum_comm (s:=(univ : Finset (Tri n))) (t:=(univ : Finset (Slot r n)))]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

lemma energy_positive (f : Tri n → Slot r n → ℝ) (v : Tri n → ℝ) :
    0 ≤ testEnergy v f := by
  have eq (s t : Slot r n) : value n s t = kernel s t := rfl
  simp only [testEnergy,eq,kernel_eq,sum_mul,mul_sum]
  simp_rw [sum_comm (s:=(univ : Finset (Slot r n))) (t:=univ.filter
      (matching (r:=r) (n:=n)))]
  refine sum_nonneg fun P _ => ?_
  convert sq_nonneg (∑ s, readRow v f s * signRow P s) using 1
  rw [sq,sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun t _ => by ring

lemma all_rows {v : Tri n → ℝ} (hn : 12 ≤ n)
    (hv : ∀ r, r < 7 → ∀ a, testEnergy v (observe a r) = 0) :
    ∀ r, r < 7 → ∀ (f : Tri n → Slot r n → ℝ), equivariant f → onInjections f →
      ∀ s, readRow v f s = 0 := by
  have step (r : ℕ) (hr : r<7)
      (hm : ∀ a (i : Fin r) (s : Slot r n), ∑ k : Fin n,
        readRow v (observe a r) (Function.update s i k) = 0)
      (f : Tri n → Slot r n → ℝ) (hf : equivariant f) (hs : onInjections f) (s : Slot r n) :
      readRow v f s = 0 := by
    refine level_decomp v f hr hf hs s (fun a => ?_)
    by_contra h
    have he : ∀ t, ¬ Function.Injective t → readRow v (observe a r) t = 0 := by
      intro t ht
      exact sum_eq_zero fun x _ => by rw [observe_onInjections a r x t ht,mul_zero]
    exact (harmonic_strict _ he (by omega) (by omega) (hm a) ⟨s,h⟩).ne (hv r hr a).symm
  intro r
  induction r with
  | zero =>
    intro hr
    exact step 0 hr (fun _ i => Fin.elim0 i)
  | succ r ih =>
    intro hr
    apply step _ hr
    intro a i s
    rw [lower_read]
    exact ih (by omega) _ (lower_equiv i (observe_equiv a _))
      (lower_onInjections i (observe_onInjections a _)) _

end DenseSix
end





/-! An overcomplete matrix of all invariant slot tests. -/
noncomputable section
namespace DenseSix
open MOthree.Mark Finset
open scoped Classical

variable {n r : ℕ}


open Matrix

def frameMat (n : ℕ) : Matrix (Tri n) (Tri n) ℝ :=
   Matrix.of fun x y => ∑ r ∈ range 7, ∑ a : tests n, squareMatrix (observe a r) x y

lemma frame_fixed (σ : Equiv.Perm (Fin n)) :
    (frameMat n).submatrix (relabelEquiv σ) (relabelEquiv σ) = frameMat n := by
  ext x y
  change (∑ r ∈ range 7, ∑ a : tests n,
    squareMatrix (observe a r) (relabel σ x) (relabel σ y)) = _
  exact sum_congr rfl fun r _ => sum_congr rfl fun a _ =>
    square_equiv (observe_equiv a r) σ x y

theorem frame_posdef (hn : 12 ≤ n) : (frameMat n).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  constructor
  · unfold Matrix.IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial]
    ext x y
    simp only [transpose_apply,frameMat,of_apply]
    exact sum_congr rfl fun r _ => sum_congr rfl fun a _ => square_sym _ _ _
  intro v hv
  have h : star v ⬝ᵥ (frameMat n) *ᵥ v =
      ∑ r ∈ range 7, ∑ a : tests n, testEnergy v (observe a r) := by
    simp only [dotProduct,mulVec,frameMat,of_apply,star_trivial,sum_mul,mul_sum]
    simp_rw [sum_comm (s:=(univ : Finset (Tri n))) (t:=range 7)]
    simp_rw [sum_comm (s:=(univ : Finset (Tri n))) (t:=(univ : Finset (tests n)))]
    refine sum_congr rfl fun r _ => sum_congr rfl fun a _ => ?_
    simpa only [mul_sum] using square_energy (observe a r) v
  rw [h]
  have he : ∃ (r : ℕ), r < 7 ∧ ∃ a, testEnergy v (observe a r) ≠ 0 := by
    by_contra! h'
    exact hv (singleton_rows (all_rows hn h'))
  obtain ⟨r,hr,a,ha⟩ := he
  exact sum_pos' (fun _ _ => sum_nonneg fun _ _ => energy_positive _ _)
     ⟨r,mem_range.mpr hr,sum_pos' (fun _ _ => energy_positive _ _)
       ⟨a,mem_univ _,lt_of_le_of_ne (energy_positive _ _) (Ne.symm ha)⟩⟩

def acted (M : Matrix (Tri n) (Tri n) ℝ) (f : Tri n → Slot r n → ℝ)
    (x : Tri n) (s : Slot r n) : ℝ := ∑ y, M x y * f y s

lemma acted_equiv {M : Matrix (Tri n) (Tri n) ℝ}
    (hm : ∀ σ, M.submatrix (relabelEquiv σ) (relabelEquiv σ) = M)
    {f : Tri n → Slot r n → ℝ} (hf : equivariant f) :
    equivariant (acted M f) := by
  intro σ x s
  symm
  refine Fintype.sum_equiv (relabelEquiv σ) _ _ (fun y => ?_)
  have he : M (relabel σ x) (relabel σ y) = M x y := congrArg (fun N : Matrix (Tri n) (Tri n) ℝ => N x y) (hm σ)
  change _ = M (relabel σ x) (relabel σ y) * f (relabel σ y) (σ ∘ s)
  rw [he,hf]

lemma square_acted (M : Matrix (Tri n) (Tri n) ℝ)
    (f : Tri n → Slot r n → ℝ) (x y : Tri n) :
    squareMatrix (acted M f) x y = ∑ t, (∑ s, M x s * squareMatrix f s t) * M y t := by
  simp only [acted,squareMatrix,sum_mul,mul_sum]
  simp_rw [sum_comm (s:=(univ : Finset (Tri n))) (t:=(univ : Finset (Slot r n)))]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma frame_acted (M : Matrix (Tri n) (Tri n) ℝ) (x y : Tri n) :
     (M * frameMat n * Mᵀ) x y =
     ∑ r ∈ range 7, ∑ a : tests n, squareMatrix (acted M (observe a r)) x y := by
  simp only [Matrix.mul_apply,transpose_apply,frameMat,of_apply,
    square_acted,mul_sum,sum_mul]
  simp_rw [sum_comm (s:=(univ : Finset (Tri n))) (t:=range 7)]
  simp_rw [sum_comm (s:=(univ : Finset (Tri n))) (t:=(univ : Finset (tests n)))]

theorem frame_decompose (hn : 12 ≤ n)
    (K : Matrix (Tri n) (Tri n) ℝ) (hk : K.PosSemidef)
    (hI : ∀ (σ : Equiv.Perm (Fin n)) (x y : Tri n), K (relabel σ x) (relabel σ y)=K x y) :
    ∃ (F : ∀ r, tests n → Tri n → Slot r n → ℝ),
         (∀ r a, equivariant (F r a)) ∧
         ∀ x y, K x y = ∑ r ∈ range 7, ∑ a, squareMatrix (F r a) x y := by
  let M := congruence (frameMat n) K
  have hi (σ : Equiv.Perm (Fin n)) : M.submatrix (relabelEquiv σ) (relabelEquiv σ) = M :=
    congruence_fixed (frame_posdef hn) hk _ (frame_fixed σ) (Matrix.ext (hI σ))
  refine ⟨fun r a => acted M (observe a r),
    fun r a => acted_equiv hi (observe_equiv a r), fun x y => ?_⟩
  rw [← frame_acted,show M * frameMat n * Mᵀ = K from congruence_form (frame_posdef hn) hk]

end DenseSix
end

/-! Decoding a marked incidence mask and the eight ordinary vertex colors. -/
noncomputable section
namespace DenseSix
open MOthree.Mark Finset
open scoped Classical

variable {n r : ℕ}


def codeword (p : Fin r → Prop) := ∑ i, if p i then 2^i.val else (0:ℕ)
lemma word_split (p : Fin (r+1) → Prop) :
    codeword p = (if p 0 then 1 else 0) + 2 * codeword (fun i : Fin r => p i.succ) := by
  unfold codeword
  rw [Fin.sum_univ_succ,mul_sum]
  simp only [Fin.val_zero,pow_zero,Fin.val_succ,pow_succ',mul_ite,mul_zero]

lemma word_unique : Function.Injective (codeword (r:=r)) := by
  induction r with
  | zero =>
    intro p q _
    exact funext (fun i => Fin.elim0 i)
  | succ r ih =>
    intro p q h
    rw [word_split,word_split] at h
    have a : p 0 ↔ q 0 := by
      by_cases hp : p 0 <;> by_cases hq : q 0 <;> simp [hp,hq] at h ⊢ <;> omega
    have b := ih (show codeword (fun i : Fin r => p i.succ) =
        codeword (fun i : Fin r => q i.succ) from by simp only [a] at h; omega)
    funext i
    refine Fin.cases (propext a) ?_ i
    exact fun j => congrFun b j

lemma masks_word (A : Edge n) (t : Slot r n) :
    masks A t = codeword (fun i => t i ∈ A) := by
  unfold masks codeword
  exact sum_congr rfl fun i _ => by by_cases h : t i ∈ A <;> simp [h]

lemma masks_equal {A B : Edge n} {s t : Slot r n} (he : masks A s = masks B t)
    (i : Fin r) : s i ∈ A ↔ t i ∈ B := by
  have eq : codeword (fun j => s j ∈ A) = codeword (fun j => t j ∈ B) := by
    rw [← masks_word,← masks_word,he]
  exact Iff.of_eq (congrFun (word_unique eq) i)

def trimMark (I : Finset (Fin r)) (z : ℕ) :=
  codeword (fun i => i ∉ I ∧ Function.invFun (codeword (r:=r)) z i)

lemma trim_masks (I : Finset (Fin r)) (A : Edge n) (t : Slot r n) :
    trimMark I (masks A t) = codeword (fun i => i∉I ∧ t i∈A) := by
  rw [trimMark,masks_word,Function.leftInverse_invFun word_unique _]

abbrev Ink := Bool × Bool × Bool
def ink (x : Tri n) (z : Fin n) : Ink :=
  (decide (z∈x.1.val),decide (z∈x.2.1.val),decide (z∈x.2.2.val))

def countInk (x : Tri n) (c : Ink) := (univ.filter (fun z => ink x z = c)).card

def geometry (x : Tri n) :=
  ((x.1.val ∪ x.2.1.val).card,(x.1.val ∪ x.2.2.val).card,
   (x.2.1.val ∪ x.2.2.val).card,(depth x).card)

lemma count_colors (x : Tri n) (p : Ink → Bool) :
    (univ.filter (fun i => p (ink x i))).card =
      ∑ c : Ink, if p c then countInk x c else 0 := by
  have h : (univ.filter (fun i => p (ink x i))).card =
      ∑ i, if p (ink x i) then (1:ℕ) else 0 := by rw [← sum_filter];simp
  rw [h]
  rw [← Finset.sum_fiberwise univ (ink x)]
  refine sum_congr rfl fun c _ => ?_
  have eq : (∑ i ∈ univ.filter (fun i => ink x i=c), if p (ink x i) then (1:ℕ) else 0) =
      ∑ _i ∈ univ.filter (fun i => ink x i=c), if p c then 1 else 0 :=
    sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  rw [eq]
  cases p c <;> simp [countInk]

lemma same_colors {x y : Tri n} (he : geometry x = geometry y) :
    ∀ c, countInk x c = countInk y c := by
  have A := count_colors (n:=n)
  have e (p : Ink → Bool)
      (hp : (univ.filter fun i => p (ink x i)).card =
            (univ.filter fun i => p (ink y i)).card) :
      (∑ c : Ink, if p c then countInk x c else 0) =
      ∑ c : Ink, if p c then countInk y c else 0 := by rw [← A,← A,hp]
  simp only [geometry,Prod.mk.injEq] at he
  have u := e (fun _ => true) (by simp)
  have a := e (fun c => c.1) (by simp [ink,x.1.property,y.1.property])
  have b := e (fun c => c.2.1) (by simp [ink,x.2.1.property,y.2.1.property])
  have c := e (fun c => c.2.2) (by simp [ink,x.2.2.property,y.2.2.property])
  have key (A B : Edge n) :
      (univ.filter fun i => i∈A ∨ i∈B) = A ∪ B := by ext i; simp
  have d := e (fun t => t.1 || t.2.1) (by simpa [ink,key] using he.1)
  have f := e (fun t => t.1 || t.2.2) (by simpa [ink,key] using he.2.1)
  have g := e (fun t => t.2.1 || t.2.2) (by simpa [ink,key] using he.2.2.1)
  have all (A B C : Edge n) :
      (univ.filter fun i => (i∈A ∨ i∈B) ∨ i∈C) = (A ∪ B) ∪ C := by ext i; simp [or_assoc]
  have h := e (fun t => (t.1 || t.2.1) || t.2.2)
    (by simpa [ink,all,depth] using he.2.2.2)
  simp [Ink,Fintype.sum_prod_type] at u a b c d f g h
  rintro ⟨i,j,k⟩
  cases i <;> cases j <;> cases k <;> omega

end DenseSix
end

/-! An equivariant coefficient depends only on geometry and marked incidences. -/
noncomputable section
namespace DenseSix
open MOthree.Mark Finset
open scoped Classical

variable {n r : ℕ}


def markAt (s : Slot r n) (z : Fin n) : Option (Fin r) :=
  if h : ∃ i,s i = z then some h.choose else none

lemma markAt_eq {s : Slot r n} (hs : Function.Injective s) (i : Fin r) :
    markAt s (s i) = some i := by
  unfold markAt
  split
  next h => exact congrArg _ (hs h.choose_spec)
  next h => exact False.elim (h ⟨i,rfl⟩)

lemma markAt_some {s : Slot r n} (hs : Function.Injective s) (z : Fin n) (i : Fin r) :
    markAt s z = some i ↔ s i = z := by
  constructor
  · unfold markAt
    split
    next h =>
      intro e
      rw [← Option.some.inj e]
      exact h.choose_spec
    · simp
  · rintro rfl
    exact markAt_eq hs _

lemma markAt_none {s : Slot r n} (z : Fin n) :
    markAt s z = none ↔ z ∉ univ.image s := by
  by_cases h : ∃ i,s i = z <;> simp [markAt,h]

def palette (x : Tri n) (s : Slot r n) (z : Fin n) := (ink x z,markAt s z)

lemma color_complement (x : Tri n) (s : Slot r n) (hs : Function.Injective s) (a : Ink) :
    (univ.filter fun z => palette x s z = (a,none)).card =
       countInk x a - (univ.filter fun i => ink x (s i)=a).card := by
  let U := univ.filter fun z => ink x z = a
  let I := univ.filter fun i => ink x (s i) = a
  have eq : (univ.filter fun z => palette x s z = (a,none)) = U \ I.image s := by
    ext z
    simp only [U,I,mem_filter,mem_univ,palette,Prod.mk.injEq,markAt_none,mem_sdiff,
      mem_image,true_and]
    constructor
    · exact fun ⟨h,h'⟩ => ⟨h,by rintro ⟨i,_,e⟩; exact h' ⟨i,e⟩⟩
    · rintro ⟨h,h'⟩
      exact ⟨h,by rintro ⟨i,e⟩; exact h' ⟨i,e.symm ▸ h,e⟩⟩
  have hsub : I.image s ⊆ U :=
    image_subset_iff.mpr fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  rw [eq,card_sdiff_of_subset hsub,card_image_of_injective _ hs]
  rfl

lemma color_equality {x y : Tri n} {s t : Slot r n}
    (he : geometry x = geometry y) (hi : ∀ i, ink x (s i) = ink y (t i))
    (hs : Function.Injective s) (ht : Function.Injective t)
    (c : Ink × Option (Fin r)) :
    (univ.filter fun z => palette x s z = c).card =
      (univ.filter fun z => palette y t z = c).card := by
  rcases c with ⟨a,_|i⟩
  · rw [color_complement _ _ hs,color_complement _ _ ht,same_colors he]
    simp only [hi]
  · have eq (w : Tri n) (q : Slot r n) (hq : Function.Injective q) :
        (univ.filter fun z => palette w q z = (a,some i)) =
          if ink w (q i)=a then {q i} else ∅ := by
      ext z
      simp only [mem_filter,mem_univ,palette,Prod.mk.injEq,markAt_some hq,true_and]
      by_cases h : q i=z
      · subst z
        split <;> simp [*]
      · split <;> simp [h,Ne.symm h]
    rw [eq _ _ hs,eq _ _ ht,hi]
    split <;> simp

lemma palette_transport {x y : Tri n} {s t : Slot r n}
    (he : geometry x = geometry y) (hi : ∀ i, ink x (s i) = ink y (t i))
    (hs : Function.Injective s) (ht : Function.Injective t) :
    ∃ σ : Equiv.Perm (Fin n), relabel σ x = y ∧ σ ∘ s = t := by
  have h (c : Ink × Option (Fin r)) :
      Fintype.card {z // palette x s z = c} = Fintype.card {z // palette y t z = c} := by
    simpa only [Fintype.card_subtype] using color_equality he hi hs ht c
  let m (c : Ink × Option (Fin r)) := Fintype.equivOfCardEq (h c)
  let σ := (Equiv.sigmaFiberEquiv (palette x s)).symm.trans
      ((Equiv.sigmaCongrRight m).trans (Equiv.sigmaFiberEquiv (palette y t)))
  have hσ (i : Fin n) : palette y t (σ i) = palette x s i :=
    (m (palette x s i) ⟨i,rfl⟩).property
  have a (A B : CardEdge n) (hA : ∀ i, decide (σ i ∈ B.val) = decide (i ∈ A.val)) :
      ren σ A = B := by
    apply Subtype.ext
    ext z
    obtain ⟨i,rfl⟩ := σ.surjective z
    change σ.toEmbedding i ∈ A.val.map σ.toEmbedding ↔ σ i ∈ B.val
    rw [mem_map']
    simpa using (hA i).symm
  refine ⟨σ,Prod.ext (a _ _ (fun i => congrArg (fun u => u.1.1) (hσ i)))
     (Prod.ext (a _ _ (fun i => congrArg (fun u => u.1.2.1) (hσ i)))
       (a _ _ (fun i => congrArg (fun u => u.1.2.2) (hσ i)))),?_⟩
  funext i
  have e : markAt t (σ (s i)) = markAt s (s i) := congrArg Prod.snd (hσ (s i))
  rw [markAt_eq hs i,markAt_some ht] at e
  exact e.symm

end DenseSix
end

/-! Vanishing of the nonconstant Möbius terms on matching rows. -/
noncomputable section
namespace DenseSix
open MOthree.Mark Finset
open scoped Classical

variable {n r : ℕ}


lemma sign_zero {P : Pairs r n} (h : matching P) (s : Slot r n)
    (hs : ¬ Function.Injective s) : signRow P s = 0 := by
  by_contra he
  have good (i : Fin r) : s i ∈ P i := by
    by_contra hi
    exact he (prod_eq_zero (mem_univ i) (by simp [orient,hi]))
  apply hs
  intro i j h'
  by_contra hij
  exact disjoint_left.mp (h.2 i j hij) (good i) (h'.symm ▸ good j)

lemma orient_zero {P : Edge n} (hp : P.card=2) : ∑ i,orient P i = 0 := by
  have eq : ∑ i,orient P i = ∑ i ∈ P,orient P i :=
    (sum_subset (subset_univ P) (fun i _ hi => by simp [orient,hi])).symm
  rw [eq]
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hp
  rcases lt_or_gt_of_ne hij with h|h <;>
    simp [orient,hij,h,not_lt.mpr h.le]

lemma sign_marginal {P : Pairs r n} (h : matching P) (s : Slot r n) (i : Fin r) :
    ∑ k : Fin n, signRow P (Function.update s i k) = 0 := by
  have e (k : Fin n) :
      signRow P (Function.update s i k) =
      (∏ j ∈ univ.erase i, orient (P j) (s j))* orient (P i) k := by
    unfold signRow
    rw [← prod_erase_mul _ _ (mem_univ i),Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  simp_rw [e]
  rw [← mul_sum,orient_zero (h.1 i),mul_zero]

lemma alt_cancel (f : Finset (Fin r) → ℝ) (i : Fin r)
    (hf : ∀ J, i∉J → f (insert i J) = f J) :
    ∑ J : Finset (Fin r), (-1:ℝ)^J.card * f J = 0 := by
  let toggle (J : Finset (Fin r)) := if i∈J then J.erase i else insert i J
  have e (J : Finset (Fin r)) (h : i∉J) :
      (-1:ℝ)^J.card * f J + (-1:ℝ)^(insert i J).card * f (insert i J) = 0 := by
    rw [hf J h,card_insert_of_notMem h,pow_succ]
    ring
  refine sum_involution (fun J _ => toggle J) ?_ ?_ (fun _ _ => mem_univ _) ?_
  · intro J _
    by_cases h : i∈J
    · rw [show toggle J = J.erase i from if_pos h,add_comm]
      simpa only [insert_erase h] using e (J.erase i) (notMem_erase i J)
    · rw [show toggle J = insert i J from if_neg h]
      exact e J h
  · intro J _ _ ht
    by_cases h : i∈J
    · have he : i∉toggle J := by simp [toggle,h]
      exact he (ht.symm ▸ h)
    · have he : i∈toggle J := by simp [toggle,h]
      exact h (ht ▸ he)
  · intro J _
    by_cases h : i∈J <;> simp [toggle,h]

theorem square_rows (f : Tri n → Slot r n → ℝ) (x y : Tri n) :
    squareMatrix f x y = ∑ P ∈ univ.filter (matching (r:=r) (n:=n)),
      (∑ s, f x s * signRow P s) * (∑ t, f y t * signRow P t) := by
  have he (s t : Slot r n) : value n s t = kernel s t := rfl
  simp only [squareMatrix,he,kernel_eq,sum_mul,mul_sum]
  simp_rw [sum_comm (s:=(univ : Finset (Slot r n))) (t:=univ.filter
      (matching (r:=r) (n:=n)))]
  refine sum_congr rfl fun P _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring

end DenseSix
end

/-! Localize each full tuple coefficient to its triple's at most six labels. -/
noncomputable section
namespace DenseSix
open MOthree.Mark Finset
open scoped Classical

variable {n r : ℕ}


abbrev Pattern := ℕ × ℕ × ℕ × ℕ

def lookupCoeff (f : Tri n → Slot r n → ℝ) (G : Pattern) (a b c : ℕ) : ℝ :=
  if h : ∃ p : Tri n × Slot r n, Function.Injective p.2 ∧ geometry p.1 = G ∧
      masks p.1.1.val p.2 = a ∧ masks p.1.2.1.val p.2 = b ∧ masks p.1.2.2.val p.2 = c then
    f h.choose.1 h.choose.2 else 0

lemma lookup_eq {f : Tri n → Slot r n → ℝ} (hf : equivariant f)
    (x : Tri n) (s : Slot r n) (hs : Function.Injective s) :
    lookupCoeff f (geometry x) (masks x.1.val s) (masks x.2.1.val s) (masks x.2.2.val s) =
      f x s := by
  unfold lookupCoeff
  split
  next h =>
    obtain ⟨ht,he,ha,hb,hc⟩ := h.choose_spec
    have hi (i : Fin r) : ink h.choose.1 (h.choose.2 i) = ink x (s i) := by
      simp only [ink,masks_equal ha i,masks_equal hb i,masks_equal hc i]
    obtain ⟨σ,h1,h2⟩ := palette_transport he hi ht hs
    exact (hf σ h.choose.1 h.choose.2).symm.trans (by rw [h1,h2])
  next h => exact False.elim (h ⟨(x,s),hs,rfl,rfl,rfl,rfl⟩)

def cutTerm (f : Tri n → Slot r n → ℝ) (G : Pattern) (a b c : ℕ)
    (I : Finset (Fin r)) :=
  lookupCoeff f G (trimMark I a) (trimMark I b) (trimMark I c)

def bundleTerm (f : Tri n → Slot r n → ℝ) (G : Pattern) (a b c : ℕ) :=
   ∑ I : Finset (Fin r), (-1:ℝ)^I.card * cutTerm f G a b c I

def chopped (f : Tri n → Slot r n → ℝ) (x : Tri n) (s : Slot r n) :=
   cutTerm f (geometry x) (masks x.1.val s) (masks x.2.1.val s) (masks x.2.2.val s)

def bundled (f : Tri n → Slot r n → ℝ) (x : Tri n) (s : Slot r n) :=
   bundleTerm f (geometry x) (masks x.1.val s) (masks x.2.1.val s) (masks x.2.2.val s)

lemma chop_insert {x : Tri n} {s : Slot r n} {i : Fin r} (hi : s i∉depth x)
    (I : Finset (Fin r)) (f : Tri n → Slot r n → ℝ) :
    chopped f x s (insert i I) = chopped f x s I := by
  have h (A : Edge n) (ha : s i∉A) :
      trimMark (insert i I) (masks A s) = trimMark I (masks A s) := by
    rw [trim_masks,trim_masks]
    exact congrArg _ (funext (fun j => propext (by
      by_cases hji : j=i
      · simp [hji,ha]
      · simp [hji])))
  simp only [depth,mem_union,not_or] at hi
  simp only [chopped,cutTerm,h _ hi.1.1,h _ hi.1.2,h _ hi.2]

lemma chop_update (f : Tri n → Slot r n → ℝ) (x : Tri n) (s : Slot r n)
    {I : Finset (Fin r)} {i : Fin r} (hi : i∈I) (k : Fin n) :
    chopped f x (Function.update s i k) I = chopped f x s I := by
  have h (A : Edge n) : trimMark I (masks A (Function.update s i k)) =
      trimMark I (masks A s) := by
    rw [trim_masks,trim_masks]
    exact congrArg _ (funext (fun j => propext (by
      by_cases hji : j=i
      · simp [hji,hi]
      · simp [Function.update_of_ne hji])))
  simp only [chopped,cutTerm,h]

lemma chop_original {f : Tri n → Slot r n → ℝ} (hf : equivariant f)
    (x : Tri n) (s : Slot r n) (hs : Function.Injective s) :
    chopped f x s ∅ = f x s := by
  have h (A : Edge n) : trimMark (∅ : Finset (Fin r)) (masks A s) = masks A s := by
    rw [trim_masks,masks_word]
    simp
  simp only [chopped,cutTerm,h,lookup_eq hf x s hs]

lemma charge_bundled {f : Tri n → Slot r n → ℝ} (hf : equivariant f)
    (hn : 0 < n) (x : Tri n) {P : Pairs r n} (hp : matching P) :
    charge P (depth x) (bundled f x) = ∑ s, f x s*signRow P s := by
  have e : charge P (depth x) (bundled f x) =
      ∑ s, (∑ I : Finset (Fin r), (-1:ℝ)^I.card * chopped f x s I) * signRow P s := by
    unfold charge
    apply sum_subset (subset_univ _)
    intro s _ hs
    by_cases h : Function.Injective s
    · have ho : ¬∀ i, s i∈depth x := fun hall => hs (slots_mem.mpr ⟨h,hall⟩)
      obtain ⟨i,hi⟩ := not_forall.mp ho
      have hc := alt_cancel (chopped f x s) i (fun I _ => chop_insert hi I f)
      exact mul_eq_zero_of_left hc _
    · rw [sign_zero hp s h,mul_zero]
  rw [e]
  simp_rw [sum_mul]
  rw [sum_comm,sum_eq_single (∅ : Finset (Fin r))]
  · refine sum_congr rfl fun s _ => ?_
    by_cases hs : Function.Injective s
    · simp [chop_original hf x s hs]
    · rw [sign_zero hp s hs,mul_zero,mul_zero]
  · intro I _ hI
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hI
    exact zero_fiber hn (signRow P) (fun s => (-1:ℝ)^I.card * chopped f x s I)
       i (fun s => sign_marginal hp s i) (fun s k => by rw [chop_update f x s hi k])
  · simp

theorem localize_form {f : Tri n → Slot r n → ℝ} (hf : equivariant f)
    (hn : 0 < n) (x y : Tri n) :
    squareMatrix f x y = atom n (depth x) (depth y) (bundled f x) (bundled f y) := by
  rw [square_rows,atom_eq]
  exact sum_congr rfl fun P hp => by
    rw [charge_bundled hf hn x (mem_filter.mp hp).2, charge_bundled hf hn y (mem_filter.mp hp).2]

theorem invariant_certificate (hn : 12 ≤ n)
    (K : Matrix (Tri n) (Tri n) ℝ) (hk : K.PosSemidef)
    (hI : ∀ (σ : Equiv.Perm (Fin n)) (x y : Tri n), K (relabel σ x) (relabel σ y) = K x y) :
    ∃ (d : ℕ) (H : Coeff d), ∀ x y : Tri n,
      K x y = tensor n H x.1.val x.2.1.val x.2.2.val y.1.val y.2.1.val y.2.2.val := by
  obtain ⟨F,hF,hK⟩ := frame_decompose hn K hk hI
  let e := Fintype.equivFin (tests n)
  let H : Coeff (Fintype.card (tests n)) :=
    fun r a b c u i j k m => bundleTerm (F r (e.symm m)) (a,b,c,u) i j k
  refine ⟨_,H, fun x y => ?_⟩
  rw [hK,tensor]
  refine sum_congr rfl fun r _ => Fintype.sum_equiv e _ _ (fun j => ?_)
  rw [localize_form (hF r j) (by omega)]
  have he (z : Tri n) : flag (r:=r) H (e j) z.1.val z.2.1.val z.2.2.val = bundled (F r j) z := by
    funext s
    simp only [flag,H,Equiv.symm_apply_apply]
    rfl
  rw [he x,he y]
  rfl

end DenseSix
end
end

-- Diagonal
section
/-! Recover symmetric coefficients from diagonal identities in any degree.
Use all submultisets of the indexed arguments. This also covers repetitions. -/
noncomputable section
namespace DenseSix
open Finset
open scoped Classical

variable {α : Type} {m : ℕ}

def unseen (j : Fin m → Fin m) : Finset (Fin m) :=
  univ.filter fun b => ∀ i, j i ≠ b

lemma unseen_sum (j : Fin m → Fin m) :
    (∑ t ∈ (unseen j).powerset, (-1:ℝ)^t.card) =
    if Function.Bijective j then 1 else 0 := by
  have H := prod_one_add (f:=fun _ : Fin m => (-1:ℝ)) (unseen j)
  simp only [prod_const] at H
  rw [← H]
  split
  next hb =>
    have e : unseen j = ∅ := by
      ext b
      obtain ⟨i,hi⟩ := hb.2 b
      simp [unseen,show ∃ i, j i = b from ⟨i,hi⟩]
    simp [e]
  next hn =>
    have e : ¬ Function.Surjective j := fun hh => hn (Finite.surjective_iff_bijective.mp hh)
    unfold Function.Surjective at e
    push Not at e
    obtain ⟨b,hb⟩ := e
    have a : b ∈ unseen j := by simpa [unseen] using hb
    have x := card_pos.mpr (show (unseen j).Nonempty from ⟨b,a⟩)
    simp [zero_pow x.ne']

def polarProbe (x : Fin m → α) (t : Finset (Fin m)) (a : α) :=
  ∑ u : Fin m, if x u = a ∧ u ∉ t then (1:ℝ) else 0

lemma drops (x : Fin m → α) (t : Finset (Fin m)) (y : Fin m → α) :
    (∏ i, polarProbe x t (y i)) =
      ∑ j : Fin m → Fin m, if x ∘ j = y ∧ t ⊆ unseen j then (1:ℝ) else 0 := by
  unfold polarProbe
  rw [Fintype.prod_sum (κ:=fun _ : Fin m => Fin m)]
  refine sum_congr rfl fun j _ => ?_
  rw [prod_boole]
  have E : (∀ i ∈ univ, x (j i) = y i ∧ j i ∉ t) ↔ x ∘ j = y ∧ t ⊆ unseen j := by
    constructor
    · intro h
      refine ⟨funext fun i => (h i (mem_univ _)).1,fun b hb =>
        mem_filter.mpr ⟨mem_univ _,fun i e => ?_⟩⟩
      exact (h i (mem_univ _)).2 (by rw [e]; exact hb)
    · rintro ⟨eq,h⟩ i _
      exact ⟨congrFun eq i, fun he => (mem_filter.mp (h he)).2 i rfl⟩
  simp only [E]

lemma collapse (E : Finset α) (x : Fin m → α) (hx : ∀ i, x i ∈ E)
    (t : Finset (Fin m)) (f : (Fin m → α) → ℝ) :
    integrate E (polarProbe x t) f =
      ∑ j : Fin m → Fin m, if t ⊆ unseen j then f (x ∘ j) else 0 := by
  unfold integrate
  simp_rw [drops x t, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  let u : Fin m → ↥E := fun i => ⟨x (j i),hx (j i)⟩
  rw [sum_eq_single_of_mem u (mem_univ _)]
  · change f (x ∘ j) * (if x ∘ j = x ∘ j ∧ t ⊆ unseen j then (1:ℝ) else 0) = _
    simp
  · intro y _ hy
    have ne : x ∘ j ≠ fun i => (y i).val := fun e =>
      hy (funext fun i => Subtype.ext (congrFun e.symm i))
    simp [ne]

lemma polar_identity (E : Finset α) (f : (Fin m → α) → ℝ)
    (x : Fin m → α) (hx : ∀ i, x i ∈ E) :
    (∑ t : Finset (Fin m), (-1:ℝ)^t.card * integrate E (polarProbe x t) f) =
      ∑ p : Equiv.Perm (Fin m), f (x ∘ p) := by
  simp_rw [collapse E x hx, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ j : Fin m → Fin m, if Function.Bijective j then f (x ∘ j) else 0 := by
      refine sum_congr rfl fun j _ => ?_
      simp only [mul_ite,mul_zero,← sum_filter]
      have ht : (univ.filter fun t => t ⊆ unseen j) = (unseen j).powerset := by
        ext t
        simp
      rw [ht,← sum_mul,unseen_sum]
      simp
    _ = _ := by
      rw [← sum_filter]
      symm
      refine sum_bij (fun p _ => p.toFun) ?_ ?_ ?_ ?_
      · intro p _
        exact mem_filter.mpr ⟨mem_univ _,p.bijective⟩
      · intro p _ q _ e
        exact Equiv.ext (fun i => congrFun e i)
      · intro j hj
        exact ⟨Equiv.ofBijective j (mem_filter.mp hj).2,mem_univ _,rfl⟩
      · intros; rfl

theorem from_diagonal (E : Finset α) (f : (Fin m → α) → ℝ)
    (h : ∀ w, integrate E w f = 0)
    (x : Fin m → α) (hx : ∀ i, x i ∈ E) :
    (∑ p : Equiv.Perm (Fin m), f (x ∘ p)) = 0 := by
  rw [← polar_identity E f x hx]
  simp [h]

end DenseSix
end
end

-- FromSextic
section
noncomputable section
namespace DenseSix
open Finset MOthree.Mark
open scoped Classical
variable {n : ℕ} {α : Type}

theorem six_sym (E : Finset α) (F : α → α → α → α → α → α → ℝ)
    (hs : ∀ w, six E w F = 0)
    (x : Fin 6 → α) (hx : ∀ i, x i ∈ E) :
    ∑ p : Equiv.Perm (Fin 6),
      F (x (p 0)) (x (p 1)) (x (p 2)) (x (p 3)) (x (p 4)) (x (p 5)) = 0 := by
  simp only [six_eq] at hs
  exact from_diagonal E _ hs x hx

theorem to_twelve (hn : 12 ≤ n) {p h L : ℝ}
    {d : ℕ} (H : Coeff d)
    (hs : ∀ w, six ((univ : Edge n).powersetCard 2) w (gap n p h L H) = 0) :
    reduced n p h L := by
  refine ⟨d,H,?_⟩
  intro x hx
  let u := Fin.castLEEmb hn
  let a := fun i => (x i).map u
  have hcard (i : Fin 6) : a i ∈ (univ : Edge n).powersetCard 2 :=
    mem_powersetCard.mpr ⟨subset_univ _,by simp [a,hx]⟩
  have q := six_sym _ _ hs a hcard
  simpa only [a,gap_map] using q

theorem certified_iff (hn : 12 ≤ n) (p h L : ℝ) :
    reduced n p h L ↔ ∃ (d : ℕ) (H : Coeff d), ∀ w,
      six ((univ : Edge n).powersetCard 2) w (gap n p h L H) = 0 := by
  refine ⟨transferred hn,?_⟩
  rintro ⟨d,H,hH⟩
  exact to_twelve hn H hH

end DenseSix
end
end

-- TriKernel
section
noncomputable section
namespace DenseSix
open Finset MOthree.Mark
open scoped Classical

variable {n d : ℕ}

def triple (w : Edge n → ℝ) (t : Tri n) :=
  w t.1.val * w t.2.1.val * w t.2.2.val

def contract (K : Matrix (Tri n) (Tri n) ℝ) (w : Edge n → ℝ) :=
  ∑ x, ∑ y, K x y * triple w x * triple w y

def kernel6 (f : Edge n → Edge n → Edge n → Edge n → Edge n → Edge n → ℝ) :
    Matrix (Tri n) (Tri n) ℝ :=
  Matrix.of fun x y => f x.1.val x.2.1.val x.2.2.val y.1.val y.2.1.val y.2.2.val

lemma via_pairs (g : Edge n → ℝ) :
    (∑ x ∈ (univ : Edge n).powersetCard 2, g x) = ∑ x : CardEdge n, g x.val := by
  exact Finset.sum_subtype _ (p:=fun a : Edge n => a.card=2) (by simp) _

theorem contract_six (f : Edge n → Edge n → Edge n → Edge n → Edge n → Edge n → ℝ)
    (w : Edge n → ℝ) :
    six ((univ : Edge n).powersetCard 2) w f = contract (kernel6 f) w := by
  simp only [six,via_pairs,contract,Fintype.sum_prod_type,kernel6,Matrix.of_apply,triple,mul_assoc]

def mainPart (n : ℕ) (p h L : ℝ) (a b c d e f : Edge n) :=
  (L * MOtie.qLaw p h (a ∪ b).card * MOtie.qLaw p h (c ∪ d).card -
      MOtie.qLaw p h ((a ∪ b) ∪ (c ∪ d)).card) * base n e f

def rhs (p h L : ℝ) (w : Edge n → ℝ) :=
  (L * (MOtie.form2 p h w)^2 - MOtie.form4 p h w) * den w

lemma moment_contract (p h L : ℝ) (w : Edge n → ℝ) :
    contract (kernel6 (mainPart n p h L)) w = rhs p h L w := by
  let E := (univ : Edge n).powersetCard 2
  let G (a b : Edge n) := MOtie.qLaw p h (a ∪ b).card
  let R (a b c d : Edge n) := L * G a b * G c d -
      MOtie.qLaw p h ((a ∪ b) ∪ (c ∪ d)).card
  have hs : quad4 E w R = L*(MOtie.form2 p h w)^2 - MOtie.form4 p h w := by
    change quad4 E w R = L*(MOtie.quad2 E w G)^2 - MOtie.form4 p h w
    rw [← MOtie.split4]
    simp only [R,G,quad4,MOtie.form4,E,sub_mul,sum_sub_distrib]
  rw [← contract_six,rhs,← hs]
  exact six_split _ _ _ _

lemma via_kernel (hn : 12 ≤ n) (p h L : ℝ)
    (K : Matrix (Tri n) (Tri n) ℝ) (H : Coeff d)
    (he : ∀ x y : Tri n, K x y =
      tensor n H x.1.val x.2.1.val x.2.2.val y.1.val y.2.1.val y.2.2.val)
    (hk : ∀ w, contract K w = rhs p h L w) : reduced n p h L := by
  have hK : K = kernel6 (tensor n H) := Matrix.ext he
  rw [hK] at hk
  apply to_twelve hn H
  intro w
  have h := sub_eq_zero.mpr ((moment_contract p h L w).trans (hk w).symm)
  simp only [← contract_six,mainPart,six,← sum_sub_distrib] at h
  simpa only [six,gap,sub_mul] using h

end DenseSix
end
end

-- AverageGram
section
/-! Average an arbitrary Gram representation. The input need not have any
permutation symmetries or canonical ordering of its cubic factors. -/
noncomputable section
namespace DenseSix
open Finset MOthree.Mark
open scoped Classical

variable {n : ℕ}
abbrev SigmaN (n : ℕ) := Equiv.Perm (Fin n)
abbrev KernelN (n : ℕ) := Matrix (Tri n) (Tri n) ℝ

def conjGram (K : KernelN n) (σ : SigmaN n) :=
  K.submatrix (relabel σ) (relabel σ)
def symGram (K : KernelN n) :=
  (Fintype.card (SigmaN n) : ℝ)⁻¹ • ∑ σ : SigmaN n, conjGram K σ

lemma relabel_mul (σ τ : SigmaN n) (x : Tri n) :
    relabel (σ * τ) x = relabel σ (relabel τ x) := by
  have e (v : CardEdge n) : ren (σ*τ) v = ren σ (ren τ v) := by
    apply Subtype.ext
    simp only [ren,map_map]
    rfl
  simp only [relabel,e]

lemma symGram_pos {K : KernelN n} (hk : K.PosSemidef) : (symGram K).PosSemidef := by
  exact (Matrix.posSemidef_sum univ (x:=conjGram K)
    (fun σ _ => hk.submatrix (relabel σ))).smul (by positivity)

lemma symGram_inv (K : KernelN n) (τ : SigmaN n) (x y : Tri n) :
    symGram K (relabel τ x) (relabel τ y) = symGram K x y := by
  simp only [symGram, Matrix.smul_apply, Matrix.sum_apply,conjGram,
    Matrix.submatrix_apply,← relabel_mul]
  exact congrArg (_ • ·) (Equiv.sum_comp (Equiv.mulRight τ)
    (fun σ => K (relabel σ x) (relabel σ y)))

lemma contract_relabel (K : KernelN n) (σ : SigmaN n) (w : Edge n → ℝ) :
    contract (conjGram K σ) w =
      contract K (fun a => w (a.map σ.symm.toEmbedding)) := by
  let v := fun a : Edge n => w (a.map σ.symm.toEmbedding)
  have ha (i : CardEdge n) : v (ren σ i).val = w i.val := by
    exact congrArg (fun a : CardEdge n => w a.val) (ren_inv σ i)
  have hb (x : Tri n) : triple v (relabel σ x) = triple w x := by
    simp only [triple,relabel,ha]
  change _ = contract K v
  symm
  unfold contract
  rw [← Equiv.sum_comp (relabelEquiv σ)]
  refine sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (relabelEquiv σ)]
  refine sum_congr rfl fun y _ => ?_
  change K (relabel σ x) (relabel σ y) * triple v (relabel σ x) *
    triple v (relabel σ y) = _
  rw [hb,hb]
  rfl

lemma main_inv (p h L : ℝ) (σ : SigmaN n) :
    conjGram (kernel6 (mainPart n p h L)) σ = kernel6 (mainPart n p h L) := by
  have hd (e f : Edge n) :
      base n (e.map σ.toEmbedding) (f.map σ.toEmbedding) = base n e f :=
    atom_map n σ.toEmbedding e f _ _ _ _ (fun _ => rfl) (fun _ => rfl)
  ext x y
  simp only [conjGram,kernel6,Matrix.of_apply,Matrix.submatrix_apply,relabel,ren,
    mainPart,hd,← map_union,card_map]

theorem average (K : KernelN n) (p h L : ℝ) (he : ∀ w, contract K w = rhs p h L w)
    (w : Edge n → ℝ) : contract (symGram K) w = rhs p h L w := by
  have h (σ : SigmaN n) : contract (conjGram K σ) w = rhs p h L w := by
    rw [contract_relabel, he,← moment_contract,← contract_relabel,main_inv,moment_contract]
  have ev : contract (symGram K) w =
      (Fintype.card (SigmaN n) : ℝ)⁻¹ * ∑ σ : SigmaN n, contract (conjGram K σ) w := by
    simp only [contract,symGram,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,
      mul_assoc, sum_mul,mul_sum]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
  rw [ev]
  simp_rw [h]
  have hp : (Fintype.card (SigmaN n) : ℝ) ≠ 0 := by positivity
  rw [sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ hp]

def Represents (n : ℕ) : Prop :=
  ∀ K : KernelN n, K.PosSemidef →
  (∀ (σ : SigmaN n) (x y : Tri n), K (relabel σ x) (relabel σ y) = K x y) →
  ∃ (d : ℕ) (H : Coeff d), ∀ x y : Tri n,
    K x y = tensor n H x.1.val x.2.1.val x.2.2.val y.1.val y.2.1.val y.2.2.val

theorem invariantize (hn : 12 ≤ n) (hr : Represents n)
    (p h L : ℝ) (K : KernelN n) (hk : K.PosSemidef)
    (he : ∀ w, contract K w = rhs p h L w) : reduced n p h L := by
  obtain ⟨d,H,hH⟩ := hr _ (symGram_pos hk) (symGram_inv K)
  exact via_kernel hn p h L (symGram K) H hH (average K p h L he)

end DenseSix
end
end

-- CubicGram
section
/-! The cubic polynomials need not be invariant, and a vertex index
may occur in several factors. -/
noncomputable section
namespace DenseSix
open Finset MOthree.Mark
open scoped Matrix
open scoped Classical
variable {n : ℕ} {I : Type}

abbrev Space (n : ℕ) := Edge n → ℝ

def Cubic (g : Space n → ℝ) : Prop :=
  ∃ B : Tri n → ℝ, ∀ w, g w = ∑ v, B v * triple w v

def SumSquares (g : Space n → ℝ) : Prop :=
  ∃ (d : ℕ) (u : Fin d → Space n → ℝ),
    (∀ i, Cubic (u i)) ∧ ∀ w, g w = ∑ i, (u i w)^2

lemma of_gram [Fintype I] (A : Matrix I (Tri n) ℝ) (w : Space n) :
    contract (Aᴴ * A) w = ∑ i : I, (∑ t : Tri n, A i t * triple w t)^2 := by
  simp only [contract,Matrix.mul_apply,Matrix.conjTranspose_apply,star_trivial,sum_mul]
  symm
  simp only [sq,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

theorem gram_of_cubes {f : Space n → ℝ} (hf : SumSquares f) :
    ∃ K : KernelN n, K.PosSemidef ∧ ∀ w, contract K w = f w := by
  obtain ⟨d,g,hg,eq⟩ := hf
  unfold Cubic at hg
  choose a ha using hg
  let A : Matrix (Fin d) (Tri n) ℝ := Matrix.of a
  refine ⟨Aᴴ*A,Matrix.posSemidef_conjTranspose_mul_self A,fun w => ?_⟩
  rw [of_gram,eq]
  simp_rw [ha]
  rfl

theorem squares_suffice (hn : 12 ≤ n) (hr : Represents n) (p h L : ℝ)
    (hS : SumSquares (n:=n) (rhs p h L)) : reduced n p h L := by
  obtain ⟨K,hK,he⟩ := gram_of_cubes hS
  exact invariantize hn hr p h L K hK he

end DenseSix
end
end

-- PairMultiplier
section
noncomputable section
namespace DenseSix
open Finset MOthree.Mark
open scoped Classical

variable {n : ℕ} {i j k l : Fin n}

lemma two_slots (h : i ≠ j) :
    slots 2 ({i,j} : Edge n) = {![i,j], ![j,i]} := by
  ext s
  rw [slots_mem,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hf,hm⟩
    have ha := hm 0
    have hb := hm 1
    have hd := hf.ne (show (0:Fin 2) ≠ 1 by decide)
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact False.elim (hd (ha.trans hb.symm))
    · exact Or.inl (by funext x; fin_cases x <;> simp [ha,hb])
    · exact Or.inr (by funext x; fin_cases x <;> simp [ha,hb])
    · exact False.elim (hd (ha.trans hb.symm))
  · intro e
    rcases e with rfl|rfl
    all_goals
      constructor
      · intro x y
        fin_cases x <;> fin_cases y <;> simp [h,h.symm]
      · intro x
        fin_cases x <;> simp

lemma different_order (h : i ≠ j) : (![i,j] : Slot 2 n) ≠ ![j,i] :=
  fun e => h (congrFun e 0)

lemma two_value (h : i ≠ j) (g : k ≠ l) :
    value n (![i,j] : Slot 2 n) ![k,l] =
    if i=l ∨ j=k then 0 else
      if i=k then (if j=l then ((n-2).descFactorial 2:ℝ) else -((n-3:ℕ):ℝ))
      else if j=l then -((n-3:ℕ):ℝ) else 1 := by
  have S : separated (![i,j] : Slot 2 n) ![k,l] ↔ ¬ (i=l ∨ j=k) := by
    simp [separated,Fin.forall_fin_two]
    grind
  have C : (equalSlots (![i,j] : Slot 2 n) ![k,l]).card =
      (if i=k then 1 else 0) + if j=l then 1 else 0 := by
    rw [equalSlots,Finset.card_filter,Fin.sum_univ_two]
    by_cases H : i=k <;> by_cases G : j=l <;> simp [H,G]
  rw [value,C]
  by_cases a : i=l ∨ j=k
  · rw [if_neg (mt S.mp (not_not.mpr a)),if_pos a]
  rw [if_pos (S.mpr a),if_neg a]
  have n1 : n+1-2*2 = n-3 := by omega
  have n2 : n+2-2*2 = n-2 := by omega
  by_cases b : i=k <;> by_cases c : j=l <;>
    simp [b,c,n1,n2]

set_option maxHeartbeats 2200000 in
lemma two_base (h : i ≠ j) (g : k ≠ l) :
    base n ({i,j} : Edge n) {k,l} =
    if ({i,j} : Edge n) = {k,l} then 2*((n-2).descFactorial 2:ℝ)
    else if Disjoint ({i,j} : Edge n) {k,l} then 4 else -2*((n-3:ℕ):ℝ) := by
  rw [base,atom,two_slots h,two_slots g]
  simp only [sum_pair (different_order h),sum_pair (different_order g),one_mul,
    two_value h g,two_value h g.symm,two_value h.symm g,two_value h.symm g.symm]
  have R : ({i,j} : Edge n) = {k,l} ↔ (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by
    constructor
    · intro e
      have a : i ∈ ({k,l} : Edge n) := e ▸ (show i ∈ ({i,j} : Edge n) by simp)
      have b : j ∈ ({k,l} : Edge n) := e ▸ (show j ∈ ({i,j} : Edge n) by simp)
      simp only [mem_insert,mem_singleton] at a b
      grind
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · rfl
      · exact pair_comm _ _
  have D : Disjoint ({i,j} : Edge n) {k,l} ↔ (i ≠ k ∧ i ≠ l) ∧ j ≠ k ∧ j ≠ l := by
    simp
    grind
  simp only [R,D]
  by_cases a : i = k <;> by_cases b : i = l <;> by_cases c : j = k <;>
    by_cases d : j = l <;> simp [a,b,c,d] <;> first | ring1 | grind

def multiplier (n : ℕ) (a b : Edge n) : ℝ :=
  if a=b then 2*((n-2).descFactorial 2:ℝ) else if Disjoint a b then 4 else -2*((n-3:ℕ):ℝ)

lemma eval_base (a b : CardEdge n) : base n a.val b.val = multiplier n a.val b.val := by
  obtain ⟨i,j,h,e⟩ := card_eq_two.mp a.property
  obtain ⟨k,l,g,t⟩ := card_eq_two.mp b.property
  rw [e,t]
  exact two_base h g

end DenseSix
end
end

open Finset MOthree.Mark OMA.S_mo_506044 DenseSix
open scoped Classical

set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_mo_506044_R4_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro n k hk hn h12 L
  dsimp only
  rintro ⟨d,C,hC⟩
  let h := 1 / ((n : ℝ)-2)
  let p := ((k : ℝ)-2)*h
  change reduced n p h L
  apply squares_suffice h12 (invariant_certificate h12) p h L
  refine ⟨d,fun j w => ∑ x : Tri n, C j x * triple w x,
    fun j => ⟨C j, fun _ => rfl⟩, fun w => ?_⟩
  have e := hC w
  have hN : 0 < ((n-2).choose (k-2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show k-2 ≤ n-2 by omega)
  rw [MOtie.normalized4 (by omega) hn p h rfl rfl,
    MOtie.normalized2 (by omega) hn p h rfl rfl,
    mul_div_cancel_left₀ _ hN.ne',mul_div_cancel_left₀ _ hN.ne'] at e
  unfold rhs den
  simp only [via_pairs,eval_base]
  exact e
