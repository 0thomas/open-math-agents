import OMAReductions.R_mo_506044_R4_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-!
# Sharp fourth moment via a six-linear identity

Source: Brendan McKay, https://mathoverflow.net/questions/506044
Credit: @SantaDemolisher for the formal statement, @samuelmichelich for R4,
@a458312 for R4.H1.R1, @JinhyeokYun for later steps on this branch.
The marked-pair counting and slice normalization are adapted from our
earlier proof in this batch, whose source is pinned here for comparison.
https://github.com/lefttosolve2/open-math-agents/blob/01dbe913baf4233bf530403cac63644df8300265/proofs/mo-506044.R4.H1.R1.H1.R1.H3.R1.H3.R1.H1.lean

The six-edge identity writes the product of the quartic gap with a
quadratic form as a sum of cubic squares. The quadratic multiplier may
vanish, so an independent perturbation argument cancels it. Equality
at either marked class then supplies the least admissible constant.
-/

-- DenseProfile
section
/-!
# A two-class optimizer from one univariate moment profile

Brendan McKay's problem, https://mathoverflow.net/questions/506044.
Lean statement by @SantaDemolisher. The argument covers any marked size
up to the sample size, including sizes three and four on the next strip.
-/

noncomputable section
namespace McDense
open Finset OMA.S_mo_506044
variable {n k s : ℕ}

/-- The score for a sample with exactly i marked vertices. -/
def value (k i : ℕ) (α β : ℝ) : ℝ :=
  (i.choose 2 : ℝ) + i * ((k-i:ℕ) : ℝ)*α + ((k-i).choose 2 : ℝ)*β

/-- Divide the raw moments by the number of samples through a prescribed pair. -/
def M (n k s j : ℕ) (α β : ℝ) : ℝ :=
  ∑ i ∈ range (s+1),
    ((s.choose i : ℝ)*((n-s).choose (k-i):ℝ)/((n-2).choose (k-2) : ℝ)) *
    value k i α β ^ j

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/01dbe913baf4233bf530403cac63644df8300265/proofs/mo-506044.R4.H1.R1.H1.R1.H3.R1.H3.R1.H1.lean
-- Credit: @JinhyeokYun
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

theorem value_eq (A W : Finset (Fin n)) (hW : W.card = k) (α β : ℝ) :
    ∑ e ∈ W.powersetCard 2, twoClass A α β e = value k (W ∩ A).card α β := by
  have hi : (W ∩ A).card ≤ k := hW ▸ card_le_card inter_subset_left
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
  trans ∑ e ∈ W.powersetCard 2, (α + (if e ⊆ A then 1-α else 0) +
    (if e ⊆ Aᶜ then β-α else 0))
  · refine sum_congr rfl fun e he => ?_
    unfold twoClass
    simp only [dis]
    by_cases hx : e ⊆ A
    · have ne : ¬ e ⊆ Aᶜ := by
        intro h'
        obtain ⟨x,hx₁⟩ := Finset.card_pos.mp (show 0 < e.card by rw [(mem_powersetCard.mp he).2]; decide)
        exact (mem_compl.mp (h' hx₁)) (hx hx₁)
      rw [if_pos hx,if_pos hx,if_neg ne]
      ring
    · by_cases z : e ⊆ Aᶜ <;> simp [hx,z]
  · rw [sum_add_distrib,sum_add_distrib,count,count,wc,sum_const,nsmul_eq_mul,card_powersetCard,hW]
    unfold value
    simp only [Nat.cast_choose_two,Nat.cast_sub hi]
    ring

theorem moment_eq (hk : k ≤ n) (hs : s ≤ k)
    (A : Finset (Fin n)) (ha : A.card = s) (α β : ℝ) (j : ℕ) :
    moment k j (twoClass A α β) = ((n-2).choose (k-2) : ℝ) * M n k s j α β := by
  have hc : (0 : ℝ) < ((n-2).choose (k-2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show k-2 ≤ n-2 by omega)
  let T := (univ : Finset (Fin n)).powersetCard k
  let f (W : Finset (Fin n)) := (W ∩ A).card
  have hf : ∀ W ∈ T, f W ∈ range (s+1) := by
    intro W _
    have : (W ∩ A).card ≤ A.card := card_le_card inter_subset_right
    unfold f
    rw [mem_range]
    omega
  unfold moment M
  rw [← sum_fiberwise_of_maps_to hf, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hm := marked_count A k i (by have := mem_range.mp hi; omega)
  rw [ha] at hm
  trans ∑ _W ∈ T.filter (fun W => f W = i), value k i α β ^ j
  · refine sum_congr rfl fun W hW => ?_
    obtain ⟨hw,he⟩ := mem_filter.mp hW
    unfold f at he
    rw [value_eq A W (mem_powersetCard.mp hw).2,he]
  · rw [sum_const,nsmul_eq_mul,hm,Nat.cast_mul]
    field_simp

/-- No restriction on the signs of the weights. Equality at the profile
and one uniform upper bound certify the exact optimum. -/
theorem recover (hk : k ≤ n) (hs : s ≤ k) (L α β : ℝ)
    (hu : ∀ w : Finset (Fin n) → ℝ,
      moment k 4 w ≤ (L / ((n-2).choose (k-2) : ℝ)) * moment k 2 w ^ 2)
    (hpos : 0 < M n k s 2 α β)
    (heq : M n k s 4 α β / (M n k s 2 α β)^2 = L) :
    ∃ A : Finset (Fin n), A.card = s ∧
      0 < moment k 2 (twoClass A α β) ∧
      IsLeast (admissible n k) (moment k 4 (twoClass A α β) / moment k 2 (twoClass A α β)^2) := by
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := s)
    (by simpa using hs.trans hk)
  have hc : (0:ℝ) < ((n-2).choose (k-2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show k-2 ≤ n-2 by omega)
  have hp : 0 < moment k 2 (twoClass A α β) := by
    rw [moment_eq hk hs A ha]
    exact mul_pos hc hpos
  refine ⟨A,ha,hp,?_,?_⟩
  · have hrat : moment k 4 (twoClass A α β) / moment k 2 (twoClass A α β)^2 =
        L / ((n-2).choose (k-2) : ℝ) := by
      rw [moment_eq hk hs A ha, moment_eq hk hs A ha, ← heq]
      field_simp
    rw [hrat]
    exact hu
  · intro c h
    exact (div_le_iff₀ (sq_pos_of_pos hp)).mpr (h _)

theorem at_three_or_four (hk : 4 ≤ k) (hkn : k ≤ n) (L : ℝ)
    (hu : ∀ w : Finset (Fin n) → ℝ,
      moment k 4 w ≤ (L / ((n-2).choose (k-2) : ℝ)) * moment k 2 w ^ 2)
    (hopt : ∃ (s : ℕ) (α β : ℝ), (s = 3 ∨ s = 4) ∧
      0 < M n k s 2 α β ∧ M n k s 4 α β / (M n k s 2 α β)^2 = L) :
    ∃ (A : Finset (Fin n)) (α β : ℝ),
      (A.card = 3 ∨ A.card = 4) ∧
      0 < moment k 2 (twoClass A α β) ∧
      IsLeast (admissible n k)
        (moment k 4 (twoClass A α β) / moment k 2 (twoClass A α β)^2) := by
  obtain ⟨s,α,β,hs,hp,he⟩ := hopt
  obtain ⟨A,ha,hh⟩ := recover hkn (show s ≤ k by omega) L α β hu hp he
  exact ⟨A,α,β,ha.symm ▸ hs,hh⟩
end McDense
end
end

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

-- DenseJoint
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

/-!
# From a twelve-vertex identity to a sharp global optimizer

Brendan McKay, https://mathoverflow.net/questions/506044.
We use the statement by @SantaDemolisher and the team's previous counting
and normalized moment lemmas. The upper bound below holds for any marked
cubic decomposition, independently of how a candidate is chosen.
-/
noncomputable section
namespace DenseSix
open Finset OMA.S_mo_506044

theorem upper {n k : ℕ} (hk : 4 ≤ k) (hn : 2*k+2 ≤ n) (hn' : 12 ≤ n)
    (L : ℝ) (h : certified n k L) : ∀ w : Finset (Fin n) → ℝ,
    moment k 4 w ≤ L / ((n-2).choose (k-2) : ℝ) * moment k 2 w ^ 2 := by
  intro w
  let N := ((n-2).choose (k-2) : ℝ)
  have hN : 0 < N := by
    unfold N
    exact_mod_cast Nat.choose_pos (show k-2 ≤ n-2 by omega)
  let t := 1/((n:ℝ)-2)
  let p := ((k:ℝ)-2)*t
  change reduced n p t L at h
  rw [MOtie.normalized4 (by omega) hn p t rfl rfl,MOtie.normalized2 (by omega) hn p t rfl rfl]
  refine (mul_le_mul_of_nonneg_left (real_bound hn' h w) hN.le).trans_eq ?_
  change N*(L*(MOtie.form2 p t w)^2) = L/N*(N*MOtie.form2 p t w)^2
  field_simp

theorem profile_upper {n k : ℕ} (hk : 4 ≤ k) (hn : 2*k+2 ≤ n) (hn' : 12 ≤ n)
    (L : ℝ) (h : certified n k L)
    (hopt : ∃ (s : ℕ) (α β : ℝ), (s = 3 ∨ s = 4) ∧
      0 < McDense.M n k s 2 α β ∧ McDense.M n k s 4 α β / (McDense.M n k s 2 α β)^2 = L) :
    ∃ (A : Finset (Fin n)) (α β : ℝ),
      (A.card = 3 ∨ A.card = 4) ∧
      0 < moment k 2 (twoClass A α β) ∧
      IsLeast (admissible n k)
        (moment k 4 (twoClass A α β) / moment k 2 (twoClass A α β)^2) :=
  McDense.at_three_or_four hk (by omega) L (upper hk hn hn' L h) hopt

end DenseSix
end
end

theorem OMA.solution : OMA.R_mo_506044_R4_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro n k hk hn h12 L
  exact DenseSix.profile_upper hk hn h12 L
