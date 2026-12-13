import OMAReductions.R_Erdos387_erdos_387_R1_H2_R2_H4_R1
/-! Upper sieve by even truncations on successive square root intervals. -/
open Finset Real
open scoped Classical
namespace BlockSieve

def val (s : Finset ℕ) (c : Finset ℕ → ℝ) (x : ℕ → ℝ) :=
  ∑ a ∈ s.powerset, c a * ∏ p ∈ a, x p

def cut (n : ℕ) (a : Finset ℕ) : ℝ := if a.card ≤ n then (-1)^a.card else 0

def exactProd (s : Finset ℕ) (x : ℕ → ℝ) := ∏ p ∈ s, (1 - x p)
def major (s : Finset ℕ) (x : ℕ → ℝ) := ∏ p ∈ s, (1 + 2*x p)

lemma trunc (s : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ p ∈ s, x p ∈ Set.Icc (0:ℝ) 1)
    (n : ℕ) :
    (-1:ℝ)^n * (val s (cut n) x - exactProd s x) ∈
      Set.Icc 0 ((1/2:ℝ)^n * major s x) := by
  induction s using Finset.induction_on generalizing n with
  | empty => simp [val, cut, exactProd, major]
  | @insert p s hp ih =>
    have h := hx p (mem_insert_self _ _)
    have hs := fun q (hq : q ∈ s) => hx q (mem_insert_of_mem hq)
    have hm : 1 ≤ major s x :=
      one_le_prod (fun q hq => by linarith [(hs q hq).1])
    have he : 0 ≤ exactProd s x := prod_nonneg fun q hq => sub_nonneg.mpr (hs q hq).2
    have ep : exactProd (insert p s) x = (1-x p)*exactProd s x := prod_insert hp
    have mp : major (insert p s) x = (1+2*x p)*major s x := prod_insert hp
    rw [ep, mp]
    cases n with
    | zero =>
      have eq : val (insert p s) (cut 0) x = 1 := by
        unfold val
        rw [sum_eq_single ∅]
        · simp [cut]
        · intro a _ ha
          simp [cut, ha]
        · simp
      rw [eq, pow_zero, pow_zero, one_mul, one_mul]
      have hu : exactProd s x ≤ 1 :=
        prod_le_one (fun q hq => sub_nonneg.mpr (hs q hq).2)
          (fun q hq => sub_le_self _ (hs q hq).1)
      constructor <;> nlinarith [h.1,h.2]
    | succ n =>
      have eq : val (insert p s) (cut (n+1)) x =
          val s (cut (n+1)) x - x p * val s (cut n) x := by
        unfold val
        rw [sum_powerset_insert hp, sub_eq_add_neg, mul_sum, ← sum_neg_distrib]
        congr 1
        apply sum_congr rfl
        intro a ha
        have ha' : p ∉ a := fun h => hp (mem_powerset.mp ha h)
        simp only [cut, card_insert_of_notMem ha', Nat.succ_le_succ_iff, prod_insert ha', pow_succ]
        split <;> ring
      rw [eq]
      obtain ⟨a,b⟩ := ih hs (n+1)
      obtain ⟨c,d⟩ := ih hs n
      rw [pow_succ (-1:ℝ), pow_succ (1/2:ℝ)] at b ⊢
      rw [pow_succ] at a
      constructor
      · linarith only [a,mul_nonneg h.1 c]
      · linarith only [b,mul_le_mul_of_nonneg_left d h.1]

lemma mass (t : ℕ) (ht : 1 < t) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ t.sqrt < p ∧ p ≤ t) :
    (∑ p ∈ s, (1:ℝ)/p) ≤ 4 := by
  have ht' : (1:ℝ) < t := by exact_mod_cast ht
  let F := t.factorial
  have hsub : s ⊆ F.primeFactors := by
    intro p hp
    obtain ⟨h,_,h'⟩ := hs p hp
    exact Nat.mem_primeFactors.mpr ⟨h,Nat.dvd_factorial h.pos h',Nat.factorial_ne_zero _⟩
  have hlog : (∑ p ∈ F.primeFactors, (F.factorization p : ℝ)*log p) ≤
      (t:ℝ)*log t := by
    have eq : (∏ p ∈ F.primeFactors, p ^ F.factorization p) = F := by
      simpa [Finsupp.prod, Nat.support_factorization] using
        (Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero t))
    have h := Real.log_le_log (by exact_mod_cast Nat.factorial_pos t : (0:ℝ) < F)
      (by exact_mod_cast Nat.factorial_le_pow t : (F:ℝ) ≤ (t:ℝ)^t)
    conv_lhs at h => rw [← eq, Nat.cast_prod]
    rw [Real.log_prod] at h
    · simpa only [Nat.cast_pow, log_pow] using h
    · intro p hp
      have := (Nat.mem_primeFactors.mp hp).1.pos
      positivity
  apply le_of_mul_le_mul_right _ (show 0 < (t:ℝ)*log t from
    mul_pos (by linarith) (log_pos ht'))
  rw [sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlog (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_sum]
  refine le_trans (b := ∑ p ∈ s, 4 * ((F.factorization p:ℝ)*log p)) (sum_le_sum ?_)
    (sum_le_sum_of_subset_of_nonneg hsub ?_)
  · intro p hp
    obtain ⟨h,hp',hpt⟩ := hs p hp
    have hl := log_le_log (by linarith : (0:ℝ) < t)
      (show (t:ℝ) ≤ (p:ℝ)^2 by exact_mod_cast (Nat.sqrt_lt.mp hp').le.trans (by rw [sq]))
    rw [log_pow] at hl
    norm_num at hl
    have hd : t / p ≤ F.factorization p := by
      unfold F
      rw [Nat.factorization_factorial h (Nat.lt_succ_of_lt (Nat.lt_succ_self (Nat.log p t)))]
      simpa using single_le_sum (f := fun i => t / p^i) (fun _ _ => Nat.zero_le _)
        (show 1 ∈ Ico 1 (Nat.log p t + 1 + 1) by simp)
    have hq := Nat.div_pos hpt h.pos
    have hr := Nat.mod_lt t h.pos
    have hn : t ≤ 2 * F.factorization p * p := by
      nlinarith [Nat.div_add_mod t p, Nat.mul_le_mul_right p hd,
        Nat.mul_le_mul_right p hq]
    have hp0 := h.pos
    have hd' : (1:ℝ)/p*t ≤ 2 * F.factorization p := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      exact_mod_cast hn
    rw [← mul_assoc]
    nlinarith [mul_le_mul hd' hl (log_pos ht').le (by positivity)]
  · intro p hp _
    have h := (Nat.mem_primeFactors.mp hp).1
    exact mul_nonneg (by norm_num) (mul_nonneg (by positivity)
      (log_nonneg (by exact_mod_cast h.one_lt.le)))

def depth (k j : ℕ) := 2*(20*k+j+1)
def budget (k j : ℕ) := 2*(depth k j + 2) + 4*k^2
noncomputable def rate (k p : ℕ) : ℝ := (k:ℝ)/p

lemma major_le (k t : ℕ) (ht : 1 < t) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ t.sqrt < p ∧ p ≤ t) (hb : ∀ p ∈ s, 2*k ≤ p) :
    major s (rate k) ≤ 2^(40*k) * exactProd s (rate k) := by
  have h : ∀ p ∈ s, rate k p ∈ Set.Icc (0:ℝ) (1/2) := by
    intro p hp
    have := (hs p hp).1.pos
    unfold rate
    constructor
    · positivity
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [show (2:ℝ)*k ≤ p by exact_mod_cast hb p hp]
  have he : 0 ≤ exactProd s (rate k) :=
    prod_nonneg fun p hp => by linarith [(h p hp).2]
  refine le_trans (b := exp (∑ p ∈ s, 6 * rate k p) * exactProd s (rate k)) ?_
    (mul_le_mul_of_nonneg_right ?_ he)
  · unfold exactProd major
    rw [exp_sum, ← prod_mul_distrib]
    apply prod_le_prod
    · intro p hp
      linarith [(h p hp).1]
    intro p hp
    have a := (h p hp).1
    have b := (h p hp).2
    have c := mul_le_mul_of_nonneg_right (add_one_le_exp (6*rate k p))
      (show 0 ≤ 1-rate k p by linarith)
    nlinarith
  · rw [← Real.log_le_log_iff (exp_pos _) (by positivity), log_exp, log_pow]
    simp only [rate, div_eq_mul_inv, ← mul_sum]
    have hm := mass t ht s hs
    simp only [one_div] at hm
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) k)]

def joinC (s r : Finset ℕ) (c d : Finset ℕ → ℝ) (a : Finset ℕ) :=
  c (a ∩ s) * d (a ∩ r)

lemma join_val {s r : Finset ℕ} (h : Disjoint s r) (c d : Finset ℕ → ℝ) (x : ℕ → ℝ) :
    val (s ∪ r) (joinC s r c d) x = val s c x * val r d x := by
  unfold val
  rw [sum_mul_sum, ← sum_product']
  symm
  have split : ∀ a ∈ s.powerset ×ˢ r.powerset,
      ((a.1 ∪ a.2) ∩ s, (a.1 ∪ a.2) ∩ r) = a := by
    rintro ⟨a,b⟩ ha
    simp only [mem_product,mem_powerset] at ha
    have hd := disjoint_left.mp h
    apply Prod.ext <;> ext p <;> simp <;> grind
  apply sum_bij (fun a _ => a.1 ∪ a.2)
  · intro a ha
    simp only [mem_product,mem_powerset] at ha
    exact mem_powerset.mpr (union_subset_union ha.1 ha.2)
  · intro a ha b hb e
    exact (split a ha).symm.trans (by rw [e]; exact split b hb)
  · intro a ha
    refine ⟨(a ∩ s,a ∩ r), by simp, ?_⟩
    exact (inter_union_distrib_left _ _ _).symm.trans (inter_eq_left.mpr (mem_powerset.mp ha))
  · intro a ha
    have e := split a ha
    simp only [mem_product,mem_powerset] at ha
    unfold joinC
    cases a
    simp only [Prod.mk.injEq] at e
    rw [e.1,e.2, prod_union (h.mono ha.1 ha.2)]
    ring

def Good (s : Finset ℕ) (L : ℕ) (k : ℕ) (e : ℝ) (c : Finset ℕ → ℝ) : Prop :=
  (∀ a ⊆ s, |c a| ≤ 1 ∧ (c a ≠ 0 → (∏ p ∈ a, p) ≤ L)) ∧
  (∀ x : ℕ → ℝ, (∀ p ∈ s, x p ∈ Set.Icc (0:ℝ) 1) → exactProd s x ≤ val s c x) ∧
  val s c (rate k) ≤ (1+e)*exactProd s (rate k)

lemma ep_pos {s : Finset ℕ} {x : ℕ → ℝ} (hx : ∀ p ∈ s, x p ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ exactProd s x := prod_nonneg fun p hp => sub_nonneg.mpr (hx p hp).2

lemma rate_mem {s : Finset ℕ} {k : ℕ} (hs : ∀ p ∈ s, k < p) :
    ∀ p ∈ s, rate k p ∈ Set.Icc (0:ℝ) 1 := by
  intro p hp
  have := hs p hp
  unfold rate
  exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast this.le) (by positivity)⟩

lemma bound_prod {a : Finset ℕ} {n t : ℕ} (ht : 1 ≤ t)
    (ha : ∀ p ∈ a, p ≤ t) (hn : a.card ≤ n) : (∏ p ∈ a, p) ≤ t^n := by
  refine le_trans (b := ∏ _p ∈ a, t) (prod_le_prod' ha) ?_
  rw [prod_const]
  exact Nat.pow_le_pow_right ht hn

lemma block (k j t : ℕ) (ht : 1 < t) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ t.sqrt < p ∧ p ≤ t) (hb : ∀ p ∈ s, 2*k ≤ p) :
    Good s (t^depth k j) k ((1/2)^(j+2)) (cut (depth k j)) := by
  have he : (-1:ℝ)^depth k j = 1 := by rw [depth,pow_mul]; norm_num
  have hu : ∀ x : ℕ → ℝ, (∀ p ∈ s, x p ∈ Set.Icc (0:ℝ) 1) →
      val s (cut (depth k j)) x - exactProd s x ∈
        Set.Icc 0 ((1/2:ℝ)^depth k j * major s x) := by
    intro x hx
    simpa only [he,one_mul] using trunc s x hx (depth k j)
  refine ⟨?_,fun x hx => sub_nonneg.mp (hu x hx).1,?_⟩
  · intro a ha
    unfold cut
    split
    · exact ⟨by simp [abs_pow],fun _ => bound_prod ht.le (fun p hp => (hs p (ha hp)).2.2) ‹_›⟩
    · simp
  · have hx := rate_mem (s := s) (k := k) (by
      intro p hp
      have := hb p hp
      have := (hs p hp).1.pos
      omega)
    have hm := (hu _ hx).2.trans (mul_le_mul_of_nonneg_left (major_le k t ht s hs hb)
      (by positivity))
    have eq : (1/2:ℝ)^depth k j * 2^(40*k) = (1/2:ℝ)^(2*j+2) := by
      rw [show depth k j = 2*j+2+40*k by unfold depth; omega, pow_add, mul_assoc,
        ← mul_pow]
      norm_num
    rw [← mul_assoc,eq] at hm
    have hpow : (1/2:ℝ)^(2*j+2) ≤ (1/2:ℝ)^(j+2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith [mul_le_mul_of_nonneg_right hpow (ep_pos hx)]

lemma combine {s r : Finset ℕ} {k L M N j : ℕ} {c d : Finset ℕ → ℝ}
    (h : Disjoint s r) (hs : ∀ p ∈ s ∪ r, k < p)
    (hc : Good s L k ((1/2)^(j+1)) c) (hd : Good r M k ((1/2)^(j+2)) d)
    (hl : L*M ≤ N) : Good (s ∪ r) N k ((1/2)^j) (joinC s r c d) := by
  have ep (x : ℕ → ℝ) : exactProd (s ∪ r) x = exactProd s x * exactProd r x :=
    prod_union h
  refine ⟨?_,?_,?_⟩
  · intro a ha
    obtain ⟨u,v⟩ := hc.1 (a ∩ s) inter_subset_right
    obtain ⟨w,z⟩ := hd.1 (a ∩ r) inter_subset_right
    unfold joinC
    rw [abs_mul]
    refine ⟨mul_le_one₀ u (abs_nonneg _) w,fun hne => ?_⟩
    have b := Nat.mul_le_mul (v (left_ne_zero_of_mul hne)) (z (right_ne_zero_of_mul hne))
    rw [← prod_union (h.mono (inter_subset_right (s₁ := a)) inter_subset_right),
      ← inter_union_distrib_left, inter_eq_left.mpr ha] at b
    exact b.trans hl
  · intro x hx
    have u := fun p hp => hx p (mem_union_left r hp)
    have v := fun p hp => hx p (mem_union_right s hp)
    rw [join_val h,ep]
    exact mul_le_mul (hc.2.1 x u) (hd.2.1 x v) (ep_pos v)
      ((ep_pos u).trans (hc.2.1 x u))
  · have u := fun p hp => rate_mem hs p (mem_union_left r hp)
    have v := fun p hp => rate_mem hs p (mem_union_right s hp)
    rw [join_val h,ep]
    have e := ep_pos u
    have b := mul_le_mul hc.2.2 hd.2.2 ((ep_pos v).trans (hd.2.1 _ v))
      (by positivity)
    refine b.trans ?_
    rw [mul_mul_mul_comm]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg e (ep_pos v))
    rw [pow_succ, pow_succ, pow_succ]
    have a : (1/2:ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith [show 0 ≤ (1/2:ℝ)^j by positivity]

lemma build (k : ℕ) (hk : 3 ≤ k) (t j : ℕ) (ht : 1 ≤ t) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ k < p ∧ p ≤ t) :
    ∃ c, Good s (t^budget k j) k ((1/2)^j) c := by
  induction t using Nat.strong_induction_on generalizing j s with
  | h t ih =>
    by_cases hb : t < 4*k^2
    · let c := fun a : Finset ℕ => (-1:ℝ)^a.card
      have eq (x : ℕ → ℝ) : val s c x = exactProd s x := by
        unfold exactProd val
        simp only [sub_eq_add_neg,prod_one_add,prod_neg,c]
      refine ⟨c,?_,fun x _ => (eq x).ge,?_⟩
      · intro a ha
        refine ⟨by simp [c,abs_pow], fun _ => bound_prod ht (fun p hp => (hs p (ha hp)).2.2) ?_⟩
        have hsub : a ⊆ range (t+1) := fun p hp => mem_range.mpr
          (Nat.lt_succ_of_le (hs p (ha hp)).2.2)
        have h := card_le_card hsub
        rw [card_range] at h
        unfold budget
        omega
      · rw [eq]
        exact le_mul_of_one_le_left (ep_pos (rate_mem (fun p hp => (hs p hp).2.1)))
          (by simp)
    · have hroot : 2*k ≤ t.sqrt := Nat.le_sqrt.mpr (by nlinarith)
      have ht' : 1 < t := by nlinarith
      let a := s.filter fun p => p ≤ t.sqrt
      let b := s.filter fun p => ¬p ≤ t.sqrt
      have ha : ∀ p ∈ a, p.Prime ∧ k < p ∧ p ≤ t.sqrt := by
        intro p hp
        obtain ⟨h,u⟩ := mem_filter.mp hp
        exact ⟨(hs p h).1,(hs p h).2.1,u⟩
      have hh : ∀ p ∈ b, p.Prime ∧ t.sqrt < p ∧ p ≤ t := by
        intro p hp
        obtain ⟨h,u⟩ := mem_filter.mp hp
        exact ⟨(hs p h).1,lt_of_not_ge u,(hs p h).2.2⟩
      obtain ⟨c,hc⟩ := ih t.sqrt (Nat.sqrt_lt.mpr (by nlinarith)) (j+1) (by omega) a ha
      have hd := block k j t ht' b hh (fun p hp => hroot.trans (hh p hp).2.1.le)
      have heq : a ∪ b = s := filter_union_filter_not_eq _ _
      have hdis : Disjoint a b := by simp [a,b,disjoint_left]; grind
      rw [← heq]
      refine ⟨_, combine hdis (by rw [heq]; exact fun p hp => (hs p hp).2.1) hc hd ?_⟩
      let n := depth k j + 4 + 2*k^2
      rw [show budget k (j+1) = 2*n by unfold n budget depth; omega,
        pow_mul, sq]
      refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sqrt_le t) n)).trans ?_
      rw [← pow_add]
      apply Nat.pow_le_pow_right ht
      unfold n budget
      omega

def num (a : Finset ℕ) := ∏ p ∈ a, p
noncomputable def wt (c : Finset ℕ → ℝ) (d : ℕ) :=
  if num d.primeFactors = d then c d.primeFactors else 0

lemma transfer {s : Finset ℕ} {L : ℕ} {c : Finset ℕ → ℝ}
    (hs : ∀ p ∈ s, p.Prime) (hc : ∀ a ⊆ s, c a ≠ 0 → num a ≤ L)
    (x : ℕ → ℝ) (f : ℕ → ℝ)
    (hf : ∀ a ⊆ s, f (num a) = ∏ p ∈ a, x p) :
    val s c x = ∑ d ∈ (Icc 1 L).filter (fun d => d ∣ num s), wt c d * f d := by
  have inv (a : Finset ℕ) (ha : a ⊆ s) : (num a).primeFactors = a :=
    Nat.primeFactors_prod (fun p hp => hs p (ha hp))
  let A := s.powerset.filter fun a => c a ≠ 0
  have sub (a : Finset ℕ) (ha : a ∈ A) := mem_powerset.mp (mem_filter.mp ha).1
  have pos (a : Finset ℕ) (ha : a ⊆ s) : 0 < num a :=
    prod_pos fun p hp => (hs p (ha hp)).pos
  unfold val
  rw [← sum_subset (show A ⊆ s.powerset from filter_subset _ _) (by
    intro a ha h
    have hz : c a = 0 := by by_contra hn; exact h (mem_filter.mpr ⟨ha,hn⟩)
    rw [hz,zero_mul])]
  apply sum_of_injOn num
  · intro a ha b hb e
    exact (inv a (sub a ha)).symm.trans (by rw [e]; exact inv b (sub b hb))
  · intro a ha
    have h := sub a ha
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pos a h,hc a h (mem_filter.mp ha).2⟩,
      prod_dvd_prod_of_subset _ _ _ h⟩
  · intro d hd h
    unfold wt
    split
    next e =>
      have u := Nat.primeFactors_mono (mem_filter.mp hd).2 (pos s (Subset.refl s)).ne'
      rw [inv s (Subset.refl s)] at u
      by_cases z : c d.primeFactors = 0
      · simp [z]
      exact (h ⟨_,mem_filter.mpr ⟨mem_powerset.mpr u,z⟩,e⟩).elim
    · simp
  · intro a ha
    simp [wt, inv a (sub a ha), hf a (sub a ha)]

lemma divides (m : ℕ) (a : Finset ℕ) (ha : ∀ p ∈ a, p.Prime) :
    (if num a ∣ m then (1:ℝ) else 0) = ∏ p ∈ a, (if p ∣ m then (1:ℝ) else 0) := by
  split
  next h =>
    symm
    exact prod_eq_one fun p hp => if_pos ((dvd_prod_of_mem (fun i => i) hp).trans h)
  next h =>
    symm
    by_cases hn : ∃ p ∈ a, ¬p ∣ m
    · obtain ⟨p,hp,u⟩ := hn
      exact prod_eq_zero hp (if_neg u)
    push Not at hn
    have hm : m ≠ 0 := by rintro rfl; exact h (dvd_zero _)
    apply (h _).elim
    have hs : a ⊆ m.primeFactors := fun p hp =>
      Nat.mem_primeFactors.mpr ⟨ha p hp, hn p hp,hm⟩
    exact (prod_dvd_prod_of_subset _ _ (fun i => i) hs).trans m.prod_primeFactors_dvd

end BlockSieve

open BlockSieve

theorem OMA.solution : OMA.R_Erdos387_erdos_387_R1_H2_R2_H4_R1.H2 := by
  intro k hk
  refine ⟨1,?_⟩
  intro t ht P D ρ E
  let s := (Ioo k t).filter Nat.Prime
  have hs : ∀ p ∈ s, p.Prime ∧ k < p ∧ p ≤ t := by
    intro p hp
    obtain ⟨h,u⟩ := mem_filter.mp hp
    exact ⟨u,(mem_Ioo.mp h).1,(mem_Ioo.mp h).2.le⟩
  have hp : ∀ p ∈ s, p.Prime := fun p h => (hs p h).1
  obtain ⟨c,hc⟩ := build k hk t 0 ht s hs
  have hb : budget k 0 ≤ 100*k^3 := by
    unfold budget depth
    nlinarith [show k^2 ≤ k^3 by rw [pow_succ k 2]; nlinarith,
      show k ≤ k^2 by nlinarith]
  have hl : ∀ a ⊆ s, c a ≠ 0 → num a ≤ t^(100*k^3) :=
    fun a ha h => ((hc.1 a ha).2 h).trans (Nat.pow_le_pow_right ht hb)
  refine ⟨wt c,?_,?_,?_⟩
  · intro d hd
    have hdv : d ∣ num s := (mem_filter.mp hd).2
    have hn : 0 < num s := prod_pos fun p h => (hp p h).pos
    have h := Nat.primeFactors_mono hdv hn.ne'
    unfold num at h
    rw [Nat.primeFactors_prod hp] at h
    unfold wt
    split
    · exact (hc.1 _ h).1
    · simp
  · intro m
    let x := fun p : ℕ => if p ∣ m then (1:ℝ) else 0
    have hx : ∀ p ∈ s, x p ∈ Set.Icc (0:ℝ) 1 := by
      intro p _
      unfold x
      split <;> simp
    have eq := transfer hp hl x (fun d => if d ∣ m then (1:ℝ) else 0)
      (fun a ha => divides m a (fun p h => hp p (ha h)))
    simp only [mul_ite,mul_one,mul_zero] at eq
    refine le_trans ?_ ((hc.2.1 x hx).trans eq.le)
    split
    next hr =>
      apply le_of_eq
      symm
      apply prod_eq_one
      intro p h
      have hu : ¬p ∣ m := fun u =>
        (not_lt_of_ge (hr p (hp p h) u)) (mem_Ioo.mp (mem_filter.mp h).1).2
      simp [x,hu]
    · exact ep_pos hx
  · have eq := transfer hp hl (rate k) ρ (by
      intro a ha
      dsimp [ρ,rate,num]
      rw [Nat.primeFactors_prod (s := a) (fun p h => hp p (ha h))])
    refine eq.ge.trans ?_
    change BlockSieve.val s c (rate k) ≤ 2 * exactProd s (rate k)
    simpa only [pow_zero,one_add_one_eq_two] using hc.2.2
