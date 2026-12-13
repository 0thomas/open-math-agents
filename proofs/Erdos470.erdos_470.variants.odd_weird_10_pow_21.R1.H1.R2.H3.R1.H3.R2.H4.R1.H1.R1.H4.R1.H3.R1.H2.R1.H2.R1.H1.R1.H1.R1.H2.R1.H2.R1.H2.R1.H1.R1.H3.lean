import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3: hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1
-- Credit: @para1lel
-- H3 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, true), (359, 1, false), (367, 1, false)] 907 2 (10 ^ 21) ∧     closes [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, false), (349, 1, false), (353, 1, false)] 355 2 (10 ^ 21) ∧     closes [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, false), (349, 1, false), (359, 1, false)] 361 2 (10 ^ 21)

/-
All three branches have n = M*p*q*r*k with M = 315*337*t, t = 349 or 359.
The size bound gives k ≤ 610000 and in particular t has exponent at most
three. Depending on that exponent, the excess σ(n) - 2*n is divisible by
18 or 42. For sums below 1014 a bit mask gives all the needed witnesses,
including p among the available divisors. Above that threshold, extend a
subset-sum interval through p, q, r, then use k-scaled summands and an
unscaled residue chosen to avoid multiples of k. Deficiency bounds the
excess by 2*n/r and complementing its witness contradicts weirdness.
-/

namespace OMA.Tail349
open Finset

/-- All sums in the interval from 1014 to `n - 1014` occur in `A`. -/
def Covers (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, 1014 ≤ z → z + 1014 ≤ n → ∃ T ⊆ A, ∑ x ∈ T, x = z

theorem Covers.mono {A B : Finset ℕ} {n : ℕ} (h : Covers A n) (ab : A ⊆ B) : Covers B n := by
  intro z lo hi
  obtain ⟨T, ht, e⟩ := h z lo hi
  exact ⟨T, ht.trans ab, e⟩

theorem Covers.adjoin {A : Finset ℕ} {n d : ℕ} (h : Covers A n) (hd : d ∉ A)
    (gap : d + 2027 ≤ n) : Covers (insert d A) (n + d) := by
  intro z lo hi
  by_cases hz : z + 1014 ≤ n
  · exact h.mono (subset_insert d A) z lo hz
  obtain ⟨T, ht, e⟩ := h (z-d) (by omega) (by omega)
  exact ⟨insert d T, insert_subset_insert d ht, by
    rw [sum_insert (fun hmem => hd (ht hmem)), e]; omega⟩

/-- Build an interval with a scaled copy of a second interval. The small
    unscaled summands fill in the gaps between consecutive multiples. -/
theorem Covers.scale {A B : Finset ℕ} {n m p : ℕ} (ha : Covers A n) (hb : Covers B m)
    (hm : 2028 ≤ m) (hp : 0 < p) (hw : 1014 * p + 2028 ≤ n)
    (dis : Disjoint A (B.image (· * p))) :
    Covers (A ∪ B.image (· * p)) (n + (m-1014) * p) := by
  intro z lo hi
  by_cases hz : z + 1014 ≤ n
  · exact ha.mono subset_union_left z lo hz
  let y := min ((z-1014)/p) (m-1014)
  have yl : 1014 ≤ y := le_min ((Nat.le_div_iff_mul_le hp).mpr (by omega)) (by omega)
  have yu : y ≤ m - 1014 := min_le_right _ _
  have ylo : y * p ≤ z - 1014 := (Nat.le_div_iff_mul_le hp).mp (min_le_left _ _)
  have yhi : z - y * p + 1014 ≤ n := by
    unfold y
    rcases le_total ((z-1014)/p) (m-1014) with h | h
    · rw [min_eq_left h]
      have := Nat.lt_div_mul_add (a := z-1014) hp
      omega
    · rw [min_eq_right h]
      omega
  obtain ⟨T, ht, et⟩ := ha (z - y*p) (by omega) yhi
  obtain ⟨U, hu, eu⟩ := hb y yl (by omega)
  refine ⟨T ∪ U.image (· * p), union_subset_union ht (image_mono _ hu), ?_⟩
  rw [sum_union (dis.mono ht (image_mono _ hu)), sum_image, et]
  · rw [← sum_mul, eu]
    omega
  · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hp e

private def growth : ℕ → List ℕ → Bool
  | _, [] => true
  | n, d :: L => decide (d + 2027 ≤ n) && growth (n+d) L

private theorem extend_list {L : List ℕ} {A : Finset ℕ} {n : ℕ} (base : Covers A n)
    (nodup : L.Nodup) (dis : ∀ d ∈ L, d ∉ A) (ok : growth n L = true) :
    Covers (A ∪ L.toFinset) (n + L.sum) := by
  induction L generalizing A n with
  | nil => simpa using base
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp nodup
    simp only [growth, Bool.and_eq_true, decide_eq_true_eq] at ok
    have step := base.adjoin (dis d (by simp)) ok.1
    have hdis : ∀ a ∈ L, a ∉ insert d A := by
      intro a ha ha'
      rcases mem_insert.mp ha' with rfl | h
      · exact hd ha
      · exact dis a (List.mem_cons_of_mem _ ha) h
    simpa [add_assoc] using ih step hn hdis ok.2

private abbrev M (t : ℕ) : ℕ := 315*337*t

private def Branch (t p : ℕ) : Prop :=
  (t = 349 ∧ (p = 353 ∨ p = 359)) ∨ (t = 359 ∧ p = 367)

private def mask : List ℕ → ℕ
  | [] => 1
  | x :: xs => let a := mask xs; a ||| (a <<< x)

private theorem witness {L : List ℕ} {z : ℕ} (hL : L.Nodup) (hz : (mask L).testBit z = true) :
    ∃ T ⊆ L.toFinset, ∑ x ∈ T, x = z := by
  induction L generalizing z with
  | nil =>
    change (2^1-1 : ℕ).testBit z = true at hz
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hz
    exact ⟨∅, empty_subset _, by rw [sum_empty]; omega⟩
  | cons d L ih =>
    obtain ⟨hd,hl⟩ := List.nodup_cons.mp hL
    simp only [mask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hz
    rw [List.toFinset_cons]
    rcases hz with h | ⟨h,hz⟩
    · obtain ⟨T,ht,e⟩ := ih hl h
      exact ⟨T, ht.trans (subset_insert ..), e⟩
    obtain ⟨T,ht,e⟩ := ih hl hz
    exact ⟨insert d T, insert_subset_insert d ht, by
      rw [sum_insert (fun hm => hd (List.mem_toFinset.mp (ht hm))), e]; omega⟩

private def base : List ℕ := [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315]

private def seed (t : ℕ) : List ℕ := base ++ [337, t, 1011, 3*t, 1685]

private theorem seed_cover {t : ℕ} (ht : t = 349 ∨ t = 359) :
    Covers (seed t).toFinset 5053 := by
  have all : (mask (seed t) >>> 1014) % 2^3026 = 2^3026-1 := by
    rcases ht with rfl|rfl <;> decide +kernel
  intro z lo hi
  have h := congrArg (fun n => Nat.testBit n (z-1014)) all
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight,
    Nat.add_sub_of_le lo, show z-1014 < 3026 by omega, decide_true, Bool.true_and] at h
  exact witness (by rcases ht with rfl|rfl <;> decide : (seed t).Nodup) h

private theorem small {z t p : ℕ} (br : Branch t p) (hu : z < 1014) (hz : 18 ∣ z ∨ 42 ∣ z) :
    ∃ T ⊆ (M t*p).properDivisors, ∑ x ∈ T, x = z := by
  have tab : ∀ i ∈ range 1014, 18 ∣ i ∨ 42 ∣ i → (mask (p :: seed t)).testBit i = true := by
    rcases br with ⟨rfl, rfl|rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  have nd : (p :: seed t).Nodup := by rcases br with ⟨rfl, rfl|rfl⟩|⟨rfl,rfl⟩ <;> decide
  obtain ⟨T,ht,e⟩ := witness nd (tab z (mem_range.mpr hu) hz)
  have ds : ∀ d ∈ (p :: seed t).toFinset, d ∣ M t*p ∧ d < M t*p := by
    rcases br with ⟨rfl, rfl|rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  exact ⟨T,fun d hd => Nat.mem_properDivisors.mpr (ds d (ht hd)),e⟩

private def middle (t : ℕ) : List ℕ :=
  [5*t, 2359, 7*t, 3033, 9*t, 5055, 15*t, 7077, 21*t, 11795, 35*t,
   15165, 45*t, 21231, 63*t, 35385, 105*t, 106155, 315*t]

private theorem medium_cover {t : ℕ} (ht : t = 349 ∨ t = 359) :
    Covers ((seed t).toFinset ∪ (middle t).toFinset) 427440 := by
  have h := extend_list (L := middle t) (seed_cover ht)
    (by rcases ht with rfl|rfl <;> decide) (by rcases ht with rfl|rfl <;> decide)
    (by rcases ht with rfl|rfl <;> decide)
  intro z lo hi
  exact h z lo (hi.trans (by rcases ht with rfl|rfl <;> decide))

private theorem prefix_cover {t : ℕ} (ht : t = 349 ∨ t = 359) :
    Covers (M t).properDivisors 36000000 := by
  let L := (base.take 11).map (· * (337*t))
  have cov := extend_list (L := L) (medium_cover ht)
    (by unfold L; rcases ht with rfl|rfl <;> decide +kernel)
    (by unfold L; rcases ht with rfl|rfl <;> decide +kernel)
    (by unfold L; rcases ht with rfl|rfl <;> decide +kernel)
  have ds : ∀ d ∈ (seed t).toFinset ∪ (middle t).toFinset ∪ L.toFinset, d ∣ M t ∧ d < M t := by
    unfold L; rcases ht with rfl|rfl <;> decide +kernel
  intro z lo hi
  exact (cov.mono (fun d hd => Nat.mem_properDivisors.mpr (ds d hd))) z lo
    (hi.trans (by unfold L; rcases ht with rfl|rfl <;> decide +kernel))

private theorem special {t k z : ℕ} {L : List ℕ} (kp : 0 < k) (ku : k ≤ 359) (nd : L.Nodup)
    (ds : ∀ d ∈ L.toFinset, (d ∣ M t ∧ d < M t) ∧ ¬ k ∣ d)
    (tab : ∀ i ∈ range k, ∃ j ∈ range 6, (mask L).testBit (i + j*k) = true) :
    ∃ w ≤ 620000, w ≡ z [MOD k] ∧ ∃ T ⊆ (M t).properDivisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ d ∈ T, d = w := by
  have m := Nat.mod_lt z kp
  obtain ⟨j,hj,h⟩ := tab (z%k) (mem_range.mpr m)
  have bound := Nat.mul_le_mul (by simpa using hj : j < 6).le ku
  obtain ⟨T,ht,e⟩ := witness nd h
  refine ⟨_, by omega, ?_, T, fun d hd => Nat.mem_properDivisors.mpr (ds d (ht hd)).1,
    fun d hd => (ds d (ht hd)).2, e⟩
  exact show (z%k+j*k)%k = z%k by simp

private theorem residue {t k z : ℕ} (ht : t = 349 ∨ t = 359) (kp : 0 < k) (hu : k ≤ 610000)
    (hk : k.Coprime 315) (hne : k ≠ 1) (zl : 1014 ≤ z) :
    ∃ w ≤ 620000, w ≡ z [MOD k] ∧ ∃ T ⊆ (M t).properDivisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ d ∈ T, d = w := by
  let w := 1014 + (z-1014)%k
  have u := Nat.mod_lt (z-1014) kp
  have e : w ≡ z [MOD k] := by
    change (1014 + (z-1014)%k)%k = z%k
    rw [Nat.add_mod_mod, Nat.add_sub_of_le zl]
  by_cases hd : k ∣ M t
  · have div := hk.dvd_of_dvd_mul_left (show k ∣ 315 * (337*t) by rw [← mul_assoc]; exact hd)
    have tp : Nat.Prime t := by rcases ht with rfl|rfl <;> decide +kernel
    have cases : k = 337 ∨ k = t ∨ k = 337*t := by
      by_cases h : 337 ∣ k
      · obtain ⟨c,rfl⟩ := h
        have dc := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 337) div
        rcases (Nat.dvd_prime tp).mp dc with rfl|rfl <;> simp
      have dc := (show Nat.Prime 337 by decide +kernel).coprime_iff_not_dvd.mpr h
      exact Or.inr (Or.inl (((Nat.dvd_prime tp).mp (dc.symm.dvd_of_dvd_mul_left div)).resolve_left hne))
    rcases cases with rfl|rfl|rfl
    · exact special (L := base ++ [t,3*t]) kp (by decide)
        (by rcases ht with rfl|rfl <;> decide) (by rcases ht with rfl|rfl <;> decide +kernel)
        (by rcases ht with rfl|rfl <;> decide +kernel)
    · exact special (L := base ++ [337,1011]) kp (by omega) (by decide)
        (by rcases ht with rfl|rfl <;> decide +kernel) (by rcases ht with rfl|rfl <;> decide +kernel)
    have d : ∀ x ∈ (seed t).toFinset ∪ (middle t).toFinset, (x ∣ M t ∧ x < M t) ∧ ¬ (337*t) ∣ x := by
      rcases ht with rfl|rfl <;> decide +kernel
    obtain ⟨T,hT,he⟩ := medium_cover ht w (by unfold w; omega) (by unfold w; omega)
    exact ⟨w, by unfold w; omega, e, T, fun x h => Nat.mem_properDivisors.mpr (d x (hT h)).1,
      fun x h => (d x (hT h)).2, he⟩
  obtain ⟨T,hT,he⟩ := prefix_cover ht w (by unfold w; omega) (by unfold w; omega)
  exact ⟨w, by unfold w; omega, e, T, hT, fun x h d => hd (d.trans (Nat.mem_properDivisors.mp (hT h)).1), he⟩

private theorem scaled_disjoint {A : Finset ℕ} {a p M : ℕ}
    (ha : ∀ x ∈ A, x ∣ a) (hp : p.Prime) (hc : a.Coprime p) :
    Disjoint A (M.properDivisors.image (· * p)) := by
  refine Finset.disjoint_left.mpr ?_
  intro d hd hm
  obtain ⟨x, _, rfl⟩ := mem_image.mp hm
  exact hp.coprime_iff_not_dvd.mp hc.symm ((dvd_mul_left _ _).trans (ha _ hd))

private theorem coprime_base {t p : ℕ} (hp : p.Prime) (ht : t = 349 ∨ t = 359) (hl : t < p) :
    (M t).Coprime p := by
  unfold M
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro d
    have := Nat.le_of_dvd (by omega) d
    omega

private theorem extend_prime {a v p : ℕ} (h : Covers a.properDivisors v) (hp : p.Prime)
    (hc : a.Coprime p) (hsize : 1014*p + 2028 ≤ v) : Covers (a*p).properDivisors (v*p) := by
  have dvd : ∀ d ∈ a.properDivisors, d ∣ a := fun _ x => (Nat.mem_properDivisors.mp x).1
  have h' := h.scale h (by omega) hp.pos hsize (scaled_disjoint dvd hp hc)
  intro z lo hi
  refine (h'.mono ?_) z lo ?_
  · intro d hd
    rcases mem_union.mp hd with h | h
    · obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp h
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dv _, lt.trans_le (Nat.le_mul_of_pos_right _ hp.pos)⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp hx
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dv p, Nat.mul_lt_mul_of_pos_right lt hp.pos⟩
  · rw [Nat.sub_mul]; omega

private theorem blocks {t r p q : ℕ} (ht : t = 349 ∨ t = 359) (tp : t < p) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hl : 353 ≤ p) (hpq : p < q) (hqr : q < r) (ph : p ≤ 367) (qh : q ≤ 1000000) (rh : r ≤ 216000000) :
    Covers (M t*p*q*r).properDivisors (2*M t*p*q+1014) := by
  have h1 := extend_prime (prefix_cover ht) hp (coprime_base hp ht tp) (by omega)
  have h2 := extend_prime h1 hq ((coprime_base hq ht (by omega)).mul_left
    ((Nat.coprime_primes hp hq).mpr hpq.ne)) (by omega)
  have pl := Nat.mul_le_mul (show 353 ≤ p from hl) (by omega : 353 ≤ q)
  rw [mul_assoc 36000000] at h2
  have h3 := extend_prime h2 hr (((coprime_base hr ht (by omega)).mul_left
    ((Nat.coprime_primes hp hr).mpr (lt_trans hpq hqr).ne)).mul_left
    ((Nat.coprime_primes hq hr).mpr hqr.ne)) (by omega)
  have bound := Nat.mul_le_mul_left (p*q) (by omega : 353 ≤ r)
  intro z lo hi
  rw [mul_assoc (2*M t)] at hi
  refine h3 z lo ?_
  rw [mul_assoc 36000000]
  have := Nat.mul_le_mul_right (p*q) (show 2*M t ≤ 78000000 by unfold M; omega)
  omega

private theorem lift_blocks {t k p q r : ℕ} (ht : t = 349 ∨ t = 359) (tp : t < p) (kp : 0 < k)
    (ku : k ≤ 610000) (ck : k.Coprime 315) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hl : 353 ≤ p) (pq : p < q) (qr : q < r) (pu : p ≤ 367) (qu : q ≤ 1000000) (ru : r ≤ 216000000)
    (z : ℕ) (lo : 1014 ≤ z) (hi : z ≤ 2*M t*p*q*k) :
    ∃ T ⊆ (M t*p*q*r*k).properDivisors, ∑ x ∈ T, x = z := by
  have block := blocks ht tp hp hq hr hl pq qr pu qu ru
  have sub : (M t*p*q*r).properDivisors ⊆ (M t*p*q*r*k).properDivisors := by
    intro d hd
    obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dvd _, lt.trans_le (Nat.le_mul_of_pos_right _ kp)⟩
  by_cases hsmall : z ≤ 2*M t*p*q
  · exact (block.mono sub) z lo (by omega)
  have large := Nat.mul_le_mul (Nat.mul_le_mul (show 74000000 ≤ 2*M t by unfold M; omega) hl) (by omega : 353 ≤ q)
  have hne : k ≠ 1 := by rintro rfl; rw [mul_one] at hi; omega
  obtain ⟨w,wu,hw,T,ht,hnd,et⟩ := residue ht kp ku ck hne lo
  have dvd : k ∣ z-w := (Nat.modEq_iff_dvd' (by omega : w ≤ z)).mp hw
  let y := (z-w)/k
  have eq : y*k = z-w := Nat.div_mul_cancel dvd
  have yli : 1014 ≤ y := by unfold y; exact (Nat.le_div_iff_mul_le kp).mpr (by omega)
  have yhi : y ≤ 2*M t*p*q := Nat.le_of_mul_le_mul_right (by omega : y*k ≤ 2*M t*p*q*k) kp
  have tm : T ⊆ (M t*p*q*r).properDivisors := by
    intro d h
    obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp (ht h)
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left dv _) _) _, lt.trans_le ((Nat.le_mul_of_pos_right _ hp.pos).trans
        ((Nat.le_mul_of_pos_right _ hq.pos).trans (Nat.le_mul_of_pos_right _ hr.pos)))⟩
  obtain ⟨U, hu, eu⟩ := block y yli (by omega)
  have dis : Disjoint T (U.image (· * k)) := by
    refine disjoint_left.mpr ?_
    intro d hd hm
    obtain ⟨x, _, rfl⟩ := mem_image.mp hm
    exact hnd _ hd (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * k), union_subset (tm.trans sub) ?_, ?_⟩
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    obtain ⟨dvd, lt⟩ := Nat.mem_properDivisors.mp (hu hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dvd k, Nat.mul_lt_mul_of_pos_right lt kp⟩
  rw [sum_union dis, sum_image, et]
  · rw [← sum_mul, eu]; omega
  · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right kp e

private theorem sigma_lt {n d : ℕ} (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (dvd : d ∣ n) (lt : d < n) : ∑ x ∈ d.divisors, x < 2*d := by
  have h := hd d (Nat.mem_properDivisors.mpr ⟨dvd,lt⟩)
  unfold Nat.Deficient at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega

private theorem upper {u q j z : ℕ} (hu : 0 < u) (hq : q.Prime) (hc : u.Coprime q)
    (hd : ∀ x ∈ (u*q^(j+1)).properDivisors, x.Deficient)
    (hz : ∑ i ∈ (u*q^(j+1)).divisors, i = 2*(u*q^(j+1)) + z) : z ≤ 2*u*q^j := by
  have lt := lt_mul_of_one_lt_right hu (one_lt_pow₀ hq.one_lt (Nat.succ_ne_zero j))
  have s1 := sigma_lt hd (dvd_mul_right ..) lt
  have sublt : u*q^j < u*q^(j+1) := by
    rw [pow_succ, ← mul_assoc]
    exact lt_mul_of_one_lt_right (Nat.mul_pos hu (pow_pos hq.pos _)) hq.one_lt
  have s2 := sigma_lt hd (mul_dvd_mul_left u (pow_dvd_pow q (Nat.le_succ j))) sublt
  rw [(hc.pow_right j).sum_divisors_mul, Nat.sum_divisors_prime_pow hq] at s2
  rw [(hc.pow_right (j+1)).sum_divisors_mul, Nat.sum_divisors_prime_pow hq, sum_range_succ, mul_add] at hz
  have t := Nat.mul_le_mul_right (q^(j+1)) s1.le
  rw [mul_assoc 2 u] at t
  rw [mul_assoc 2 u]
  omega

private theorem excess_dvd {t b u z : ℕ} (ht : t = 349 ∨ t = 359) (bu : b ≤ 2)
    (hu : (315*t^(b+1)).Coprime u)
    (h : ∑ x ∈ (315*t^(b+1)*u).divisors, x = 2*(315*t^(b+1)*u)+z) :
    18 ∣ z ∨ 42 ∣ z := by
  have c : Nat.Coprime 315 t := by rcases ht with rfl|rfl <;> decide
  have tp : t.Prime := by rcases ht with rfl|rfl <;> decide +kernel
  rw [hu.sum_divisors_mul, (c.pow_right _).sum_divisors_mul, Nat.sum_divisors_prime_pow tp,
    show ∑ x ∈ Nat.divisors 315, x = 624 by decide] at h
  rcases ht with rfl|rfl <;> interval_cases b <;>
    simp only [sum_range_succ, sum_range_zero, pow_zero] at h <;> omega

private theorem not_weird {d e t p q r i j l : ℕ} (br : Branch t p)
    (hq : q.Prime) (hr : r.Prime) (qlow : 355 ≤ q) (pq : p < q) (qr : q < r) :
    let n := 315*337^(d+1)*t^(e+1)*p^(i+1)*q^(j+1)*r^(l+1)
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n sz hw hd
  have ht : t = 349 ∨ t = 359 := by unfold Branch at br; omega
  have tp : t < p := by unfold Branch at br; omega
  have hp : p.Prime := by rcases br with ⟨_,rfl|rfl⟩|⟨_,rfl⟩ <;> decide +kernel
  have hl : 353 ≤ p := by unfold Branch at br; omega
  have pu : p ≤ 367 := by unfold Branch at br; omega
  have pl := hp.pos
  have ql := hq.pos
  have rl := hr.pos
  have tl : 0 < t := by omega
  let k := 337^d*t^e*p^i*q^j*r^l
  have kp : 0 < k := by unfold k; positivity
  have nk : n = M t*p*q*r*k := by
    unfold n M k
    rw [pow_succ 337, pow_succ t, pow_succ p, pow_succ q, pow_succ r]
    ring
  have bound := sz
  rw [nk] at bound
  have base := (Nat.le_mul_of_pos_right _ kp).trans_lt bound
  have ml : 37000000 ≤ M t := by unfold M; omega
  have low := Nat.mul_le_mul (Nat.mul_le_mul ml hl) qlow
  have ku : k ≤ 610000 := by
    have := (Nat.mul_le_mul_right k (Nat.mul_le_mul low (by omega : 355 ≤ r))).trans_lt bound
    omega
  have ru : r ≤ 216000000 := by
    have := (Nat.mul_le_mul_right r low).trans_lt base
    omega
  have qu : q ≤ 1000000 := by
    by_contra! h
    exact absurd ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ml hl)
      (by omega : 1000000 ≤ q)) (by omega : 1000000 ≤ r)).trans_lt base) (by decide)
  have eu : e ≤ 2 := by
    by_contra! h
    have dv : t^3 ∣ k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (pow_dvd_pow t h) _) _) _) _
    exact absurd ((Nat.le_of_dvd kp dv).trans ku) (by rcases ht with rfl|rfl <;> decide)
  have cp := coprime_base hp ht tp
  have cq := coprime_base hq ht (by omega)
  have cr := coprime_base hr ht (by omega)
  have ct : t.Coprime 315 := by rcases ht with rfl|rfl <;> decide
  unfold M at cp cq cr
  simp only [Nat.coprime_mul_iff_left] at cp cq cr
  have ck : k.Coprime 315 := by
    unfold k
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨(by decide : Nat.Coprime 337 315).pow_left _,
      ct.pow_left _⟩, cp.1.1.symm.pow_left _⟩,
      cq.1.1.symm.pow_left _⟩, cr.1.1.symm.pow_left _⟩
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
  have excess : ∑ x ∈ n.divisors, x = 2*n + (z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have repr : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = z+1 := by
    by_cases lo : 1014 ≤ z+1
    · let u := 315*337^(d+1)*t^(e+1)*p^(i+1)*q^(j+1)
      have hu : 0 < u := by unfold u; positivity
      have cc : u.Coprime r := by
        unfold u
        simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _)]
        exact ⟨⟨cr, (Nat.coprime_primes hp hr).mpr (by omega)⟩, (Nat.coprime_primes hq hr).mpr qr.ne⟩
      have hi := upper (j := l) hu hr cc hd excess
      have prod : 2*u*r^l = 2*M t*p*q*k := by
        unfold u M k
        rw [pow_succ 337, pow_succ t, pow_succ p, pow_succ q]
        ring
      rw [prod] at hi
      rw [nk]
      exact lift_blocks ht tp kp ku ck hp hq hr hl pq qr pu qu ru (z+1) lo hi
    let v := 337^(d+1)*p^(i+1)*q^(j+1)*r^(l+1)
    have cv : (315*t^(e+1)).Coprime v := by
      unfold v
      simp only [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_left,
        Nat.coprime_pow_left_iff (Nat.succ_pos _), Nat.coprime_pow_right_iff (Nat.succ_pos _)]
      have a : Nat.Coprime 315 337 := by decide
      have b : Nat.Coprime t 337 := by rcases ht with rfl|rfl <;> decide
      tauto
    have eq : n = 315*t^(e+1)*v := by unfold n v; ring
    rw [eq] at excess
    obtain ⟨T,ht,h⟩ := small br (by omega : z+1 < 1014) (excess_dvd ht eu cv excess)
    refine ⟨T, ht.trans ?_, h⟩
    rw [nk]
    intro x hx
    obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp hx
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left dv _) _) _, lt.trans_le ((Nat.le_mul_of_pos_right _ ql).trans
        ((Nat.le_mul_of_pos_right _ rl).trans (Nat.le_mul_of_pos_right _ kp)))⟩
  obtain ⟨T,hT,he⟩ := repr
  apply hw.2
  have np : 0 < n := by unfold n; positivity
  refine ⟨np, n.properDivisors \ T, sdiff_subset, ?_⟩
  have hh := sum_sdiff (f := fun x => x) hT
  change ∑ x ∈ n.properDivisors \ T, x = n
  omega

private def Fits (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private theorem fixed_slot {p v : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,v,true) :: L) xs) :
    ∃ ys, xs = (p,v) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  exact ⟨ys, by rw [show p = q from hf.2.1, show v = i from hf.2.2.2 rfl], hr⟩

private theorem positive_slot {p : ℕ} {fixed : Bool} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,1,fixed) :: L) xs) :
    ∃ e ys, xs = (p,e+1) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have hi : 1 ≤ i := hf.2.2.1
  exact ⟨i-1, ys, by rw [show p = q from hf.2.1, Nat.sub_add_cancel hi], hr⟩

private theorem closes_pair {t p cut : ℕ} {flag : Bool} (br : Branch t p) (pu : p < cut) (ql : 355 ≤ cut)
    (xs ys : List (ℕ × ℕ))
    (hx : List.Forall₂ Fits [(3,2,true),(5,1,true),(7,1,true),(337,1,flag),(t,1,false),(p,1,false)] xs)
    (hy : ys.foldr (fun x rest cutoff => cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧
        0 < x.2 ∧ rest (x.1 + 2)) (fun _ : ℕ => True) cut) (hlen : ys.length = 2) :
    let n := ((xs ++ ys).map fun (q,j) => q^j).prod
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  obtain ⟨⟨q,j⟩,⟨r,l⟩,rfl⟩ := List.length_eq_two.mp hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨hpq, _, hq, _, hj, hqr, _, hr, _, hl, _⟩ := hy
  obtain ⟨_, rfl, h₁⟩ := fixed_slot hx
  obtain ⟨_, rfl, h₂⟩ := fixed_slot h₁
  obtain ⟨_, rfl, h₃⟩ := fixed_slot h₂
  obtain ⟨d, _, rfl, h₄⟩ := positive_slot h₃
  obtain ⟨e, _, rfl, h₅⟩ := positive_slot h₄
  obtain ⟨i, _, rfl, h₆⟩ := positive_slot h₅
  obtain rfl := List.forall₂_nil_left_iff.mp h₆
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, pow_one, mul_one, ← mul_assoc]
  exact not_weird (d := d) (e := e) (i := i) (j := j) (l := l) br hq hr (by omega) (by omega) (by omega)

end OMA.Tail349

open OMA.Tail349

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro xs ys hfit _
    exact closes_pair (t := 359) (p := 367) (cut := 907) (Or.inr ⟨rfl,rfl⟩) (by decide) (by decide)
      xs ys hfit.1 hfit.2.1 hfit.2.2
  · intro xs ys hfit _
    exact closes_pair (t := 349) (p := 353) (cut := 355) (Or.inl ⟨rfl, Or.inl rfl⟩) (by decide) (by decide)
      xs ys hfit.1 hfit.2.1 hfit.2.2
  · intro xs ys hfit _
    exact closes_pair (t := 349) (p := 359) (cut := 361) (Or.inl ⟨rfl, Or.inr rfl⟩) (by decide) (by decide)
      xs ys hfit.1 hfit.2.1 hfit.2.2

