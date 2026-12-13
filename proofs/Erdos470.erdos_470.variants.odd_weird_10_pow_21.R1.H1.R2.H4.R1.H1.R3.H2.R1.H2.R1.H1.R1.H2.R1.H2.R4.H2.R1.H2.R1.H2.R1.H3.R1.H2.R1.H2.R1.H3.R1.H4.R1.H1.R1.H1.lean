import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
import Mathlib.Tactic

/- The 43 and 59 branch

The four cuts leave five primes from 97 to 109. We adapt @para1lel's 43 and 71
branch and the method of Fang, arXiv:2207.12906. By deficiency the penultimate
prime is at least 160, bounding the repeated factors. A scaled interval of
subset sums handles large excess. For excess 30, four squarefree cores and
one with 19 squared survive the first congruence sieve. For each survivor,
small moduli exclude the last two prime powers.
-/
namespace OMA.Branch4359
open Finset

/-- All sums in the interval from 31 to `n - 31` occur in `A`. -/
def Covers (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, 31 ≤ z → z + 31 ≤ n → ∃ T ⊆ A, ∑ x ∈ T, x = z

theorem Covers.mono {A B : Finset ℕ} {n : ℕ} (h : Covers A n) (ab : A ⊆ B) : Covers B n := by
  intro z lo hi
  obtain ⟨T, ht, e⟩ := h z lo hi
  exact ⟨T, ht.trans ab, e⟩

theorem Covers.adjoin {A : Finset ℕ} {n d : ℕ} (h : Covers A n) (hd : d ∉ A)
    (gap : d + 61 ≤ n) : Covers (insert d A) (n + d) := by
  intro z lo hi
  by_cases hz : z + 31 ≤ n
  · exact h.mono (subset_insert d A) z lo hz
  obtain ⟨T, ht, e⟩ := h (z-d) (by omega) (by omega)
  exact ⟨insert d T, insert_subset_insert d ht, by
    rw [sum_insert (fun hmem => hd (ht hmem)), e]; omega⟩

/-- Build an interval with a scaled copy of a second interval. The small
    unscaled summands fill in the gaps between consecutive multiples. -/
theorem Covers.scale {A B : Finset ℕ} {n m p : ℕ} (ha : Covers A n) (hb : Covers B m)
    (hm : 62 ≤ m) (hp : 0 < p) (hw : 31 * p + 62 ≤ n)
    (dis : Disjoint A (B.image (· * p))) :
    Covers (A ∪ B.image (· * p)) (n + (m-31) * p) := by
  intro z lo hi
  by_cases hz : z + 31 ≤ n
  · exact ha.mono subset_union_left z lo hz
  let y := min ((z-31)/p) (m-31)
  have yl : 31 ≤ y := le_min ((Nat.le_div_iff_mul_le hp).mpr (by omega)) (by omega)
  have yu : y ≤ m - 31 := min_le_right _ _
  have ylo : y * p ≤ z - 31 := (Nat.le_div_iff_mul_le hp).mp (min_le_left _ _)
  have yhi : z - y * p + 31 ≤ n := by
    unfold y
    rcases le_total ((z-31)/p) (m-31) with h | h
    · rw [min_eq_left h]
      have := Nat.lt_div_mul_add (a := z-31) hp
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

private def possible : List ℕ → ℕ → Bool
  | [], z => z == 0
  | d :: L, z => possible L z || (decide (d ≤ z) && possible L (z-d))

private theorem possible_sound {L : List ℕ} (hn : L.Nodup) {z : ℕ} (h : possible L z = true) :
    ∃ T ⊆ L.toFinset, ∑ x ∈ T, x = z := by
  induction L generalizing z with
  | nil =>
    simp only [possible, beq_iff_eq] at h
    exact ⟨∅, empty_subset _, by simp [h]⟩
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp hn
    simp only [possible, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.toFinset_cons]
    rcases h with h | ⟨le, h⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      exact ⟨T, ht.trans (subset_insert ..), et⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      refine ⟨insert d T, insert_subset_insert d ht, ?_⟩
      rw [sum_insert (fun hx => hd (List.mem_toFinset.mp (ht hx))), et]
      omega

private def growth : ℕ → List ℕ → Bool
  | _, [] => true
  | n, d :: L => decide (d + 61 ≤ n) && growth (n+d) L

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

private def seed : List ℕ := [1, 3, 5, 13, 15, 19, 23, 39, 43]

private theorem seed_cover : Covers seed.toFinset 161 := by
  have cert : (List.range 100).all (fun i => possible seed (i+31)) = true := by decide +kernel
  intro z hz hz'
  apply possible_sound (by decide : seed.Nodup)
  have := List.all_eq_true.mp cert (z-31) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel hz] using this

/-- Bounded merge for the closed kernel calculation. Only the resulting
    divisor certificate matters, so no sorting theorem is needed. -/
private def mergeDivs : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | n+1, x :: xs, y :: ys =>
      if x ≤ y then x :: mergeDivs n xs (y :: ys)
      else y :: mergeDivs n (x :: xs) ys

private def withPrime (ds : List ℕ) (p : ℕ) : List ℕ :=
  mergeDivs (2 * ds.length) ds (ds.map (· * p))

/-- Start with 1 and merge each successive prime multiple into the list.
    Omit the eight seed divisors and the product itself. The certificate
    below checks membership and the interval bounds directly. -/
private def extra (P : List ℕ) : List ℕ := ((P.foldl withPrime [1]).drop seed.length).dropLast

private theorem cover_checked {P : List ℕ} {M n : ℕ}
    (chain : (seed ++ extra P).IsChain (· < ·))
    (divs : (seed ++ extra P).all (fun d => decide (d ∣ M ∧ d < M)) = true)
    (grow : growth 161 (extra P) = true) (hs : n ≤ 161 + (extra P).sum) :
    Covers M.properDivisors n := by
  have hn : (seed ++ extra P).Nodup := (List.isChain_iff_pairwise.mp chain).imp LT.lt.ne
  obtain ⟨_, hne, dis⟩ := List.nodup_append.mp hn
  have hdis : ∀ d ∈ extra P, d ∉ seed.toFinset := fun d hd h =>
    dis d (List.mem_toFinset.mp h) d hd rfl
  have h := extend_list seed_cover hne hdis grow
  intro z hz hz'
  refine (h.mono ?_) z hz (hz'.trans hs)
  intro d hd
  rw [← List.toFinset_append] at hd
  exact Nat.mem_properDivisors.mpr (of_decide_eq_true (List.all_eq_true.mp divs d (List.mem_toFinset.mp hd)))

private abbrev B : ℕ := 3664245
private def base (r : ℕ) := B * 59 * r

private theorem scaled_disjoint {A : Finset ℕ} {a p M : ℕ}
    (ha : ∀ x ∈ A, x ∣ a) (hp : p.Prime) (hc : a.Coprime p) :
    Disjoint A (M.properDivisors.image (· * p)) := by
  refine Finset.disjoint_left.mpr ?_
  intro d hd hm
  obtain ⟨x, _, rfl⟩ := mem_image.mp hm
  exact hp.coprime_iff_not_dvd.mp hc.symm ((dvd_mul_left _ _).trans (ha _ hd))

private theorem extend_scaled {A : Finset ℕ} {a p M : ℕ} (ha : ∀ x ∈ A, x ∣ a) (hm : M ∣ a) :
    ∀ x ∈ A ∪ M.properDivisors.image (· * p), x ∣ a*p := by
  intro x hx
  rcases mem_union.mp hx with h | h
  · exact (ha x h).trans (dvd_mul_right _ _)
  obtain ⟨d, hd, rfl⟩ := mem_image.mp h
  exact mul_dvd_mul_right (((Nat.mem_properDivisors.mp hd).1).trans hm) _

private theorem coprime_B {p : ℕ} (hp : p.Prime) (hl : 47 ≤ p) : B.Coprime p := by
  rw [show B = 3*5*13*19*23*43 from by decide]
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide) d; omega)).symm

private theorem coprime_base {r p : ℕ} (rl : 97 ≤ r)
    (hp : p.Prime) (hl : r+2 ≤ p) : (base r).Coprime p := by
  have sp : Nat.Prime 59 := by decide
  exact ((coprime_B hp (by omega)).mul_left ((Nat.coprime_primes sp hp).mpr (by omega))).mul_left
    (hp.coprime_iff_not_dvd.mpr (fun d => by
      have := Nat.le_of_dvd (by omega : 0 < r) d; omega)).symm

set_option maxRecDepth 4096 in
private theorem first_cover : Covers (B*59).properDivisors 201000000 := by
  apply cover_checked (P := [3,5,13,19,23,43,59])
  all_goals decide +kernel

private theorem prefix_cover {r : ℕ} (hr : r.Prime) (rl : 97 ≤ r) (ru : r ≤ 109) :
    Covers (base r).properDivisors (200000000*r) := by
  have sp : Nat.Prime 59 := by decide
  have hc : (B*59).Coprime r := (coprime_B hr (by omega)).mul_left ((Nat.coprime_primes sp hr).mpr (by omega))
  have hd : ∀ x ∈ (B*59).properDivisors, x ∣ B*59 := fun _ h => (Nat.mem_properDivisors.mp h).1
  have cov := (first_cover).scale (first_cover) (by decide) hr.pos (by omega) (scaled_disjoint hd hr hc)
  intro z lo hi
  refine (cov.mono ?_) z lo (by omega)
  intro x hx
  refine Nat.mem_properDivisors.mpr ⟨extend_scaled hd (dvd_refl _) x hx, ?_⟩
  rcases mem_union.mp hx with h | h
  · exact (Nat.mem_properDivisors.mp h).2.trans_le (Nat.le_mul_of_pos_right _ hr.pos)
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h
  exact Nat.mul_lt_mul_of_pos_right (Nat.mem_properDivisors.mp hd).2 hr.pos

private theorem blocks {r p q : ℕ} (hr : r.Prime) (rl : 97 ≤ r)
    (ru : r ≤ 109) (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p) (hlt : p < q) (hu : q ≤ 400000000) :
    Covers (base r*p*q).properDivisors (2*base r*p + 31) := by
  let M := base r
  have mp : 0 < M := by unfold M base B; omega
  have hcov := prefix_cover hr rl ru
  have cp := coprime_base rl hp hp₀
  have cq := Nat.coprime_mul_iff_left.mpr
    ⟨coprime_base rl hq (hp₀.trans hlt.le), (Nat.coprime_primes hp hq).mpr hlt.ne⟩
  have base_dvd : ∀ d ∈ M.properDivisors, d ∣ M := fun _ h => (Nat.mem_properDivisors.mp h).1
  have bound : 5*(M*p) ≤ 9*((200000000*r-31)*p) := by
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right p (by unfold M base B; omega)
  have bound' := Nat.mul_le_mul_left (200000000*r-31) hlt.le
  have ph := hp.pos
  have mp' := Nat.mul_pos mp ph
  have h1 := hcov.scale hcov (by omega) hp.pos (by omega) (scaled_disjoint base_dvd hp cp)
  have left := extend_scaled (p := p) base_dvd (dvd_refl M)
  have h2 := h1.scale hcov (by omega) hq.pos (by omega) (scaled_disjoint left hq cq)
  have hltp : M < M*p := lt_mul_of_one_lt_right mp hp.one_lt
  have hltq : M*p < M*p*q := lt_mul_of_one_lt_right (Nat.mul_pos mp hp.pos) hq.one_lt
  have small : ∀ d ∈ M.properDivisors ∪ M.properDivisors.image (· * p), d < M*p := by
    intro d hd
    rcases mem_union.mp hd with h | h
    · exact (Nat.mem_properDivisors.mp h).2.trans hltp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h
    exact Nat.mul_lt_mul_of_pos_right (Nat.mem_properDivisors.mp ha).2 hp.pos
  have h3 := h2.adjoin (d := M*p) (by
    intro hm
    rcases mem_union.mp hm with h | h
    · exact (lt_irrefl _ (small _ h))
    obtain ⟨d, _, e⟩ := mem_image.mp h
    exact hq.coprime_iff_not_dvd.mp cq.symm ⟨d, by rw [mul_comm q d, e]⟩)
    (by omega)
  intro z lo hi
  change z + 31 ≤ 2*M*p + 31 at hi
  rw [mul_assoc 2 M p] at hi
  refine (h3.mono ?_) z lo (by omega)
  intro d h
  rcases mem_insert.mp h with rfl | h
  · exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, hltq⟩
  refine Nat.mem_properDivisors.mpr ⟨extend_scaled (M := M) left (dvd_mul_right _ _) d h, ?_⟩
  rcases mem_union.mp h with h | h
  · exact (small _ h).trans hltq
  obtain ⟨a, ha, rfl⟩ := mem_image.mp h
  exact Nat.mul_lt_mul_of_pos_right ((Nat.mem_properDivisors.mp ha).2.trans hltp) hq.pos

-- Stop extending as soon as the next coin might be divisible by k.
private def wide : ℕ → List ℕ → Bool
  | _, [] => true
  | n, d :: L => decide (d + 101 ≤ n) && wide (n+d) L

private theorem stop_before {A : Finset ℕ} {L : List ℕ} {k n : ℕ}
    (h : Covers A n) (low : ∀ d ∈ A, d < k) (hl : L.Nodup)
    (hd : ∀ d ∈ L, d ∉ A) (hw : wide n L) (hk : k + 101 ≤ n + L.sum) :
    ∃ F ⊆ A ∪ L.toFinset, (∀ d ∈ F, d < k) ∧ Covers F (k+101) := by
  induction L generalizing A n with
  | nil => exact ⟨A, subset_union_left, low, fun z lo hi => h z lo (hi.trans (by simpa using hk))⟩
  | cons d L ih =>
    obtain ⟨h1,h2⟩ := List.nodup_cons.mp hl
    simp only [wide, Bool.and_eq_true, decide_eq_true_eq] at hw
    by_cases he : d < k
    · have step := h.adjoin (hd d (by simp)) (by omega)
      have nd : ∀ x ∈ insert d A, x < k := by
        intro x hx
        rcases mem_insert.mp hx with rfl|hx
        · exact he
        · exact low x hx
      have ds : ∀ x ∈ L, x ∉ insert d A := by
        intro x hx hm
        rcases mem_insert.mp hm with rfl|h
        · exact h1 hx
        · exact hd x (List.mem_cons_of_mem _ hx) h
      simpa [add_assoc] using ih step nd h2 ds hw.2 (by simpa [add_assoc] using hk)
    exact ⟨A, subset_union_left, low, fun z lo hi => h z lo (by omega)⟩

private theorem residue {k z : ℕ} (hk : k.Coprime 15) (hne : k ≠ 1) (hu : k ≤ 1900000)
    (zl : 70 ≤ z) (zu : z < 70 + k) :
    ∃ T ⊆ B.divisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ x ∈ T, x = z := by
  by_cases hgt : 43 < k
  · let A := seed.toFinset
    let L : List ℕ := [57, 65, 69, 95, 115, 129, 195, 215, 247, 285, 299, 345, 437, 559, 645, 741, 817, 897, 989, 1235, 1311, 1495, 1677, 2185, 2451, 2795, 2967, 3705, 4085, 4485, 4945, 5681, 6555, 8385, 10621, 12255, 12857, 14835, 17043, 18791, 28405, 31863, 38571, 53105, 56373, 64285, 85215, 93955, 159315, 192855, 244283, 281865, 732849, 1221415]
    have init : Covers A 161 := seed_cover
    have small : ∀ d ∈ A, d < k := fun d h =>
      ((by decide +kernel : ∀ v ∈ A, v ≤ 43) d h).trans_lt hgt
    have sup : k + 101 ≤ 161 + L.sum := le_trans (by omega : k + 101 ≤ 3400101) (by decide)
    obtain ⟨F,hF,km,cov⟩ := stop_before init small (by decide) (by decide) (by decide) sup
    have d : ∀ x ∈ A ∪ L.toFinset, x ∣ B ∧ 0 < x := by decide +kernel
    obtain ⟨T,ht,e⟩ := cov z (by omega) (by omega)
    refine ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (hF (ht h))).1, by decide⟩, ?_, e⟩
    exact fun x h hd => (not_le_of_gt (km _ (ht h))) (Nat.le_of_dvd (d x (hF (ht h))).2 hd)
  by_cases hd : k ∣ B
  · have tab : ∀ i ∈ range 44, i.Coprime 15 → i ∣ B → i ≠ 1 →
        i = 13 ∨ i = 19 ∨ i = 23 ∨ i = 43 := by decide +kernel
    rcases tab k (mem_range.mpr (by omega)) hk hd hne with rfl|rfl|rfl|rfl
    · let L : List ℕ := [1, 3, 5, 15, 19, 23, 43, 57]
      have cert : (List.range 13).all (fun i => possible L (i+70)) = true := by decide +kernel
      have h := List.all_eq_true.mp cert (z-70) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel zl] at h
      obtain ⟨T, ht, e⟩ := possible_sound (by decide : L.Nodup) h
      have d : ∀ x ∈ L.toFinset, x ∣ B ∧ ¬13 ∣ x := by decide +kernel
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
    · let L : List ℕ := [1, 3, 5, 13, 15, 23, 39, 43]
      have cert : (List.range 19).all (fun i => possible L (i+70)) = true := by decide +kernel
      have h := List.all_eq_true.mp cert (z-70) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel zl] at h
      obtain ⟨T, ht, e⟩ := possible_sound (by decide : L.Nodup) h
      have d : ∀ x ∈ L.toFinset, x ∣ B ∧ ¬19 ∣ x := by decide +kernel
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
    · let L : List ℕ := [1, 3, 5, 13, 15, 19, 39, 43]
      have cert : (List.range 23).all (fun i => possible L (i+70)) = true := by decide +kernel
      have h := List.all_eq_true.mp cert (z-70) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel zl] at h
      obtain ⟨T, ht, e⟩ := possible_sound (by decide : L.Nodup) h
      have d : ∀ x ∈ L.toFinset, x ∣ B ∧ ¬23 ∣ x := by decide +kernel
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
    · let L : List ℕ := [1, 3, 5, 13, 15, 19, 23, 39, 57, 65]
      have cert : (List.range 43).all (fun i => possible L (i+70)) = true := by decide +kernel
      have h := List.all_eq_true.mp cert (z-70) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel zl] at h
      obtain ⟨T, ht, e⟩ := possible_sound (by decide : L.Nodup) h
      have d : ∀ x ∈ L.toFinset, x ∣ B ∧ ¬43 ∣ x := by decide +kernel
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
  have small_cover : Covers B.properDivisors 1900000 := cover_checked (P := [3,5,13,19,23,43])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨T, ht, e⟩ := small_cover z (by omega) (by omega)
  exact ⟨T, ht.trans Nat.properDivisors_subset_divisors,
    fun x h d => hd (d.trans (Nat.mem_properDivisors.mp (ht h)).1), e⟩

private theorem lift_blocks {k r p q : ℕ} (hr : r.Prime) (rl : 97 ≤ r) (ru : r ≤ 109) (kp : 0 < k)
    (ku : k ≤ 1900000) (ck : k.Coprime 15) (hp : p.Prime) (hq : q.Prime)
    (hp₀ : r+2 ≤ p) (hlt : p < q) (hu : q ≤ 400000000)
    (z : ℕ) (lo : 31 ≤ z) (hi : z ≤ 2*base r*p*k) :
    ∃ T ⊆ (base r*p*q*k).properDivisors, ∑ x ∈ T, x = z := by
  have block := blocks hr rl ru hp hq hp₀ hlt hu
  by_cases hone : k = 1
  · subst k
    rw [mul_one] at hi ⊢
    exact block z lo (by omega)
  have hm : B ∣ base r*p*q*k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _) _
  have mlt : B < base r*p*q*k := by
    have h : B < base r := by unfold base B; omega
    exact h.trans_le ((Nat.le_mul_of_pos_right _ hp.pos).trans
      ((Nat.le_mul_of_pos_right _ hq.pos).trans (Nat.le_mul_of_pos_right _ kp)))
  have sub : B.divisors ⊆ (base r*p*q*k).properDivisors := by
    intro d hd
    have hd' := (Nat.mem_divisors.mp hd).1
    exact Nat.mem_properDivisors.mpr ⟨hd'.trans hm, (Nat.le_of_dvd (by decide) hd').trans_lt mlt⟩
  by_cases hsmall : z + 31 ≤ 15000000000
  · have sub' : (base r).properDivisors ⊆ (base r*p*q*k).properDivisors := by
      have pos : 0 < base r := by unfold base B; omega
      have dt : base r ∣ base r*p*q*k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
      have hn := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos pos hp.pos) hq.pos) kp
      intro d hd
      obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp hd
      exact Nat.mem_properDivisors.mpr ⟨dvd.trans dt, lt.trans_le (Nat.le_of_dvd hn dt)⟩
    exact ((prefix_cover hr rl ru).mono sub') z lo (by omega)
  let y := (z-70)/k
  have yli : 31 ≤ y := (Nat.le_div_iff_mul_le kp).mpr (by omega)
  have yhi : y ≤ 2*(base r)*p := Nat.le_of_mul_le_mul_right
    ((Nat.div_mul_le_self (z-70) k).trans (by omega)) kp
  have rlo : 70 ≤ z - y*k := by have := Nat.div_mul_le_self (z-70) k; unfold y; omega
  have rhi : z - y*k < 70+k := by have := Nat.lt_div_mul_add (a := z-70) kp; unfold y; omega
  obtain ⟨T, ht, hnd, et⟩ := residue ck hone ku rlo rhi
  obtain ⟨U, hu, eu⟩ := block y yli (by omega)
  have dis : Disjoint T (U.image (· * k)) := by
    refine disjoint_left.mpr ?_
    intro d hd hm
    obtain ⟨x, _, rfl⟩ := mem_image.mp hm
    exact hnd _ hd (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * k), union_subset (ht.trans sub) ?_, ?_⟩
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    obtain ⟨dvd, lt⟩ := Nat.mem_properDivisors.mp (hu hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dvd k, Nat.mul_lt_mul_of_pos_right lt kp⟩
  rw [sum_union dis, sum_image, et]
  · rw [← sum_mul, eu]; omega
  · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right kp e

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | a+1 => geom p a + p^(a+1)

private def factor (r d e f a b c : ℕ) := 13^d * 19^e * 23^f * 43^a * 59^b * r^c
private def six (r d e f a b c : ℕ) := 4 * geom 13 (d+1) * geom 19 (e+1) * geom 23 (f+1) * geom 43 (a+1) * geom 59 (b+1) * geom r (c+1)
private def coeff (e r : ℕ) := 4 * 14 * geom 19 (e+1) * 24 * 44 * 12 * (1+r)
private def reduced (n : ℕ) := if 5 ∣ n then n/5 else n
private def num (r : ℕ) := 244283 * 59 * r
private def mBase (e r : ℕ) := base r * 19^e
private def mNum (e r : ℕ) := num r * 19^e

private theorem reduce5 {s m y : ℕ} (he : s*y = 5*m) : ∃ z, m = reduced s * z := by
  unfold reduced
  split
  · rename_i h
    exact ⟨y, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) (by rw [← he, ← mul_assoc, Nat.mul_div_cancel' h])⟩
  · rename_i h
    exact (((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left
      (show s ∣ 5*m by rw [← he]; exact dvd_mul_right _ _))

/-- When a prefix exponent grows, either a common divisor excludes 30
    or a least residue for the tail product exceeds the size cap. -/
private def rulesOut (s n r : ℕ) : Prop :=
  Nat.gcd s n ≠ 1 ∨
    (r < s ∧ s ∣ n*r+1 ∧ 10^21 ≤ 15*n*r)

private instance (s n r : ℕ) : Decidable (rulesOut s n r) := by
  unfold rulesOut; infer_instance

private theorem ruled {s n r t y : ℕ} (h : rulesOut s n r) (he : n*t+1 = s*y)
    (hl : 15*n*t < 10^21) : False := by
  have g1 : Nat.gcd s n = 1 := by
    have hdiv : Nat.gcd s n ∣ n*t + 1 := by rw [he]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _
    exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) _)).mpr hdiv)
  rcases h with h | ⟨rs, hd, hs⟩
  · exact h g1
  have lt : t < r := lt_of_not_ge (fun h => (not_le_of_gt hl) (hs.trans (Nat.mul_le_mul_left _ h)))
  have hmod : n*t+1 ≡ n*r+1 [MOD s] := by
    rw [he]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans (Nat.modEq_zero_iff_dvd.mpr hd).symm
  exact lt.ne ((Nat.ModEq.cancel_left_of_coprime g1
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hmod)).eq_of_lt_of_lt (lt.trans rs) rs)

private def w97 : ℕ → ℕ
  | 13 => 11957856467
  | 23 => 6373993057
  | 43 => 39473560997
  | 59 => 7933760437
  | 97 => 35614456343
  | 169 => 225607885919
  | 247 => 159519737921
  | 299 => 237858026149
  | 361 => 238648180511
  | 437 => 102636585787
  | 529 => 585517068359
  | 559 => 199651585529
  | 767 => 437645399113
  | 817 => 857308500071
  | 989 => 409643137699
  | 1121 => 1626997156375
  | 1261 => 986538208691
  | 1357 => 1014957502227
  | 1843 => 1590490926701
  | 1849 => 508383619439
  | 2197 => 502075686683
  | 2231 => 1130115793921
  | 2537 => 2725390008223
  | 3211 => 3294164868101
  | 3481 => 1708625061071
  | 3887 => 3236143727353
  | 4171 => 5607174522821
  | 4693 => 3686700827867
  | 5681 => 6908084907751
  | 5723 => 2229874110421
  | 6859 => 5577554034245
  | 6877 => 5707444603043
  | 7267 => 5289115557533
  | 8303 => 9087935895097
  | 9409 => 11178860309879
  | 9971 => 1821945949741
  | 10051 => 3307324329341
  | 10621 => 8402544572483
  | 12167 => 3532046455633
  | 12857 => 160299966703
  | 14573 => 91070062759603
  | 15523 => 19293093060317
  | 16393 => 16721879080127
  | 17641 => 17588888090399
  | 18791 => 5253741093553
  | 21299 => 21727996519021
  | 22747 => 24772566435413
  | 23959 => 32676108845537
  | 24037 => 32288005149803
  | 25783 => 151711894357889
  | 28561 => 16599546649031
  | 29003 => 23968143426757
  | 31211 => 39731495033701
  | 32981 => 31818704798299
  | 35017 => 21698694336383
  | 35131 => 47690523673781
  | 41743 => 52841590499801
  | 42389 => 14737227285787
  | 42527 => 10622262489193
  | 45253 => 37119483176267
  | 48203 => 224859742026181
  | 50531 => 38340289922461
  | 51313 => 28685706727847
  | 54223 => 27191880733337
  | 58351 => 35260974522617
  | 61009 => 47136580089479
  | 66139 => 33519646427093
  | 73853 => 69046887682627
  | 74399 => 18854151522025
  | 79249 => 90013411688135
  | 79507 => 72453265800653
  | 80063 => 74000832498697
  | 89167 => 11730167215385
  | 89401 => 65244811923311
  | 94471 => 92660462518481
  | 95933 => 132255686443267
  | 107939 => 60108619843549
  | 108737 => 321574534156663
  | 109091 => 116483983203421
  | 122317 => 59109454593683
  | 129623 => 27887594505889
  | 130321 => 180222179992391
  | 130663 => 118694056484657
  | 131629 => 67134009886835
  | 138073 => 178220266358927
  | 149683 => 41740559886317
  | 157757 => 218279742304003
  | 158171 => 109174127222101
  | 167141 => 47444545720171
  | 178771 => 245991525228941
  | 179353 => 76894760795087
  | 189449 => 25177187536063
  | 190969 => 149642179395119
  | 201799 => 165971404457489
  | 205379 => 271095552493693
  | 213109 => 239060864821499
  | 216407 => 300802605255073
  | 229333 => 156788748973147
  | 231173 => 214977323534731
  | 244283 => 228140129856757
  | 246089 => 297989929121023
  | 276887 => 177837576129505
  | 294937 => 287257175951183
  | 295711 => 219204785905001
  | 311467 => 320382333216293
  | 312481 => 301150060703831
  | 335179 => 772868366921765
  | 337657 => 28660633326383
  | 357029 => 179745398320939
  | 371293 => 93372386568227
  | 377039 => 171847863767449
  | 404587 => 434535374190053
  | 404681 => 709598915118463
  | 405743 => 2100113603257
  | 428753 => 174502552661767
  | 432193 => 534030339635447
  | 455221 => 613029922553531
  | 456703 => 366455888145737
  | 489877 => 383522479460891
  | 523181 => 580338355328371
  | 542659 => 70805999232509
  | 551057 => 693301848080647
  | 552851 => 141547275910861
  | 555131 => 355732903944181
  | 588289 => 411639827926199
  | 593009 => 156877568374183
  | 626639 => 891508601207641
  | 656903 => 222391307057617
  | 665323 => 643738468595813
  | 667069 => 518118900434819
  | 667489 => 495459956203799
  | 704899 => 799581876320189
  | 717853 => 939694904050659
  | 758563 => 315235072673405
  | 793117 => 2530367444963
  | 805391 => 552655677180121
  | 808013 => 914235350070547
  | 859807 => 998681269306601
  | 912673 => 260942466358487
  | 915857 => 1171474920524743
  | 960089 => 1301725128267535
  | 967187 => 1275850208512333
  | 974947 => 144723159272093
  | 978121 => 236490176721791
  | 1030237 => 694136236408739
  | 1033591 => 88860621703361
  | 1040819 => 1281026160197869
  | 1108669 => 6034101456154595
  | 1159171 => 1191830599636541
  | 1162213 => 1359107204682347
  | 1180199 => 428370710366449
  | 1228123 => 1067725453996757
  | 1247129 => 62353681813519
  | 1256641 => 1129975780423031
  | 1342073 => 515580613550767
  | 1403207 => 967160405824273
  | 1413581 => 4754841869390611
  | 1418183 => 1258028299145617
  | 1505731 => 420148693366781
  | 1510633 => 1399389043306655
  | 1521197 => 1267524025474291
  | 1590121 => 1027293782421791
  | 1685099 => 1353254801747941
  | 1694173 => 2344839352248227
  | 1698619 => 384665010124469
  | 1711177 => 2139713629631
  | 1794949 => 2293834505724683
  | 1822727 => 1251610608284497
  | 1828661 => 1771657097247931
  | 1841449 => 1177566819260639
  | _ => 0

private def w101 : ℕ → ℕ
  | 13 => 10911192439
  | 19 => 24109165609
  | 23 => 6367633709
  | 43 => 7174397089
  | 59 => 37922510705
  | 101 => 85339904687
  | 169 => 145532663443
  | 247 => 38220773773
  | 299 => 111371864993
  | 361 => 88188813907
  | 437 => 150877171391
  | 529 => 489490520923
  | 559 => 31008371173
  | 767 => 307574244341
  | 817 => 520922496763
  | 989 => 1376604760583
  | 1121 => 1616275983083
  | 1313 => 1736379089579
  | 1357 => 413348545975
  | 1849 => 1988243037283
  | 1919 => 1257808915061
  | 2197 => 2393389205791
  | 2323 => 2993147203369
  | 2537 => 564475821779
  | 3211 => 1295153168257
  | 3481 => 4875195217987
  | 3887 => 745520307941
  | 4343 => 674071325069
  | 4693 => 588420600799
  | 5681 => 7095676643963
  | 5959 => 6005005405213
  | 6859 => 4656906292417
  | 6877 => 8329899550471
  | 7267 => 4526714623801
  | 8303 => 10404119126309
  | 9971 => 2556209952137
  | 10051 => 5826607612057
  | 10201 => 10794380270467
  | 10621 => 10692212793127
  | 12167 => 4916697060701
  | 12857 => 4411123492451
  | 14573 => 65449694276567
  | 15523 => 1121610214009
  | 17069 => 11390618574743
  | 17641 => 496898882899
  | 18791 => 18834195607229
  | 21299 => 20441183698121
  | 22747 => 21298630031761
  | 24037 => 27876220895791
  | 24947 => 16137027748361
  | 25783 => 26960147391565
  | 28561 => 35401993574107
  | 30199 => 34293580675213
  | 31211 => 10317894373217
  | 32981 => 45706495470431
  | 35131 => 17484435897457
  | 36461 => 27001556295767
  | 41743 => 60510590000197
  | 42527 => 9949998473621
  | 44137 => 20861048075731
  | 45253 => 7354466268559
  | 48203 => 340609128807233
  | 50531 => 36120588032057
  | 53429 => 4028722655423
  | 56459 => 42153657523073
  | 58351 => 63509676688165
  | 61009 => 18323632913563
  | 66139 => 79170305809681
  | 73853 => 10171638402599
  | 77467 => 23127046048849
  | 79507 => 98781976737961
  | 80063 => 59750842636469
  | 82517 => 9770087364575
  | 89167 => 86688731899525
  | 89401 => 75093920762467
  | 94471 => 22344984191197
  | 99889 => 76388363179003
  | 107939 => 83467373170553
  | 109091 => 77995133458937
  | 113221 => 152132693856271
  | 129623 => 105521623582829
  | 130321 => 171872661705307
  | 130663 => 3499932763069
  | 132613 => 181546712135119
  | 137057 => 27948415251307
  | 138073 => 31918387661059
  | 149683 => 75915922768969
  | 157757 => 96146867246567
  | 158171 => 104223456366737
  | 167141 => 176853780752687
  | 186749 => 177098458482983
  | 189449 => 187418004107123
  | 190969 => 235920307870243
  | 193819 => 211763652027601
  | 201799 => 224679312114973
  | 205379 => 274215924178841
  | 221897 => 257226994530611
  | 229333 => 141483568350559
  | 231173 => 188058994554575
  | 234623 => 304195329251189
  | 244283 => 97282749196337
  | 256237 => 198146504214487
  | 276887 => 388507606195373
  | 294937 => 307233460844227
  | 295711 => 371270692571797
  | 312481 => 434886465060907
  | 324311 => 174347693488877
  | 335179 => 1346559078480865
  | 351581 => 343755342563207
  | 357029 => 345591011814383
  | 371293 => 29106670219399
  | 392587 => 299248190989441
  | 404681 => 2887244475709235
  | 405743 => 173457759482789
  | 428753 => 513443775387419
  | 432193 => 77303119550539
  | 438643 => 268183558458889
  | 456703 => 415381976889589
  | 473993 => 271110196131059
  | 489877 => 130930456111135
  | 523181 => 263306924494487
  | 542659 => 123685246922521
  | 552851 => 565640685499817
  | 573781 => 262578002527327
  | 588289 => 354579005557003
  | 593009 => 705969944127803
  | 601859 => 759501422966105
  | 626639 => 1926782271770117
  | 656903 => 713507869141469
  | 667489 => 25629701876203
  | 692759 => 346495147152173
  | 694577 => 656080723768571
  | 717853 => 115974646959943
  | 733967 => 56958686200901
  | 758563 => 30014187759289
  | 793117 => 899793688935751
  | 808013 => 945809147480759
  | 838603 => 437113068339649
  | 859807 => 1127268241724437
  | 915857 => 301823585912027
  | 960089 => 343921691103107
  | 978121 => 137566562911027
  | 1007071 => 212972425854037
  | 1015151 => 813556116912677
  | 1030301 => 1207148138023367
  | 1033591 => 497980004649997
  | 1040819 => 764015445725513
  | 1072721 => 811351302113051
  | 1108669 => 3433427638479751
  | 1159171 => 1526807467094617
  | 1162213 => 668287739635759
  | 1228123 => 479685616612369
  | 1228867 => 875105291131801
  | 1256641 => 953797730077387
  | 1298557 => 201010235997031
  | 1342073 => 71200582291619
  | 1403207 => 480130665149981
  | 1418183 => 1274786249339549
  | 1471873 => 5377219822621579
  | 1510633 => 820111350284755
  | 1521197 => 2061382489407767
  | 1567823 => 528765802763909
  | 1685099 => 2227955912550881
  | 1694173 => 2399839184804359
  | 1698619 => 1920290617710193
  | 1723969 => 837697473223243
  | 1781741 => 482874914738519
  | 1794949 => 2364362361451855
  | 1828661 => 1662856894540607
  | 1841449 => 1666179852075283
  | 1897891 => 2571663839850073
  | _ => 0

private def w103 : ℕ → ℕ
  | 103 => 134567070023
  | 1339 => 38755464611
  | 1957 => 236751587453
  | 2369 => 2703561065041
  | 4429 => 6011588644181
  | 6077 => 1309874267749
  | 17407 => 3902704111727
  | 25441 => 7036585108529
  | 30797 => 33259155309397
  | 37183 => 10141108436783
  | 45011 => 20978229127819
  | 54487 => 16572091698647
  | 57577 => 78240667431017
  | 79001 => 54088070897593
  | 84151 => 20939095918583
  | 101867 => 116182024054387
  | 115463 => 567507889673383
  | 139771 => 172937998317923
  | 190447 => 163674734863487
  | 226291 => 38650825074539
  | 261311 => 374345197600687
  | 330733 => 148149923690933
  | 358543 => 17418296961503
  | 400361 => 548451623667049
  | 483379 => 405418944663851
  | 585143 => 421852745473399
  | 706477 => 350039712925685
  | 708331 => 286419041020019
  | 748501 => 191981822032589
  | 855209 => 695328017298601
  | 1027013 => 529587814386013
  | 1035253 => 424363648807853
  | 1092727 => 1229956989379127
  | 1093963 => 1073839773449747
  | 1253201 => 850265149005889
  | 1324271 => 449518686327679
  | 1501019 => 433435445393923
  | 1598869 => 654177066389261
  | 1817023 => 1884351525738095
  | _ => 0

private def w107 : ℕ → ℕ
  | 13 => 12889667737
  | 19 => 21938559943
  | 23 => 7129169027
  | 43 => 3930208207
  | 59 => 62098292735
  | 169 => 256430959549
  | 247 => 154586155555
  | 299 => 164332554959
  | 361 => 281742705661
  | 437 => 284595272657
  | 529 => 220772879989
  | 559 => 50304922699
  | 767 => 508277025083
  | 817 => 1046136503509
  | 989 => 977525553929
  | 1121 => 2304073691621
  | 1357 => 1074138942553
  | 1849 => 648837394669
  | 2197 => 1495825210993
  | 2537 => 2123119115645
  | 3211 => 1031803346671
  | 3481 => 2365504866061
  | 3887 => 1420718981963
  | 4693 => 1082643163057
  | 5681 => 5807363542229
  | 6859 => 7811478109615
  | 6877 => 8033721746953
  | 7267 => 6455654229943
  | 8303 => 5273514398987
  | 9971 => 5782380756071
  | 10051 => 6038246324311
  | 10621 => 13554215843305
  | 11449 => 10595411017069
  | 12167 => 3535031159123
  | 12857 => 5360025123053
  | 14573 => 110959713739577
  | 15523 => 23394024624247
  | 17641 => 23881130396797
  | 18791 => 16665907584371
  | 21299 => 5216842694951
  | 22747 => 32389822790623
  | 24037 => 20616449596513
  | 25783 => 33488784859363
  | 28561 => 42265797802741
  | 31211 => 43469643919631
  | 32981 => 22039109692721
  | 35131 => 49039340817151
  | 41743 => 32724578775019
  | 42527 => 14853934626203
  | 45253 => 49829907161857
  | 48203 => 182159599312175
  | 50531 => 66841433282231
  | 58351 => 4075847177995
  | 61009 => 78271938918709
  | 66139 => 37302502891615
  | 73853 => 8354147587817
  | 79507 => 74186549526343
  | 80063 => 47461072569467
  | 89167 => 75674248268203
  | 89401 => 82499417465581
  | 94471 => 70657119586771
  | 107939 => 83299068046199
  | 109091 => 17315912403191
  | 129623 => 106247941825859
  | 130321 => 71647518279541
  | 130663 => 179968689900787
  | 138073 => 30461226298957
  | 148837 => 45655897881313
  | 149683 => 44953168052647
  | 157757 => 30592624129577
  | 158171 => 208578410910431
  | 167141 => 23697291046241
  | 189449 => 72258958513373
  | 190969 => 166042554152749
  | 201799 => 85221267680659
  | 205379 => 88147800021335
  | 217531 => 144103239220351
  | 229333 => 205853639497777
  | 231173 => 191559363809729
  | 244283 => 368041739880959
  | 263327 => 37914707615003
  | 276887 => 339385685656835
  | 294937 => 82528476318349
  | 295711 => 156890854409371
  | 312481 => 430273573774501
  | 335179 => 2097027682523311
  | 357029 => 333066363791009
  | 371293 => 24502000133257
  | 404681 => 2702729368460573
  | 405743 => 435106452218507
  | 428753 => 537898156212917
  | 432193 => 131391674218117
  | 456703 => 145351844231227
  | 489877 => 546305101002097
  | 492307 => 484715833488583
  | 523181 => 515666574142841
  | 542659 => 652959039920599
  | 552851 => 175619311618631
  | 588289 => 484975324773829
  | 593009 => 388492279552661
  | 626639 => 1572181377415595
  | 656903 => 616070333649107
  | 667489 => 69495827136229
  | 675491 => 853739542390391
  | 717853 => 465595123496905
  | 758563 => 1071491411069431
  | 793117 => 944208603327433
  | 808013 => 559946169378137
  | 859807 => 402303711693595
  | 915857 => 1047849030727925
  | 960089 => 635772807821645
  | 978121 => 142337828709661
  | 1033591 => 1271951433647011
  | 1040819 => 207038561682599
  | 1108669 => 6096963509872201
  | 1159171 => 1022439584955031
  | 1162213 => 280303441712737
  | 1225043 => 715515411898247
  | 1228123 => 369169648623967
  | 1256641 => 813039269298181
  | 1342073 => 306035346760877
  | 1403207 => 1570423679169683
  | 1418183 => 1849570510194707
  | 1510633 => 411102217412221
  | 1521197 => 140687079451385
  | 1685099 => 1468783356096143
  | 1694173 => 2327804841288457
  | 1698619 => 819529384505599
  | 1794949 => 1433162269361473
  | 1828661 => 2383602557696081
  | 1841449 => 2712466182551869
  | _ => 0

private def w109 : ℕ → ℕ
  | 13 => 17010281951
  | 19 => 17979042497
  | 23 => 10262578981
  | 43 => 41245112441
  | 59 => 52290843337
  | 109 => 67604549567
  | 169 => 222551465627
  | 247 => 294541106309
  | 299 => 324145986937
  | 361 => 295144379483
  | 437 => 503302160359
  | 529 => 463226022947
  | 559 => 770791772957
  | 767 => 540133869229
  | 817 => 887356788419
  | 989 => 457480176367
  | 1121 => 1597194261811
  | 1357 => 257651173919
  | 1417 => 587753089019
  | 1849 => 1568672426987
  | 2071 => 1302330355493
  | 2197 => 1064352139079
  | 2507 => 3361914136729
  | 2537 => 3380795269339
  | 3211 => 3209811769433
  | 3481 => 5081391467723
  | 3887 => 735686251549
  | 4687 => 701197322429
  | 4693 => 3140349174791
  | 5681 => 5878612068163
  | 6431 => 8598175374925
  | 6859 => 10268898370457
  | 6877 => 9832960327919
  | 7267 => 1472744100689
  | 8303 => 12451271830621
  | 9971 => 4142624523553
  | 10051 => 3684673377713
  | 10621 => 5973758402063
  | 12167 => 7428738194389
  | 12857 => 8700229252459
  | 14573 => 2418116918335
  | 15523 => 22782266868881
  | 17641 => 18531675895643
  | 18421 => 4699088152103
  | 18791 => 13679893889653
  | 21299 => 2706551585377
  | 22747 => 30204129021929
  | 24037 => 32763700118999
  | 25783 => 20394099849029
  | 26923 => 14297307434873
  | 28561 => 34546987006883
  | 31211 => 17355851935033
  | 32591 => 41324758653373
  | 32981 => 30882686353543
  | 35131 => 46863837462473
  | 39349 => 21198224186087
  | 41743 => 16072870673021
  | 42527 => 42077941889869
  | 45253 => 28019228463671
  | 47633 => 72690437629603
  | 48203 => 34403540479897
  | 50531 => 43481835285073
  | 57661 => 74442253362383
  | 58351 => 51398316956573
  | 60931 => 11760736354673
  | 61009 => 69047137803107
  | 66139 => 91307224516457
  | 73853 => 115408925990671
  | 79507 => 61721524556609
  | 80063 => 31379824219501
  | 83603 => 31785797689153
  | 89053 => 1308582267887
  | 89167 => 5568891061949
  | 89401 => 137532529846763
  | 94471 => 42172908391253
  | 107801 => 25112880431563
  | 107939 => 46534857430417
  | 109091 => 126434388248593
  | 122189 => 376694420151583
  | 129623 => 102532193024101
  | 130321 => 117841371802403
  | 130663 => 117896375701301
  | 138073 => 111286073397131
  | 147913 => 9817084996283
  | 149683 => 135844531963361
  | 157757 => 222519639277519
  | 158171 => 129396509880553
  | 167141 => 234574266249943
  | 189449 => 227416335299707
  | 190969 => 248033440269227
  | 201541 => 118206179202743
  | 201799 => 38223983225237
  | 205379 => 163087801492657
  | 229333 => 285635586271111
  | 231173 => 243136093578871
  | 239473 => 323083529758211
  | 244283 => 57101237768521
  | 276533 => 28260708758887
  | 276887 => 425371444017829
  | 294937 => 303409836802379
  | 295711 => 157039232787533
  | 312481 => 171353161719923
  | 335179 => 384440512970489
  | 349999 => 259943543866397
  | 357029 => 96970486269847
  | 371293 => 332580036308591
  | 379429 => 291060621291287
  | 404681 => 252515771446843
  | 405743 => 209811057451741
  | 423683 => 477098571880561
  | 428753 => 660217533580771
  | 432193 => 462681802137491
  | 456703 => 250893738517421
  | 489877 => 226823601323079
  | 511537 => 591293694358979
  | 523181 => 228685294836223
  | 542659 => 55171582855217
  | 552851 => 475661486286913
  | 588289 => 907080932304467
  | 593009 => 253812933754627
  | 619229 => 969318877559407
  | 626639 => 936604913206141
  | 656903 => 333929598376021
  | 667489 => 143038360994867
  | 717853 => 1071924675865391
  | 747631 => 340279313143901
  | 749593 => 938427860239691
  | 758563 => 627247195860881
  | 792103 => 58231776120821
  | 793117 => 708747221851439
  | 808013 => 1163144303397151
  | 859807 => 1258812000842189
  | 905027 => 624911583154609
  | 915857 => 1016175829253539
  | 960089 => 760273863013387
  | 978121 => 548521162412603
  | 1033591 => 517213422674693
  | 1040819 => 444939141002977
  | 1086839 => 142504859485957
  | 1095559 => 1024573838284757
  | 1108669 => 128172107569391
  | 1157689 => 1252353921993707
  | 1159171 => 1048440069853553
  | 1162213 => 1271097678625751
  | 1228123 => 897064883979881
  | 1256641 => 1400787128410643
  | 1295029 => 346359659354087
  | 1326203 => 1099074480673801
  | 1342073 => 1783837650636331
  | 1401413 => 509903541697591
  | 1403207 => 688237307548309
  | 1418183 => 1681467166800661
  | 1510633 => 1546833428394971
  | 1521197 => 606176566136959
  | 1588457 => 6673042473009883
  | 1685099 => 1803472823344057
  | 1692007 => 560878493984309
  | 1694173 => 988814135016431
  | 1698619 => 770521796024777
  | 1794949 => 1221015898551287
  | 1828661 => 930304256897383
  | 1841449 => 2097046170748187
  | _ => 0

private def witness : ℕ → ℕ → ℕ
  | 97 => w97
  | 101 => w101
  | 103 => w103
  | 107 => w107
  | 109 => w109
  | _ => fun _ => 0

private def checkLast (r d e f a : ℕ) : Prop :=
  ∀ b ∈ range 4, 13^d * 19^e * 23^f * 43^a * 59^b ≤ 1900000 →
      ∀ c ∈ range 4, factor r d e f a b c ≤ 1900000 →
      (((e = 0 ∧ r = 97) ∨ (e = 1 ∧ r = 97) ∨ (e = 0 ∧ r = 101) ∨ (e = 0 ∧ r = 107) ∨ (e = 0 ∧ r = 109)) ∧ d = 0 ∧ f = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
      rulesOut (reduced (six r d e f a b c)) (num r * factor r d e f a b c) (witness r (factor r d e f a b c))

private instance (r d e f a : ℕ) : Decidable (checkLast r d e f a) := by
  unfold checkLast; infer_instance

-- At each exponent stop if the partial cofactor already exceeds the bound.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem larger {r d e f a b c t y : ℕ} (hr : r = 97 ∨ r = 101 ∨ r = 103 ∨ r = 107 ∨ r = 109)
    (hm : factor r d e f a b c ≤ 1900000)
    (he : num r * factor r d e f a b c * t + 1 = reduced (six r d e f a b c) * y)
    (hl : base r * factor r d e f a b c * t < 10^21) :
    ((e = 0 ∧ r = 97) ∨ (e = 1 ∧ r = 97) ∨ (e = 0 ∧ r = 101) ∨ (e = 0 ∧ r = 107) ∨ (e = 0 ∧ r = 109)) ∧ d = 0 ∧ f = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  have pos : 0 < r := by omega
  have fp : 0 < factor r d e f a b c := by unfold factor; positivity
  have low : ∀ n : ℕ, n ∣ factor r d e f a b c → n ≤ 1900000 := fun _ h => (Nat.le_of_dvd fp h).trans hm
  have hd' : d < 6 := by
    by_contra! h
    have hh := low (13^6) (dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left (pow_dvd_pow 13 h) _)) _)) _)) _)) _)
    exact absurd hh (by decide)
  have he' : e < 6 := by
    by_contra! h
    have hh := low (19^6) (dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 19 h) _) _)) _)) _)) _)
    exact absurd hh (by decide)
  have hf' : f < 5 := by
    by_contra! h
    have hh := low (23^5) (dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 23 h) _) _)) _)) _)
    exact absurd hh (by decide)
  have ha' : a < 4 := by
    by_contra! h
    have hh := low (43^4) (dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 43 h) _) _)) _)
    exact absurd hh (by decide)
  have hb' : b < 4 := by
    by_contra! h
    have hh := low (59^4) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 59 h) _) _)
    exact absurd hh (by decide)
  have hc' : c < 4 := by
    by_contra! h
    have hh := low (r^4) (dvd_mul_of_dvd_right (pow_dvd_pow r h) _)
    have := Nat.pow_le_pow_left (by omega : 97 ≤ r) 4
    omega
  have tab : ∀ d ∈ range 6, ∀ e ∈ range 6, 13^d * 19^e ≤ 1900000 →
      ∀ f ∈ range 5, 13^d * 19^e * 23^f ≤ 1900000 →
      ∀ a ∈ range 4, 13^d * 19^e * 23^f * 43^a ≤ 1900000 →
      checkLast r d e f a := by
    rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  unfold checkLast at tab
  refine (tab d (mem_range.mpr hd') e (mem_range.mpr he') (low _ ?_)
    f (mem_range.mpr hf') (low _ ?_) a (mem_range.mpr ha') (low _ ?_)
    b (mem_range.mpr hb') (low _ ?_) c (mem_range.mpr hc') hm).resolve_right ?_
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  · exact dvd_mul_right ..
  intro bad
  have hbase : 15*num r = base r := by unfold num base B; ring
  exact ruled bad he (by rw [← mul_assoc, hbase]; exact hl)

-- For the surviving prefixes, solve for the product and divisor sum of
-- the last two prime powers. At most thirty-five pairs of values remain.
private def impossible (m t y i j : ℕ) : Bool :=
  (List.range m).all fun x => (List.range m).all fun z =>
    decide (x^(i+1)*z^(j+1) % m = t % m → geom x (i+1)*geom z (j+1) % m ≠ y % m)

private def moduli : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, 97, 0, 0 => [3, 2, 19, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3]
  | 0, 97, 1, 0 => [3, 2, 19, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 4, 2, 3]
  | 0, 97, 1, 1 => [2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2]
  | 0, 97, 2, 0 => [3, 2, 13, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 8, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3]
  | 1, 97, 0, 0 => [2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 13, 2]
  | 1, 97, 1, 0 => [2, 3, 2, 11, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 16, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 4, 2]
  | 1, 97, 1, 1 => [3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3]
  | 1, 97, 2, 0 => [2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 8, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2]
  | 0, 101, 0, 0 => [2, 5, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 7, 2, 4, 2, 3, 2]
  | 0, 101, 1, 0 => [2, 3, 2, 4, 2, 7, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 8, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 7, 2]
  | 0, 101, 1, 1 => [3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4]
  | 0, 101, 2, 0 => [2, 3, 2, 4, 2, 7, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 9, 2, 3, 2, 5, 2]
  | 0, 107, 0, 0 => [9, 2, 4, 2, 3, 2, 4, 2, 7, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4, 2, 9, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 9, 2, 3]
  | 0, 107, 1, 0 => [4, 2, 3, 2, 4, 2, 7, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 9, 2, 4, 2, 3, 2, 4, 2, 9, 2, 3, 2, 5]
  | 0, 107, 1, 1 => [2, 3, 2, 8, 2, 5, 2, 3, 2, 7, 2, 8, 2, 3, 2, 5, 2, 5, 2, 3, 2, 8, 2, 7, 2, 3, 2, 5, 2, 7, 2, 3, 2, 7, 2]
  | 0, 107, 2, 0 => [5, 2, 3, 2, 11, 2, 4, 2, 3, 2, 4, 2, 11, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 7, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4]
  | 0, 109, 0, 0 => [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2]
  | 0, 109, 1, 0 => [2, 3, 2, 3, 2, 8, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2]
  | 0, 109, 1, 1 => [3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3]
  | 0, 109, 2, 0 => [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2]
  | _, _, _, _ => []

private def t₀ : ℕ → ℕ → ℕ
  | 0, 97 => 965247671
  | 1, 97 => 1372137293
  | 0, 101 => 906503947
  | 0, 107 => 1365811141
  | 0, 109 => 559764563
  | _, _ => 0

private def y₀ : ℕ → ℕ → ℕ
  | 0, 97 => 970211662
  | 1, 97 => 1375573869
  | 0, 101 => 911534207
  | 0, 107 => 1374145572
  | 0, 109 => 563276047
  | _, _ => 0

private def tailProduct (e r j : ℕ) := t₀ e r + coeff e r * j
private def tailSum (e r j : ℕ) := y₀ e r + mNum e r * j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem table {e r : ℕ} (hr : (e = 0 ∧ r = 97) ∨ (e = 1 ∧ r = 97) ∨ (e = 0 ∧ r = 101) ∨ (e = 0 ∧ r = 107) ∨ (e = 0 ∧ r = 109)) :
    ∀ w ∈ range 35, ∀ i ∈ range 3, ∀ j ∈ range 2, j ≤ i → i+j ≤ 2 →
      let m := (moduli e r i j).getD w 0
      0 < m ∧ impossible m (tailProduct e r w) (tailSum e r w) i j = true := by
  rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

private theorem geom_mod {x y m : ℕ} (h : x ≡ y [MOD m]) (a : ℕ) : geom x a ≡ geom y a [MOD m] := by
  induction a with
  | zero => exact Nat.ModEq.refl _
  | succ a ih => rw [geom, geom]; exact ih.add (h.pow _)

private theorem obstruct {e r w i j : ℕ} (hr : (e = 0 ∧ r = 97) ∨ (e = 1 ∧ r = 97) ∨ (e = 0 ∧ r = 101) ∨ (e = 0 ∧ r = 107) ∨ (e = 0 ∧ r = 109)) (hw : w < 35) (p q : ℕ)
    (hij : i+j ≤ 2) (hji : j ≤ i)
    (ht : tailProduct e r w = p^(i+1)*q^(j+1))
    (hy : tailSum e r w = geom p (i+1)*geom q (j+1)) : False := by
  obtain ⟨hm, h⟩ := table hr w (mem_range.mpr hw) i (mem_range.mpr (by omega))
    j (mem_range.mpr (by omega)) hji hij
  let m := (moduli e r i j).getD w 0
  have check := List.all_eq_true.mp (List.all_eq_true.mp h (p%m)
    (List.mem_range.mpr (Nat.mod_lt _ hm))) (q%m) (List.mem_range.mpr (Nat.mod_lt _ hm))
  have hp : p%m ≡ p [MOD m] := Nat.mod_mod ..
  have hq : q%m ≡ q [MOD m] := Nat.mod_mod ..
  rw [ht, hy] at check
  exact of_decide_eq_true check ((hp.pow _).mul (hq.pow _)) ((geom_mod hp _).mul (geom_mod hq _))

private theorem residueClass {e r t y : ℕ} (hr : (e = 0 ∧ r = 97) ∨ (e = 1 ∧ r = 97) ∨ (e = 0 ∧ r = 101) ∨ (e = 0 ∧ r = 107) ∨ (e = 0 ∧ r = 109))
    (hs : mBase e r * t < 10^21) (he : mNum e r * t + 1 = coeff e r * y) :
    ∃ j < 35, tailProduct e r j = t ∧ tailSum e r j = y := by
  have data : t₀ e r < coeff e r ∧ Nat.gcd (coeff e r) (mNum e r) = 1 ∧
      mNum e r * t₀ e r + 1 = coeff e r * y₀ e r ∧ 10^21 ≤ mBase e r * tailProduct e r 35 := by
    rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
  obtain ⟨lt, cop, base_eq, max_bound⟩ := data
  have hmod : mNum e r * t + 1 ≡ mNum e r * t₀ e r + 1 [MOD coeff e r] := by
    rw [he, base_eq]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
  have rem := Nat.ModEq.cancel_left_of_coprime cop
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hmod)
  let j := t / coeff e r
  have tr : tailProduct e r j = t := by
    unfold Nat.ModEq at rem
    rw [Nat.mod_eq_of_lt lt] at rem
    unfold tailProduct j
    rw [← rem, Nat.mod_add_div]
  refine ⟨j, ?_, tr, ?_⟩
  · by_contra! h
    have tl : tailProduct e r 35 ≤ t := (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _).trans tr.le
    exact (not_le_of_gt hs) (max_bound.trans (Nat.mul_le_mul_left _ tl))
  · apply Nat.eq_of_mul_eq_mul_left ((Nat.zero_le _).trans_lt lt)
    rw [← he, ← tr]
    unfold tailSum tailProduct
    rw [mul_add, ← base_eq, mul_add]
    ring

private theorem noThirty {e r p q i j : ℕ} (hr : (e = 0 ∧ r = 97) ∨ (e = 1 ∧ r = 97) ∨ (e = 0 ∧ r = 101) ∨ (e = 0 ∧ r = 107) ∨ (e = 0 ∧ r = 109))
    (hp : 160 ≤ p) (hcp : p ≤ q)
    (hs : mBase e r * (p^(i+1)*q^(j+1)) < 10^21)
    (he : mNum e r * (p^(i+1)*q^(j+1)) + 1 = coeff e r * (geom p (i+1)*geom q (j+1))) : False := by
  obtain ⟨w, hw, tr, yr⟩ := residueClass hr hs he
  have sum : i+j ≤ 2 := by
    by_contra! hh
    have low := Nat.mul_le_mul (le_refl (p^(i+1))) (Nat.pow_le_pow_left hcp (j+1))
    rw [← pow_add] at low
    have high := (Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 5 ≤ i+1+(j+1))).trans low
    have lowM : 20000000000 ≤ mBase e r := by rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
    exact absurd ((Nat.mul_le_mul lowM ((Nat.pow_le_pow_left hp 5).trans high)).trans_lt hs) (by decide)
  rcases le_total j i with hj|hi
  · exact obstruct hr hw p q sum hj tr yr
  · exact obstruct hr hw q p (by omega) hi (by rw [tr, mul_comm]) (by rw [yr, mul_comm])

private def core (r d e f a b c : ℕ) : ℕ :=
  3*5*13^(d+1)*19^(e+1)*23^(f+1)*43^(a+1)*59^(b+1)*r^(c+1)

private theorem core_pos {r : ℕ} (rl : 97 ≤ r) (d e f a b c : ℕ) : 0 < core r d e f a b c := by
  have : 0 < r := by omega
  unfold core; positivity

private theorem core0 (r : ℕ) : core r 0 0 0 0 0 0 = base r := by
  unfold core base B; ring

private theorem core_split (r d e f a b c : ℕ) : core r d e f a b c = base r * factor r d e f a b c := by
  unfold core base B factor; ring

private theorem core_dvd {r d e f a b c d' e' f' a' b' c' : ℕ}
    (hd : d ≤ d') (he : e ≤ e') (hf : f ≤ f') (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    core r d e f a b c ∣ core r d' e' f' a' b' c' := by
  unfold core
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
    (dvd_refl _) (pow_dvd_pow _ (Nat.succ_le_succ hd))) (pow_dvd_pow _ (Nat.succ_le_succ he)))
    (pow_dvd_pow _ (Nat.succ_le_succ hf))) (pow_dvd_pow _ (Nat.succ_le_succ ha)))
    (pow_dvd_pow _ (Nat.succ_le_succ hb))) (pow_dvd_pow _ (Nat.succ_le_succ hc))

private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem core_sum {r : ℕ} (hr : r.Prime) (rl : 97 ≤ r) (d e f a b c : ℕ) :
    ∑ x ∈ (core r d e f a b c).divisors, x =
    24 * geom 13 (d+1) * geom 19 (e+1) * geom 23 (f+1) * geom 43 (a+1) * geom 59 (b+1) * geom r (c+1) := by
  have sp : Nat.Prime 59 := by decide
  unfold core
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)*43^(a+1)*59^(b+1)) (r^(c+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals exact (hr.coprime_iff_not_dvd.mpr (fun d => by
      have := Nat.le_of_dvd (by omega) d; omega)).symm)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)*43^(a+1)) (59^(b+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)) (43^(a+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)) (23^(f+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)) (19^(e+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5) (13^(d+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime 3 5)]
  rw [geom_eq (by decide : Nat.Prime 13), geom_eq (by decide : Nat.Prime 19),
    geom_eq (by decide : Nat.Prime 23), geom_eq (by decide : Nat.Prime 43),
    geom_eq sp, geom_eq hr]
  have e3 : ∑ x ∈ Nat.divisors 3, x = 4 := by decide
  have e5 : ∑ x ∈ Nat.divisors 5, x = 6 := by decide
  rw [e3,e5]

private theorem calc_sum {r : ℕ} (hr : r.Prime) (rl : 97 ≤ r) (d e f a b c : ℕ) :
    ∑ x ∈ (core r d e f a b c).divisors, x = 6 * six r d e f a b c := by
  rw [core_sum hr rl]
  unfold six
  simp only [← mul_assoc]
  rfl

private theorem core_coprime {r p : ℕ} (rl : 97 ≤ r) (hp : p.Prime) (hl : r+2 ≤ p)
    (d e f a b c : ℕ) : (core r d e f a b c).Coprime p := by
  have hh := coprime_base rl hp hl
  rw [← core0] at hh
  unfold core at hh ⊢
  simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _)] at hh ⊢
  exact hh

private theorem sigma_lt {n d : ℕ} (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (dvd : d ∣ n) (lt : d < n) : ∑ x ∈ d.divisors, x < 2*d := by
  have h := hd d (Nat.mem_properDivisors.mpr ⟨dvd,lt⟩)
  unfold Nat.Deficient at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega

private theorem prime_bound {r d e f a b c p q i j : ℕ} (hr : r = 97 ∨ r = 101 ∨ r = 103 ∨ r = 107 ∨ r = 109)
    (rl : 97 ≤ r)
    (hrp : r.Prime) (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p)
    (hd : ∀ x ∈ (core r d e f a b c*p^(i+1)*q^(j+1)).properDivisors, x.Deficient) :
    160 ≤ p := by
  have dv := core_dvd (r := r) (Nat.zero_le d) (Nat.zero_le e) (Nat.zero_le f)
    (Nat.zero_le a) (Nat.zero_le b) (Nat.zero_le c)
  have h := mul_dvd_mul dv (pow_dvd_pow p (Nat.succ_le_succ (Nat.zero_le i)))
  have lower := Nat.le_of_dvd (Nat.mul_pos (core_pos rl ..) (pow_pos hp.pos _)) h
  have hq' := one_lt_pow₀ hq.one_lt (by omega : j+1 ≠ 0)
  have t := sigma_lt hd (dvd_mul_of_dvd_left h _) (lower.trans_lt
    (lt_mul_of_one_lt_right (Nat.mul_pos (core_pos rl ..) (pow_pos hp.pos _)) hq'))
  rw [((core_coprime rl hp hp₀ 0 0 0 0 0 0).pow_right 1).sum_divisors_mul, core_sum hrp rl, geom_eq hp] at t
  simp only [geom, Nat.zero_add, pow_one, core] at t
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega

private theorem bounds {r p q k : ℕ} (hp : 160 ≤ p) (hq : 160 ≤ q) (rl : 97 ≤ r) (hk : 0 < k)
    (hs : base r*p*q*k < 10^21) : k ≤ 1900000 ∧ q ≤ 400000000 := by
  have high := (Nat.le_mul_of_pos_right (base r*p*q) hk).trans_lt hs
  have bp : 3300000000000 ≤ base r * p :=
    le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left (B*59) rl) hp)
  have low := Nat.mul_le_mul_right k (Nat.mul_le_mul bp hq)
  have ql := Nat.mul_le_mul_right q bp
  constructor
  · have ht := low.trans_lt hs; omega
  have ht := ql.trans_lt high
  omega

private theorem upper {u q j z : ℕ} (hu : 0 < u) (hq : q.Prime) (hc : u.Coprime q)
    (hd : ∀ x ∈ (u*q^(j+1)).properDivisors, x.Deficient)
    (hz : ∑ i ∈ (u*q^(j+1)).divisors, i = 2*(u*q^(j+1)) + z) : z ≤ 2*u*q^j := by
  have lt := lt_mul_of_one_lt_right hu (one_lt_pow₀ hq.one_lt (Nat.succ_ne_zero j))
  have s1 := sigma_lt hd (dvd_mul_right ..) lt
  have sublt : u*q^j < u*q^(j+1) := by
    rw [pow_succ, ← mul_assoc]
    exact lt_mul_of_one_lt_right (Nat.mul_pos hu (pow_pos hq.pos _)) hq.one_lt
  have s2 := sigma_lt hd (mul_dvd_mul_left u (pow_dvd_pow q (Nat.le_succ j))) sublt
  rw [(hc.pow_right j).sum_divisors_mul, geom_eq hq] at s2
  rw [(hc.pow_right (j+1)).sum_divisors_mul, geom_eq hq, geom, mul_add] at hz
  have t := Nat.mul_le_mul_right (q^(j+1)) s1.le
  rw [mul_assoc 2 u] at t
  rw [mul_assoc 2 u]
  omega

private theorem lower {r d e f a b c p q i j : ℕ}
    (hsml : r = 97 ∨ r = 101 ∨ r = 103 ∨ r = 107 ∨ r = 109)
    (hp : 160 ≤ p) (hcp : p ≤ q) (hfac : factor r d e f a b c ≤ 1900000)
    (hs : base r * factor r d e f a b c * (p^(i+1)*q^(j+1)) < 10^21)
    (he : 6 * six r d e f a b c * (geom p (i+1)*geom q (j+1)) =
      2*(base r * factor r d e f a b c * (p^(i+1)*q^(j+1))) + 30) : False := by
  let t := p^(i+1)*q^(j+1)
  let y := geom p (i+1)*geom q (j+1)
  have hbase : 2*base r = 30*num r := by unfold base B num; ring
  have he' : 6 * (six r d e f a b c * y) = 30 * (num r * factor r d e f a b c * t) + 30 := by
    simpa only [← mul_assoc, t, y, hbase] using he
  have claim : six r d e f a b c * y = 5*(num r * factor r d e f a b c * t + 1) := by omega
  obtain ⟨w, hw⟩ := reduce5 claim
  obtain ⟨h6, rfl, rfl, rfl, rfl, rfl⟩ := larger hsml hfac hw hs
  rw [show factor r 0 e 0 0 0 0 = 19^e by simp [factor]] at hs claim
  have key : six r 0 e 0 0 0 0 = 5 * coeff e r := by
    rcases h6 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  rw [key, mul_assoc] at claim
  exact noThirty h6 hp hcp hs (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) claim.symm)

private theorem not_weird {r d e f a b c p q i j : ℕ} (hr : r.Prime)
    (path : r = 97 ∨ r = 101 ∨ r = 103 ∨ r = 107 ∨ r = 109)
    (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p)
    (hlt : p < q) (hs : core r d e f a b c*p^(i+1)*q^(j+1) < 10^21)
    (hw : (core r d e f a b c*p^(i+1)*q^(j+1)).Weird)
    (hd : ∀ v ∈ (core r d e f a b c*p^(i+1)*q^(j+1)).properDivisors, v.Deficient) : False := by
  have rl : 97 ≤ r := by omega
  have ru : r ≤ 109 := by omega
  let k := factor r d e f a b c * p^i * q^j
  let n := core r d e f a b c*p^(i+1)*q^(j+1)
  have nk : n = base r*p*q*k := by unfold n k; rw [core_split, pow_succ, pow_succ q]; ring
  have kp : 0 < k := by
    have hp' := hp.pos
    have hq' := hq.pos
    have : 0 < r := by omega
    unfold k factor
    positivity
  have pl := prime_bound (d:=d) (e:=e) (f:=f) (a:=a) (b:=b) (c:=c) (i:=i) (j:=j) path rl hr hp hq hp₀ hd
  obtain ⟨ku, qu⟩ := bounds pl (pl.trans hlt.le) rl kp (nk ▸ (show n < 10^21 from hs))
  have hfac : factor r d e f a b c ≤ 1900000 := by
    have dv : factor r d e f a b c ∣ k := dvd_mul_of_dvd_left (dvd_mul_right ..) _
    exact (Nat.le_of_dvd kp dv).trans ku
  have cp := (core_coprime rl hp hp₀ d e f a b c).pow_right (i+1)
  have cq := Nat.coprime_mul_iff_left.mpr ⟨core_coprime rl hq (hp₀.trans hlt.le) d e f a b c,
    ((Nat.coprime_primes hp hq).mpr hlt.ne).pow_left (i+1)⟩
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_lt hw.1
  have excess : ∑ x ∈ n.divisors, x = 2*n + (z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
    omega
  have hi : z+1 ≤ 2*base r*p*k := by
    have u := upper (Nat.mul_pos (core_pos rl ..) (pow_pos hp.pos _)) hq cq hd excess
    rw [core_split] at u
    unfold k
    convert u using 1
    ring
  have not30 : z+1 ≠ 30 := by
    intro h
    unfold n at excess
    rw [h,(cq.pow_right (j+1)).sum_divisors_mul, cp.sum_divisors_mul, geom_eq hp, geom_eq hq,
      mul_assoc (∑ x ∈ (core r d e f a b c).divisors, x), mul_assoc (core r d e f a b c)] at excess
    rw [mul_assoc (core r d e f a b c), core_split] at hs
    rw [calc_sum hr rl, core_split] at excess
    exact lower path pl hlt.le hfac hs excess
  have ck : k.Coprime 15 := by
    have cp' := (coprime_B hp (by omega)).coprime_dvd_left (by decide : 15 ∣ B)
    have cq' := (coprime_B hq (by omega)).coprime_dvd_left (by decide : 15 ∣ B)
    have cr : Nat.Coprime 15 r := (coprime_B hr (by omega)).coprime_dvd_left (by decide : 15 ∣ B)
    have cs : Nat.Coprime 15 59 := by decide
    apply Nat.Coprime.symm
    unfold k factor
    exact ((((((((show Nat.Coprime 15 13 by decide).pow_right d).mul_right
      ((show Nat.Coprime 15 19 by decide).pow_right e)).mul_right
        ((show Nat.Coprime 15 23 by decide).pow_right f)).mul_right
        ((show Nat.Coprime 15 43 by decide).pow_right a)).mul_right
        (cs.pow_right b)).mul_right (cr.pow_right c)).mul_right (cp'.pow_right i)).mul_right (cq'.pow_right j)
  have odd : Odd n := by
    rw [nk]
    have rOdd : Odd r := hr.odd_of_ne_two (by omega)
    have hpOdd := hp.odd_of_ne_two (by omega)
    have hqOdd := hq.odd_of_ne_two (by omega)
    have so : Odd 59 := by decide
    have ko : Odd k := by
      unfold k factor
      repeat' first | apply Odd.mul | apply Odd.pow
      all_goals first | assumption | decide
    have mo : Odd (base r) := Odd.mul (Odd.mul (by decide : Odd B) so) rOdd
    exact (((mo.mul hpOdd).mul hqOdd).mul ko)
  have three : 3 ∣ n := by
    rw [nk]
    have dv : B ∣ base r*p*q*k := by unfold base; simp only [mul_assoc]; exact dvd_mul_right ..
    exact dvd_trans (by decide : 3 ∣ B) dv
  have four : 24 ∣ ∑ x ∈ n.divisors, x := by
    unfold n
    rw [(cq.pow_right (j+1)).sum_divisors_mul, cp.sum_divisors_mul, core_sum hr rl]
    simp only [mul_assoc]
    exact dvd_mul_of_dvd_left (by decide : 24 ∣ 24) _
  obtain ⟨T, hT, he⟩ : ∃ T ⊆ (base r*p*q*k).properDivisors, ∑ x ∈ T, x = z+1 := by
    by_cases hh : 31 ≤ z+1
    · exact lift_blocks hr rl ru kp ku ck hp hq hp₀ hlt qu (z+1) hh hi
    have sm : z+1 = 6 ∨ z+1 = 18 := by obtain ⟨u, hu⟩ := odd; omega
    have sb : B.properDivisors ⊆ (base r*p*q*k).properDivisors := by
      have dv : B ∣ base r*p*q*k := by unfold base; simp only [mul_assoc]; exact dvd_mul_right ..
      have pos : 0 < base r*p*q*k := nk ▸ hw.pos
      intro x hx
      have h := Nat.mem_properDivisors.mp hx
      exact Nat.mem_properDivisors.mpr ⟨h.1.trans dv,h.2.trans_le (Nat.le_of_dvd pos dv)⟩
    have sub : ({1,3,5,15} : Finset ℕ) ⊆ B.properDivisors := by
      intro x hx
      exact Nat.mem_properDivisors.mpr ((show ∀ x ∈ ({1,3,5,15} : Finset ℕ), x ∣ B ∧ x < B by decide) x hx)
    rcases sm with h|h
    · exact ⟨{1,5}, subset_trans (by decide) (sub.trans sb), by rw [h]; decide⟩
    · exact ⟨{3,15}, subset_trans (by decide) (sub.trans sb), by rw [h]; decide⟩
  rw [← nk] at hT
  apply hw.2
  refine ⟨Nat.mul_pos (Nat.mul_pos (core_pos rl ..) (pow_pos hp.pos _)) (pow_pos hq.pos _),
    n.properDivisors \ T, sdiff_subset, ?_⟩
  have hh := sum_sdiff (f := fun x => x) hT
  change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
  change ∑ x ∈ n.properDivisors \ T, x = n
  omega

private def Fits (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private theorem fixed_slot {p : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,1,true) :: L) xs) :
    ∃ ys, xs = (p,1) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  exact ⟨ys, by rw [show p = q from hf.2.1, show 1 = i from hf.2.2.2 rfl], hr⟩

private theorem free_slot {p : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,1,false) :: L) xs) :
    ∃ e ys, xs = (p,e+1) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have hi : 1 ≤ i := hf.2.2.1
  exact ⟨i-1, ys, by rw [show p = q from hf.2.1, Nat.sub_add_cancel hi], hr⟩

private abbrev slots : List (ℕ × ℕ × Bool) :=
  [(3,1,true),(5,1,true),(13,1,false),(19,1,false),(23,1,false),(43,1,false)]

private abbrev more (s : ℕ) := slots ++ [(s,1,false)]

private def after (ys : List (ℕ × ℕ)) (cutoff : ℕ) :=
  ys.foldr (fun x rest k =>
    k ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
    (fun _ : ℕ => True) cutoff

private def excludes (zs : List (ℕ × ℕ)) :=
  ((∀ x ∈ zs, x.1.Prime) ∧ zs.Pairwise (fun x y => x.1 < y.1)) →
  let n := (zs.map fun (p,e) => p ^ e).prod
  n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private def closes (ss : List (ℕ × ℕ × Bool)) (k a : ℕ) :=
  ∀ xs ys : List (ℕ × ℕ), List.Forall₂ Fits ss xs ∧ after ys k ∧ ys.length = a → excludes (xs ++ ys)

private theorem push {ss : List (ℕ × ℕ × Bool)} {xs ys : List (ℕ × ℕ)} {r h n : ℕ}
    (hr : r.Prime) (hh : 0 < h) (hx : List.Forall₂ Fits ss xs) (hy : after ys (r+2))
    (hl : ys.length = n) (H : closes (ss ++ [(r,1,false)]) (r+2) n) :
    excludes (xs ++ (r,h) :: ys) := by
  have hk : Fits (r,1,false) (r,h) := ⟨hr, rfl, hh, by simp⟩
  have ht : List.Forall₂ Fits [(r,1,false)] [(r,h)] := .cons hk .nil
  have hxt : List.Forall₂ Fits (ss ++ [(r,1,false)]) (xs ++ [(r,h)]) := by
    clear H
    induction hx with
    | nil => exact ht
    | cons h _ ih => exact .cons h ih
  have hd := H (xs ++ [(r,h)]) ys ⟨hxt, hy, hl⟩
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using hd

end OMA.Branch4359

open OMA.Branch4359

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
  change (closes (more 59 ++ [(79,1,false)]) 81 2 ∧
    closes (more 59 ++ [(83,1,false)]) 85 2 ∧ closes (more 59 ++ [(89,1,false)]) 91 2 ∧
    closes (more 59) 111 3) → closes (more 59) 75 3
  rintro ⟨h79,h83,h89,h111⟩ xs ys ht
  obtain ⟨hx, hy, hl⟩ := ht
  obtain ⟨⟨r,h⟩,ys,rfl,hlen⟩ := List.length_eq_succ_iff.mp hl
  simp only [after, List.foldr_cons] at hy
  obtain ⟨lo, h₂, hr, ho, hh, hy⟩ := hy
  change after ys (r+2) at hy
  by_cases hu : 111 ≤ r
  · exact h111 _ _ ⟨hx, ⟨hu,h₂,hr,ho,hh,hy⟩, hl⟩
  have tab : ∀ v ∈ Finset.Ico 75 111, Nat.Prime v →
      v = 79 ∨ v = 83 ∨ v = 89 ∨ v = 97 ∨ v = 101 ∨ v = 103 ∨ v = 107 ∨ v = 109 := by decide +kernel
  rcases tab r (Finset.mem_Ico.mpr ⟨lo,by omega⟩) hr with rfl|rfl|rfl|path
  · exact push hr hh hx hy hlen h79
  · exact push hr hh hx hy hlen h83
  · exact push hr hh hx hy hlen h89
  obtain ⟨⟨p,i⟩,⟨q,j⟩,rfl⟩ := List.length_eq_two.mp hlen
  simp only [after, List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨hp₀, _, hp, _, hi, hlt, _, hq, _, hj, _⟩ := hy
  obtain ⟨_, rfl, hx₁⟩ := fixed_slot hx
  obtain ⟨_, rfl, hx₂⟩ := fixed_slot hx₁
  obtain ⟨d, _, rfl, hx₃⟩ := free_slot hx₂
  obtain ⟨e, _, rfl, hx₄⟩ := free_slot hx₃
  obtain ⟨f, _, rfl, hx₅⟩ := free_slot hx₄
  obtain ⟨a, _, rfl, hx₆⟩ := free_slot hx₅
  obtain ⟨b, _, rfl, hx₇⟩ := free_slot hx₆
  obtain rfl := List.forall₂_nil_left_iff.mp hx₇
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  unfold excludes
  intro _
  dsimp only
  intro hs hw hd
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, pow_one, mul_one, ← mul_assoc] at hs hw hd
  exact not_weird hr path hp hq hp₀ (by omega)
    (d:=d) (e:=e) (f:=f) (a:=a) (b:=b) (c:=c) (i:=i) (j:=j) hs hw hd
