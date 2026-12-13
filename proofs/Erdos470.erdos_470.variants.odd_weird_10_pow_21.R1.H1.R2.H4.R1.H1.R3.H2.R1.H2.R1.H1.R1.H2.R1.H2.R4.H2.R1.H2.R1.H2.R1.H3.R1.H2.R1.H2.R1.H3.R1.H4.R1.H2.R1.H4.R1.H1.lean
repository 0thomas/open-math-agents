import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1
import Mathlib.Tactic

/- For the 43,53 prefix, lower the cutoff from 169 to 133.

We adapt the 43,61 case of @para1lel and the method of Fang, arXiv:2207.12906.
Deficiency and separation imply that the next-to-last prime is at least 151.
Consequently repeated factors contribute at most 1700000, allowing scaled
divisor intervals to cover large excess. At excess 30 only five squarefree
cores survive the first sieve. For each survivor there are at most twenty-one
pairs of values for the product and divisor sum of the final two prime powers.
Each pair is impossible modulo some integer between 2 and 13.
-/
namespace OMA.Upper4353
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
private def base (r : ℕ) := B * 53 * r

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

private theorem coprime_base {r p : ℕ} (rl : 137 ≤ r)
    (hp : p.Prime) (hl : r+2 ≤ p) : (base r).Coprime p := by
  have sp : Nat.Prime 53 := by decide
  exact ((coprime_B hp (by omega)).mul_left ((Nat.coprime_primes sp hp).mpr (by omega))).mul_left
    (hp.coprime_iff_not_dvd.mpr (fun d => by
      have := Nat.le_of_dvd (by omega : 0 < r) d; omega)).symm

set_option maxRecDepth 4096 in
private theorem first_cover : Covers (B*53).properDivisors 181000000 := by
  apply cover_checked (P := [3,5,13,19,23,43,53])
  all_goals decide +kernel

private theorem prefix_cover {r : ℕ} (hr : r.Prime) (rl : 137 ≤ r) (ru : r ≤ 167) :
    Covers (base r).properDivisors (180000000*r) := by
  have sp : Nat.Prime 53 := by decide
  have hc : (B*53).Coprime r := (coprime_B hr (by omega)).mul_left ((Nat.coprime_primes sp hr).mpr (by omega))
  have hd : ∀ x ∈ (B*53).properDivisors, x ∣ B*53 := fun _ h => (Nat.mem_properDivisors.mp h).1
  have cov := (first_cover).scale (first_cover) (by decide) hr.pos (by omega) (scaled_disjoint hd hr hc)
  intro z lo hi
  refine (cov.mono ?_) z lo (by omega)
  intro x hx
  refine Nat.mem_properDivisors.mpr ⟨extend_scaled hd (dvd_refl _) x hx, ?_⟩
  rcases mem_union.mp hx with h | h
  · exact (Nat.mem_properDivisors.mp h).2.trans_le (Nat.le_mul_of_pos_right _ hr.pos)
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h
  exact Nat.mul_lt_mul_of_pos_right (Nat.mem_properDivisors.mp hd).2 hr.pos

private theorem blocks {r p q : ℕ} (hr : r.Prime) (rl : 137 ≤ r)
    (ru : r ≤ 167) (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p) (hlt : p < q) (hu : q ≤ 400000000) :
    Covers (base r*p*q).properDivisors (2*base r*p + 31) := by
  let M := base r
  have mp : 0 < M := by unfold M base B; omega
  have hcov := prefix_cover hr rl ru
  have cp := coprime_base rl hp hp₀
  have cq := Nat.coprime_mul_iff_left.mpr
    ⟨coprime_base rl hq (hp₀.trans hlt.le), (Nat.coprime_primes hp hq).mpr hlt.ne⟩
  have base_dvd : ∀ d ∈ M.properDivisors, d ∣ M := fun _ h => (Nat.mem_properDivisors.mp h).1
  have bound : 5*(M*p) ≤ 9*((180000000*r-31)*p) := by
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right p (by unfold M base B; omega)
  have bound' := Nat.mul_le_mul_left (180000000*r-31) hlt.le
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

private theorem residue {k z : ℕ} (hk : k.Coprime 15) (hne : k ≠ 1) (hu : k ≤ 1700000)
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
  have small_cover : Covers B.properDivisors 1700000 := cover_checked (P := [3,5,13,19,23,43])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨T, ht, e⟩ := small_cover z (by omega) (by omega)
  exact ⟨T, ht.trans Nat.properDivisors_subset_divisors,
    fun x h d => hd (d.trans (Nat.mem_properDivisors.mp (ht h)).1), e⟩

private theorem lift_blocks {k r p q : ℕ} (hr : r.Prime) (rl : 137 ≤ r) (ru : r ≤ 167) (kp : 0 < k)
    (ku : k ≤ 1700000) (ck : k.Coprime 15) (hp : p.Prime) (hq : q.Prime)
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

private def factor (r d e f a b c : ℕ) := 13^d * 19^e * 23^f * 43^a * 53^b * r^c
private def six (r d e f a b c : ℕ) := 4 * geom 13 (d+1) * geom 19 (e+1) * geom 23 (f+1) * geom 43 (a+1) * geom 53 (b+1) * geom r (c+1)
private def coeff (r : ℕ) := 4 * 14 * 4 * 24 * 44 * 54 * (1+r)
private def reduced (n : ℕ) := if 5 ∣ n then n/5 else n
private def num (r : ℕ) := 244283 * 53 * r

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

private def w137 : ℕ → ℕ
  | 137 => 227260363433
  | 1781 => 1016680377869
  | 2603 => 22186045326803
  | 3151 => 4649687884351
  | 5891 => 1586053110395
  | 7261 => 12116305853221
  | 23153 => 27178654159361
  | 33839 => 114322495273055
  | 40963 => 50073116997499
  | 49457 => 10046217895745
  | 59869 => 211996420824997
  | 76583 => 56526252240551
  | 94393 => 64250000445817
  | 111929 => 739022094536825
  | 135493 => 228522835595389
  | 137959 => 676907019050215
  | 167003 => 127572379328931
  | 253313 => 239237307758321
  | 300989 => 355469997816005
  | 312223 => 174195597373423
  | 384833 => 239042060538161
  | 439907 => 208115291841563
  | 532519 => 746587128654247
  | 642941 => 758298180797189
  | 778297 => 4751703905537977
  | 939683 => 5315279867432411
  | 995579 => 1305984669137027
  | 1137511 => 502023335525479
  | 1227109 => 571567847840797
  | 1455077 => 7647957643851293
  | 1666879 => 2065416701888335
  | _ => 0

private def w139 : ℕ → ℕ
  | 13 => 11628910583
  | 19 => 12446128553
  | 23 => 26295695533
  | 43 => 48019320353
  | 53 => 54799757503
  | 169 => 209503413011
  | 247 => 2642006285
  | 299 => 271438628641
  | 361 => 377246453459
  | 437 => 540299160127
  | 559 => 915093822821
  | 689 => 992443612411
  | 817 => 492490506107
  | 989 => 810616527751
  | 1007 => 1722466601509
  | 1219 => 135153142681
  | 1849 => 915906085091
  | 2197 => 3799569967007
  | 2279 => 1800389024701
  | 2809 => 4937681798051
  | 3211 => 224630956289
  | 3887 => 2382230867557
  | 4693 => 4891292963423
  | 5681 => 3336630920827
  | 6859 => 10651517105729
  | 7267 => 9545401224377
  | 8303 => 3369277155493
  | 8957 => 12996240994087
  | 10621 => 18422779696295
  | 12167 => 14425736063197
  | 12857 => 15968332327267
  | 13091 => 18045241400953
  | 15523 => 6642448035833
  | 15847 => 9457062257597
  | 18791 => 19836729127165
  | 19133 => 23821492118503
  | 19321 => 32210462590499
  | 23161 => 16173275436323
  | 24037 => 6887015545007
  | 28561 => 34302901366619
  | 29627 => 15916803075697
  | 35131 => 25670152431089
  | 36517 => 3085615740527
  | 41743 => 64953822444485
  | 42527 => 47350972016917
  | 43301 => 68612099085295
  | 50531 => 21759159144889
  | 52417 => 67707780092747
  | 53371 => 77248874045489
  | 61009 => 16193760621851
  | 64607 => 114079313790037
  | 73853 => 118396117178023
  | 79507 => 19123672905257
  | 89167 => 21093790268933
  | 94471 => 36725685503069
  | 97997 => 152858169528247
  | 107939 => 106966882358521
  | 116441 => 67692875328259
  | 120787 => 210024710846057
  | 130321 => 215249141435099
  | 138073 => 178654619120003
  | 148877 => 78728727895927
  | 157757 => 21297058298983
  | 158171 => 262818863293969
  | 167141 => 131680723194799
  | 170183 => 108080566640413
  | 201799 => 86512287545501
  | 206011 => 136545794445169
  | 231173 => 205785690600271
  | 244283 => 169266266431921
  | 248729 => 365039903843011
  | 251173 => 178280374362863
  | 294937 => 25796508073283
  | 301093 => 321603103859375
  | 312481 => 189812042682539
  | 357029 => 418305543132271
  | 363527 => 120723821127517
  | 367099 => 393599095464881
  | 371293 => 581717524032263
  | 385151 => 200873801061109
  | 440059 => 596630638997681
  | 444383 => 641882948404693
  | 456703 => 372149348059253
  | 474721 => 141711730390379
  | 523181 => 918848001472279
  | 542659 => 525869800303769
  | 552851 => 121336371277609
  | 562913 => 984714305869291
  | 644851 => 977911593506569
  | 656903 => 903041520666973
  | 667489 => 1194804455053931
  | 681421 => 794295699593399
  | 693823 => 994245927431093
  | 793117 => 1037504038344647
  | 808013 => 558962738412343
  | 822719 => 61179470160181
  | 830803 => 1482912238337513
  | 839891 => 580704499097449
  | 960089 => 88616039250691
  | 995923 => 1463348093765801
  | 1014049 => 1651249400213291
  | 1024013 => 390276771653623
  | 1033591 => 393068973225869
  | 1159171 => 85288466536409
  | 1227533 => 1548692781766903
  | 1228123 => 1932800427666833
  | 1273961 => 812629535640019
  | 1403207 => 175747848065437
  | 1510633 => 2658219937360979
  | 1513733 => 1364969619727183
  | 1570231 => 829842363741389
  | 1694173 => 1107998881215623
  | _ => 0

private def w149 : ℕ → ℕ
  | 13 => 3755181673
  | 19 => 19106775031
  | 23 => 36185160563
  | 43 => 81936969343
  | 53 => 12715510433
  | 149 => 88411756481
  | 169 => 101005526221
  | 247 => 145062851347
  | 299 => 379739309951
  | 361 => 389788528909
  | 437 => 387386061857
  | 559 => 158484666811
  | 689 => 1137935495141
  | 817 => 765071407717
  | 989 => 448574842841
  | 1007 => 1011160928507
  | 1219 => 265370091271
  | 1849 => 2576784181501
  | 1937 => 1018592299397
  | 2197 => 1619615303617
  | 2279 => 1478147013731
  | 2809 => 2992304832061
  | 2831 => 8400540352859
  | 3211 => 90174995359
  | 3427 => 3266379608551
  | 3887 => 2762989527227
  | 4693 => 4092464731393
  | 5681 => 6231159059429
  | 6407 => 1982583395267
  | 6859 => 596799489631
  | 7267 => 3531395785447
  | 7897 => 3140148050653
  | 8303 => 182806837883
  | 8957 => 13398921094457
  | 10621 => 7341023631289
  | 12167 => 12966406439747
  | 12857 => 4188065548157
  | 13091 => 13687780985639
  | 15523 => 15742878001063
  | 15847 => 21485041860067
  | 18791 => 5116910522819
  | 19133 => 35500625938553
  | 22201 => 18119215303549
  | 23161 => 24005737357309
  | 24037 => 44486386278577
  | 25181 => 5043190099289
  | 28561 => 14636312991109
  | 29627 => 34044437648687
  | 35131 => 19808215932079
  | 36517 => 41231240403697
  | 36803 => 265261410761735
  | 41743 => 69653801287003
  | 42527 => 24622511256587
  | 43301 => 11222350406129
  | 44551 => 395838947011
  | 50531 => 27065425691879
  | 52417 => 14006834877397
  | 53371 => 57241824721519
  | 53789 => 6674248558745
  | 61009 => 58050815416261
  | 64607 => 39427287343307
  | 65113 => 564091752030109
  | 73853 => 13279444789433
  | 79507 => 72260717420407
  | 83291 => 73917339894287
  | 89167 => 106848775970587
  | 94471 => 122131240609219
  | 97997 => 76003878850217
  | 102661 => 16126732851217
  | 107939 => 6599873485991
  | 116441 => 56319076090589
  | 120787 => 225880796182327
  | 121733 => 777643660359185
  | 130321 => 9677867416069
  | 138073 => 57493332459613
  | 147361 => 146412811949365
  | 148877 => 221418816290537
  | 150043 => 405469433814607
  | 157757 => 291048678818297
  | 158171 => 18835391160719
  | 167141 => 137723586547889
  | 170183 => 45923372921603
  | 181631 => 95700446361771
  | 201799 => 105488149771651
  | 206011 => 271947544531759
  | 231173 => 421708640522513
  | 244283 => 71566629654383
  | 248729 => 414309388561181
  | 275501 => 454772913026249
  | 288613 => 367651400097073
  | 294937 => 157499792693917
  | 301093 => 133900360934353
  | 312481 => 332369798821429
  | 327353 => 611014240961405
  | 339571 => 584946780902167
  | 357029 => 457911681648881
  | 363527 => 112621551253187
  | 371293 => 55980733416793
  | 385151 => 88994493139499
  | 418541 => 71830304195849
  | 421819 => 536723346090031
  | 440059 => 718090749500911
  | 456703 => 128782090535083
  | 474721 => 408626591287669
  | 478439 => 858178587522659
  | 510623 => 710467600340363
  | 523181 => 615747233443529
  | 542659 => 209521100169991
  | 552851 => 202039637998199
  | 562913 => 493539677065013
  | 579163 => 778443661977103
  | 644851 => 1190415122408599
  | 656903 => 706796525055683
  | 667489 => 1154804363674741
  | 681421 => 930630679118569
  | 693823 => 871131967590763
  | 699257 => 857411301221309
  | 793117 => 151015828947097
  | 808013 => 1202974914296873
  | 822719 => 1373003847329771
  | 839891 => 1011156861251639
  | 846469 => 7404070049886865
  | 954643 => 1592897393297143
  | 960089 => 714713944996061
  | 995923 => 306817064833063
  | 1014049 => 1832559288395701
  | 1021991 => 5764956091181603
  | 1033591 => 958591952622739
  | 1082783 => 1084758156450443
  | 1159171 => 1425764731902919
  | 1176653 => 1691400381441833
  | 1227533 => 501563051579753
  | 1228123 => 2046804957346063
  | 1237147 => 2122900616827087
  | 1273961 => 1465918522717709
  | 1334593 => 782109539890453
  | 1403207 => 445971967128707
  | 1510633 => 255694578480013
  | 1513733 => 389291381531153
  | 1570231 => 1307904480356179
  | 1582529 => 14382006910048277
  | 1694173 => 3243425591575513
  | _ => 0

private def w151 : ℕ → ℕ
  | 151 => 278566011113
  | 1963 => 2178448999757
  | 2869 => 439011407507
  | 3473 => 2313525638143
  | 6493 => 12360944783675
  | 8003 => 12874867152997
  | 25519 => 47971601063489
  | 37297 => 277760272154399
  | 45149 => 15396451692091
  | 54511 => 8672131193729
  | 65987 => 538608139841125
  | 84409 => 23960479909991
  | 104039 => 155409034374073
  | 123367 => 783032983534649
  | 149339 => 50695239076285
  | 152057 => 236501871513511
  | 184069 => 278415144959075
  | 279199 => 355023331168049
  | 331747 => 477147338592773
  | 344129 => 31987883850415
  | 424159 => 483783253514609
  | 484861 => 247536817883867
  | 586937 => 584386504162663
  | 708643 => 232761885575237
  | 857831 => 7713498147683065
  | 1097317 => 1684041709087043
  | 1253753 => 835988471360551
  | 1352507 => 248877861226333
  | 1603771 => 11579693229974813
  | _ => 0

private def w157 : ℕ → ℕ
  | 13 => 20509316225
  | 19 => 149145427679
  | 23 => 37262033659
  | 43 => 9506189351
  | 53 => 39889906681
  | 157 => 163825315505
  | 169 => 295302403397
  | 247 => 1737344124827
  | 299 => 552209499943
  | 361 => 4663138181
  | 437 => 3688511187961
  | 559 => 17906051075
  | 689 => 373458693277
  | 817 => 6145879336733
  | 989 => 122948015089
  | 1007 => 6312379486531
  | 1219 => 538293214831
  | 1849 => 2135724640757
  | 2041 => 2100107974709
  | 2197 => 2767702561817
  | 2279 => 2691124964971
  | 2809 => 5621209730357
  | 2983 => 18824812144811
  | 3211 => 2746742126663
  | 3611 => 3990948601975
  | 3887 => 3843421509379
  | 4693 => 3757658201945
  | 5681 => 21943822581277
  | 6751 => 12946875829907
  | 6859 => 34292989489415
  | 7267 => 1507989514319
  | 8303 => 4918423083715
  | 8321 => 13073444782093
  | 8957 => 15461654213329
  | 10621 => 51776409354449
  | 12167 => 773389186123
  | 12857 => 20631707967349
  | 13091 => 82356802439311
  | 15523 => 12857572767503
  | 15847 => 1843115614955
  | 18791 => 22171745219755
  | 19133 => 27333245711377
  | 23161 => 73279508067125
  | 24037 => 32043980074889
  | 24649 => 29805199851557
  | 26533 => 29694795092681
  | 29627 => 21757468175959
  | 35131 => 44208870317783
  | 36517 => 35269302104009
  | 38779 => 138592768820375
  | 41743 => 251451267257507
  | 42527 => 24436035925459
  | 43301 => 86093860907977
  | 46943 => 63690979794835
  | 50531 => 21468611880271
  | 52417 => 64674445200653
  | 53371 => 96988508417687
  | 56677 => 62701044296201
  | 61009 => 1629796392317
  | 64607 => 30254095486099
  | 68609 => 447312056809741
  | 73853 => 29140326344785
  | 79507 => 84008169303647
  | 87763 => 101517424575263
  | 89167 => 854961015804515
  | 94471 => 185020434871499
  | 97997 => 135444749707969
  | 107939 => 16287319009807
  | 108173 => 185989519362049
  | 116441 => 107178582606037
  | 120787 => 178903001909279
  | 128269 => 850744186475009
  | 130321 => 122120476743101
  | 138073 => 56558816983637
  | 148877 => 45832389189889
  | 155273 => 196086625952293
  | 157757 => 1151973805743505
  | 158099 => 809737446555487
  | 158171 => 205255239352759
  | 167141 => 248592367417993
  | 170183 => 252844834634251
  | 191383 => 208832788575227
  | 201799 => 166265062165643
  | 206011 => 372716119112023
  | 231173 => 1706309299492969
  | 244283 => 1618353643278871
  | 248729 => 248769522218773
  | 290293 => 527198529561401
  | 294937 => 2423373857537429
  | 301093 => 1538538557895497
  | 312481 => 408572008927853
  | 320437 => 354085442196089
  | 344929 => 277028909459117
  | 357029 => 49130270921929
  | 357803 => 649134822139303
  | 363527 => 822195961105867
  | 371293 => 492172118941169
  | 385151 => 466576736366323
  | 440059 => 96831959189527
  | 441013 => 189735409995641
  | 456703 => 538019450772851
  | 468331 => 714411867299303
  | 474721 => 66778022511533
  | 504127 => 236029369068851
  | 523181 => 460717753907041
  | 552851 => 515694433326943
  | 562913 => 3326569392822061
  | 566927 => 1089183108833059
  | 610259 => 177239555621407
  | 644851 => 1249749626605951
  | 667489 => 243794609837
  | 681421 => 1184592761363969
  | 693823 => 468092984867891
  | 736801 => 481927099457261
  | 793117 => 682404393150257
  | 808013 => 257564051361601
  | 822719 => 303940584281779
  | 839891 => 43970006975263
  | 891917 => 2464622766274945
  | 960089 => 7955291542952917
  | 995923 => 7106064431918063
  | 1014049 => 260588770953197
  | 1033591 => 174066523903259
  | 1059907 => 1677731863849199
  | 1076863 => 9148168406095091
  | 1140919 => 668314758768347
  | 1159171 => 2007232392697391
  | 1227533 => 2204449447531393
  | 1273961 => 533580341345413
  | 1303571 => 2192957763347167
  | 1306397 => 682526592069169
  | 1403207 => 524769265186699
  | 1406249 => 247105947753157
  | 1510633 => 14115686933242373
  | 1570231 => 1908014031490523
  | 1667497 => 15768763257242501
  | 1694173 => 2814929871016049
  | _ => 0

private def w163 : ℕ → ℕ
  | 13 => 18000714047
  | 19 => 173870480225
  | 23 => 13395719749
  | 43 => 7059229721
  | 53 => 96355505095
  | 169 => 206632329083
  | 247 => 2250993675173
  | 299 => 55398759193
  | 361 => 699674406203
  | 437 => 110579293255
  | 559 => 463054980413
  | 689 => 190486100515
  | 817 => 3603018112163
  | 989 => 1134059053903
  | 1007 => 219894390781
  | 1219 => 2302550306257
  | 1849 => 3637034565323
  | 2197 => 1443098063783
  | 2279 => 483541961941
  | 2809 => 221452774283
  | 3211 => 5465160720377
  | 3887 => 7763018411581
  | 4693 => 4182968461415
  | 5681 => 17287288367779
  | 6859 => 20628433486649
  | 7267 => 7805226354161
  | 8303 => 14034793528957
  | 8957 => 10800160528111
  | 10621 => 17540389489007
  | 12167 => 20669811455221
  | 12857 => 1159786027723
  | 13091 => 34776286275505
  | 15523 => 3877661118257
  | 15847 => 17950363459541
  | 18791 => 31181974314901
  | 19133 => 28682412754351
  | 23161 => 188284012980491
  | 24037 => 38118568201271
  | 26569 => 33108110829083
  | 28561 => 24623116648835
  | 29627 => 59976209409001
  | 35131 => 15162868305257
  | 36517 => 67291121638391
  | 41743 => 63308345233565
  | 42527 => 10275002088301
  | 43301 => 159030276026743
  | 50531 => 1715020947697
  | 52417 => 65844088492019
  | 53371 => 17918955095465
  | 61009 => 109392089979203
  | 64607 => 93020318962861
  | 73853 => 86157497344111
  | 79507 => 121510867061729
  | 89167 => 822151429641437
  | 94471 => 155185864469621
  | 97997 => 82727121896191
  | 107939 => 74812587961393
  | 116441 => 229177934141419
  | 120787 => 173643941646881
  | 130321 => 99007328469251
  | 138073 => 91250147286635
  | 148877 => 242198650557631
  | 157757 => 1219604908655407
  | 158171 => 221874008291977
  | 167141 => 166015092079927
  | 170183 => 227041609486645
  | 201799 => 188701093582517
  | 206011 => 359517292368617
  | 231173 => 2270777630580439
  | 244283 => 749039390617801
  | 248729 => 316560501817771
  | 294937 => 521488547213867
  | 301093 => 927900181652471
  | 312481 => 641762657962067
  | 345397 => 468314741927111
  | 357029 => 264363535356919
  | 363527 => 2251911095674741
  | 371293 => 648266200716239
  | 385151 => 696025701025357
  | 440059 => 400243163850281
  | 456703 => 4005881231309
  | 474721 => 604950598682387
  | 504811 => 285900103406297
  | 523181 => 979841786494303
  | 542659 => 3328985039476433
  | 552851 => 594956550372577
  | 562913 => 5783942687687827
  | 611087 => 795195639097501
  | 644851 => 565699861968321
  | 656903 => 1256485918710133
  | 667489 => 1271208818689043
  | 681421 => 931239307947839
  | 693823 => 413576090603789
  | 793117 => 878473206594191
  | 808013 => 1320721250130559
  | 822719 => 1037531740172941
  | 839891 => 1379149226869537
  | 960089 => 5872925648148331
  | 995923 => 5982207801943745
  | 1014049 => 1996088925041363
  | 1033591 => 879192387037733
  | 1142467 => 2201918133610961
  | 1159171 => 2042018380376081
  | 1227533 => 1760647030228543
  | 1228123 => 1670688989861897
  | 1273961 => 1003232821710907
  | 1403207 => 211208714592181
  | 1408157 => 2377715245094671
  | 1510633 => 6238006287494843
  | 1513733 => 2421200893874647
  | 1570231 => 52319154790757
  | 1694173 => 1218473717072207
  | _ => 0

private def w167 : ℕ → ℕ
  | 13 => 9763136155
  | 19 => 146217744517
  | 23 => 16952131961
  | 43 => 31030658845
  | 53 => 22561776707
  | 167 => 99539274761
  | 169 => 295615552327
  | 247 => 244847019097
  | 299 => 50478068765
  | 361 => 429511538695
  | 437 => 976144349123
  | 559 => 817066999633
  | 689 => 1311385395599
  | 817 => 1305097205263
  | 989 => 1097190616811
  | 1007 => 7122534091025
  | 1219 => 2375598452917
  | 1849 => 3543693900247
  | 2171 => 3561945943277
  | 2197 => 2159080898467
  | 2279 => 4761769111625
  | 2809 => 962382909847
  | 3173 => 6757921779443
  | 3211 => 5173746435709
  | 3841 => 7420640401375
  | 3887 => 4742795107409
  | 4693 => 6939104608099
  | 5681 => 37183435568399
  | 6859 => 31182089539261
  | 7181 => 7481562949787
  | 7267 => 771004057429
  | 8303 => 11110956395921
  | 8851 => 7104039705349
  | 8957 => 5200071038219
  | 10621 => 38851210596235
  | 12167 => 4122817880297
  | 12857 => 23087189099735
  | 13091 => 47111097602069
  | 15523 => 12266342776213
  | 15847 => 15292602366793
  | 18791 => 52708187296841
  | 19133 => 21430523008715
  | 23161 => 88222566426391
  | 24037 => 294404834419
  | 27889 => 16503527300047
  | 28223 => 29411289724001
  | 28561 => 53840992109167
  | 29627 => 53349143129645
  | 35131 => 15554454675373
  | 36517 => 5872159591219
  | 41249 => 379391302555391
  | 41743 => 36931594650673
  | 42527 => 16041126657089
  | 43301 => 185997773109683
  | 49933 => 72485687987995
  | 50531 => 49084096884821
  | 52417 => 41272447582111
  | 53371 => 103275678048493
  | 60287 => 93063602739617
  | 61009 => 92293104185647
  | 64607 => 4542536215169
  | 72979 => 487596786294661
  | 73853 => 46127458897547
  | 79507 => 4161929050885
  | 89167 => 832028821618033
  | 93353 => 198984048222023
  | 94471 => 118741853592169
  | 97997 => 94459652516699
  | 107939 => 116118682345109
  | 115063 => 101815077866713
  | 116441 => 57346957708151
  | 120787 => 183613981381189
  | 130321 => 134938986369007
  | 136439 => 1390096286986073
  | 138073 => 169588083589111
  | 148877 => 38098566265883
  | 157757 => 535328738180171
  | 158171 => 281885088066893
  | 165163 => 190152798578461
  | 167141 => 266962571500403
  | 168169 => 4624101512839
  | 170183 => 119376975275561
  | 201799 => 356272903387561
  | 203573 => 91182812920643
  | 206011 => 254644683136813
  | 231173 => 1001829096091283
  | 244283 => 1568270482730477
  | 248729 => 19073408975927
  | 294937 => 2461366991700151
  | 301093 => 1502252373817267
  | 308783 => 610886181589841
  | 312481 => 206482653083263
  | 357029 => 136821408678707
  | 362557 => 122613547792459
  | 363527 => 2607430008681833
  | 366899 => 24543171940517
  | 371293 => 79429299958123
  | 380593 => 313690351613071
  | 385151 => 549208586645153
  | 440059 => 419881400046445
  | 456703 => 208134207682081
  | 469103 => 870627242173841
  | 474721 => 188543046215743
  | 523181 => 1020875296876859
  | 529891 => 687882558850261
  | 536237 => 912217037967419
  | 542659 => 1715372305401781
  | 552851 => 670204889883653
  | 562913 => 3739069337949887
  | 641447 => 553244962807049
  | 644851 => 1317777346119781
  | 649129 => 626312307685447
  | 656903 => 638210166884201
  | 667489 => 699020624836927
  | 681421 => 587553934430683
  | 693823 => 673195229064289
  | 783731 => 380680060692197
  | 793117 => 627100228135723
  | 808013 => 1400887343301851
  | 822719 => 489485889291233
  | 839891 => 1797441207505733
  | 948727 => 4903739385607705
  | 960089 => 1808556256109303
  | 995923 => 3019192168501381
  | 1014049 => 927796000840447
  | 1033591 => 2079775458293977
  | 1145453 => 5697735117657083
  | 1159171 => 53459506791925
  | 1199227 => 385390800305389
  | 1213589 => 295552178954147
  | 1227533 => 2173958323374491
  | 1228123 => 780146962317517
  | 1273961 => 1398526880233223
  | 1386601 => 181256056554247
  | 1403207 => 559288270343849
  | 1478117 => 780681423484019
  | 1495819 => 1464011947567357
  | 1510633 => 15876114662546311
  | 1513733 => 2108281622770835
  | 1570231 => 1932761558807833
  | 1694173 => 2283145829397739
  | _ => 0

private def witness : ℕ → ℕ → ℕ
  | 137 => w137
  | 139 => w139
  | 149 => w149
  | 151 => w151
  | 157 => w157
  | 163 => w163
  | 167 => w167
  | _ => fun _ => 0

private def checkLast (r d e f a : ℕ) : Prop :=
  ∀ b ∈ range 4, 13^d * 19^e * 23^f * 43^a * 53^b ≤ 1700000 →
      ∀ c ∈ range 4, factor r d e f a b c ≤ 1700000 →
      ((r = 139 ∨ r = 149 ∨ r = 157 ∨ r = 163 ∨ r = 167) ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
      rulesOut (reduced (six r d e f a b c)) (num r * factor r d e f a b c) (witness r (factor r d e f a b c))

private instance (r d e f a : ℕ) : Decidable (checkLast r d e f a) := by
  unfold checkLast; infer_instance

-- At each exponent stop if the partial cofactor already exceeds the bound.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem larger {r d e f a b c t y : ℕ} (hr : r = 137 ∨ r = 139 ∨ r = 149 ∨ r = 151 ∨ r = 157 ∨ r = 163 ∨ r = 167)
    (hm : factor r d e f a b c ≤ 1700000)
    (he : num r * factor r d e f a b c * t + 1 = reduced (six r d e f a b c) * y)
    (hl : base r * factor r d e f a b c * t < 10^21) :
    (r = 139 ∨ r = 149 ∨ r = 157 ∨ r = 163 ∨ r = 167) ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  have pos : 0 < r := by omega
  have fp : 0 < factor r d e f a b c := by unfold factor; positivity
  have low : ∀ n : ℕ, n ∣ factor r d e f a b c → n ≤ 1700000 := fun _ h => (Nat.le_of_dvd fp h).trans hm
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
    have hh := low (53^4) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 53 h) _) _)
    exact absurd hh (by decide)
  have hc' : c < 4 := by
    by_contra! h
    have hh := low (r^4) (dvd_mul_of_dvd_right (pow_dvd_pow r h) _)
    have := Nat.pow_le_pow_left (by omega : 137 ≤ r) 4
    omega
  have tab : ∀ d ∈ range 6, ∀ e ∈ range 6, 13^d * 19^e ≤ 1700000 →
      ∀ f ∈ range 5, 13^d * 19^e * 23^f ≤ 1700000 →
      ∀ a ∈ range 4, 13^d * 19^e * 23^f * 43^a ≤ 1700000 →
      checkLast r d e f a := by
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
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
-- the last two prime powers. At most twenty-one pairs of values remain.
private def impossible (m t y i j : ℕ) : Bool :=
  (List.range m).all fun x => (List.range m).all fun z =>
    decide (x^(i+1)*z^(j+1) % m = t % m → geom x (i+1)*geom z (j+1) % m ≠ y % m)

private def moduli : ℕ → ℕ → ℕ → List ℕ
  | 139, 0, 0 => [2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2]
  | 139, 1, 0 => [2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2]
  | 139, 1, 1 => [3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3]
  | 139, 2, 0 => [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2]
  | 149, 0, 0 => [2, 5, 2, 3, 2, 11, 2, 4, 2, 3, 2, 4, 2, 7, 2, 3, 2, 5, 2, 4, 2]
  | 149, 1, 0 => [2, 3, 2, 11, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 7, 2, 4, 2, 3, 2]
  | 149, 1, 1 => [3, 2, 7, 2, 5, 2, 3, 2, 7, 2, 7, 2, 3, 2, 5, 2, 7, 2, 3, 2, 7]
  | 149, 2, 0 => [2, 3, 2, 4, 2, 5, 2, 3, 2, 9, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2]
  | 157, 0, 0 => [7, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 4, 2, 3]
  | 157, 1, 0 => [4, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3]
  | 157, 1, 1 => [2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2]
  | 157, 2, 0 => [5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 8, 2, 3, 2, 3, 2, 4, 2, 3]
  | 163, 0, 0 => [2, 7, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 4, 2]
  | 163, 1, 0 => [2, 7, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2]
  | 163, 1, 1 => [3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3]
  | 163, 2, 0 => [2, 8, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2]
  | 167, 0, 0 => [4, 2, 8, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 9, 2, 3, 2, 5, 2, 4]
  | 167, 1, 0 => [4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 8, 2, 3]
  | 167, 1, 1 => [2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2]
  | 167, 2, 0 => [4, 2, 3, 2, 4, 2, 7, 2, 3, 2, 8, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3]
  | _, _, _ => []

private def t₀ : ℕ → ℕ
  | 139 => 66799499
  | 149 => 232913749
  | 157 => 219581069
  | 163 => 2081269811
  | 167 => 1843872223
  | _ => 0

private def y₀ : ℕ → ℕ
  | 139 => 67223851
  | 149 => 234505781
  | 157 => 221157096
  | 163 => 2096696447
  | 167 => 1857810570
  | _ => 0

private def tailProduct (r j : ℕ) := t₀ r + coeff r * j
private def tailSum (r j : ℕ) := y₀ r + num r * j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem table {r : ℕ} (hr : r = 139 ∨ r = 149 ∨ r = 157 ∨ r = 163 ∨ r = 167) :
    ∀ w ∈ range 21, ∀ i ∈ range 3, ∀ j ∈ range 2, j ≤ i → i+j ≤ 2 →
      let m := (moduli r i j).getD w 0
      0 < m ∧ impossible m (tailProduct r w) (tailSum r w) i j = true := by
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem geom_mod {x y m : ℕ} (h : x ≡ y [MOD m]) (a : ℕ) : geom x a ≡ geom y a [MOD m] := by
  induction a with
  | zero => exact Nat.ModEq.refl _
  | succ a ih => rw [geom, geom]; exact ih.add (h.pow _)

private theorem obstruct {r w i j : ℕ} (hr : r = 139 ∨ r = 149 ∨ r = 157 ∨ r = 163 ∨ r = 167) (hw : w < 21) (p q : ℕ)
    (hij : i+j ≤ 2) (hji : j ≤ i)
    (ht : tailProduct r w = p^(i+1)*q^(j+1))
    (hy : tailSum r w = geom p (i+1)*geom q (j+1)) : False := by
  obtain ⟨hm, h⟩ := table hr w (mem_range.mpr hw) i (mem_range.mpr (by omega))
    j (mem_range.mpr (by omega)) hji hij
  let m := (moduli r i j).getD w 0
  have check := List.all_eq_true.mp (List.all_eq_true.mp h (p%m)
    (List.mem_range.mpr (Nat.mod_lt _ hm))) (q%m) (List.mem_range.mpr (Nat.mod_lt _ hm))
  have hp : p%m ≡ p [MOD m] := Nat.mod_mod ..
  have hq : q%m ≡ q [MOD m] := Nat.mod_mod ..
  rw [ht, hy] at check
  exact of_decide_eq_true check ((hp.pow _).mul (hq.pow _)) ((geom_mod hp _).mul (geom_mod hq _))

private theorem residueClass {r t y : ℕ} (hr : r = 139 ∨ r = 149 ∨ r = 157 ∨ r = 163 ∨ r = 167)
    (hs : base r * t < 10^21) (he : num r * t + 1 = coeff r * y) :
    ∃ j < 21, tailProduct r j = t ∧ tailSum r j = y := by
  have data : t₀ r < coeff r ∧ Nat.gcd (coeff r) (num r) = 1 ∧
      num r * t₀ r + 1 = coeff r * y₀ r ∧ 10^21 ≤ base r * tailProduct r 21 := by
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨lt, cop, base_eq, max_bound⟩ := data
  have hmod : num r * t + 1 ≡ num r * t₀ r + 1 [MOD coeff r] := by
    rw [he, base_eq]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
  have rem := Nat.ModEq.cancel_left_of_coprime cop
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hmod)
  let j := t / coeff r
  have tr : tailProduct r j = t := by
    unfold Nat.ModEq at rem
    rw [Nat.mod_eq_of_lt lt] at rem
    unfold tailProduct j
    rw [← rem, Nat.mod_add_div]
  refine ⟨j, ?_, tr, ?_⟩
  · by_contra! h
    have tl : tailProduct r 21 ≤ t := (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _).trans tr.le
    exact (not_le_of_gt hs) (max_bound.trans (Nat.mul_le_mul_left _ tl))
  · apply Nat.eq_of_mul_eq_mul_left ((Nat.zero_le _).trans_lt lt)
    rw [← he, ← tr]
    unfold tailSum tailProduct
    rw [mul_add, ← base_eq, mul_add]
    ring

private theorem noThirty {r p q i j : ℕ} (hr : r = 139 ∨ r = 149 ∨ r = 157 ∨ r = 163 ∨ r = 167)
    (hp : 151 ≤ p) (hcp : p ≤ q)
    (hs : base r * (p^(i+1)*q^(j+1)) < 10^21)
    (he : num r * (p^(i+1)*q^(j+1)) + 1 = coeff r * (geom p (i+1)*geom q (j+1))) : False := by
  obtain ⟨w, hw, tr, yr⟩ := residueClass hr hs he
  have sum : i+j ≤ 2 := by
    by_contra! hh
    have low := Nat.mul_le_mul (le_refl (p^(i+1))) (Nat.pow_le_pow_left hcp (j+1))
    rw [← pow_add] at low
    have high := (Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 5 ≤ i+1+(j+1))).trans low
    have lowM : 20000000000 ≤ base r := by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
    exact absurd ((Nat.mul_le_mul lowM ((Nat.pow_le_pow_left hp 5).trans high)).trans_lt hs) (by decide)
  rcases le_total j i with hj|hi
  · exact obstruct hr hw p q sum hj tr yr
  · exact obstruct hr hw q p (by omega) hi (by rw [tr, mul_comm]) (by rw [yr, mul_comm])

private def core (r d e f a b c : ℕ) : ℕ :=
  3*5*13^(d+1)*19^(e+1)*23^(f+1)*43^(a+1)*53^(b+1)*r^(c+1)

private theorem core_pos {r : ℕ} (rl : 137 ≤ r) (d e f a b c : ℕ) : 0 < core r d e f a b c := by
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

private theorem core_sum {r : ℕ} (hr : r.Prime) (rl : 137 ≤ r) (d e f a b c : ℕ) :
    ∑ x ∈ (core r d e f a b c).divisors, x =
    24 * geom 13 (d+1) * geom 19 (e+1) * geom 23 (f+1) * geom 43 (a+1) * geom 53 (b+1) * geom r (c+1) := by
  have sp : Nat.Prime 53 := by decide
  unfold core
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)*43^(a+1)*53^(b+1)) (r^(c+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals exact (hr.coprime_iff_not_dvd.mpr (fun d => by
      have := Nat.le_of_dvd (by omega) d; omega)).symm)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)*43^(a+1)) (53^(b+1)) from by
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

private theorem calc_sum {r : ℕ} (hr : r.Prime) (rl : 137 ≤ r) (d e f a b c : ℕ) :
    ∑ x ∈ (core r d e f a b c).divisors, x = 6 * six r d e f a b c := by
  rw [core_sum hr rl]
  unfold six
  simp only [← mul_assoc]
  rfl

private theorem core_coprime {r p : ℕ} (rl : 137 ≤ r) (hp : p.Prime) (hl : r+2 ≤ p)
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

private theorem prime_bound {r d e f a b c p q i j : ℕ} (hr : r = 137 ∨ r = 139 ∨ r = 149 ∨ r = 151 ∨ r = 157 ∨ r = 163 ∨ r = 167)
    (rl : 137 ≤ r)
    (hrp : r.Prime) (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p)
    (hd : ∀ x ∈ (core r d e f a b c*p^(i+1)*q^(j+1)).properDivisors, x.Deficient) :
    151 ≤ p := by
  have dv := core_dvd (r := r) (Nat.zero_le d) (Nat.zero_le e) (Nat.zero_le f)
    (Nat.zero_le a) (Nat.zero_le b) (Nat.zero_le c)
  have h := mul_dvd_mul dv (pow_dvd_pow p (Nat.succ_le_succ (Nat.zero_le i)))
  have lower := Nat.le_of_dvd (Nat.mul_pos (core_pos rl ..) (pow_pos hp.pos _)) h
  have hq' := one_lt_pow₀ hq.one_lt (by omega : j+1 ≠ 0)
  have t := sigma_lt hd (dvd_mul_of_dvd_left h _) (lower.trans_lt
    (lt_mul_of_one_lt_right (Nat.mul_pos (core_pos rl ..) (pow_pos hp.pos _)) hq'))
  rw [((core_coprime rl hp hp₀ 0 0 0 0 0 0).pow_right 1).sum_divisors_mul, core_sum hrp rl, geom_eq hp] at t
  simp only [geom, Nat.zero_add, pow_one, core] at t
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem bounds {r p q k : ℕ} (hp : 151 ≤ p) (hq : 151 ≤ q) (rl : 137 ≤ r) (hk : 0 < k)
    (hs : base r*p*q*k < 10^21) : k ≤ 1700000 ∧ q ≤ 400000000 := by
  have high := (Nat.le_mul_of_pos_right (base r*p*q) hk).trans_lt hs
  have bp : 4000000000000 ≤ base r * p :=
    le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left (B*53) rl) hp)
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
    (hsml : r = 137 ∨ r = 139 ∨ r = 149 ∨ r = 151 ∨ r = 157 ∨ r = 163 ∨ r = 167)
    (hp : 151 ≤ p) (hcp : p ≤ q) (hfac : factor r d e f a b c ≤ 1700000)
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
  obtain ⟨h6, rfl, rfl, rfl, rfl, rfl, rfl⟩ := larger hsml hfac hw hs
  rw [show factor r 0 0 0 0 0 0 = 1 by simp [factor]] at hs claim
  simp only [mul_one] at hs claim
  have key : six r 0 0 0 0 0 0 = 5 * coeff r := by
    rcases h6 with rfl | rfl | rfl | rfl | rfl <;> decide
  rw [key, mul_assoc] at claim
  exact noThirty h6 hp hcp hs (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) claim.symm)

private theorem not_weird {r d e f a b c p q i j : ℕ} (hr : r.Prime)
    (path : r = 137 ∨ r = 139 ∨ r = 149 ∨ r = 151 ∨ r = 157 ∨ r = 163 ∨ r = 167)
    (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p)
    (hlt : p < q) (hs : core r d e f a b c*p^(i+1)*q^(j+1) < 10^21)
    (hw : (core r d e f a b c*p^(i+1)*q^(j+1)).Weird)
    (hd : ∀ v ∈ (core r d e f a b c*p^(i+1)*q^(j+1)).properDivisors, v.Deficient) : False := by
  have rl : 137 ≤ r := by omega
  have ru : r ≤ 167 := by omega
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
  have hfac : factor r d e f a b c ≤ 1700000 := by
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
    have cs : Nat.Coprime 15 53 := by decide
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
    have so : Odd 53 := by decide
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
  [(3,1,true),(5,1,true),(13,1,false),(19,1,false),(23,1,false),(43,1,false),(53,1,false)]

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

end OMA.Upper4353

open OMA.Upper4353

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1.H1 := by
  change closes slots 169 3 → closes slots 133 3
  rintro h169 xs ys ht
  obtain ⟨hx, hy, hl⟩ := ht
  obtain ⟨⟨r,h⟩,ys,rfl,hlen⟩ := List.length_eq_succ_iff.mp hl
  simp only [after, List.foldr_cons] at hy
  obtain ⟨lo, h₂, hr, ho, hh, hy⟩ := hy
  change after ys (r+2) at hy
  by_cases hu : 169 ≤ r
  · exact h169 _ _ ⟨hx, ⟨hu,h₂,hr,ho,hh,hy⟩, hl⟩
  have tab : ∀ v ∈ Finset.Ico 133 169, Nat.Prime v →
      v = 137 ∨ v = 139 ∨ v = 149 ∨ v = 151 ∨ v = 157 ∨ v = 163 ∨ v = 167 := by decide +kernel
  have path := tab r (Finset.mem_Ico.mpr ⟨lo,by omega⟩) hr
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
