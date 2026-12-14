import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Tactic

/- The cutoff 39 leaves only 31 and 37 as the next prime v. We handle
all positive exponents at 29 and v at once. An Euler estimate makes
the following prime u smaller than 200. With B = 3²·5·29·v, three
ranges of the cofactor k use divisors of B, B·u, or B·u·t to correct
the residue before scaling by k. For the two larger ranges, a second
division yields two subset sums with all weights below k. A singleton
among the four largest primes and the exact 5 force the excess to be
6 modulo 12. See Fang, arXiv:2207.12906 for the computational bound. -/

namespace OMA.OddWeirdSeven2931
open Finset

/-- All sums in the interval from 119 to `n - 119` occur in `A`. -/
def Covers (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, 119 ≤ z → z + 119 ≤ n → ∃ T ⊆ A, ∑ x ∈ T, x = z

theorem Covers.mono {A B : Finset ℕ} {n : ℕ} (h : Covers A n) (ab : A ⊆ B) : Covers B n := by
  intro z lo hi
  obtain ⟨T, ht, e⟩ := h z lo hi
  exact ⟨T, ht.trans ab, e⟩

theorem Covers.adjoin {A : Finset ℕ} {n d : ℕ} (h : Covers A n) (hd : d ∉ A)
    (gap : d + 237 ≤ n) : Covers (insert d A) (n + d) := by
  intro z lo hi
  by_cases hz : z + 119 ≤ n
  · exact h.mono (subset_insert d A) z lo hz
  obtain ⟨T, ht, e⟩ := h (z-d) (by omega) (by omega)
  exact ⟨insert d T, insert_subset_insert d ht, by
    rw [sum_insert (fun hmem => hd (ht hmem)), e]; omega⟩

/-- Build an interval with a scaled copy of a second interval. The small
    unscaled summands fill in the gaps between consecutive multiples. -/
theorem Covers.scale {A B : Finset ℕ} {n m p : ℕ} (ha : Covers A n) (hb : Covers B m)
    (hm : 238 ≤ m) (hp : 0 < p) (hw : 119 * p + 238 ≤ n)
    (dis : Disjoint A (B.image (· * p))) :
    Covers (A ∪ B.image (· * p)) (n + (m-119) * p) := by
  intro z lo hi
  by_cases hz : z + 119 ≤ n
  · exact ha.mono subset_union_left z lo hz
  let y := min ((z-119)/p) (m-119)
  have yl : 119 ≤ y := le_min ((Nat.le_div_iff_mul_le hp).mpr (by omega)) (by omega)
  have yu : y ≤ m - 119 := min_le_right _ _
  have ylo : y * p ≤ z - 119 := (Nat.le_div_iff_mul_le hp).mp (min_le_left _ _)
  have yhi : z - y * p + 119 ≤ n := by
    unfold y
    rcases le_total ((z-119)/p) (m-119) with h | h
    · rw [min_eq_left h]
      have := Nat.lt_div_mul_add (a := z-119) hp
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

private def choices : List ℕ → ℕ
  | [] => 1
  | d :: L => let bits := choices L; bits ||| (bits <<< d)

private def possible (L : List ℕ) (z : ℕ) := (choices L).testBit z

private theorem possible_sound {L : List ℕ} (hn : L.Nodup) {z : ℕ} (h : possible L z = true) :
    ∃ T ⊆ L.toFinset, ∑ x ∈ T, x = z := by
  induction L generalizing z with
  | nil =>
    simp only [possible, choices, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact ⟨∅, empty_subset _, by simp [h]⟩
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp hn
    simp only [possible, choices, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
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
  | n, d :: L => decide (d + 237 ≤ n) && growth (n+d) L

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

private def base (v : ℕ) := 3^2 * 5 * 29 * v

private def seed (v : ℕ) : List ℕ := [1,3,5,9,15,29,v,45,87,3*v,145]
private def more (v : ℕ) : List ℕ :=
  [5*v,261,9*v,435,15*v,29*v,1305,45*v,87*v,145*v,261*v,435*v]

private theorem seed_cover {v : ℕ} (hv : v = 31 ∨ v = 37) : Covers (seed v).toFinset 463 := by
  have cert : (List.range 226).all (fun i => possible (seed v) (i+119)) = true := by
    rcases hv with rfl | rfl <;> decide +kernel
  intro z hz hz'
  apply possible_sound (by rcases hv with rfl | rfl <;> decide : (seed v).Nodup)
  have := List.all_eq_true.mp cert (z-119) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel hz] using this

private theorem checked {v : ℕ} (hv : v = 31 ∨ v = 37) :
    (seed v ++ more v).Nodup ∧ (∀ x ∈ seed v ++ more v, x ∣ base v ∧ x < base v) := by
  rcases hv with rfl | rfl <;> decide +kernel

private theorem first {v : ℕ} (hv : v = 31 ∨ v = 37) :
    Covers (base v).properDivisors (34000+119) := by
  obtain ⟨_,hm,dis⟩ := List.nodup_append.mp (checked hv).1
  have hd : ∀ d ∈ more v, d ∉ (seed v).toFinset := fun d hd hs =>
    dis d (List.mem_toFinset.mp hs) d hd rfl
  have cov := extend_list (seed_cover hv) hm hd (by rcases hv with rfl|rfl <;> decide)
  intro z lo hi
  refine (cov.mono ?_) z lo (hi.trans (by rcases hv with rfl|rfl <;> decide))
  intro d hd
  rw [← List.toFinset_append] at hd
  exact Nat.mem_properDivisors.mpr ((checked hv).2 d (List.mem_toFinset.mp hd))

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

private theorem multiply_cover {a n p : ℕ} (h : Covers a.properDivisors (n+119))
    (hp : p.Prime) (hc : a.Coprime p) (hn : 119*p+119 ≤ n) :
    Covers (a*p).properDivisors (n*p+119) := by
  have hd : ∀ d ∈ a.properDivisors, d ∣ a := fun _ h => (Nat.mem_properDivisors.mp h).1
  have cov := h.scale h (by omega) hp.pos (by omega) (scaled_disjoint hd hp hc)
  rw [Nat.add_sub_cancel] at cov
  intro z lo hi
  refine (cov.mono ?_) z lo (by omega)
  intro d h'
  refine Nat.mem_properDivisors.mpr ⟨extend_scaled hd (dvd_refl _) d h', ?_⟩
  rcases mem_union.mp h' with h' | h'
  · exact (Nat.mem_properDivisors.mp h').2.trans_le (Nat.le_mul_of_pos_right _ hp.pos)
  obtain ⟨b,hb,rfl⟩ := mem_image.mp h'
  exact Nat.mul_lt_mul_of_pos_right (Nat.mem_properDivisors.mp hb).2 hp.pos

private theorem coprime_B {v p : ℕ} (hv : v = 31 ∨ v = 37) (hp : p.Prime) (vp : v < p) :
    (base v).Coprime p := by
  unfold base
  simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (by decide : 0 < 2)]
  repeat' apply And.intro
  all_goals exact (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by first | decide | omega) d; omega)).symm

private theorem step {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (cm : m.Coprime q) : (m*p).Coprime q := by
  refine cm.mul_left (hp.coprime_iff_not_dvd.mpr ?_)
  exact fun h => (ne_of_lt pq) ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

private theorem initial {v u : ℕ} (hv : v = 31 ∨ v = 37) (vu : v < u)
    (hu : u.Prime) (ul : 37 ≤ u) (uu : u < 200) :
    Covers ((base v)*u).properDivisors (1200000+119) := by
  have cov := multiply_cover (first hv) hu (coprime_B hv hu vu) (by omega)
  intro z lo hi
  exact cov z lo (by omega)

private theorem triple {v u t s : ℕ} (hv : v = 31 ∨ v = 37) (vu : v < u)
    (hu : u.Prime) (ul : 37 ≤ u) (uu : u < 200) (ut : u+2 ≤ t)
    (ht : t.Prime) (tl : 41 ≤ t) (tu : t < 10000) (hs : s.Prime) (ts : t+2 ≤ s) (su : s < 10000) :
    Covers ((base v)*u*t*s).properDivisors (500000119+119) := by
  have init := multiply_cover (initial hv vu hu ul uu) ht (step hu ht (by omega) (coprime_B hv ht (by omega))) (by omega)
  have cs := step ht hs (by omega) (step hu hs (by omega) (coprime_B hv hs (by omega)))
  have a := multiply_cover init hs cs (by omega)
  have large := Nat.mul_le_mul (Nat.mul_le_mul_left 1200000 tl) (show 43 ≤ s by omega)
  intro z lo hi
  exact a z lo (by omega)

private theorem blocks {v u t s r p q : ℕ} (hv : v = 31 ∨ v = 37) (vu : v < u)
    (hu : u.Prime) (ul : 37 ≤ u) (uu : u < 200) (ut : u+2 ≤ t)
    (ht : t.Prime) (tl : 41 ≤ t) (tu : t < 10000)
    (hs : s.Prime) (ts : t+2 ≤ s) (su : s < 10000) (hr : r.Prime) (sr : s+2 ≤ r) (ru : r < 1000000)
    (hp : p.Prime) (hq : q.Prime) (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qu : q ≤ 179169213) :
    Covers ((base v)*u*t*s*r*p*q).properDivisors (2*((base v)*u*t*s*r*p)+119) := by
  have cr := step hs hr (by omega) (step ht hr (by omega) (step hu hr (by omega) (coprime_B hv hr (by omega))))
  have cp := step hr hp (by omega) (step hs hp (by omega)
    (step ht hp (by omega) (step hu hp (by omega) (coprime_B hv hp (by omega)))))
  have cq := step hp hq (by omega) (step hr hq (by omega)
    (step hs hq (by omega) (step ht hq (by omega) (step hu hq (by omega) (coprime_B hv hq (by omega))))))
  have cu := multiply_cover (first hv) hu (coprime_B hv hu vu) (by omega)
  have ct := multiply_cover cu ht (step hu ht (by omega) (coprime_B hv ht (by omega))) (by omega)
  have cs := step ht hs (by omega) (step hu hs (by omega) (coprime_B hv hs (by omega)))
  have utlow := Nat.mul_le_mul (Nat.mul_le_mul_left 34000 ul) tl
  have st := multiply_cover ct hs cs (by omega)
  have stlow := Nat.mul_le_mul utlow (show 43 ≤ s by omega)
  have a := multiply_cover st hr cr (by omega)
  have hr₁ := Nat.mul_le_mul stlow (show 45 ≤ r by omega)
  have hr₂ := hr₁.trans (Nat.le_mul_of_pos_right _ hp.pos)
  have c := multiply_cover a hp cp (by omega)
  have d := multiply_cover c hq cq (by omega)
  have bl : (base v) ≤ 48285 := by unfold base; omega
  have hi := Nat.mul_le_mul_left (u*t*s*r*p) (by omega : 2*(base v) ≤ 34000*q)
  intro z lo h
  refine d z lo (h.trans ?_)
  apply Nat.add_le_add_right
  convert hi using 1 <;> ring

private def wide : ℕ → List ℕ → Bool
  | _, [] => true
  | n, d :: L => decide (d + 237 ≤ n) && wide (n+d) L

private theorem stop_before {A : Finset ℕ} {L : List ℕ} {k n : ℕ}
    (h : Covers A n) (low : ∀ d ∈ A, d < k) (hl : L.Nodup)
    (hd : ∀ d ∈ L, d ∉ A) (hw : wide n L) (hk : k + 237 ≤ n + L.sum) :
    ∃ F ⊆ A ∪ L.toFinset, (∀ d ∈ F, d < k) ∧ Covers F (k+237) := by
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

private theorem large_residue {v k z : ℕ} (hv : v=31 ∨ v=37) (ku : k ≤ 34000)
    (kl : 145 < k) (zl : 119 ≤ z) (zu : z < 119+k) :
    ∃ T ⊆ (base v).divisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ w ∈ T, w = z := by
  obtain ⟨_,hm,dis⟩ := List.nodup_append.mp (checked hv).1
  have hd : ∀ d ∈ (more v), d ∉ (seed v).toFinset := fun d hd hs =>
    dis d (List.mem_toFinset.mp hs) d hd rfl
  have low : ∀ x ∈ (seed v).toFinset, x < k := fun x hx =>
    lt_of_le_of_lt ((show ∀ x ∈ (seed v).toFinset, x ≤ 145 by rcases hv with rfl|rfl <;> decide) x hx) kl
  obtain ⟨F,hF,km,cov⟩ := stop_before (seed_cover hv) low hm hd (by rcases hv with rfl|rfl <;> decide)
    ((Nat.add_le_add_right ku 237).trans (by rcases hv with rfl|rfl <;> decide))
  obtain ⟨T,hT,e⟩ := cov z zl (by omega)
  rw [← List.toFinset_append] at hF
  have dv : ∀ d ∈ T, d ∣ (base v) := fun d h => ((checked hv).2 d (List.mem_toFinset.mp (hF (hT h)))).1
  refine ⟨T,fun d h => Nat.mem_divisors.mpr ⟨dv d h,by rcases hv with rfl|rfl <;> decide⟩,?_,e⟩
  intro d h div
  exact (km d (hT h)).not_ge (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (dv d h) (by rcases hv with rfl|rfl <;> decide)) div)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
private theorem short_residues {v : ℕ} (hv : v=31 ∨ v=37) : ∀ k ∈ Ico 1 146, ∀ z ∈ range k, ∃ m ∈ range 4,
    possible ((seed v).filter (fun d => decide (¬k ∣ d))) (z + m*k) = true := by
  rcases hv with rfl|rfl <;> decide +kernel

private theorem scaled_residue {A N k z u : ℕ}
    (first : Covers A.properDivisors (N+119)) (bp : 0 < A) (bu : A ≤ 2*N)
    (hu : u.Prime) (hc : A.Coprime u) (gap : 119*u+119 ≤ N)
    (ku : k ≤ N*u) (low : N < k) (zl : 119 ≤ z) (zu : z < 119+k) :
    ∃ T ⊆ (A*u).divisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ w ∈ T, w = z := by
  have up := hu.pos
  have sub : A.divisors ⊆ (A*u).divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨((Nat.mem_divisors.mp hd).1).trans (dvd_mul_right ..), by positivity⟩
  have proper : ∀ x ∈ A.properDivisors, x ∣ A := fun _ h => (Nat.mem_properDivisors.mp h).1
  have low_d : ∀ d ∈ A.properDivisors, ¬ k ∣ d := by
    intro d hd dv
    have dp := Nat.pos_of_dvd_of_pos (proper _ hd) bp
    have dl := Nat.le_of_dvd dp dv
    have lt := (Nat.mem_properDivisors.mp hd).2
    obtain ⟨q,hq⟩ := proper d hd
    have two : 2 ≤ q := by
      by_contra! h
      have : d*q ≤ d*1 := Nat.mul_le_mul_left d (by omega)
      omega
    have := Nat.mul_le_mul_left d two
    omega
  have subset : A.properDivisors ⊆ (A*u).divisors := fun d hd => sub (Nat.mem_divisors.mpr ⟨proper d hd, bp.ne'⟩)
  by_cases small : z ≤ N
  · obtain ⟨T,hT,e⟩ := first z zl (by omega)
    exact ⟨T,hT.trans subset,fun d hd => low_d _ (hT hd),e⟩
  let b := (z-119)/u
  have b0 : 119 ≤ b := (Nat.le_div_iff_mul_le up).mpr (by omega)
  have bh : b*u ≤ z-119 := Nat.div_mul_le_self _ _
  have h : z-119 < b*u+u := Nat.lt_div_mul_add (a := z-119) up
  have bu' : b ≤ N := Nat.le_of_mul_le_mul_right (bh.trans ((by omega : z-119 ≤ k).trans ku)) up
  obtain ⟨T,hT,eT⟩ := first (z-b*u) (by omega) (by omega)
  obtain ⟨U,hU,eU⟩ := first b b0 (by omega)
  have dis := (scaled_disjoint (M:=A) proper hu (hc)).mono hT (image_mono _ hU)
  refine ⟨T ∪ U.image (· * u),?_,?_,?_⟩
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨extend_scaled proper (dvd_refl _) d ((union_subset_union hT (image_mono _ hU)) hd),by positivity⟩
  · intro d hd dv
    rcases mem_union.mp hd with h | h
    · exact low_d d (hT h) dv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    have ap := Nat.pos_of_dvd_of_pos (proper a (hU ha)) bp
    have da : a ≤ b := eU ▸ single_le_sum (f:=fun x => x) (fun _ _ => Nat.zero_le _) ha
    have := Nat.mul_le_mul_right u da
    have := Nat.le_of_dvd (Nat.mul_pos ap up) dv
    omega
  · rw [sum_union dis, sum_image, eT]
    · rw [← sum_mul, eU]; omega
    · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right up e

private theorem combined {v u t k z : ℕ} (hv : v=31 ∨ v=37) (hu : u.Prime)
    (vu : v < u) (ul : 37 ≤ u) (uu : u < 200) (ht : t.Prime) (ut : u+2 ≤ t)
    (tu : t < 10000) (ku : k ≤ 3656514) (kl : 145 < k) (zl : 119 ≤ z) (zu : z < 119+k) :
    ∃ T ⊆ (base v*u*t).divisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ w ∈ T, w = z := by
  have bp : 0 < base v := by unfold base; omega
  have up := hu.pos
  have tp := ht.pos
  have bu : base v ≤ 2*34000 := by unfold base; omega
  have hc := coprime_B hv hu vu
  have sub : (base v*u).divisors ⊆ (base v*u*t).divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨((Nat.mem_divisors.mp hd).1).trans (dvd_mul_right ..), by positivity⟩
  by_cases low : k ≤ 34000
  · obtain ⟨T,hT,nd,e⟩ := large_residue hv low kl zl zu
    refine ⟨T,?_,nd,e⟩
    intro d hd
    exact sub (Nat.mem_divisors.mpr ⟨((Nat.mem_divisors.mp (hT hd)).1).trans (dvd_mul_right ..), by positivity⟩)
  by_cases mid : k ≤ 34000*u
  · obtain ⟨T,hT,nd,e⟩ := scaled_residue (first hv) bp bu hu hc (by omega) mid (by omega) zl zu
    exact ⟨T,hT.trans sub,nd,e⟩
  have cu := multiply_cover (first hv) hu hc (by omega)
  have ct := step hu ht (by omega) (coprime_B hv ht (by omega))
  have big := Nat.mul_le_mul (Nat.mul_le_mul_left 34000 ul) (by omega : 37 ≤ t)
  apply scaled_residue cu (Nat.mul_pos bp up) _ ht ct (by omega) (by omega) (by omega) zl zu
  simpa only [mul_assoc] using Nat.mul_le_mul_right u bu

private theorem shift {v u t k z : ℕ} (hv : v=31 ∨ v=37) (hu : u.Prime)
    (vu : v < u) (ul : 37 ≤ u) (uu : u < 200) (ht : t.Prime) (ut : u+2 ≤ t) (tu : t < 10000) (kp : 0 < k)
    (ku : k ≤ 3656514) (hz : 500000000 < z) :
    ∃ j, 119 ≤ j ∧ j*k ≤ z ∧ ∃ T ⊆ (((base v))*u*t).divisors, (∀ d ∈ T, ¬ k ∣ d) ∧
      ∑ w ∈ T, w = z - j*k := by
  by_cases big : 145 < k
  · let j := (z-119)/k
    have hj := Nat.div_mul_le_self (z-119) k
    have rlo : 119 ≤ z - j*k := by unfold j; omega
    have rhi : z - j*k < 119+k := by have := Nat.lt_div_mul_add (a := z-119) kp; unfold j; omega
    exact ⟨j,(Nat.le_div_iff_mul_le kp).mpr (by omega), hj.trans (Nat.sub_le ..),
      combined hv hu vu ul uu ht ut tu ku big rlo rhi⟩
  obtain ⟨m,hm,w⟩ := short_residues hv k (mem_Ico.mpr ⟨kp,by omega⟩) (z%k)
    (mem_range.mpr (Nat.mod_lt z kp))
  have ml := mem_range.mp hm
  have hl : 122 ≤ z/k := (Nat.le_div_iff_mul_le kp).mpr (by omega)
  have d := Nat.mod_add_div z k
  rw [mul_comm k] at d
  have mlt : m ≤ z/k := by omega
  have tm : (z/k-m)*k = z/k*k-m*k := Nat.sub_mul ..
  have lt := Nat.mul_le_mul_right k mlt
  obtain ⟨T,hsub,et⟩ := possible_sound (List.Nodup.filter _ (by rcases hv with rfl|rfl <;> decide : (seed v).Nodup)) w
  refine ⟨z/k-m,by omega,by omega,T,?_,?_,by omega⟩
  · intro d hd
    have div := (by rcases hv with rfl|rfl <;> decide : ∀ a ∈ (seed v), a ∣ (base v)) d (List.mem_filter.mp (List.mem_toFinset.mp (hsub hd))).1
    exact Nat.mem_divisors.mpr ⟨(div.trans (dvd_mul_right (base v) u)).trans (dvd_mul_right ..),Nat.mul_ne_zero (Nat.mul_ne_zero (by unfold base; omega) hu.ne_zero) ht.ne_zero⟩
  · intro d hd
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp (hsub hd))).2

private theorem lift_blocks {v k u t s r p q : ℕ} (hv : v = 31 ∨ v = 37) (vu : v < u)
    (hu : u.Prime) (ul : 37 ≤ u) (uu : u < 200) (ut : u+2 ≤ t)
    (ht : t.Prime) (tl : 41 ≤ t) (tu : t < 10000)
    (hs : s.Prime) (ts : t+2 ≤ s) (su : s < 10000)
    (hr : r.Prime) (sr : s+2 ≤ r) (ru : r < 1000000) (kp : 0 < k)
    (ku : k ≤ 3656514) (hp : p.Prime) (hq : q.Prime)
    (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qu : q ≤ 179169213)
    (z : ℕ) (lo : 119 ≤ z) (hi : z ≤ 2*((base v)*u*t*s*r*p)*k) :
    ∃ T ⊆ ((base v)*u*t*s*r*p*q*k).properDivisors, ∑ x ∈ T, x = z := by
  have bu := Nat.mul_pos (Nat.mul_pos (by unfold base; omega : 0 < base v) hu.pos) ht.pos
  have hm : (base v)*u*t ∣ (base v)*u*t*s*r*p*q*k := by
    rw [show (base v)*u*t*s*r*p*q*k = (base v)*u*t*(s*r*p*q*k) by ring]; exact dvd_mul_right ..
  have mlt : (base v)*u*t < (base v)*u*t*s*r*p*q*k :=
    (lt_mul_of_one_lt_right bu hs.one_lt).trans_le
      ((Nat.le_mul_of_pos_right _ hr.pos).trans ((Nat.le_mul_of_pos_right _ hp.pos).trans
      ((Nat.le_mul_of_pos_right _ hq.pos).trans (Nat.le_mul_of_pos_right _ kp))))
  have sub : ((base v)*u*t).divisors ⊆ ((base v)*u*t*s*r*p*q*k).properDivisors := by
    intro d hd
    have hd' := (Nat.mem_divisors.mp hd).1
    exact Nat.mem_properDivisors.mpr ⟨hd'.trans hm, (Nat.le_of_dvd bu hd').trans_lt mlt⟩
  by_cases hsmall : z ≤ 500000000
  · refine ((triple hv vu hu ul uu ut ht tl tu hs ts su).mono ?_) z lo (by omega)
    intro d h
    obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp h
    have dvu : (base v)*u*t*s ∣ (base v)*u*t*s*r*p*q*k := by
      rw [show (base v)*u*t*s*r*p*q*k = (base v)*u*t*s*(r*p*q*k) by ring]; exact dvd_mul_right ..
    exact Nat.mem_properDivisors.mpr ⟨hd.trans dvu, hl.trans_le (Nat.le_of_dvd (lt_trans bu mlt) dvu)⟩
  obtain ⟨j,yli,jz,T,htsub,hnd,et⟩ := shift hv hu vu ul uu ht ut tu kp ku (by omega : 500000000 < z)
  have yhi : j ≤ 2*((base v)*u*t*s*r*p) := Nat.le_of_mul_le_mul_right (jz.trans hi) kp
  obtain ⟨U,hu,eu⟩ := blocks hv vu hu ul uu ut ht tl tu hs ts su hr sr ru hp hq rp pq qu j yli (by omega)
  have dis : Disjoint T (U.image (· * k)) := by
    refine disjoint_left.mpr ?_
    intro d hd hm
    obtain ⟨x, _, rfl⟩ := mem_image.mp hm
    exact hnd _ hd (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * k), union_subset (htsub.trans sub) ?_, ?_⟩
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    obtain ⟨dvd, lt⟩ := Nat.mem_properDivisors.mp (hu hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dvd k, Nat.mul_lt_mul_of_pos_right lt kp⟩
  rw [sum_union dis, sum_image, et]
  · rw [← sum_mul, eu]
    exact Nat.sub_add_cancel jz
  · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right kp e

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | a+1 => geom p a + p^(a+1)

private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem sigma_lt {n d : ℕ} (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (dvd : d ∣ n) (lt : d < n) : ∑ x ∈ d.divisors, x < 2*d := by
  have h := hd d (Nat.mem_properDivisors.mpr ⟨dvd,lt⟩)
  unfold Nat.Deficient at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega

-- Compare the two proper divisors obtained by reducing the last exponent.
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

private theorem geom_le {p c : ℕ} (cp : c ≤ p) (cp0 : 1 ≤ c) (i : ℕ) :
    geom p i * (c-1) ≤ p^i*c := by
  induction i with
  | zero => simp [geom]
  | succ i ih =>
    rw [geom, add_mul]
    have h : geom p i * (c-1) ≤ p^(i+1) := ih.trans (by rw [pow_succ]; exact Nat.mul_le_mul_left _ cp)
    calc
      _ ≤ p^(i+1)*1 + p^(i+1)*(c-1) := Nat.add_le_add_right (by simpa using h) _
      _ = p^(i+1)*c := by rw [← mul_add, show 1+(c-1)=c by omega]

private theorem mul_bound {x n d m y a b c : ℕ} (h : x*d ≤ n*m) (r : y*b ≤ a*c) :
    x*y*(d*b) ≤ n*a*(m*c) := by
  rw [mul_mul_mul_comm x, mul_mul_mul_comm n]
  exact Nat.mul_le_mul h r

private def core (v d e f b u t : ℕ) :=
  3^2 * 5 * 29^(d+1) * v^(e+1) * u^(f+1) * t^(b+1)

private theorem core_pos (v d e f b u t : ℕ) (v0 : 0 < v) (u0 : 0 < u) (t0 : 0 < t) : 0 < core v d e f b u t := by
  unfold core; positivity

private theorem core_coprime {v u t r : ℕ} (hv : v=31 ∨ v=37) (vu : v < u) (hr : r.Prime) (ut : u+2 ≤ t) (tr : t < r) (d e f b : ℕ) :
    (core v d e f b u t).Coprime r := by
  unfold core
  simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _)]
  repeat' apply And.intro
  all_goals exact (hr.coprime_iff_not_dvd.mpr (fun h => by
    have := Nat.le_of_dvd (by first | decide | omega) h; omega)).symm

private theorem core_sigma {v d e f b u t : ℕ} (hv : v=31 ∨ v=37) (vu : v < u)
    (hu : u.Prime) (ht : t.Prime) (ut : u+2 ≤ t) :
    ∑ x ∈ (core v d e f b u t).divisors, x =
      78*geom 29 (d+1)*geom v (e+1)*geom u (f+1)*geom t (b+1) := by
  unfold core
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime
    (3^2*5*29^(d+1)*v^(e+1)*u^(f+1)) (t^(b+1)) from by
      simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
        Nat.coprime_pow_right_iff (Nat.succ_pos _)]
      repeat' apply And.intro
      all_goals exact (ht.coprime_iff_not_dvd.mpr (fun d => by
        have := Nat.le_of_dvd (by first | decide | omega) d; omega)).symm)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime
    (3^2*5*29^(d+1)*v^(e+1)) (u^(f+1)) from by
      simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
        Nat.coprime_pow_right_iff (Nat.succ_pos _)]
      repeat' apply And.intro
      all_goals exact (hu.coprime_iff_not_dvd.mpr (fun d => by
        have := Nat.le_of_dvd (by first | decide | omega) d; omega)).symm)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime
    (3^2*5*29^(d+1)) (v^(e+1)) from by
      simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _), Nat.coprime_pow_right_iff (Nat.succ_pos _)]
      rcases hv with rfl | rfl <;> decide)]
  rw [Nat.Coprime.sum_divisors_mul ((by decide : Nat.Coprime (3^2*5) 29).pow_right _)]
  have vp : v.Prime := by rcases hv with rfl | rfl <;> decide
  rw [geom_eq (by decide : Nat.Prime 29), geom_eq vp, geom_eq hu, geom_eq ht,
    show (∑ x ∈ (3^2*5 : ℕ).divisors, x) = 78 by decide +kernel]

private theorem six {v d e f b u t : ℕ} (hv : v=31 ∨ v=37) (vu : v < u)
    (hu : u.Prime) (ht : t.Prime) (ut : u+2 ≤ t) :
    6 ∣ ∑ x ∈ (core v d e f b u t).divisors, x := by
  rw [core_sigma hv vu hu ht ut]
  iterate 4 apply dvd_mul_of_dvd_left
  decide

private theorem even_geom {r : ℕ} (hr : r.Prime) (rl : 41 ≤ r) : 2 ∣ geom r (0+1) := by
  obtain ⟨s,es⟩ := hr.odd_of_ne_two (by omega)
  change 2 ∣ 1 + r^1
  rw [pow_one]
  omega

private theorem some_zero {s r p q c h i j : ℕ} (sp : 1 ≤ s) (rp : 1 ≤ r) (pp : 1 ≤ p) (qp : 1 ≤ q)
    (hi : s^c*r^h*p^i*q^j ≤ 3656514) (lo : 3656514 < s*r*p*q) : c = 0 ∨ h = 0 ∨ i = 0 ∨ j = 0 := by
  by_contra! hx
  have hl := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.pow_le_pow_right sp (by omega : 1 ≤ c)) (Nat.pow_le_pow_right rp (by omega : 1 ≤ h)))
    (Nat.pow_le_pow_right pp (by omega : 1 ≤ i))) (Nat.pow_le_pow_right qp (by omega : 1 ≤ j))
  simp only [pow_one] at hl
  exact lo.not_ge (hl.trans hi)

private theorem coprime_step {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (cm : m.Coprime q) (i : ℕ) : (m*p^i).Coprime q := by
  refine cm.mul_left (Nat.Coprime.pow_left i (hp.coprime_iff_not_dvd.mpr ?_))
  exact fun h => (ne_of_lt pq) ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

private theorem bounds {v u t s r p q k : ℕ} (hv : v=31 ∨ v=37) (ul : 37 ≤ u) (tl : 41 ≤ t)
    (ts : t+2 ≤ s) (sr : s+2 ≤ r) (rp : r+2 ≤ p) (pq : p+2 ≤ q)
    (kp : 0 < k) (small : (base v)*u*t*s*r*p*q*k < 10^21) :
    k ≤ 3656514 ∧ q ≤ 179169213 ∧ t < 10000 ∧ s < 10000 ∧ r < 1000000 := by
  have sl : 43 ≤ s := (Nat.add_le_add_right tl 2).trans ts
  have rl : 45 ≤ r := (Nat.add_le_add_right sl 2).trans sr
  have pl : 47 ≤ p := (Nat.add_le_add_right rl 2).trans rp
  have ql : 49 ≤ q := (Nat.add_le_add_right pl 2).trans pq
  have ts' := (Nat.le_add_right t 2).trans ts
  have sr' := (Nat.le_add_right s 2).trans sr
  have rp' := (Nat.le_add_right r 2).trans rp
  have pq' := (Nat.le_add_right p 2).trans pq
  have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (base v) ul)
    tl) sl) rl) pl
  have baseSmall := (Nat.le_mul_of_pos_right _ kp).trans_lt small
  have ku : k ≤ 3656514 := by
    by_contra! hk
    exact small.not_ge (le_trans (by rcases hv with rfl | rfl <;> decide : 10^21 ≤ (base v)*37*41*43*45*47*49*3656515)
      (Nat.mul_le_mul (Nat.mul_le_mul low ql) hk))
  have qu : q ≤ 179169213 := by
    by_contra! hq
    exact baseSmall.not_ge (le_trans (by rcases hv with rfl | rfl <;> decide : 10^21 ≤ (base v)*37*41*43*45*47*179169214)
      (Nat.mul_le_mul low hq))
  have tu : t < 10000 := by
    by_contra! ht
    have hs := ht.trans ts'
    have hr := hs.trans sr'
    have hp := hr.trans rp'
    have bad := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (base v) ul) ht) hs) hr) hp) (hp.trans pq')
    exact baseSmall.not_ge (le_trans (by rcases hv with rfl | rfl <;> decide : 10^21 ≤ (base v)*37*10000*10000*10000*10000*10000) bad)
  have su : s < 10000 := by
    by_contra! hs
    have hr := hs.trans sr'
    have hp := hr.trans rp'
    have bad := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (base v) ul) tl) hs) hr) hp) (hp.trans pq')
    exact baseSmall.not_ge (le_trans (by rcases hv with rfl | rfl <;> decide : 10^21 ≤ (base v)*37*41*10000*10000*10000*10000) bad)
  have ru : r < 1000000 := by
    by_contra! hr
    have hp := hr.trans rp'
    have bad := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (base v) ul) tl) sl) hr) hp) (hp.trans pq')
    exact baseSmall.not_ge (le_trans (by rcases hv with rfl | rfl <;> decide : 10^21 ≤ (base v)*37*41*43*1000000*1000000*1000000) bad)
  exact ⟨ku,qu,tu,su,ru⟩

private theorem tiny {v z : ℕ} (hv : v=31 ∨ v=37) (h : z < 119) (hm : z % 12 = 6) :
    ∃ T ⊆ (base v).properDivisors, ∑ x ∈ T, x = z := by
  have cert : ∀ z ∈ range 119, z % 12 = 6 → possible (seed v) z = true := by rcases hv with rfl | rfl <;> decide +kernel
  obtain ⟨T,hT,e⟩ := possible_sound (by rcases hv with rfl | rfl <;> decide : (seed v).Nodup) (cert z (mem_range.mpr h) hm)
  refine ⟨T,fun d hd => Nat.mem_properDivisors.mpr ?_,e⟩
  exact (checked hv).2 d (List.mem_append_left _ (List.mem_toFinset.mp (hT hd)))

set_option maxHeartbeats 2000000 in
private theorem not_weird {v d e f b u t c s r p q h i j : ℕ}
    (hv : v=31 ∨ v=37) (vu : v < u) (tl : 41 ≤ t)
    (hu : u.Prime) (ul : 37 ≤ u) (ht : t.Prime) (ut : u+2 ≤ t) (hs₀ : s.Prime) (ts : t+2 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (hq : q.Prime) (rp : r+2 ≤ p) (pq : p+2 ≤ q)
    (hs : core v d e f b u t*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1) < 10^21)
    (hw : (core v d e f b u t*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)).Weird)
    (hd : ∀ x ∈ (core v d e f b u t*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)).properDivisors, x.Deficient) : False := by
  let A := 29^d*v^e*u^f
  let C := s^c*r^h*p^i*q^j
  let D := t^b
  let k := A*C*D
  let n := core v d e f b u t*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)
  have nk : n = (base v)*u*t*s*r*p*q*k := by unfold n core base k A C D; ring
  have v0 : 0 < v := by omega
  have u0 := hu.pos
  have t0 := ht.pos
  have s0 := hs₀.pos
  have r0 := hr.pos
  have p0 := hp.pos
  have q0 := hq.pos
  have ap : 0 < A := by unfold A; positivity
  have cp : 0 < C := by unfold C; positivity
  have dp : 0 < D := by unfold D; positivity
  have kp := Nat.mul_pos (Nat.mul_pos ap cp) dp
  have small : (base v)*u*t*s*r*p*q*k < 10^21 := nk ▸ (show n < 10^21 from hs)
  have rl : 45 ≤ r := by omega
  obtain ⟨ku,qu,tu,su,ru⟩ := bounds hv ul tl ts sr rp pq kp small
  have cu : C ≤ 3656514 := (Nat.le_mul_of_pos_left C ap).trans
    ((Nat.le_mul_of_pos_right _ dp).trans ku)
  have cc := some_zero s0 r0 p0 q0 cu ((by decide : 3656514 < 43*45*47*49).trans_le
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) rl) (by omega)) (by omega)))
  have cs := core_coprime hv vu hs₀ ut (by omega) d e f b
  have cr := coprime_step hs₀ hr (by omega) (core_coprime hv vu hr ut (by omega) d e f b) (c+1)
  have pc := coprime_step hr hp (by omega)
    (coprime_step hs₀ hp (by omega) (core_coprime hv vu hp ut (by omega) d e f b) (c+1)) (h+1)
  have qc := coprime_step hp hq (by omega) (coprime_step hr hq (by omega)
    (coprime_step hs₀ hq (by omega) (core_coprime hv vu hq ut (by omega) d e f b) (c+1)) (h+1)) (i+1)
  have uu : u < 200 := by
    by_contra! ge
    have a := mul_bound (by decide : 78*45 ≤ 3^2*5*78)
      (geom_le (by decide : 29 ≤ 29) (by decide) (d+1))
    have l1 := mul_bound a (geom_le (by omega : 31 ≤ v) (by decide) (e+1))
    have l2 := mul_bound l1 (geom_le ge (by decide) (f+1))
    have l3 := mul_bound l2 (geom_le (by omega : 200 ≤ t) (by decide) (b+1))
    have l4 := mul_bound l3 (geom_le (by omega : 200 ≤ s) (by decide) (c+1))
    have l5 := mul_bound l4 (geom_le (by omega : 200 ≤ r) (by decide) (h+1))
    have l6 := mul_bound l5 (geom_le (by omega : 200 ≤ p) (by decide) (i+1))
    have l7 := mul_bound l6 (geom_le (by omega : 200 ≤ q) (by decide) (j+1))
    have lim : (∑ x ∈ n.divisors, x) * (45*28*30*199*199*199*199*199*199) ≤
        n * (78*29*31*200*200*200*200*200*200) := by
      unfold n
      rw [(qc.pow_right (j+1)).sum_divisors_mul, (pc.pow_right (i+1)).sum_divisors_mul,
        (cr.pow_right (h+1)).sum_divisors_mul, (cs.pow_right (c+1)).sum_divisors_mul,
        geom_eq hr, geom_eq hp, geom_eq hq, geom_eq hs₀, core_sigma hv vu hu ht ut]
      exact l7
    have ab : 2*n < ∑ x ∈ n.divisors, x := by
      rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      have : n < ∑ x ∈ n.properDivisors, x := hw.1
      omega
    omega
  have div12 : 12 ∣ ∑ x ∈ n.divisors, x := by
    unfold n
    rw [(qc.pow_right (j+1)).sum_divisors_mul, (pc.pow_right (i+1)).sum_divisors_mul,
      (cr.pow_right (h+1)).sum_divisors_mul, geom_eq hr, geom_eq hp, geom_eq hq,
      mul_assoc, mul_assoc, ← mul_assoc (geom r (h+1))]
    rw [show 12 = 6*2 by decide]
    rw [(cs.pow_right (c+1)).sum_divisors_mul]
    rw [geom_eq hs₀, mul_assoc]
    refine mul_dvd_mul (six hv vu hu ht ut) ?_
    rcases cc with rfl | tail
    · exact dvd_mul_of_dvd_left (even_geom hs₀ (by omega)) _
    apply dvd_mul_of_dvd_right
    rcases tail with rfl|rfl|rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (even_geom hr (by omega)) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (even_geom hp (by omega)) _) _
    · exact dvd_mul_of_dvd_right (even_geom hq (by omega)) _
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  have excess : ∑ x ∈ n.divisors, x = 2*n+(z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change ∑ x ∈ n.properDivisors, x = n+z+1 at hz
    omega
  have high : z+1 ≤ 2*((base v)*u*t*s*r*p)*k := by
    have maxex := upper (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (core_pos v d e f b u t (by omega) u0 t0) (pow_pos s0 _))
      (pow_pos r0 _)) (pow_pos p0 _)) hq qc hd excess
    unfold k A C D base
    convert maxex using 1
    unfold core; ring
  obtain ⟨T,hT,eT⟩ : ∃ T ⊆ ((base v)*u*t*s*r*p*q*k).properDivisors, ∑ w ∈ T, w = z+1 := by
    by_cases hl : 119 ≤ z+1
    · exact lift_blocks hv vu hu ul uu ut ht tl tu hs₀ ts su hr sr ru kp ku hp hq rp pq qu _ hl high
    have odd : Odd n := by
      have vo : Odd v := by rcases hv with rfl|rfl <;> decide
      have huo := hu.odd_of_ne_two (by omega)
      have hto := ht.odd_of_ne_two (by omega)
      have hso := hs₀.odd_of_ne_two (by omega)
      have hro := hr.odd_of_ne_two (by omega)
      have op := hp.odd_of_ne_two (by omega)
      have oq := hq.odd_of_ne_two (by omega)
      unfold n core
      repeat' first | apply Odd.mul | apply Odd.pow
      all_goals first | assumption | decide
    have three : 3 ∣ n := by
      rw [nk]
      exact dvd_trans (by rcases hv with rfl | rfl <;> decide : 3 ∣ (base v)) (by simp only [mul_assoc]; exact dvd_mul_right ..)
    have sm : (z+1) % 12 = 6 := by obtain ⟨w,hw⟩ := odd; omega
    have dv : (base v) ∣ (base v)*u*t*s*r*p*q*k := by simp only [mul_assoc]; exact dvd_mul_right ..
    have hn : 0 < (base v)*u*t*s*r*p*q*k := nk ▸ hw.pos
    obtain ⟨T,hT,e⟩ := tiny hv (by omega : z+1 < 119) sm
    refine ⟨T,?_,e⟩
    intro x hx
    obtain ⟨xd,xl⟩ := Nat.mem_properDivisors.mp (hT hx)
    exact Nat.mem_properDivisors.mpr ⟨xd.trans dv,xl.trans_le (Nat.le_of_dvd hn dv)⟩
  rw [← nk] at hT
  apply hw.2
  refine ⟨hw.pos,n.properDivisors \ T, sdiff_subset, ?_⟩
  have hh := sum_sdiff (f := fun x => x) hT
  change ∑ x ∈ n.properDivisors, x = n+z+1 at hz
  change ∑ x ∈ n.properDivisors \ T, x = n
  omega

private def Fits (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private theorem fixed_slot {p t : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,t,true) :: L) xs) :
    ∃ ys, xs = (p,t) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  exact ⟨ys, by rw [show p = q from hf.2.1, show t = i from hf.2.2.2 rfl], hr⟩

private theorem free_slot {p t : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,t,false) :: L) xs) :
    ∃ e ys, xs = (p,e+t) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have hi : t ≤ i := hf.2.2.1
  exact ⟨i-t, ys, by rw [show p = q from hf.2.1, Nat.sub_add_cancel hi], hr⟩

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

end OMA.OddWeirdSeven2931

open OMA.OddWeirdSeven2931

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  change (closes [(3,2,true),(5,1,true),(29,1,false)] 39 7 ∧
    closes [(3,2,true),(5,1,true),(29,2,true),(37,1,false)] 43 6 ∧
    closes [(3,2,true),(5,1,true),(29,2,true),(37,1,false),(41,1,false)] 45 5 ∧
    closes [(3,2,true),(5,1,true),(29,2,true),(37,1,false),(41,1,false),(43,1,false)] 55 4) →
    closes [(3,2,true),(5,1,true),(29,1,false)] 31 7
  rintro ⟨upper,_⟩ xs ys ⟨hx,hy,hlen⟩
  obtain ⟨⟨v,e⟩,ys,rfl,len₃⟩ := List.length_eq_succ_iff.mp hlen
  simp only [after, List.foldr_cons] at hy
  obtain ⟨vl,v2,hv,vo,he,tail⟩ := hy
  by_cases g : 39 ≤ v
  · exact upper xs ((v,e)::ys) ⟨hx,⟨g,v2,hv,vo,he,tail⟩,hlen⟩
  have veq : v = 31 ∨ v = 37 :=
    (by decide : ∀ n ∈ Finset.Ico 31 39, Nat.Prime n → (n = 31 ∨ n = 37)) v
      (Finset.mem_Ico.mpr ⟨vl,by omega⟩) hv
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  obtain ⟨⟨u,f⟩,ys,rfl,len₂⟩ := List.length_eq_succ_iff.mp len₃
  obtain ⟨⟨t,b⟩,ys,rfl,len₁⟩ := List.length_eq_succ_iff.mp len₂
  obtain ⟨⟨s,c⟩,ys,rfl,len₀⟩ := List.length_eq_succ_iff.mp len₁
  obtain ⟨⟨r,h⟩,ys,rfl,len⟩ := List.length_eq_succ_iff.mp len₀
  obtain ⟨⟨p,i⟩,⟨q,j⟩,rfl⟩ := List.length_eq_two.mp len
  simp only [after, List.foldr_cons, List.foldr_nil] at tail
  obtain ⟨ul, _, hu, _, hf, ut, _, ht, _, hb, ts, _, hs₀, _, hc, sr, _, hr, _, hh, rp, _, hp, _, hi, pq, _, hq, _, hj, _⟩ := tail
  obtain ⟨_, rfl, hx₁⟩ := fixed_slot hx
  obtain ⟨_, rfl, hx₂⟩ := fixed_slot hx₁
  obtain ⟨d,_,rfl,hx₃⟩ := free_slot hx₂
  obtain rfl := List.forall₂_nil_left_iff.mp hx₃
  obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  unfold excludes
  intro _
  dsimp only
  intro hs hw hd
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, pow_one, mul_one, ← mul_assoc] at hs hw hd
  have ul' : 37 ≤ u := by
    by_contra! h
    exact (by decide : ∀ n ∈ Finset.Ico 33 37, ¬ Nat.Prime n) u (Finset.mem_Ico.mpr ⟨by omega,h⟩) hu
  have tl : 41 ≤ t := by
    by_contra! h
    exact (by decide : ∀ n ∈ Finset.Ico 39 41, ¬ Nat.Prime n) t (Finset.mem_Ico.mpr ⟨by omega,h⟩) ht
  exact not_weird veq (by omega) tl hu ul' ht ut hs₀ ts hr sr hp hq rp pq (d:=d) (e:=e) (f:=f) (b:=b)
    (c:=c) (h:=h) (i:=i) (j:=j) hs hw hd
