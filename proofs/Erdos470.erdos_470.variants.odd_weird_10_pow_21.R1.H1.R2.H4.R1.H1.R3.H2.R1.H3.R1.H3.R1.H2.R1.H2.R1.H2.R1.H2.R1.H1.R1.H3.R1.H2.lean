import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1
-- Credit: @para1lel
-- H2 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3, 3, false), (7, 1, false), (13, 1, false)] 39 7 (10 ^ 21)

/- For M=3³·7·13 the proper divisors cover [19,2000−19]. Adjoin copies
scaled by each prime and then by the remaining powers. Lower sums outside
this interval reduce to five exceptions. Abundancy and the size restriction
bound the first three primes. Two successive congruences on divisor sums
exclude the exceptions, using the deficiency of each proper prefix. -/

namespace OMA.ThirteenLargeTail
open Finset

/-- All sums in the interval from 19 to `n - 19` occur in `A`. -/
def Covers (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, 19 ≤ z → z + 19 ≤ n → ∃ T ⊆ A, ∑ x ∈ T, x = z

theorem Covers.mono {A B : Finset ℕ} {n : ℕ} (h : Covers A n) (ab : A ⊆ B) : Covers B n := by
  intro z lo hi
  obtain ⟨T, ht, e⟩ := h z lo hi
  exact ⟨T, ht.trans ab, e⟩

theorem Covers.adjoin {A : Finset ℕ} {n d : ℕ} (h : Covers A n) (hd : d ∉ A)
    (gap : d + 37 ≤ n) : Covers (insert d A) (n + d) := by
  intro z lo hi
  by_cases hz : z + 19 ≤ n
  · exact h.mono (subset_insert d A) z lo hz
  obtain ⟨T, ht, e⟩ := h (z-d) (by omega) (by omega)
  exact ⟨insert d T, insert_subset_insert d ht, by
    rw [sum_insert (fun hmem => hd (ht hmem)), e]; omega⟩

/-- Build an interval with a scaled copy of a second interval. The small
    unscaled summands fill in the gaps between consecutive multiples. -/
theorem Covers.scale {A B : Finset ℕ} {n m p : ℕ} (ha : Covers A n) (hb : Covers B m)
    (hm : 38 ≤ m) (hp : 0 < p) (hw : 19 * p + 38 ≤ n)
    (dis : Disjoint A (B.image (· * p))) :
    Covers (A ∪ B.image (· * p)) (n + (m-19) * p) := by
  intro z lo hi
  by_cases hz : z + 19 ≤ n
  · exact ha.mono subset_union_left z lo hz
  let y := min ((z-19)/p) (m-19)
  have yl : 19 ≤ y := le_min ((Nat.le_div_iff_mul_le hp).mpr (by omega)) (by omega)
  have yu : y ≤ m - 19 := min_le_right _ _
  have ylo : y * p ≤ z - 19 := (Nat.le_div_iff_mul_le hp).mp (min_le_left _ _)
  have yhi : z - y * p + 19 ≤ n := by
    unfold y
    rcases le_total ((z-19)/p) (m-19) with h | h
    · rw [min_eq_left h]
      have := Nat.lt_div_mul_add (a := z-19) hp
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

private def growth : ℕ → List ℕ → Bool
  | _, [] => true
  | n, d :: L => decide (d + 37 ≤ n) && growth (n+d) L

private theorem extend_list {L : List ℕ} {A : Finset ℕ} {n k : ℕ} (base : Covers A n)
    (nodup : L.Nodup) (dis : ∀ d ∈ L, d ∉ A) (ok : growth n L = true)
    (small : ∀ d ∈ A, d < k) {z : ℕ} (lo : 19 ≤ z) (hi : z + 19 ≤ n + L.sum)
    (lim : z ≤ k+18) : ∃ T ⊆ A ∪ L.toFinset, (∀ d ∈ T, d < k) ∧ ∑ d ∈ T, d = z := by
  induction L generalizing A n with
  | nil =>
    obtain ⟨T,hT,e⟩ := base z lo (by simpa using hi)
    exact ⟨T,hT.trans subset_union_left,fun d hd => small d (hT hd),e⟩
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp nodup
    simp only [growth, Bool.and_eq_true, decide_eq_true_eq] at ok
    by_cases h : d < k
    · have step := base.adjoin (dis d (by simp)) ok.1
      have hdis : ∀ a ∈ L, a ∉ insert d A := by
        intro a ha ha'
        rcases mem_insert.mp ha' with rfl | h'
        · exact hd ha
        · exact dis a (List.mem_cons_of_mem _ ha) h'
      have hsm : ∀ a ∈ insert d A, a < k := by
        intro a ha
        rcases mem_insert.mp ha with rfl|h'
        · exact h
        exact small a h'
      simpa using ih step hn hdis ok.2 hsm (by simpa [add_assoc] using hi)
    obtain ⟨T,hT,e⟩ := base z lo (by omega)
    exact ⟨T,hT.trans subset_union_left,fun d hd => small d (hT hd),e⟩

private abbrev M : ℕ := 27*7*13
private def first : List ℕ := [41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131]
private def second : List ℕ := [43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211]
private def third : List ℕ := [47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743]
private def holes : List ℕ := [2,5,6,15,18]
private def seed : List ℕ := [1,3,7,9,13,21,27,39]

private theorem seed_cover : Covers seed.toFinset 120 := by
  have cert : ∀ i ∈ List.range 121, 19 ≤ i → i+19 ≤ 120 → (mask seed).testBit i = true := by
    decide +kernel
  exact fun z lo hi => witness (by decide) (cert z (List.mem_range.mpr (by omega)) lo hi)

private def rest : List ℕ := [63,91,117,189,273,351,819]

private def offset (k : ℕ) := if k ≤ 39 then 19+5*k else 19

private theorem shifted {k w : ℕ} (kl : 18 < k) (ku : k ≤ 39) (lo : offset k ≤ w)
    (hi : w < offset k+k) :
    ∃ T ⊆ M.properDivisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ d ∈ T, d = w := by
  let L := fun b : ℕ => [1,3,7,9,13,21,27,39,63,91,117,189,273].filter (fun d => decide (¬ b ∣ d))
  have tab : ∀ b ∈ List.range 40, 18 < b → (L b).Nodup ∧
      (∀ x ∈ L b, x ∣ M ∧ x < M ∧ ¬ b ∣ x) ∧
      (mask (L b) >>> offset b) % 2^b = 2^b - 1 := by decide +kernel
  obtain ⟨hn,ds,bits⟩ := tab k (List.mem_range.mpr (by omega)) kl
  have h := congrArg (fun a => Nat.testBit a (w-offset k)) bits
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight,
    Nat.add_sub_of_le lo, show w-offset k < k by omega, decide_true, Bool.true_and] at h
  obtain ⟨T,hT,e⟩ := witness hn h
  refine ⟨T,?_,fun x hx => (ds x (List.mem_toFinset.mp (hT hx))).2.2,e⟩
  intro x hx
  obtain ⟨dv,lt,_⟩ := ds x (List.mem_toFinset.mp (hT hx))
  exact Nat.mem_properDivisors.mpr ⟨dv,lt⟩

set_option maxRecDepth 4096 in
private theorem residue_small {k w : ℕ} (kl : 39 < k)
    (lo : 19 ≤ w) (hi : w ≤ k+18) (hu : w+19 ≤ 2000) :
    ∃ T ⊆ M.properDivisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ d ∈ T, d = w := by
  have ds : ∀ d ∈ seed.toFinset ∪ rest.toFinset, d ∣ M ∧ d < M := by
    simp only [mem_union, List.mem_toFinset, ← List.mem_append]
    decide +kernel
  have sm : ∀ d ∈ seed.toFinset, d < k := fun d h =>
    lt_of_le_of_lt ((by decide : ∀ u ∈ seed.toFinset, u ≤ 39) d h) (by omega)
  have length_bound : 2000 ≤ 120 + rest.sum := by
    decide +kernel
  obtain ⟨T,hT,small,e⟩ := extend_list (L := rest) seed_cover
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel) sm lo (hu.trans length_bound) hi
  refine ⟨T, fun d hd => Nat.mem_properDivisors.mpr (ds d (hT hd)), ?_, e⟩
  intro d hd div
  have pos : 0 < M := by decide
  have dp := Nat.pos_of_dvd_of_pos (ds d (hT hd)).1 pos
  exact (Nat.not_le_of_gt (small d hd)) (Nat.le_of_dvd dp div)

private theorem prefix_cover  :
    Covers M.properDivisors 2000 := by
  intro z lo hi
  obtain ⟨T,hT,_,e⟩ := residue_small (k := 2000) (by decide) lo (by omega) (by omega)
  exact ⟨T,hT,e⟩

private theorem tiny {n z : ℕ} (dv : M ∣ n) (np : 0 < n)
    (hu : z < 19) (miss : z ∉ holes) : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = z := by
  have bits : ∀ x ∈ List.range 19, x ∉ holes → (mask seed).testBit x = true := by decide +kernel
  obtain ⟨T,hT,e⟩ := witness (L := seed) (by decide) (bits z (List.mem_range.mpr hu) miss)
  refine ⟨T,?_,e⟩
  intro v hv
  obtain ⟨div,lt⟩ := (by decide : ∀ v ∈ seed, v ∣ M ∧ v < M) v (List.mem_toFinset.mp (hT hv))
  exact Nat.mem_properDivisors.mpr ⟨div.trans dv,lt.trans_le (Nat.le_of_dvd np dv)⟩

private def mults (d : ℕ) := (seed ++ rest).map (· * d)

private theorem expand {d w : ℕ} (hd : d ∈ first ++ second)
    (lo : 19 ≤ w) (hi : w+19 ≤ 2000*d) :
    ∃ T ⊆ (M*d).properDivisors, (∀ v ∈ T, ¬ M ∣ v) ∧ ∑ v ∈ T, v = w := by
  have tab : ∀ i ∈ first ++ second, (mults i).Nodup ∧ (∀ v ∈ mults i, ¬ v ∣ M) ∧
      growth 2000 (mults i) = true ∧ 2000*i ≤ 2000 + (mults i).sum ∧ 0 < i ∧
      (∀ v ∈ mults i, v ∣ M*i ∧ v < M*i ∧ ¬ M ∣ v) := by decide +kernel
  obtain ⟨hn,ds,ok,hu,dp,vals⟩ := tab d hd
  have dis : ∀ v ∈ mults d, v ∉ M.properDivisors := fun v h hv => ds v h (Nat.mem_properDivisors.mp hv).1
  obtain ⟨T,hT,_,e⟩ := extend_list prefix_cover hn dis ok
    (k := w+M) (fun _ h => by have := (Nat.mem_properDivisors.mp h).2; omega) lo (hi.trans hu) (by omega)
  have prop : ∀ v ∈ T, v ∈ (M*d).properDivisors ∧ ¬ M ∣ v := by
    intro v hv
    rcases mem_union.mp (hT hv) with h|h
    · obtain ⟨div,lt⟩ := Nat.mem_properDivisors.mp h
      exact ⟨Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left div _, lt.trans_le (Nat.le_mul_of_pos_right _ dp)⟩,
        fun h => lt.not_ge (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos div (by decide)) h)⟩
    obtain ⟨div,lt,ne⟩ := vals v (List.mem_toFinset.mp h)
    exact ⟨Nat.mem_properDivisors.mpr ⟨div,lt⟩,ne⟩
  exact ⟨T,fun v h => (prop v h).1,fun v h => (prop v h).2,e⟩

private theorem start {d : ℕ} (hd : d ∈ first ++ second) : Covers (M*d).properDivisors (2000*d) := by
  intro w lo hi
  obtain ⟨T,hT,_,e⟩ := expand hd lo hi
  exact ⟨T,hT,e⟩

private theorem scaled_disjoint {A B : Finset ℕ} {a p : ℕ}
    (ha : ∀ x ∈ A, x ∣ a) (hp : p.Prime) (hc : a.Coprime p) :
    Disjoint A (B.image (· * p)) := by
  refine Finset.disjoint_left.mpr ?_
  intro d hd hm
  obtain ⟨x, _, rfl⟩ := mem_image.mp hm
  exact hp.coprime_iff_not_dvd.mp hc.symm ((dvd_mul_left _ _).trans (ha _ hd))

private theorem extend_prime {a v p : ℕ} (h : Covers a.properDivisors v) (hp : p.Prime)
    (hc : a.Coprime p) (hsize : 19*p + 38 ≤ v) : Covers (a*p).properDivisors (v*p) := by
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

private theorem small_coprime {a p : ℕ} (hp : p.Prime) (hl : 29 ≤ p) (ha : 0 < a) (hh : a < 29) :
    a.Coprime p := by
  exact (hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd ha d; omega)).symm

private theorem coprime_base {p : ℕ} (hp : p.Prime) (hl : 29 ≤ p) : M.Coprime p := by
  change Nat.Coprime (27*7*13) p
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact small_coprime hp hl (by decide) (by decide)

private theorem avoid_div {k x y n : ℕ} (hc : x.Coprime y)
    (dx : k ∣ n*x) (dy : k ∣ n*y) : k ∣ n := by
  have := Nat.dvd_gcd dx dy
  rwa [Nat.gcd_mul_left,hc.gcd_eq_one,mul_one] at this

private theorem residue {d m p k w a : ℕ}
    (hd : d ∈ first) (hm : m ∈ second) (dl : 29 ≤ d) (dm : d < m) (mp : m < p)
    (dd : d.Prime) (pm : m.Prime) (pp : p.Prime) (mu : m < 212) (pu : p < 746)
    (dv : M*d*m*p ∣ a) (ap : 0 < a) (ku : k ≤ 385000) (kl : 18 < k)
    (lo' : offset k ≤ w) (hi' : w < offset k+k) :
    ∃ T ⊆ a.properDivisors, (∀ x ∈ T, ¬ k ∣ x) ∧ ∑ x ∈ T, x = w := by
  have dm_dv : M*d*m ∣ a := dvd_trans (dvd_mul_right ..) dv
  have dm₀ := dvd_trans (dvd_mul_right M d) (dvd_trans (dvd_mul_right ..) dm_dv)
  have sub : ∀ v : ℕ, v ∣ a → v.properDivisors ⊆ a.properDivisors := by
    intro v hv d hd
    obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨dv.trans hv,lt.trans_le (Nat.le_of_dvd ap hv)⟩
  by_cases short : k ≤ 39
  · obtain ⟨T,hT,avoid,e⟩ := shifted kl short lo' hi'
    exact ⟨T,hT.trans (sub _ dm₀),avoid,e⟩
  simp only [offset, if_neg short] at lo' hi'
  have lo : 19 ≤ w := lo'
  have hi : w ≤ k+18 := by omega
  by_cases hu : w+19 ≤ 2000
  · obtain ⟨T,hT,avoid,eq⟩ := residue_small (by omega) lo hi hu
    exact ⟨T,hT.trans (sub _ dm₀),avoid,eq⟩
  have use_block : ∀ {b n : ℕ}, b ∣ a → ¬ k ∣ b → Covers b.properDivisors n → w+19 ≤ n →
      ∃ T ⊆ a.properDivisors, (∀ x ∈ T, ¬ k ∣ x) ∧ ∑ x ∈ T, x = w := by
    intro b n bd skip cov hu
    obtain ⟨T,hT,e⟩ := cov w (by omega) hu
    refine ⟨T,?_,fun x hx kx => skip (kx.trans (Nat.mem_properDivisors.mp (hT hx)).1),e⟩
    intro x hx
    obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp (hT hx)
    exact Nat.mem_properDivisors.mpr ⟨dv.trans bd,lt.trans_le (Nat.le_of_dvd ap bd)⟩
  by_cases h : k ∣ M
  · have kM : k = M := by
      obtain ⟨a,ha⟩ := h
      have h : a < 2 := by
        by_contra! h
        have := Nat.mul_le_mul_left k h
        change 2457 = _ at ha
        omega
      have : a = 1 := by
        rcases Nat.eq_zero_or_pos a with h0 | h0
        · simp [h0,M] at ha
        omega
      simpa [this] using ha.symm
    subst k
    have wu : w ≤ 2457+18 := hi
    obtain ⟨T,hT,avoid,e⟩ := expand (List.mem_append_left second hd) lo (by omega)
    exact ⟨T,hT.trans (sub _ ((dvd_mul_right ..).trans dm_dv)),avoid,e⟩
  have two : ∀ x y : ℕ, x ∈ first ++ second → x.Prime → y.Prime → 29 ≤ x → x < y → y < 746 →
      M*x*y ∣ a → ¬ k ∣ M*x*y → ∃ T ⊆ a.properDivisors, (∀ v ∈ T, ¬ k ∣ v) ∧ ∑ v ∈ T, v = w := by
    intro x y hx xp yp xl xy yu da skip
    have start := start hx
    have cov := extend_prime start yp ((coprime_base yp (by omega)).mul_left
      ((Nat.coprime_primes xp yp).mpr xy.ne)) (by omega)
    have := Nat.mul_le_mul (show 58000 ≤ 2000*x by omega) (show 30 ≤ y by omega)
    exact use_block da skip cov (by omega)
  have dm' := List.mem_append_left second hd
  by_cases h₁ : k ∣ M*d*m
  · by_cases h₂ : k ∣ M*d*p
    · have early := avoid_div ((Nat.coprime_primes pm pp).mpr mp.ne) h₁ h₂
      refine two m p (List.mem_append_right first hm) pm pp (by omega) mp pu
        (dvd_trans (mul_dvd_mul_right (mul_dvd_mul_right (dvd_mul_right ..) m) p) dv) ?_
      intro h₃
      rw [mul_assoc M m p] at h₃
      exact h (avoid_div (((Nat.coprime_primes dd pm).mpr dm.ne).mul_right
        ((Nat.coprime_primes dd pp).mpr (by omega))) early h₃)
    exact two d p dm' dd pp dl (by omega) pu (dvd_trans (mul_dvd_mul_right (dvd_mul_right ..) p) dv) h₂
  exact two d m dm' dd pm dl dm (by omega) dm_dv h₁

private theorem lift_blocks {k a b z : ℕ}
    (res : ∀ w : ℕ, 18 < k → offset k ≤ w → w < offset k+k →
      ∃ T ⊆ a.properDivisors, (∀ v ∈ T, ¬ k ∣ v) ∧ ∑ v ∈ T, v = w)
    (kp : 0 < k) (ku : k ≤ 385000)
    (bl : 100000000 ≤ b) (block : Covers a.properDivisors (b*18+19))
    (lo : 19 ≤ z) (hi : z ≤ b*k) : ∃ T ⊆ (a*k).properDivisors, ∑ x ∈ T, x = z := by
  have sub : a.properDivisors ⊆ (a*k).properDivisors := by
    intro d hd
    obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dvd _, lt.trans_le (Nat.le_mul_of_pos_right _ kp)⟩
  by_cases hsmall : z ≤ b*18
  · exact (block.mono sub) z lo (by omega)
  have kl : 18 < k := by
    by_contra! h
    exact hsmall (hi.trans (Nat.mul_le_mul_left _ h))
  have gap : offset k ≤ z := by unfold offset; split <;> omega
  let w := offset k+(z-offset k)%k
  let y := (z-offset k)/k
  have eq : w + y*k = z := by
    unfold w y
    rw [mul_comm _ k, add_assoc, Nat.mod_add_div, Nat.add_sub_of_le gap]
  have wu : w < offset k+k := Nat.add_lt_add_left (Nat.mod_lt _ kp) _
  obtain ⟨T,hT,avoid,eT⟩ := res w kl (Nat.le_add_right ..) wu
  have yl : 19 ≤ y := by
    by_contra! h
    have := Nat.mul_le_mul_right k (show y ≤ 18 by omega)
    unfold offset at wu
    split at wu <;> omega
  have yh : y ≤ b := Nat.le_of_mul_le_mul_right (by omega : y*k ≤ b*k) kp
  obtain ⟨U,hU,eU⟩ := block y yl (by omega)
  have dis : Disjoint T (U.image (· * k)) := by
    refine Finset.disjoint_left.mpr ?_
    intro d hd hm
    obtain ⟨x,_,rfl⟩ := mem_image.mp hm
    exact avoid _ hd (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * k), union_subset ?_ ?_, ?_⟩
  · exact hT.trans sub
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp (hU hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dvd k, Nat.mul_lt_mul_of_pos_right lt kp⟩
  rw [sum_union dis, sum_image, eT]
  · rw [← sum_mul,eU,eq]
  exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right kp e

private theorem blocks {d m p q r s t : ℕ} (hd : d ∈ first) (dd : d.Prime) (dl : 29 ≤ d) (dm : d < m)
    (hm : m.Prime) (ml : 31 ≤ m)
    (mp : m < p) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hl : 31 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (st : s < t) (tl : 53 ≤ t) (mu : m < 212) (pu : p < 746) (qu : q ≤ 1500)
    (ru : r ≤ 4600) (su : s ≤ 40000) (tu : t ≤ 26000000) :
    Covers (M*d*m*p*q*r*s*t).properDivisors (2*M*d*m*p*q*r*s*18+19) := by
  have mpos := hm.pos
  have pl := hp.pos
  have ql := hq.pos
  have rl := hr.pos
  have sl := hs.pos
  have base := extend_prime (start (List.mem_append_left second hd)) hm
    ((coprime_base hm (by omega)).mul_left ((Nat.coprime_primes dd hm).mpr dm.ne)) (by omega)
  have lowm := Nat.mul_le_mul (show 58000 ≤ 2000*d by omega) ml
  have cop : ∀ w : ℕ, w.Prime → m < w → (M*d*m).Coprime w := fun w hw mw =>
    ((coprime_base hw (by omega)).mul_left
      ((Nat.coprime_primes dd hw).mpr (by omega))).mul_left ((Nat.coprime_primes hm hw).mpr mw.ne)
  have h1 := extend_prime base hp (cop p hp mp) (by omega)
  have h1low := Nat.mul_le_mul lowm hl
  have h2 := extend_prime h1 hq ((cop q hq (by omega)).mul_left
    ((Nat.coprime_primes hp hq).mpr pq.ne)) (by omega)
  have l2 := Nat.mul_le_mul h1low (by omega : 32 ≤ q)
  have h3 := extend_prime h2 hr (((cop r hr (by omega)).mul_left
    ((Nat.coprime_primes hp hr).mpr (by omega))).mul_left
    ((Nat.coprime_primes hq hr).mpr qr.ne)) (by omega)
  have l3 := Nat.mul_le_mul l2 (by omega : 31 ≤ r)
  have h4 := extend_prime h3 hs ((((cop s hs (by omega)).mul_left
    ((Nat.coprime_primes hp hs).mpr (by omega))).mul_left
    ((Nat.coprime_primes hq hs).mpr (by omega))).mul_left
    ((Nat.coprime_primes hr hs).mpr rs.ne)) (by omega)
  have l4 := Nat.mul_le_mul l3 (by omega : 31 ≤ s)
  have h5 := extend_prime h4 ht (((((cop t ht (by omega)).mul_left
    ((Nat.coprime_primes hp ht).mpr (by omega))).mul_left
    ((Nat.coprime_primes hq ht).mpr (by omega))).mul_left
    ((Nat.coprime_primes hr ht).mpr (by omega))).mul_left
    ((Nat.coprime_primes hs ht).mpr st.ne)) (by omega)
  have big : 2*M*18+19 ≤ 2000*t := by change 2*2457*18+19 ≤ _; omega
  have dp := dd.pos
  have low : 0 < d*m*p*q*r*s := by positivity
  intro z lo hi
  refine h5 z lo (hi.trans ?_)
  calc
    2*M*d*m*p*q*r*s*18+19 ≤ (2*M*18+19)*(d*m*p*q*r*s) := by nlinarith only [low]
    _ ≤ (2000*t)*(d*m*p*q*r*s) := Nat.mul_le_mul_right _ big
    _ = 2000*d*m*p*q*r*s*t := by ring

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => geom p i + p^(i+1)



private def factor (m p d h e f u v a : ℕ) := 3^h*7^e*13^f*d^u*m^v*p^a
private def core (m p d h e f u v a : ℕ) := 3^(h+3)*7^(e+1)*13^(f+1)*d^(u+1)*m^(v+1)*p^(a+1)
private def sigma (m p d h e f u v a : ℕ) :=
  geom 3 (h+3)*geom 7 (e+1)*geom 13 (f+1)*geom d (u+1)*geom m (v+1)*geom p (a+1)

private def bez (s : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | l+1, a, b, u, v => if b = 0 then u else bez s l b (a%b) v ((u+s-(a/b*v)%s)%s)

private def rule (n s z : ℕ) (test : ℕ → ℕ → ℕ → Bool) : Bool :=
  let g := Nat.gcd n s
  let u := bez s 92 s (n%s) 0 1
  let L := (2*10^21-1)/n
  let w := u*z%s
  let bound := (g*L+w)/s
  decide (¬ g ∣ z) || (decide (u*n % s = g % s) &&
    (decide (bound = 0) || test bound w g))

private def clearTail (q n s x y : ℕ) : Bool :=
  decide (x ≤ q^3) || (List.range (min 4600 (3*n/(n-s))-q)).all fun i =>
    let r := i+(q+1)
    decide (¬ r ∣ x) || decide (x < r^3) || decide (¬ Nat.Coprime 223092870 r) ||
    decide (¬ r^2 ∣ x ∧ ¬ r+1 ∣ y)

private def reject (q n s z : ℕ) : Bool :=
  decide (n ≤ s) || rule n s z fun bound w g =>
    (List.range bound).all fun i =>
      let x := ((i+1)*s-w)/g
      clearTail q n s x ((n*x+z)/s)

private def checkGap (p n s z : ℕ) : Bool :=
  rule n s z fun _ _ _ =>
    (List.range (min 1500 (4*n/(n-s))-p)).all fun i =>
      let q := i+(p+1)
      decide (¬ Nat.Coprime 223092870 q) || (List.range 5).all fun j =>
        decide (2*10^21 ≤ n*q^(j+1)*q^3) || reject q (n*q^(j+1)) (s*geom q (j+1)) z

private def certified (m p d h e f u v a : ℕ) : Bool :=
  let s := sigma m p d h e f u v a
  let n := 2*core m p d h e f u v a
  decide (n ≤ s) ||
    (decide (19 ≤ n.gcd s) ||
      (decide (2 ∣ s) && [2,6,18].all (checkGap p n s)))

/-- At each prime, pass only the remaining quotient to the next check. -/
private def scan (cap b limit : ℕ) (test : ℕ → ℕ → Bool) : Bool :=
  (List.range limit).all fun i => decide (cap < b^i) || test (cap / b^i) i

private theorem scan_sound {cap b limit i tail : ℕ} {test : ℕ → ℕ → Bool}
    (ok : scan cap b limit test = true) (hb : 0 < b) (hi : i < limit)
    (ht : 0 < tail) (h : tail * b^i ≤ cap) :
    test (cap / b^i) i = true ∧ tail ≤ cap / b^i := by
  have row := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  have lo := (Nat.le_mul_of_pos_left _ ht).trans h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at row
  exact ⟨row.resolve_left (not_lt_of_ge lo), (Nat.le_div_iff_mul_le (pow_pos hb i)).mpr h⟩

private def checkPrime (d m p : ℕ) : Bool :=
  decide (¬ m < p) || decide (91*d*m*p ≤ 96*(d-1)*(m-1)*(p-5)) ||
    scan (min 385000 ((10^21-1)/(M*d*m*p^5))) p 5 fun c a =>
    scan c m 5 fun c v =>
    scan c d 5 fun c u =>
    scan c 13 6 fun c f => decide (f = 0) ||
    scan c 7 9 fun c e =>
    scan c 3 12 fun _ h => certified m p d h e f u v a

set_option maxRecDepth 4096 in
private theorem table : (first.all fun d => second.all fun m =>
    decide (¬ d < m) || third.all (checkPrime d m)) = true := by
  decide +kernel

private theorem wheel {p : ℕ} (hp : p.Prime) (pl : 29 ≤ p) : Nat.Coprime 223092870 p := by
  change Nat.Coprime (2*3*5*7*11*13*17*19*23) p
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact small_coprime hp pl (by decide) (by decide)

/-- The product and divisor sum have relative difference at most D/q
    measured against the larger quantity, if all D primes are at least q. -/
private def Ratio (q D x y : ℕ) : Prop := x ≤ y ∧ q*y ≤ q*x + D*y

private theorem ratio_one {q p : ℕ} (hp : q ≤ p) (i : ℕ) :
    Ratio q 1 (p^i) (geom p i) := by
  have id : p*geom p i + 1 = p*p^i + geom p i := by
    induction i with
    | zero => simp [geom]
    | succ i ih => rw [geom,mul_add,pow_succ' p i]; omega
  have le : p^i ≤ geom p i := by cases i <;> simp [geom]
  have h := Nat.mul_le_mul_right (geom p i-p^i) hp
  rw [Nat.mul_sub, Nat.mul_sub] at h
  exact ⟨le, by omega⟩

private theorem Ratio.mul {q d e x y u v : ℕ} (a : Ratio q d x y) (b : Ratio q e u v) :
    Ratio q (d+e) (x*u) (y*v) := by
  refine ⟨Nat.mul_le_mul a.1 b.1, ?_⟩
  calc
    q*(y*v) ≤ (q*x+d*y)*v := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ a.2
    _ = (q*v)*x + d*(y*v) := by ring
    _ ≤ (q*u+e*v)*x + d*(y*v) := Nat.add_le_add_right (Nat.mul_le_mul_right _ b.2) _
    _ = q*(x*u)+d*(y*v)+(e*v)*x := by ring
    _ ≤ q*(x*u)+d*(y*v)+(e*v)*y := Nat.add_le_add_left (Nat.mul_le_mul_left _ a.1) _
    _ = q*(x*u)+(d+e)*(y*v) := by ring

private theorem Ratio.bound {p d x y n s z : ℕ} (rat : Ratio p d x y)
    (eq : s*y = n*x+z) (defic : s < n) (xp : 0 < x) :
    p ≤ d*n/(n-s) := by
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt defic)).mpr
  have low : p*n*y ≤ p*s*y + d*n*y := calc
    p*n*y = n*(p*y) := by ring
    _ ≤ n*(p*x + d*y) := Nat.mul_le_mul_left _ rat.2
    _ = p*(n*x) + d*n*y := by ring
    _ ≤ p*(s*y) + d*n*y := Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
    _ = p*s*y + d*n*y := by ring
  rw [Nat.mul_sub]
  have := Nat.le_of_mul_le_mul_right (show p*n*y ≤ (p*s+d*n)*y by rw [add_mul]; exact low) (xp.trans_le rat.1)
  omega

/-- Multiplying s*y = n*t+z by u satisfying u*n ≡ gcd(n,s) [MOD s]
    places the tail product in an explicitly bounded progression. -/
private theorem rule_sound {n s t y z : ℕ} {test : ℕ → ℕ → ℕ → Bool}
    (cert : rule n s z test = true) (hn : 0 < n) (hs : 0 < s) (ht : 0 < t)
    (sz : n*t < 2*10^21) (he : s*y = n*t+z) :
    ∃ B w g h, 0 < h ∧ h ≤ B ∧ (h*s-w)/g = t ∧ test B w g = true := by
  let g := Nat.gcd n s
  let u := bez s 92 s (n%s) 0 1
  have dg : g ∣ z := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left n s) t)).mpr
    (he ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_right n s) y : g ∣ n*t + z)
  unfold rule at cert
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at cert
  obtain ⟨hm,tab⟩ := cert.resolve_left (not_not.mpr dg)
  have aux : g*t + u*z%s ≡ u*n*t + u*z [MOD s] :=
    ((show u*n ≡ g [MOD s] from hm).symm.mul_right t).add (Nat.mod_mod _ _)
  rw [mul_assoc u n t, ← mul_add, ← he] at aux
  have dd := Nat.modEq_zero_iff_dvd.mp (aux.trans (Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_right (dvd_mul_right s y) u)))
  obtain ⟨h, eh⟩ := dd
  rw [mul_comm s] at eh
  have lim : t ≤ (2*10^21-1)/n := (Nat.le_div_iff_mul_le hn).mpr (by rw [mul_comm t n]; omega)
  have hlim : h ≤ (g*((2*10^21-1)/n)+u*z%s)/s := (Nat.le_div_iff_mul_le hs).mpr
    (eh ▸ Nat.add_le_add_right (Nat.mul_le_mul_left g lim) _)
  have et : (h*s-u*z%s)/g = t := by
    rw [← eh, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (Nat.gcd_pos_of_pos_left s hn)]
  have hpos : 0 < h := by
    by_contra! hz
    rw [show h = 0 by omega, zero_mul] at eh
    have := Nat.mul_pos (Nat.gcd_pos_of_pos_left s hn) ht
    unfold g at eh
    omega
  exact ⟨_,_,_,h,hpos,hlim,et,tab.resolve_left (Nat.ne_of_gt (hpos.trans_le hlim))⟩

private theorem reject_sound {n s q r x y z : ℕ} (cert : reject q n s z = true)
    (hs : 0 < s) (de : s < n) (sz : n*x < 2*10^21) (he : s*y = n*x+z)
    (hl : 31 ≤ q) (qr : q < r) (hr : r.Prime) (ru : r ≤ 4600) (rat : Ratio r 3 x y)
    (rd : r ∣ x) (rx : r^3 ≤ x) (rd' : r^2 ∣ x ∨ r+1 ∣ y) : False := by
  have xl := (Nat.pow_lt_pow_left qr (by decide : 3 ≠ 0)).trans_le rx
  have xp : 0 < x := by omega
  simp only [reject,Bool.or_eq_true, decide_eq_true_eq] at cert
  obtain ⟨B,w,g,h,hp,hu,et,rows⟩ := rule_sound (cert.resolve_left (not_le.mpr de))
    (hs.trans de) hs xp sz he
  have row := List.all_eq_true.mp rows (h-1) (List.mem_range.mpr (by omega))
  have ey : (n*x+z)/s = y := by rw [← he,Nat.mul_div_cancel_left _ hs]
  simp only [Nat.sub_add_cancel hp, et, ey, clearTail, Bool.or_eq_true, decide_eq_true_eq] at row
  have lim := le_min ru (rat.bound he de xp)
  have test := List.all_eq_true.mp (row.resolve_left (not_le.mpr xl)) (r-(q+1))
    (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel qr, Bool.or_eq_true, decide_eq_true_eq] at test
  obtain ⟨h₁,h₂⟩ := test.resolve_left (fun c => c.elim (fun h => h.elim
    (fun hd => hd rd) (not_lt_of_ge rx)) (fun h => h (wheel hr (by omega))))
  exact rd'.elim h₁ h₂

private theorem checkGap_sound {n s p q r j x y z : ℕ} (cert : checkGap p n s z = true)
    (hs : 0 < s) (de : s < n) (sz : n*q^(j+1)*x < 2*10^21)
    (he : s*geom q (j+1)*y = n*q^(j+1)*x+z)
    (deq : s*geom q (j+1) < n*q^(j+1)) (pl : 31 ≤ p) (pq : p < q) (qr : q < r)
    (hq : q.Prime) (hr : r.Prime) (qu : q ≤ 1500) (ru : r ≤ 4600) (ju : j < 5)
    (rat : Ratio r 3 x y) (ratq : Ratio q 3 x y)
    (rd : r ∣ x) (rx : r^3 ≤ x) (rd' : r^2 ∣ x ∨ r+1 ∣ y) : False := by
  have xp := (pow_pos hr.pos 3).trans_le rx
  have hx := Nat.mul_pos (pow_pos hq.pos (j+1)) xp
  have full := (ratio_one (le_refl q) (j+1)).mul ratq
  have size := sz
  have eq := he
  rw [mul_assoc] at size
  rw [mul_assoc, mul_assoc n] at eq
  unfold checkGap at cert
  obtain ⟨_,_,_,_,_,_,_,rows⟩ := rule_sound cert (hs.trans de) hs hx size eq
  have lim : q ≤ min 1500 (4*n/(n-s)) := le_min qu (full.bound eq de hx)
  have row := List.all_eq_true.mp rows (q-(p+1)) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel pq, Bool.or_eq_true, decide_eq_true_eq] at row
  have test := List.all_eq_true.mp (row.resolve_left (not_not.mpr (wheel hq (by omega))))
    j (List.mem_range.mpr ju)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at test
  have low := (Nat.mul_le_mul_left (n*q^(j+1)) ((Nat.pow_le_pow_left qr.le 3).trans rx)).trans_lt sz
  have hg := Nat.mul_pos hs ((pow_pos hq.pos (j+1)).trans_le (ratio_one (le_refl q) (j+1)).1)
  exact reject_sound (test.resolve_left (not_le.mpr low)) hg deq sz he (by omega) qr hr ru rat rd rx rd'

private theorem mul_bound {d b y x a c v u : ℕ} (h : d*y ≤ b*x) (h' : a*v ≤ c*u) :
    d*a*(y*v) ≤ b*c*(x*u) := by
  rw [mul_mul_mul_comm d a y v, mul_mul_mul_comm b c x u]
  exact Nat.mul_le_mul h h'

private theorem restrict_first {m p d H e f u v a q j x y z : ℕ} (dl : 41 ≤ d) (dm : d < m)
    (ml : 43 ≤ m) (mp : m < p) (pq : p < q) (xp : 0 < x) (zp : 0 < z)
    (eq : sigma m p d H e f u v a * geom q (j+1)*y = 2*(core m p d H e f u v a * q^(j+1) * x)+z)
    (rat : ∀ i ≤ p, Ratio i 3 x y) : d < 135 ∧ m < 212 ∧ 91*d*m*p > 96*(d-1)*(m-1)*(p-5) := by
  have h3 : 2*geom 3 (H+3) ≤ 3*3^(H+3) := by
    have := (ratio_one (le_refl 3) (H+3)).2; omega
  have h7 : 6*geom 7 (e+1) ≤ 7*7^(e+1) := by
    have := (ratio_one (le_refl 7) (e+1)).2; omega
  have h13 : 12*geom 13 (f+1) ≤ 13*13^(f+1) := by
    have := (ratio_one (le_refl 13) (f+1)).2; omega
  have hd : 40*geom d (u+1) ≤ 41*d^(u+1) := by
    have := (ratio_one dl (u+1)).2; omega
  have hm : 42*geom m (v+1) ≤ 43*m^(v+1) := by
    have := (ratio_one ml (v+1)).2; omega
  have pre : 48*(geom 3 (H+3) * geom 7 (e+1) * geom 13 (f+1)) ≤
      91*(3^(H+3) * 7^(e+1) * 13^(f+1)) := by
    have hh := mul_bound (mul_bound h3 h7) h13
    omega
  have pos : 0 < 3^(H+3)*7^(e+1)*13^(f+1)*d^(u+1)*m^(v+1)*p^(a+1)*q^(j+1)*x := by
    have dp : 0 < d := by omega
    have mp' : 0 < m := by omega
    have pp : 0 < p := by omega
    have qp : 0 < q := by omega
    positivity
  unfold sigma core at eq
  simp only [mul_assoc] at pos eq
  refine ⟨?_,?_,?_⟩
  · by_contra! hc
    have tail := ((((ratio_one hc (u+1)).mul (ratio_one (by omega : 135 ≤ m) (v+1))).mul
      (ratio_one (by omega : 135 ≤ p) (a+1))).mul (ratio_one (by omega : 135 ≤ q) (j+1))).mul
      (rat 135 (by omega))
    have post : 128*(geom d (u+1)*geom m (v+1)*geom p (a+1)*geom q (j+1)*y) ≤
        135*(d^(u+1)*m^(v+1)*p^(a+1)*q^(j+1)*x) := by have := tail.2; omega
    have bad := mul_bound pre post
    simp only [mul_assoc] at bad
    omega
  · by_contra! hc
    have tail := (((ratio_one hc (v+1)).mul (ratio_one (by omega : 212 ≤ p) (a+1))).mul
      (ratio_one (by omega : 212 ≤ q) (j+1))).mul (rat 212 (by omega))
    have post : 206*(geom m (v+1)*geom p (a+1)*geom q (j+1)*y) ≤
        212*(m^(v+1)*p^(a+1)*q^(j+1)*x) := by have := tail.2; omega
    have bad := mul_bound (mul_bound pre hd) post
    simp only [mul_assoc] at bad
    omega
  · have hd' : (d-1)*geom d (u+1) ≤ d*d^(u+1) := by
      rw [Nat.sub_mul,one_mul]; exact Nat.sub_le_iff_le_add.mpr (by have := (ratio_one (le_refl d) (u+1)).2; omega)
    have hm' : (m-1)*geom m (v+1) ≤ m*m^(v+1) := by
      rw [Nat.sub_mul,one_mul]; exact Nat.sub_le_iff_le_add.mpr (by have := (ratio_one (le_refl m) (v+1)).2; omega)
    have post : (p-5)*(geom p (a+1)*geom q (j+1)*y) ≤ p*(p^(a+1)*q^(j+1)*x) := by
      have h := (((ratio_one (le_refl p) (a+1)).mul (ratio_one pq.le (j+1))).mul (rat p le_rfl)).2
      rw [Nat.sub_mul]; exact Nat.sub_le_iff_le_add.mpr (by omega)
    have bound := mul_bound (mul_bound (mul_bound pre hd') hm') post
    let A := 48*(d-1)*(m-1)*(p-5)
    have ap : 0 < A := by
      unfold A
      have : 0 < d - 1 := by omega
      have : 0 < m - 1 := by omega
      have : 0 < p - 5 := by omega
      positivity
    change A * _ ≤ 91*d*m*p * _ at bound
    simp only [mul_assoc] at bound
    rw [eq] at bound
    have raw : 2*A < 91*d*m*p := by
      apply Nat.lt_of_mul_lt_mul_right (a := 3^(H+3)*(7^(e+1)*(13^(f+1)*(d^(u+1)*(m^(v+1)*(p^(a+1)*(q^(j+1)*x)))))))
      rw [mul_comm 2 A, mul_assoc A]
      refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_right zp) ap) ?_
      simpa only [mul_assoc] using bound
    unfold A at raw
    simp only [←mul_assoc] at raw
    exact raw

private theorem gaps {m p d H e f u v a x y z q r j : ℕ} (hd : d ∈ first) (hm : m ∈ second)
    (hp : p ∈ third) (dl : 29 ≤ d) (dm : d < m) (guard : 91*d*m*p > 96*(d-1)*(m-1)*(p-5)) (ml : 31 ≤ m)
    (mp : m < p) (pl : 31 ≤ p) (zp : 0 < z)
    (budget : factor m p d H e f u v a * (M*d*m*p^5) < 10^21)
    (ku : factor m p d H e f u v a ≤ 385000) (size : core m p d H e f u v a * q^(j+1) * x < 10^21)
    (defic : sigma m p d H e f u v a < 2*core m p d H e f u v a)
    (eq : sigma m p d H e f u v a * geom q (j+1)*y = 2*(core m p d H e f u v a * q^(j+1) * x)+z)
    (deq : sigma m p d H e f u v a * geom q (j+1) < 2*(core m p d H e f u v a * q^(j+1)))
    (pq : p < q) (qr : q < r) (hq : q.Prime) (hr : r.Prime)
    (qu : q ≤ 1500) (ru : r ≤ 4600) (ju : j < 5)
    (rat : Ratio r 3 x y) (ratq : Ratio q 3 x y)
    (rd : r ∣ x) (rx : r^3 ≤ x) (rd' : r^2 ∣ x ∨ r+1 ∣ y) :
    z ∉ holes := by
  intro missing
  have kp : 0 < p := by omega
  have mp0 : 0 < m := by omega
  have dp : 0 < d := by omega
  have fac : 0 < factor m p d H e f u v a := by unfold factor; positivity
  have hu : H < 12 := by
    by_contra! h
    have dv : 3^12 ∣ factor m p d H e f u v a :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow 3 h) _) _) _) _) _
    exact absurd ((Nat.le_of_dvd fac dv).trans ku) (by decide)
  have eu : e < 9 := by
    by_contra! h
    have dv : 7^9 ∣ factor m p d H e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 7 h) _) _) _) _) _)
    exact absurd ((Nat.le_of_dvd fac dv).trans ku) (by decide)
  have fu : f < 6 := by
    by_contra! h
    have dv : 13^6 ∣ factor m p d H e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 13 h) _) _) _) _)
    exact absurd ((Nat.le_of_dvd fac dv).trans ku) (by decide)
  have uu : u < 5 := by
    by_contra! h
    have dv : d^5 ∣ factor m p d H e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow d h) _) _) _)
    exact absurd ((Nat.pow_le_pow_left dl 5).trans ((Nat.le_of_dvd fac dv).trans ku)) (by decide)
  have vu : v < 5 := by
    by_contra! h
    have dv : m^5 ∣ factor m p d H e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow m h) _) _)
    exact absurd ((Nat.pow_le_pow_left (by omega : 31 ≤ m) 5).trans ((Nat.le_of_dvd fac dv).trans ku)) (by decide)
  have au : a < 5 := by
    by_contra! h
    have dv : p^5 ∣ factor m p d H e f u v a :=
      (dvd_mul_of_dvd_right (pow_dvd_pow p h) _)
    exact absurd ((Nat.pow_le_pow_left pl 5).trans ((Nat.le_of_dvd fac dv).trans ku)) (by decide)
  have row := List.all_eq_true.mp (List.all_eq_true.mp table d hd) m hm
  simp only [Bool.or_eq_true,decide_eq_true_eq] at row
  have tab := List.all_eq_true.mp (row.resolve_left (not_not.mpr dm)) p hp
  simp only [checkPrime,Bool.or_eq_true,decide_eq_true_eq] at tab
  have scanned := tab.resolve_left (fun H => H.elim (not_not.mpr mp) (not_le.mpr guard))
  have rem : factor m p d H e f u v a ≤ (10^21-1)/(M*d*m*p^5) := by
    apply (Nat.le_div_iff_mul_le (by unfold M; positivity : 0 < M*d*m*p^5)).mpr
    omega
  have rem := le_min ku rem
  unfold factor at rem
  obtain ⟨t1,h1⟩ := scan_sound scanned kp au (by positivity) rem
  obtain ⟨t2,h2⟩ := scan_sound t1 mp0 vu (by positivity) h1
  obtain ⟨t3,h3⟩ := scan_sound t2 dp uu (by positivity) h2
  obtain ⟨t4,h4⟩ := scan_sound t3 (by decide) fu (by positivity) h3
  have f0 : f ≠ 0 := by
    intro h
    subst f
    have seven : 7 ∣ sigma m p d H e 0 u v a := by
      unfold sigma
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (by decide : 7 ∣ geom 13 (0+1)) _) _) _) _
    have dv : 7 ∣ core m p d H e 0 u v a := by
      unfold core
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow_self 7 (Nat.succ_ne_zero e)) _) _) _) _) _
    have hs := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left seven (geom q (j+1))) y
    rw [eq] at hs
    have hz := (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left dv (q^(j+1))) x) 2)).mp hs
    exact (by decide : ∀ n ∈ holes, ¬ 7 ∣ n) z missing hz
  simp only [Bool.or_eq_true,decide_eq_true_eq] at t4
  have t4 := t4.resolve_left f0
  obtain ⟨t5,h5⟩ := scan_sound t4 (by decide) eu (by positivity) h4
  obtain ⟨cert,_⟩ := scan_sound t5 (by decide) hu Nat.one_pos (by simpa using h5 : 1 * 3^H ≤ _)
  simp only [certified, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at cert
  have checks := cert.resolve_left (not_le.mpr defic)
  have hn : 0 < 2 * core m p d H e f u v a := by unfold core; positivity
  have hs : 0 < sigma m p d H e f u v a := by
    have pos : ∀ r i, 0 < geom r i := by
      intro r i
      induction i with
      | zero => exact Nat.one_pos
      | succ i ih => exact Nat.add_pos_left ih _
    unfold sigma
    repeat' first | apply Nat.mul_pos | exact pos ..
  rw [← mul_assoc 2, ← mul_assoc 2] at eq
  rw [← mul_assoc 2] at deq
  have sz : 2*core m p d H e f u v a*q^(j+1)*x < 2*10^21 := by
    rw [mul_assoc 2, mul_assoc 2]; omega
  have prop : ∀ i ∈ holes, i < 19 ∧ (2 ∣ i → i ∈ [2,6,18]) := by decide
  obtain ⟨small,exceptions⟩ := prop z missing
  have dv := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (Nat.gcd_dvd_right (2*core m p d H e f u v a) (sigma m p d H e f u v a)) (geom q (j+1))) y
  rw [eq] at dv
  have add := (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (Nat.gcd_dvd_left (2*core m p d H e f u v a) (sigma m p d H e f u v a)) (q^(j+1))) x)).mp dv
  rcases checks with cg|checks
  · exact (not_le.mpr small) (cg.trans (Nat.le_of_dvd zp add))
  have even := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left checks.1 (geom q (j+1))) y
  rw [eq] at even
  have hz := exceptions ((Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) x)).mp even)
  exact checkGap_sound (List.all_eq_true.mp checks.2 z hz) hs defic sz eq deq (by omega) pq qr hq hr qu ru ju
    rat ratq rd rx rd'

private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem core_sum {d m p : ℕ} (dd : d.Prime) (dl : 29 ≤ d) (dm : d < m)
    (hm : m.Prime) (pp : p.Prime) (mp : m < p) (H e f u v a : ℕ) :
    ∑ x ∈ (core m p d H e f u v a).divisors, x = sigma m p d H e f u v a := by
  unfold core sigma
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(H+3)*7^(e+1)*13^(f+1)*d^(u+1)*m^(v+1)) (p^(a+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals first | exact (Nat.coprime_primes hm pp).mpr mp.ne
                    | exact (Nat.coprime_primes dd pp).mpr (by omega)
                    | exact small_coprime pp (by omega) (by decide) (by decide))]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(H+3)*7^(e+1)*13^(f+1)*d^(u+1)) (m^(v+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals first | exact (Nat.coprime_primes dd hm).mpr dm.ne
                    | exact small_coprime hm (by omega) (by decide) (by decide))]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(H+3)*7^(e+1)*13^(f+1)) (d^(u+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals exact small_coprime dd dl (by decide) (by decide))]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(H+3)*7^(e+1)) (13^(f+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(H+3)) (7^(e+1)) from by
    simp only [Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [geom_eq (by decide : Nat.Prime 3), geom_eq (by decide : Nat.Prime 7),
    geom_eq (by decide : Nat.Prime 13), geom_eq dd,
    geom_eq hm, geom_eq pp]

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
  rw [(hc.pow_right j).sum_divisors_mul, geom_eq hq] at s2
  rw [(hc.pow_right (j+1)).sum_divisors_mul, geom_eq hq, geom, mul_add] at hz
  have t := Nat.mul_le_mul_right (q^(j+1)) s1.le
  rw [mul_assoc 2 u] at t
  rw [mul_assoc 2 u]
  omega


set_option maxRecDepth 5000 in
set_option maxHeartbeats 700000 in
private theorem third_complete : ∀ i ∈ List.range 746, 47 ≤ i → Nat.Prime i → i ∈ third := by
  decide +kernel

private theorem not_weird {m d H e f u v a p q r s t j l b c : ℕ}
    (dmin : 41 ≤ d) (ml : 43 ≤ m) (dd : d.Prime) (dm : d < m) (hm : m.Prime) (mp : m < p) (pp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) :
    let n := core m p d H e f u v a * q^(j+1)*r^(l+1)*s^(b+1)*t^(c+1)
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n sz hw hd
  have dl : 29 ≤ d := by omega
  have dpos := dd.pos
  have mpos := hm.pos
  have pl := pp.pos
  have qp := hq.pos
  have rp := hr.pos
  have sp := hs.pos
  have tp := ht.pos
  have step : ∀ a ∈ [(44,47),(48,53),(54,59),(60,61),(62,67)], ∀ i ∈ List.range 67,
      a.1 ≤ i → Nat.Prime i → a.2 ≤ i := by decide +kernel
  have advance : ∀ a ∈ [(44,47),(48,53),(54,59),(60,61),(62,67)], ∀ i, a.1 ≤ i → Nat.Prime i → a.2 ≤ i := by
    intro a ha i h hp
    by_cases lt : i < 67
    · exact step a ha i (List.mem_range.mpr lt) h hp
    exact le_trans ((by decide : ∀ a ∈ [(44,47),(48,53),(54,59),(60,61),(62,67)], a.2 ≤ 67) a ha) (by omega)
  have hl : 47 ≤ p := advance (44,47) (by simp) p (by omega) pp
  have qmin : 53 ≤ q := advance (48,53) (by simp) q (by omega) hq
  have rmin : 59 ≤ r := advance (54,59) (by simp) r (by omega) hr
  have smin : 61 ≤ s := advance (60,61) (by simp) s (by omega) hs
  have tmin : 67 ≤ t := advance (62,67) (by simp) t (by omega) ht
  let k := factor m p d H e f u v a * q^j*r^l*s^b*t^c
  have kp : 0 < k := by unfold k factor; positivity
  have nk : n = M*d*m*p*q*r*s*t*k := by
    unfold n core M k factor
    rw [pow_add 3 H 3,pow_succ 7, pow_succ 13, pow_succ d, pow_succ m, pow_succ p, pow_succ q,
      pow_succ r, pow_succ s, pow_succ t]
    ring
  have bound := sz
  rw [nk] at bound
  have base := Nat.mul_le_mul (Nat.mul_le_mul_left M dmin) ml
  have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul base hl) qmin) rmin) smin
  have ku : k ≤ 385000 := by
    have := (Nat.mul_le_mul_right k (Nat.mul_le_mul low tmin)).trans_lt bound
    change 2457*41*43*47*53*59*61*67*k < 10^21 at this
    omega
  have tu : t ≤ 26000000 := by
    have := (Nat.mul_le_mul_right t low).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    change 2457*41*43*47*53*59*61*t < 10^21 at this
    omega
  have qu : q ≤ 1500 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul base hl) (by omega : 1500 ≤ q)) (by omega : 1500 ≤ r))
      (by omega : 1500 ≤ s)) (by omega : 1500 ≤ t)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have ru : r ≤ 4600 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul base hl) qmin) (by omega : 4600 ≤ r))
      (by omega : 4600 ≤ s)) (by omega : 4600 ≤ t)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have su : s ≤ 40000 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul base hl) qmin) rmin) (by omega : 40000 ≤ s))
      (by omega : 40000 ≤ t)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have p5 : M*d*m*p^5 ≤ M*d*m*p*q*r*s*t := by
    rw [show M*d*m*p^5 = M*d*m*p*p*p*p*p by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (le_refl _) pq.le) (by omega)) (by omega)) (by omega)
  have fc : ∀ w : ℕ, w.Prime → p < w → (core m p d H e f u v a).Coprime w := by
    intro w hv pv
    have C := (((coprime_base hv (by omega)).mul_left ((Nat.coprime_primes dd hv).mpr (by omega))).mul_left ((Nat.coprime_primes hm hv).mpr (by omega))).mul_left
      ((Nat.coprime_primes pp hv).mpr pv.ne)
    unfold core
    change Nat.Coprime (3^3*7*13*d*m*p) w at C
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)] at C ⊢
    exact C
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
  have excess : ∑ x ∈ n.divisors, x = 2*n + (z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have bounded : d ∈ first ∧ m ∈ second ∧ m < 212 ∧ p < 746 ∧ z+1 ∉ holes := by
    let x := r^(l+1)*s^(b+1)*t^(c+1)
    let y := geom r (l+1)*geom s (b+1)*geom t (c+1)
    have split : n = core m p d H e f u v a*q^(j+1)*x := by unfold n x; simp only [mul_assoc]
    have qcop := (fc q hq pq).pow_right (j+1)
    have cp : (core m p d H e f u v a*q^(j+1)).Coprime x := by
      unfold x
      simp only [Nat.coprime_mul_iff_right,Nat.coprime_pow_right_iff (Nat.succ_pos _),
        Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
      exact ⟨⟨⟨fc r hr (by omega),(Nat.coprime_primes hq hr).mpr qr.ne⟩,
        ⟨fc s hs (by omega),(Nat.coprime_primes hq hs).mpr (by omega)⟩⟩,
        ⟨fc t ht (by omega),(Nat.coprime_primes hq ht).mpr (by omega)⟩⟩
    have sx : ∑ i ∈ x.divisors, i = y := by
      have c₁ := (Nat.coprime_primes hr hs).mpr rs.ne
      have c₂ := (Nat.coprime_primes hr ht).mpr (show r ≠ t by omega)
      have c₃ := (Nat.coprime_primes hs ht).mpr st.ne
      unfold x y
      rw [(((c₂.pow_left _).mul_left (c₃.pow_left _)).pow_right _).sum_divisors_mul,
        ((c₁.pow_left _).pow_right _).sum_divisors_mul, geom_eq hr, geom_eq hs, geom_eq ht]
    rw [split, cp.sum_divisors_mul, sx, qcop.sum_divisors_mul,core_sum dd dl dm hm pp mp, geom_eq hq] at excess
    have rx : r^3 ≤ x := by
      rw [show r^3 = r*r*r by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_self_pow (Nat.succ_ne_zero _) r)
        (rs.le.trans (Nat.le_self_pow (Nat.succ_ne_zero _) s)))
        ((by omega : r ≤ t).trans (Nat.le_self_pow (Nat.succ_ne_zero _) t))
    have xp := (one_lt_pow₀ hr.one_lt (by decide : 3 ≠ 0)).trans_le rx
    have l₁ := lt_mul_of_one_lt_right (by unfold core; positivity : 0 < core m p d H e f u v a)
      (one_lt_pow₀ hq.one_lt (Nat.succ_ne_zero j))
    have l₂ := lt_mul_of_one_lt_right ((by unfold core; positivity : 0 < core m p d H e f u v a).trans l₁) xp
    rw [split] at hd
    have defic := sigma_lt hd (dvd_mul_of_dvd_left (dvd_mul_right ..) _) (l₁.trans l₂)
    have deq := sigma_lt hd (dvd_mul_right ..) l₂
    rw [core_sum dd dl dm hm pp mp] at defic
    rw [qcop.sum_divisors_mul, core_sum dd dl dm hm pp mp, geom_eq hq] at deq
    have dv : factor m p d H e f u v a ∣ k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _
    have fk := Nat.le_of_dvd kp dv
    have budget : factor m p d H e f u v a * (M*d*m*p^5) < 10^21 := by
      rw [mul_comm]
      exact (Nat.mul_le_mul p5 fk).trans_lt bound
    have ju : j < 5 := by
      by_contra! h
      have d5 : q^5 ∣ k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow q h) _) _) _) _
      exact absurd ((Nat.pow_le_pow_left qmin 5).trans ((Nat.le_of_dvd kp d5).trans ku)) (by decide)
    have ratio : ∀ v ≤ r, Ratio v 3 x y := fun v hv =>
      ((ratio_one hv (l+1)).mul (ratio_one (hv.trans rs.le) (b+1))).mul
        (ratio_one (by omega) (c+1))
    have rd : r ∣ x := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self r (Nat.succ_ne_zero l)) _) _
    have pu : p < 746 := by
      by_contra! h
      have := (Nat.mul_le_mul base (Nat.pow_le_pow_left h 5)).trans_lt ((Nat.le_mul_of_pos_left _
        (by unfold factor; positivity : 0 < factor m p d H e f u v a)).trans_lt budget)
      exact absurd this (by decide)
    obtain ⟨du,mu,guard⟩ := restrict_first dmin dm ml mp pq (by unfold x; positivity) (by omega) excess
      (fun i hi => ratio i (by omega))
    have md := (by decide +kernel : ∀ i ∈ List.range 135, 41 ≤ i → Nat.Prime i → i ∈ first) d
      (List.mem_range.mpr du) dmin dd
    have mm := (by decide +kernel : ∀ i ∈ List.range 212, 43 ≤ i → Nat.Prime i → i ∈ second) m
      (List.mem_range.mpr mu) ml hm
    have pm := third_complete p
      (List.mem_range.mpr pu) hl pp
    refine ⟨md,mm,by omega,by omega,?_⟩
    refine gaps md mm pm dl dm guard (by omega) mp (by omega) (Nat.succ_pos _) budget (fk.trans ku) (split ▸ sz) defic excess deq pq qr hq hr qu ru ju
      (ratio r le_rfl) (ratio q qr.le) rd rx ?_
    by_cases h : l = 0
    · right
      subst l
      have e : geom r (0+1) = r+1 := by simp [geom,add_comm]
      unfold y
      rw [e]
      exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
    left
    have h2 : 2 ≤ l+1 := by omega
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow r h2) _) _
  obtain ⟨md,mm,mu,pu,lo⟩ := bounded
  have hi : z+1 ≤ 2*M*d*m*p*q*r*s*k := by
    let pref := core m p d H e f u v a*q^(j+1)*r^(l+1)*s^(b+1)
    have hv : 0 < pref := by unfold pref core; positivity
    have cv : pref.Coprime t := by
      unfold pref
      rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left]
      exact ⟨⟨⟨fc t ht (by omega), ((Nat.coprime_primes hq ht).mpr (by omega)).pow_left _⟩,
        ((Nat.coprime_primes hr ht).mpr (by omega)).pow_left _⟩, ((Nat.coprime_primes hs ht).mpr st.ne).pow_left _⟩
    have h := Nat.mul_le_mul_right t (upper (j := c) hv ht cv hd excess)
    have hn : pref*t^(c+1) = M*d*m*p*q*r*s*t*k := nk
    apply Nat.le_of_mul_le_mul_right _ tp
    refine h.trans (le_of_eq ?_)
    rw [mul_assoc (2*pref),← pow_succ,mul_assoc 2 pref,hn]
    ring
  have dv : M*d*m*p*q ∣ M*d*m*p*q*r*s*t := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
  have bl : 100000000 ≤ 2*M*d*m*p*q*r*s := by
    have := Nat.mul_le_mul_left 2 low
    simp only [← mul_assoc] at this
    exact le_trans (by decide) this
  have block := blocks md dd dl dm hm (by omega) mp pp hq hr hs ht (by omega) pq qr rs st (by omega) mu pu qu ru su tu
  have repr : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = z+1 := by
    by_cases large : 19 ≤ z+1
    · rw [nk]
      refine lift_blocks ?_ kp ku bl block large hi
      exact fun w kl => residue md mm dl dm mp dd hm pp mu pu (dvd_trans (dvd_mul_right ..) dv) (by unfold M; positivity) ku kl
    refine tiny ?_ (by unfold n core; positivity) (by omega) lo
    rw [nk]
    exact dvd_mul_of_dvd_left (dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _) dv) _
  obtain ⟨T,hT,he⟩ := repr
  apply hw.2
  have np : 0 < n := by unfold n core; positivity
  refine ⟨np, n.properDivisors \ T, sdiff_subset, ?_⟩
  have hh := sum_sdiff (f := fun x => x) hT
  change ∑ x ∈ n.properDivisors \ T, x = n
  omega

private def Fits (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private theorem free_slot {p v : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,v,false) :: L) xs) :
    ∃ e ys, xs = (p,e+v) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have hi : v ≤ i := hf.2.2.1
  exact ⟨i-v, ys, by rw [show p = q from hf.2.1, Nat.sub_add_cancel hi], hr⟩

end OMA.ThirteenLargeTail

open OMA.ThirteenLargeTail

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro xs ys h _
  obtain ⟨hx,hy,hlen⟩ := h
  obtain ⟨H,xs₂,rfl,h₂⟩ := free_slot hx
  obtain ⟨e,xs₁,rfl,h₁⟩ := free_slot h₂
  obtain ⟨f,xs₀,rfl,h₀⟩ := free_slot h₁
  obtain rfl := List.forall₂_nil_left_iff.mp h₀
  change ys.length = 7 at hlen
  obtain ⟨⟨d,iu⟩,ys₆,rfl,len₆⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨m,iv⟩,ys₅,rfl,len₅⟩ := List.length_eq_succ_iff.mp len₆
  obtain ⟨⟨p,jp⟩,ys₄,rfl,len₄⟩ := List.length_eq_succ_iff.mp len₅
  obtain ⟨⟨q,j⟩,ys₃,rfl,len₃⟩ := List.length_eq_succ_iff.mp len₄
  obtain ⟨⟨r,l⟩,⟨s,b⟩,⟨t,c⟩,rfl⟩ := List.length_eq_three.mp len₃
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨dl, _, dd, _, iu0, dm, _, hm, _, iv0, mp, _, hp, _, hi, ql, _, hq, _, hj, hqr, _, hr, _, hl, hrs, _, hs, _, hb, hst, _, ht, _, hc, _⟩ := hy
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero iu0.ne'
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero iv0.ne'
  have dmin : 41 ≤ d := by
    by_contra! lt
    exact (by decide : ∀ i ∈ List.range 41, 39 ≤ i → ¬ Nat.Prime i) d (List.mem_range.mpr lt) dl dd
  have ml : 43 ≤ m := by
    by_contra! lt
    have sm := (by decide +kernel : ∀ i ∈ List.range 43, 39 ≤ i → Nat.Prime i → i = 41)
    have := sm d (List.mem_range.mpr (by omega)) dl dd
    have := sm m (List.mem_range.mpr lt) (by omega) hm
    omega
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← mul_assoc]
  exact not_weird (d := d) (H := H) (e := e) (f := f) (u := u) (v := v) (a := a) (j := j) (l := l) (b := b) (c := c)
    dmin ml dd (by omega) hm (by omega) hp hq hr hs ht (by omega) (by omega) (by omega) (by omega)

