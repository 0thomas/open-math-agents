import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

-- Credit: @para1lel
/-
# Three primes at least 339 after 3·5⁴·7·23²

Let B=6943125 and S=σ(B)=13820576. Size and ordering bound the new
primes by 54000, 800000 and 2300000000. Lift [18,6268121] through
their powers. The geometric divisor-sum estimate bounds the excess
by the right endpoint, and 14 ∣ E leaves only 14 below the interval.

If E=14 then abundance bounds the first new prime by 635. For each
possible prime power and prefix N, use σ(N) ∣ 2Nz+14 and Nz<10²¹.
If this does not rule out the remaining cofactor z, bound the second
new prime by the geometric estimate and project once more.

The interval and sigma lemmas below are adapted from OMA.Erdos470S15T2:
https://github.com/lefttosolve2/open-math-agents/blob/f011eb41c82c7c2ed1fba6e7105375ad6babd1ee/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1.lean
-/



namespace OddThree339
open Finset ArithmeticFunction

private def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

private lemma subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ}
    (hv : v ∉ D) (hcover : Covered D a b) (hstep : a + v ≤ b + 1) :
    Covered (insert v D) a (b + v) := by
  intro x hlo hhi
  by_cases hxb : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x hlo hxb
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    have hvt : v ∉ t := fun hmem => hv (ht hmem)
    refine ⟨insert v t, Finset.insert_subset_insert v ht, ?_⟩
    rw [Finset.sum_insert hvt, hs]
    omega

private def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let b := subsetMask ds
    b ||| (b <<< d)

private lemma subsetSum_of_testBit : ∀ {l : List ℕ} {x : ℕ},
    l.Nodup → (subsetMask l).testBit x = true →
    ∃ t ⊆ l.toFinset, ∑ d ∈ t, d = x
  | [], x, _, htb => by
    simp only [subsetMask] at htb
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at htb
    subst hx0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | d :: ds, x, hnd, htb => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at htb
    rcases htb with h1 | h2
    · obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' h1
      exact ⟨t, ht.trans (by rw [List.toFinset_cons]; exact Finset.subset_insert d _), hts⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hdx, htb'⟩ := h2
      obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' htb'
      have hdt : d ∉ t := fun hm => hnot (List.mem_toFinset.mp (ht hm))
      refine ⟨insert d t, ?_, ?_⟩
      · rw [List.toFinset_cons]; exact Finset.insert_subset_insert d ht
      · rw [Finset.sum_insert hdt, hts]; omega

private def strictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlyInc (b :: rest)

private lemma strictlyInc_pairwise : ∀ {l : List ℕ}, strictlyInc l = true → l.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => .cons (by simp) .nil
  | a :: b :: rest, h => by
    simp only [strictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have hpw := strictlyInc_pairwise h.2
    refine .cons ?_ hpw
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

private lemma strictlyInc_nodup {l : List ℕ} (h : strictlyInc l = true) : l.Nodup :=
  (strictlyInc_pairwise h).imp Nat.ne_of_lt

private def checkGreedy (C : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | S, d :: rest => decide (2 * C + d ≤ S + 1) && checkGreedy C (S + d) rest

private lemma checkGreedy_sound : ∀ {rest : List ℕ} {D : Finset ℕ} {C S : ℕ},
    checkGreedy C S rest = true →
    rest.Nodup →
    (∀ d ∈ rest, d ∉ D) →
    C ≤ S →
    Covered D C (S - C) →
    Covered (D ∪ rest.toFinset) C (S + rest.sum - C)
  | [], D, C, S, _, _, _, _, hcov => by simpa using hcov
  | d :: rest, D, C, S, hchk, hnd, hdisj, hCS, hcov => by
    simp only [checkGreedy, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hdD : d ∉ D := hdisj d (by simp)
    have hcov1 : Covered (insert d D) C (S + d - C) := by
      rw [show S + d - C = S - C + d by omega]
      exact subsetSumIntervalInsert hdD hcov (by omega)
    have hdisj' : ∀ x ∈ rest, x ∉ insert d D := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hD
      · exact hnot hx
      · exact hdisj x (by simp [hx]) hD
    have hrec := checkGreedy_sound hchk.2 hnd' hdisj' (by omega) hcov1
    have hunion : insert d D ∪ rest.toFinset = D ∪ (d :: rest).toFinset := by
      ext x; simp [List.toFinset_cons]
    rw [hunion] at hrec
    simpa [List.sum_cons, add_assoc] using hrec

private def checkBitsRange (bits C B : ℕ) : Bool :=
  let len := B - C + 1
  let mask := (1 <<< len) - 1
  ((bits >>> C) &&& mask) == mask

private lemma testBit_of_checkBitsRange {bits C B x : ℕ}
    (hchk : checkBitsRange bits C B = true) (hlo : C ≤ x) (hhi : x ≤ B) :
    bits.testBit x = true := by
  simp only [checkBitsRange, beq_iff_eq] at hchk
  have h1 := congrArg (fun n => n.testBit (x - C)) hchk
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one] at h1
  have hlt : x - C < B - C + 1 := by omega
  simp only [hlt, decide_true, Bool.and_true] at h1
  rwa [show C + (x - C) = x by omega] at h1

private def insertSorted (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | a :: as => if x ≤ a then x :: a :: as else a :: insertSorted x as

private def sortDivisors : List ℕ → List ℕ
  | [] => []
  | a :: as => insertSorted a (sortDivisors as)

private def powList (p : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | e + 1 => powList p e ++ [p ^ (e + 1)]

private def properDivsFromSpecs (specs : List (ℕ × ℕ)) (m : ℕ) : List ℕ :=
  let ds := specs.foldl (fun ds pe => ds.flatMap fun d => (powList pe.1 pe.2).map (d * ·)) [1]
  sortDivisors (ds.filter (· < m))

private def checkDivSet (specs : List (ℕ × ℕ)) (m prefLen C targetSum : ℕ) : Bool :=
  let ds := properDivsFromSpecs specs m
  let pref := ds.take prefLen
  let rest := ds.drop prefLen
  let Spref := pref.sum
  let bits := subsetMask pref
  strictlyInc ds &&
  ds.all (fun d => m % d == 0 && decide (d < m)) &&
  (ds.sum == targetSum) &&
  decide (2 * C ≤ Spref) &&
  checkBitsRange bits C (Spref - C) &&
  checkGreedy C Spref rest

private lemma checkDivSet_sound {specs : List (ℕ × ℕ)} {m prefLen C targetSum : ℕ}
    (hchk : checkDivSet specs m prefLen C targetSum = true) :
    Covered m.properDivisors C (targetSum - C) := by
  unfold checkDivSet at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hsum_eq⟩, h2C⟩, hbits⟩, hgreedy⟩ := hchk
  set ds := properDivsFromSpecs specs m
  set pref := ds.take prefLen
  set rest := ds.drop prefLen
  have hnd : ds.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = ds := List.take_append_drop prefLen ds
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hnd_pref : pref.Nodup := (List.nodup_append.mp hnd_split).1
  have hnd_rest : rest.Nodup := (List.nodup_append.mp hnd_split).2.1
  have hdisj_pr : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hmem
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hmem) d hd rfl
  have hcov_pref : Covered pref.toFinset C (pref.sum - C) := by
    intro x hlo hhi
    exact subsetSum_of_testBit hnd_pref (testBit_of_checkBitsRange hbits hlo hhi)
  have hcov_all : Covered (pref.toFinset ∪ rest.toFinset) C (pref.sum + rest.sum - C) :=
    checkGreedy_sound hgreedy hnd_rest hdisj_pr (by omega) hcov_pref
  have hfin_eq : pref.toFinset ∪ rest.toFinset = ds.toFinset := by
    rw [← hsplit, List.toFinset_append]
  have hsum_add : pref.sum + rest.sum = ds.sum := by
    rw [← List.sum_append, hsplit]
  rw [hfin_eq, hsum_add, hsum_eq] at hcov_all
  intro x hlo hhi
  obtain ⟨t, ht, hs⟩ := hcov_all x hlo hhi
  refine ⟨t, fun d hd => ?_, hs⟩
  have h1 := hdvd d (List.mem_toFinset.mp (ht hd))
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, h1.2⟩

private lemma properDivisors_mono {m n : ℕ} (hmn : m ∣ n) (hn : 0 < n) :
    m.properDivisors ⊆ n.properDivisors := by
  intro d hd
  obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdiv.trans hmn, hlt.trans_le (Nat.le_of_dvd hn hmn)⟩

private def Residues (m p A : ℕ) : Prop :=
  ∀ r < p, ∃ d ≤ A, d % p = r ∧
    ∃ t ⊆ m.properDivisors, (∀ a ∈ t, ¬p ∣ a) ∧ ∑ a ∈ t, a = d

private lemma residues_mono {m n p A : ℕ} (hmn : m ∣ n) (hn : 0 < n)
    (h : Residues m p A) : Residues n p A := by
  intro r hr
  obtain ⟨d, hd, he, t, ht, hp, hsum⟩ := h r hr
  exact ⟨d, hd, he, t, ht.trans (properDivisors_mono hmn hn), hp, hsum⟩

private def checkResidues (m p A : ℕ) (ds : List ℕ) : Bool :=
  let mask := subsetMask ds
  strictlyInc ds &&
    ds.all (fun d => m % d == 0 && decide (d < m) && decide (¬ p ∣ d)) &&
    (List.range p).all fun r => (List.range (A + 1)).any fun v => v % p == r && mask.testBit v

private lemma checkResidues_sound {m p A : ℕ} {ds : List ℕ}
    (h : checkResidues m p A ds = true) : Residues m p A := by
  simp only [checkResidues, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨hinc, hds⟩, hres⟩ := h
  intro r hr
  obtain ⟨v, hv, hvr⟩ := List.any_eq_true.mp (hres r (List.mem_range.mpr hr))
  simp only [Bool.and_eq_true] at hvr
  obtain ⟨hvr, hbit⟩ := hvr
  obtain ⟨t, ht, hsum⟩ := subsetSum_of_testBit (strictlyInc_nodup hinc) hbit
  refine ⟨v, by have := List.mem_range.mp hv; omega, beq_iff_eq.mp hvr, t, ?_, ?_, hsum⟩
  · intro d hd
    have h := hds d (List.mem_toFinset.mp (ht hd))
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h.1.1, h.1.2⟩
  · intro d hd
    have h := hds d (List.mem_toFinset.mp (ht hd))
    exact h.2

private lemma residues_of_cover {m p C T : ℕ} (hp : 0 < p) (hnd : ¬ p ∣ m)
    (hT : C + p - 1 ≤ T) (hcov : Covered m.properDivisors C T) :
    Residues m p (C + p - 1) := by
  intro r hr
  let d := C + (r + p - C % p) % p
  have hmod := Nat.mod_lt (r + p - C % p) hp
  have hCmod := Nat.mod_lt C hp
  have hl : C ≤ d := Nat.le_add_right _ _
  have hd : d ≤ C + p - 1 := by dsimp [d]; omega
  have hrem : d % p = r := by
    change (C + (r + p - C % p) % p) % p = r
    calc
      _ = (C % p + ((r + p - C % p) % p) % p) % p := Nat.add_mod _ _ _
      _ = (C % p + (r + p - C % p)) % p := by
        have h := Nat.add_mod (C % p) (r + p - C % p) p
        simpa only [Nat.mod_mod] using h.symm
      _ = r := by rw [show C % p + (r + p - C % p) = r + p by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  obtain ⟨t, ht, hsum⟩ := hcov d hl (hd.trans hT)
  exact ⟨d, hd, hrem, t, ht, fun x hx hx' => hnd (hx'.trans (Nat.mem_properDivisors.mp (ht hx)).1), hsum⟩

private lemma cover_mul {m p C A T : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hres : Residues m p A) (hcov : Covered m.properDivisors C T)
    (gap : ∀ x : ℕ, T < x → x < p*C + A → ∃ u ⊆ (m*p).properDivisors, ∑ d ∈ u, d = x) : Covered (m * p).properDivisors C (T * p) := by
  intro x hx hxt
  have hmp : 0 < m * p := Nat.mul_pos hm hp
  have hsub := properDivisors_mono (dvd_mul_right m p) hmp
  by_cases hsmall : x ≤ T
  · obtain ⟨t, ht, ht'⟩ := hcov x hx hsmall
    exact ⟨t, ht.trans hsub, ht'⟩
  by_cases hstep : x < p*C+A
  · exact gap x (by omega) hstep
  obtain ⟨a, ha, hamod, u, hu, hfree, hsum⟩ := hres (x % p) (Nat.mod_lt x hp)
  have hax : a ≤ x := by omega
  have hpa : p ∣ x - a := Nat.ModEq.dvd' hamod
  obtain ⟨y, hy⟩ := hpa
  have hxy : x = a + p * y := by omega
  have hyl : C ≤ y := by
    apply Nat.le_of_mul_le_mul_left _ hp
    omega
  have hyh : y ≤ T := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [mul_comm p T]
    omega
  obtain ⟨t, ht, hts⟩ := hcov y hyl hyh
  have hdis : Disjoint u (t.image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro z hz hzi
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hzi
    exact hfree _ hz (dvd_mul_right p d)
  refine ⟨u ∪ t.image (p * ·), ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hsub (hu hz)
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp (ht hd)
      rw [mul_comm p d]
      exact Nat.mem_properDivisors.mpr
        ⟨Nat.mul_dvd_mul_right hdiv p, Nat.mul_lt_mul_of_pos_right hlt hp⟩
  · rw [Finset.sum_union hdis, hsum,
      Finset.sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp he),
      ← Finset.mul_sum, hts, hxy]

private lemma cover_mul_pow {m p C A T : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hres : Residues m p A) (hcov : Covered m.properDivisors C T)
    (hstep : p * C + A ≤ T + 1) (e : ℕ) :
    Covered (m * p ^ e).properDivisors C (T * p ^ e) := by
  induction e with
  | zero => simpa using hcov
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    have hpow : 0 < p ^ e := pow_pos hp _
    have hm' := Nat.mul_pos hm hpow
    have hstep' := hstep.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right T hpow) 1)
    exact cover_mul hm' hp (residues_mono (dvd_mul_right m _) hm' hres) ih (by intros;omega)


private lemma cover_mul_fresh_pow {m p C T : ℕ} (hm : 0 < m) (hp : 0 < p) (hC : 1 ≤ C)
    (hnd : ¬ p ∣ m) (hcov : Covered m.properDivisors C T)
    (hstep : p * (C + 1) + C ≤ T + 2) (e : ℕ) :
    Covered (m * p ^ e).properDivisors C (T * p ^ e) := by
  have hpC : p * C + p = p * (C + 1) := by ring
  have hCp : C + p - 1 + 1 = C + p := Nat.sub_add_cancel (by omega)
  have hpC_pos : 1 ≤ p * C := Nat.mul_pos hp hC
  have hT : C + p - 1 ≤ T := by omega
  have hres := residues_of_cover hp hnd hT hcov
  exact cover_mul_pow hm hp hres hcov (by omega) e

private lemma pp_of_sum {n : ℕ} (ha : n.Abundant)
    (h : ∃ t ⊆ n.properDivisors, ∑ d ∈ t, d = sigma 1 n - 2 * n) : n.Pseudoperfect := by
  obtain ⟨t, ht, hsum⟩ := h
  refine ⟨ha.pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [sigma_one_apply] at hsum
  unfold Nat.Abundant at ha
  omega

private abbrev J : ℕ := 3^1*5^4*7^1
private abbrev T : ℕ := 11849

private lemma covered_base : Covered J.properDivisors 18 T :=
  checkDivSet_sound (specs := [(3,1),(5,4),(7,1)])
    (prefLen := 7) (targetSum := 11867) (by decide +kernel)

private lemma sigma_list (l : List (ℕ × ℕ)) (hp : ∀ x ∈ l, x.1.Prime)
    (hs : l.Pairwise (fun x y => x.1 < y.1)) :
    sigma 1 ((l.map fun x => x.1 ^ x.2).prod) = (l.map fun x => sigma 1 (x.1 ^ x.2)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    have hcop : (a.1 ^ a.2).Coprime (l.map fun x => x.1 ^ x.2).prod := by
      rw [Nat.coprime_list_prod_right_iff]
      intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      have hab := (List.pairwise_cons.mp hs).1 b hb
      have hcop' : a.1.Coprime b.1 :=
        (Nat.coprime_primes (hp a (by simp)) (hp b (by simp [hb]))).mpr hab.ne
      exact (hcop'.pow_left _).pow_right _
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop,
      ih (fun x hx => hp x (List.mem_cons_of_mem a hx)) (List.pairwise_cons.mp hs).2]

private abbrev B := J*23^2
private abbrev S := 13820576

private lemma sigma_bound (p e a : ℕ) (hp : p.Prime) (ha : 1 ≤ a) (hap : a ≤ p) :
    sigma 1 (p ^ e) * (a - 1) ≤ p ^ e * a := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hg := geom_sum_mul_of_one_le hp1 (e + 1)
  rw [← sigma_one_apply_prime_pow hp] at hg
  have hx : sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
    have hpos : 0 < p ^ (e + 1) := Nat.pow_pos hp.pos
    omega
  have hh : p ^ e ≤ sigma 1 (p ^ e) := by
    rw [sigma_one_apply_prime_pow hp]
    exact Finset.single_le_sum (f := fun k : ℕ => p ^ k) (fun _ _ => Nat.zero_le _) (by simp)
  have hmul := Nat.mul_le_mul_right (p - a) hh
  have hp' : p - 1 = (a - 1) + (p - a) := by omega
  have hpa : p = a + (p - a) := by omega
  rw [hp', Nat.mul_add, pow_succ] at hx
  have hsplit : p ^ e * p = p ^ e * a + p ^ e * (p - a) := by
    calc p ^ e * p = p ^ e * (a + (p - a)) := congrArg (p ^ e * ·) hpa
      _ = _ := Nat.mul_add ..
  omega

private lemma bound_mul {s t a b c d n m : ℕ}
    (h₁ : s * a ≤ n * b) (h₂ : t * c ≤ m * d) :
    (s * t) * (a * c) ≤ (n * m) * (b * d) := by
  calc (s * t) * (a * c) = (s * a) * (t * c) := by ac_rfl
    _ ≤ (n * b) * (m * d) := Nat.mul_le_mul h₁ h₂
    _ = (n * m) * (b * d) := by ac_rfl

private def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e * p + 1

private lemma powerSum_eq_sum (p e : ℕ) :
    powerSum p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih =>
    rw [powerSum, ih, Finset.sum_mul, Finset.sum_range_succ' (fun i => p ^ i) (e + 1)]
    simp only [pow_zero, pow_succ]

private lemma powerSum_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) = powerSum p e := by
  rw [sigma_one_apply_prime_pow hp, powerSum_eq_sum]
private def multiplier (J S E : ℕ) : ℕ :=
  let g := Nat.gcd (2*J) S
  let modulus := S/g
  if E % g != 0 then modulus else
    (Nat.gcdA (2*J/g) modulus % (modulus : ℤ)).toNat

private def quick (J S E : ℕ) : Bool :=
  let w := multiplier J S E
  let a := w*(2*J)%S
  let b := w*E%S
  decide (0 < b ∧ a*(10^21/J)+b < S)

private lemma quick_ok {J S E s z : ℕ} (ok : quick J S E = true)
    (pos : 0 < J) (bound : J*z < 10^21) (eq : S*s = 2*J*z+E) : False := by
  let w := multiplier J S E
  unfold quick at ok
  dsimp only at ok
  obtain ⟨lo, hi⟩ := of_decide_eq_true ok
  have hz : z ≤ 10^21 / J := (Nat.le_div_iff_mul_le pos).mpr (by rw [mul_comm];exact bound.le)
  have reduced : (w*(2*J) % S * z + w*E % S) % S = 0 := by
    rw [Nat.add_mod_mod, Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]
    rw [mul_assoc, ← Nat.mul_add, ← eq, mul_left_comm, Nat.mul_mod_right]
  have hs := lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left (w*(2*J)%S) hz) (w*E%S)) hi
  rw [Nat.mod_eq_of_lt hs] at reduced
  exact Nat.ne_of_gt (Nat.add_pos_right _ lo) reduced


private def candidates (limit : ℕ) : List ℕ :=
  (List.range' 17 (limit-17)).filter fun x => Nat.gcd x (Nat.factorial 16) == 1

private def scan (J S low d limit : ℕ) (good : ℕ → ℕ → ℕ → Bool) : Bool :=
  (candidates limit).all fun p =>
    decide (p < low) || decide (10^21 ≤ J*p*p^d) ||
      (decide (10^21 ≤ J*p^10*p^d) && (List.range' 1 9).all fun e =>
        let n := J*p^e
        decide (10^21 ≤ n*p^d) || good n (S*powerSum p e) (p+2))

private def cap (d j a : ℕ) : ℕ := 2 + 2*d*j/(2*j-a)

private def branchTest (E : ℕ) : Bool :=
  scan B S 339 2 636 fun w a v =>
    quick w a E ||
      (decide (a * cap 2 w a ^ 2 ≤ 2*w*(cap 2 w a - 1)^2) &&
       scan w a v 1 (cap 2 w a) fun z t _ => quick z t E || decide (2*z+E<t))

private abbrev Verified : Prop := branchTest 14 = true

private lemma scan_ok {J S low d limit p e : ℕ} {good : ℕ → ℕ → ℕ → Bool}
    (test : scan J S low d limit good = true) (hp : p.Prime) (bound : 17 ≤ p) (lo : low ≤ p) (ub : p < limit)
    (he : 0 < e) (sz : J*p^e*p^d < 10^21) :
    good (J*p^e) (S*sigma 1 (p^e)) (p+2) = true := by
  unfold scan at test
  have pu := Nat.le_self_pow he.ne' p
  have cop : p.Coprime (Nat.factorial 16) := by
    rw [hp.coprime_iff_not_dvd,hp.dvd_factorial]
    omega
  have mem : p ∈ candidates limit := by
    rw [candidates,List.mem_filter,List.mem_range',beq_iff_eq]
    exact ⟨⟨p-17, by omega, by omega⟩,cop⟩
  have t := List.all_eq_true.mp test p mem
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at t
  rcases t with (h|h)|⟨big,hs⟩
  · omega
  · exact absurd (h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left J pu))) (not_le_of_gt sz)
  have es : e < 10 := by
    by_contra! h
    exact (not_le_of_gt sz) (big.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left J
      (Nat.pow_le_pow_right hp.pos h))))
  have em : e ∈ List.range' 1 9 := by
    rw [List.mem_range'];exact ⟨e-1,by omega,by omega⟩
  have step := List.all_eq_true.mp hs e em
  simp only [Bool.or_eq_true,decide_eq_true_eq] at step
  rw [powerSum_eq_sigma hp]
  exact step.resolve_left (not_le_of_gt sz)


private lemma too_small3 {J S E v k m p f e t : ℕ} (vl : 1 < v)
    (kp : k.Prime) (kl : v ≤ k) (mp : m.Prime) (ml : v ≤ m) (pp : p.Prime) (pl : v ≤ p)
    (test : S * v^3 ≤ 2 * J * (v - 1)^3) (ep : 0 < E)
    (eq : S * (sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))) = 2*J * (k^f*(m^e*p^t)) + E) : False := by
  have hb := (bound_mul (sigma_bound k f v kp vl.le kl)
      (bound_mul (sigma_bound m e v mp vl.le ml)
      (sigma_bound p t v pp vl.le pl)))
  have hb' : (sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))) * (v-1)^3 ≤ (k^f*(m^e*p^t)) * v^3 := by
    simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using hb
  have hh := bound_mul test hb'
  rw [eq, mul_comm ((v-1)^3)] at hh
  have pos : 0 < v^3 * (v-1)^3 := by
    have : 0 < v-1 := by omega
    positivity
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right (Nat.lt_add_of_pos_right ep) pos)) hh

private lemma too_small2 {J S E v m p e t : ℕ} (vl : 1 < v)
    (mp : m.Prime) (ml : v ≤ m) (pp : p.Prime) (pl : v ≤ p)
    (test : S * v^2 ≤ 2 * J * (v - 1)^2) (ep : 0 < E)
    (eq : S * (sigma 1 (m^e)*sigma 1 (p^t)) = 2*J * (m^e*p^t) + E) : False := by
  have hb := (bound_mul (sigma_bound m e v mp vl.le ml)
      (sigma_bound p t v pp vl.le pl))
  have hb' : (sigma 1 (m^e)*sigma 1 (p^t)) * (v-1)^2 ≤ (m^e*p^t) * v^2 := by
    simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using hb
  have hh := bound_mul test hb'
  rw [eq, mul_comm ((v-1)^2)] at hh
  have pos : 0 < v^2 * (v-1)^2 := by
    have : 0 < v-1 := by omega
    positivity
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right (Nat.lt_add_of_pos_right ep) pos)) hh


private lemma cap_gt (d n a : ℕ) : 1 < cap d n a := lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_right 2 _)

private lemma scan_excludes {k m p f e t : ℕ}
    (kp : k.Prime) (kl : 339 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (size : B * (k^f*(m^e*p^t)) < 10^21) (ok : Verified)
    (eq : S * (sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))) = 2*B*(k^f*(m^e*p^t))+14) : False := by
  have jp1 : 0 < B := by decide
  have ku : k < 636 := by
    by_contra! hu
    exact too_small3 (v:=636) (by decide) kp hu mp (by omega) pp (by omega) (by decide) (by decide) eq
  unfold Verified branchTest at ok
  have s2 : B*k^f * (m^e*p^t) < 10^21 := by simpa only [mul_assoc] using size
  have n2 : B*k^f * k^2 < 10^21 := by
    have h := Nat.mul_le_mul ((show k ≤ m by omega).trans (Nat.le_self_pow he.ne' m))
        ((show k ≤ p by omega).trans (Nat.le_self_pow ht.ne' p))
    rw [sq]
    exact (Nat.mul_le_mul_left _ h).trans_lt s2
  have eq2 : S*sigma 1 (k^f) * (sigma 1 (m^e)*sigma 1 (p^t)) =
      2*(B*k^f) * (m^e*p^t) + 14 := by simpa only [mul_assoc] using eq
  have jp2 := Nat.mul_pos jp1 (pow_pos kp.pos f)
  have a2 := scan_ok ok kp (by omega) kl ku hf n2
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at a2
  rcases a2 with t2|⟨geo2,t2⟩
  · exact quick_ok t2 jp2 s2 eq2
  have mu : m < cap 2 (B*k^f) (S*sigma 1 (k^f)) := by
    by_contra! hu
    exact too_small2 (cap_gt _ _ _) mp hu pp (by omega) geo2 (by decide) eq2
  have s3 : B*k^f*m^e * p^t < 10^21 := by simpa only [mul_assoc] using size
  have n3 : B*k^f*m^e * m^1 < 10^21 := by
    rw [pow_one]
    exact (Nat.mul_le_mul_left _ ((show m ≤ p by omega).trans (Nat.le_self_pow ht.ne' p))).trans_lt s3
  have a3 := scan_ok t2 mp (by omega) ml mu he n3
  have eq3 : S*sigma 1 (k^f)*sigma 1 (m^e) * sigma 1 (p^t) =
      2*(B*k^f*m^e) * p^t + 14 := by simpa only [mul_assoc] using eq
  simp only [Bool.or_eq_true,decide_eq_true_eq] at a3
  rcases a3 with a3|a3
  · exact quick_ok a3 (Nat.mul_pos jp2 (pow_pos mp.pos _)) s3 eq3
  · have h : p^t ≤ sigma 1 (p^t) := by
      rw [sigma_one_apply]
      have := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := p^t)
      omega
    have v := (Nat.mul_lt_mul_of_pos_right a3 (pow_pos pp.pos t)).trans_le
      (Nat.mul_le_mul_left _ h)
    rw [add_mul,eq3] at v
    exact (Nat.not_le.mpr (Nat.lt_of_add_lt_add_left v)) (Nat.le_mul_of_pos_right 14 (pow_pos pp.pos t))

private lemma coverage {k m p f e t : ℕ}
    (kp : k.Prime) (kl : 339 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (size : B * (k^f*(m^e*p^t)) < 10^21) : Covered (B*(k^f*(m^e*p^t))).properDivisors 18 (6268121*(k^f*(m^e*p^t))) := by
  have k0 := Nat.le_self_pow hf.ne' k
  have m0 := Nat.le_self_pow he.ne' m
  have p0 := Nat.le_self_pow ht.ne' p
  have ku : k < 54000 := by
    by_contra! h
    have lo : 54000*(54000*54000) ≤ k^f*(m^e*p^t) :=
      Nat.mul_le_mul (h.trans k0) (Nat.mul_le_mul (by omega) (by omega))
    exact absurd ((Nat.mul_le_mul_left B lo).trans_lt size) (by decide)
  have mu : m < 800000 := by
    by_contra! h
    have lo : 251*(800000*800000) ≤ k^f*(m^e*p^t) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul (h.trans m0) (by omega))
    exact absurd ((Nat.mul_le_mul_left B lo).trans_lt size) (by decide)
  have pu : p < 2300000000 := by
    by_contra! h
    have lo : 251*(251*2300000000) ≤ k^f*(m^e*p^t) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (h.trans p0))
    exact absurd ((Nat.mul_le_mul_left B lo).trans_lt size) (by decide)
  have fresh {q : ℕ} (qp : q.Prime) (ql : 251 ≤ q) : ¬ q ∣ B := by
    have small {v : ℕ} (pos : 0 < v) (u : v ≤ 23) : ¬ q ∣ v :=
      fun d => not_le_of_gt (show v < q by omega) (Nat.le_of_dvd pos d)
    unfold B J
    simp only [qp.dvd_mul]
    intro h
    rcases h with ((d|d)|d)|d <;> exact small (by decide) (by decide) (qp.dvd_of_dvd_pow d)
  have later {q r v : ℕ} (qp : q.Prime) (rl : 0 < r) (rq : r < q) : ¬ q ∣ r^v :=
    fun d => not_le_of_gt rq (Nat.le_of_dvd rl (qp.dvd_of_dvd_pow d))
  have cm : ¬ m ∣ B*k^f := fun d => (mp.dvd_mul.mp d).elim (fresh mp (by omega)) (later mp kp.pos (by omega))
  have cp : ¬ p ∣ B*k^f*m^e := by
    exact fun h => (pp.dvd_mul.mp h).elim
      (fun h' => (pp.dvd_mul.mp h').elim (fresh pp (by omega)) (later pp kp.pos (by omega)))
      (later pp mp.pos (by omega))
  have c23 : Covered B.properDivisors 18 6268121 :=
    cover_mul_fresh_pow (m:=J) (p:=23) (by decide) (by decide) (by decide) (by decide) covered_base (by decide) 2
  have ck := cover_mul_fresh_pow (by decide) kp.pos (by decide) (fresh kp (by omega)) c23 (by omega) f
  have b1 : 0 < B*k^f := Nat.mul_pos (by decide) (pow_pos kp.pos _)
  have cv := cover_mul_fresh_pow b1 mp.pos (by decide) cm ck (by omega) e
  have needed : p*(18+1)+18 ≤ 6268121*k^f*m^e+2 := by
    have lo := Nat.mul_le_mul (Nat.mul_le_mul_left 6268121 (show 251 ≤ k^f by omega)) (show 251 ≤ m^e by omega)
    omega
  have endp := cover_mul_fresh_pow (Nat.mul_pos b1 (pow_pos mp.pos _)) pp.pos (by decide) cp cv needed t
  simpa only [mul_assoc] using endp

private lemma sigma_total {k m p f e t : ℕ}
    (kp : k.Prime) (kl : 339 ≤ k)
    (mp : m.Prime) (ml : k+2 ≤ m)
    (pp : p.Prime) (pl : m+2 ≤ p) :
    sigma 1 (B * (k^f*(m^e*p^t))) = S * (sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))) := by
  let l : List (ℕ × ℕ) := [(3,1),(5,4),(7,1),(23,2),(k,f),(m,e),(p,t)]
  have pr : ∀ w ∈ l, w.1.Prime := by
    simp only [l, List.forall_mem_cons]
    exact ⟨by decide,by decide,by decide,by decide,kp,mp,pp,by simp⟩
  have pw : l.Pairwise (fun w z => w.1 < z.1) := by
    simp only [l, List.pairwise_cons, List.forall_mem_cons]
    simp; omega
  have eq := sigma_list l pr pw
  simp only [l,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    powerSum_eq_sigma (by decide : Nat.Prime 3),powerSum_eq_sigma (by decide : Nat.Prime 7),
    powerSum_eq_sigma (by decide : Nat.Prime 5),powerSum_eq_sigma (by decide : Nat.Prime 23)] at eq
  have f : B = 3^1*5^4*7^1*23^2 := rfl
  have d : S = powerSum 3 1 * powerSum 5 4 * powerSum 7 1 * powerSum 23 2 := rfl
  rw [f,d]
  simpa only [mul_assoc] using eq

private lemma certify {k m p f e t : ℕ}
    (kp : k.Prime) (kl : 339 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (size : B * (k^f*(m^e*p^t)) < 10^21) (hw : (B * (k^f*(m^e*p^t))).Weird) (ok : Verified) : False := by
  let n := B * (k^f*(m^e*p^t))
  have ha : n.Abundant := hw.1
  have abund : 2*n < sigma 1 n := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Abundant at ha
    omega
  let E := sigma 1 n - 2*n
  have eq : sigma 1 n = S * (sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))) := sigma_total kp kl mp ml pp pl
  by_cases large : 18 ≤ E
  · have br := bound_mul (sigma_bound k f 251 kp (by omega) (by omega))
      (bound_mul (sigma_bound m e 251 mp (by omega) (by omega)) (sigma_bound p t 251 pp (by omega) (by omega)))
    apply hw.2
    apply pp_of_sum ha
    apply coverage kp kl hf mp ml he pp pl ht size E large
    unfold E
    rw [eq]
    unfold n B J S
    norm_num at br
    rw [mul_comm _ 15625000,mul_comm _ 15813251] at br
    norm_num [mul_assoc] at br ⊢
    omega
  have dv : 14 ∣ E := by
    apply Nat.dvd_sub
    · rw [eq]; exact dvd_mul_of_dvd_left (by decide : 14 ∣ S) _
    · unfold n;rw [← mul_assoc];exact dvd_mul_of_dvd_left (by decide : 14 ∣ 2*B) _
  have eh : E = 14 := by
    have pos : 0 < E := Nat.sub_pos_of_lt abund
    omega
  apply scan_excludes kp kl hf mp ml he pp pl ht size ok
  rw [← eq,mul_assoc 2,← eh]
  exact (Nat.add_sub_of_le abund.le).symm

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked : Verified := by decide +kernel

end OddThree339

open OddThree339

set_option maxHeartbeats 2100000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1
  have fixed (w : ℕ × ℕ) {p e : ℕ} (hw : p = w.1) (he : (true : Bool) = true → e = w.2) : w = (p,e) :=
    Prod.ext hw.symm (he rfl).symm
  intro closes xs ys hs pair
  rcases hs with ⟨hs,ht,hl⟩
  match ys with
  | [(k,f),(m,e),(p,t)] =>
    obtain ⟨kl,_,kp,_,hf,ml,_,mp,_,he,pl,_,pp,_,ht,_⟩ := ht
    cases hs with | cons h3 hs =>
    cases hs with | cons h5 hs =>
    cases hs with | cons h7 hs =>
    cases hs with | cons h23 hs =>
    cases hs
    cases fixed _ h3.2.1 h3.2.2.2
    cases fixed _ h5.2.1 h5.2.2.2
    cases fixed _ h7.2.1 h7.2.2.2
    cases fixed _ h23.2.1 h23.2.2.2
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    have pack : 3^1*(5^4*(7^1*(23^2*(k^f*(m^e*p^t))))) = B * (k^f*(m^e*p^t)) := by
      simp only [B,J, mul_assoc]
    rw [pack]
    intro size weird _
    exact certify kp kl hf mp ml he pp pl ht size weird checked
  | [] => cases hl
  | [_] => cases hl
  | [_,_] => cases hl
  | _ :: _ :: _ :: _ :: _ => simp at hl
