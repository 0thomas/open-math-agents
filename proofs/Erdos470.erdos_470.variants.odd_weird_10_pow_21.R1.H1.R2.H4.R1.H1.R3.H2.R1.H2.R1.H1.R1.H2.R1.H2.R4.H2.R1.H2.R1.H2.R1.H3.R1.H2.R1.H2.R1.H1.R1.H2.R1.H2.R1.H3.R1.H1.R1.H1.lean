import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1

/-!
Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1:
H1 connective closing [(3, 1, true), (5, 1, true), (13, 1, false), (23, 1, false), (31, 1, false), (43, 1, false), (47, 1, false)] 49 3 (10 ^ 21).
Dispatches q1 >= 81 and q1 in {53, 59, 67, 71} directly to the 5 supplied hypotheses, leaving only q1 in {61, 73, 79}.
Adapts the Erdos470S154 interval subset-sum + grow/carry/finish/gBB engine from proved sibling H4 to the 179 live boxes below PF * 249795 < 10^21 on q1 in [61, 73, 79].

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H4.lean (via repo)
-/

namespace Erdos470S154

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ e => simp only [sigmaPE]; exact Nat.le_add_left _ _

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    change sigmaPE p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega

private def ValidIvs (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t

private def pushIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | (a, b) :: rest =>
    if a ≤ iv.1 ∧ iv.1 ≤ b + 1 then (a, max b iv.2) :: rest
    else iv :: (a, b) :: rest

private lemma validIvs_pushIv {S : Finset ℕ} {iv : ℕ × ℕ} {acc : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hacc : ValidIvs S acc) :
    ValidIvs S (pushIv iv acc) := by
  cases acc with
  | nil =>
    intro j hj t ht1 ht2
    simp only [pushIv, List.mem_singleton] at hj
    subst hj
    exact hiv t ht1 ht2
  | cons hd tl =>
    rcases hd with ⟨a, b⟩
    dsimp only [pushIv]
    split_ifs with h
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · by_cases htb : t ≤ b
        · exact hacc (a, b) (List.mem_cons_self ..) t ht1 htb
        · exact hiv t (by omega) (by omega)
      · exact hacc j (List.mem_cons_of_mem _ htl) t ht1 ht2
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · exact hiv t ht1 ht2
      · exact hacc j htl t ht1 ht2

private def mergeIvsRev : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs, ys, acc => xs ++ ys ++ acc
  | _ + 1, [], [], acc => acc
  | fuel + 1, x :: xs, [], acc => mergeIvsRev fuel xs [] (pushIv x acc)
  | fuel + 1, [], y :: ys, acc => mergeIvsRev fuel [] ys (pushIv y acc)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if x.1 ≤ y.1 then mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
    else mergeIvsRev fuel (x :: xs) ys (pushIv y acc)

private lemma validIvs_mergeIvsRev {S : Finset ℕ} :
    ∀ (fuel : ℕ) (xs ys acc : List (ℕ × ℕ)),
      ValidIvs S xs → ValidIvs S ys → ValidIvs S acc →
      ValidIvs S (mergeIvsRev fuel xs ys acc)
  | 0, xs, ys, acc, hxs, hys, hacc => by
    intro j hj t ht1 ht2
    simp only [mergeIvsRev, List.mem_append] at hj
    rcases hj with (h | h) | h
    · exact hxs j h t ht1 ht2
    · exact hys j h t ht1 ht2
    · exact hacc j h t ht1 ht2
  | _ + 1, [], [], acc, _, _, hacc => hacc
  | fuel + 1, x :: xs, [], acc, hxs, _, hacc =>
    validIvs_mergeIvsRev fuel xs [] (pushIv x acc)
      (fun j hj => hxs j (List.mem_cons_of_mem _ hj))
      (fun _ h => nomatch h)
      (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
  | fuel + 1, [], y :: ys, acc, _, hys, hacc =>
    validIvs_mergeIvsRev fuel [] ys (pushIv y acc)
      (fun _ h => nomatch h)
      (fun j hj => hys j (List.mem_cons_of_mem _ hj))
      (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)
  | fuel + 1, x :: xs, y :: ys, acc, hxs, hys, hacc => by
    dsimp only [mergeIvsRev]
    split_ifs
    · exact validIvs_mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
        (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) hys
        (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
    · exact validIvs_mergeIvsRev fuel (x :: xs) ys (pushIv y acc)
        hxs (fun j hj => hys j (List.mem_cons_of_mem _ hj))
        (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)

private def mergeIvs (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (mergeIvsRev (xs.length + ys.length + 1) xs ys []).reverse

private lemma validIvs_mergeIvs {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : ValidIvs S xs) (hys : ValidIvs S ys) :
    ValidIvs S (mergeIvs xs ys) := by
  intro j hj t ht1 ht2
  exact validIvs_mergeIvsRev _ xs ys [] hxs hys (fun _ h => nomatch h) j (List.mem_reverse.mp hj) t ht1 ht2

private def stepIvs (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs ivs (ivs.map fun iv => (iv.1 + x, iv.2 + x))

private lemma validIvs_stepIvs {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : ValidIvs S ivs) :
    ValidIvs (insert x S) (stepIvs ivs x) := by
  apply validIvs_mergeIvs
  · intro j hj t ht1 ht2
    obtain ⟨T, hT, hs⟩ := h j hj t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert x S), hs⟩
  · intro j hj t ht1 ht2
    obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hj
    obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
    have hnx : x ∉ T := fun hxt => hx (hT hxt)
    refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
    rw [Finset.sum_insert hnx, hs]; omega

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

private lemma validIvs_subsetSumIvs : ∀ (l : List ℕ), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
  | [], _ => by
    intro j hj t ht1 ht2
    simp only [subsetSumIvs, List.mem_singleton] at hj
    subst hj
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp; omega
  | x :: xs, hnd => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    have hnot : x ∉ xs.toFinset := by simpa [List.mem_toFinset] using hx
    have ih := validIvs_subsetSumIvs xs hnd'
    have hstep := validIvs_stepIvs hnot ih
    simpa [subsetSumIvs, List.toFinset_cons] using hstep

private def nodupBool : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool xs

private lemma nodup_of_nodupBool : ∀ {l : List ℕ}, nodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_nodupBool h.2⟩
    intro hmem
    have : xs.contains x = true := List.contains_iff_mem.mpr hmem
    rw [h.1] at this; cases this

private lemma validIvs_sub {A B : Finset ℕ} {ivs : List (ℕ × ℕ)} (hAB : A ⊆ B) (h : ValidIvs A ivs) :
    ValidIvs B ivs := by
  intro iv hiv t h1 h2
  obtain ⟨T, hT, hs⟩ := h iv hiv t h1 h2
  exact ⟨T, hT.trans hAB, hs⟩

private def insD (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => bif Nat.ble y x then x :: y :: ys else y :: insD x ys

private def divsD (fs : List (ℕ × ℕ)) : List ℕ :=
  (fs.foldr (fun pe acc => acc.flatMap (fun d => (List.range (pe.2 + 1)).map (fun i => d * pe.1 ^ i))) [1]).foldr insD []

private def containedB (ivs' ivs : List (ℕ × ℕ)) : Bool :=
  ivs'.all (fun iv => ivs.any (fun iv0 => decide (iv0.1 ≤ iv.1) && decide (iv.2 ≤ iv0.2)))

private lemma validIvs_contained {S : Finset ℕ} {ivs ivs' : List (ℕ × ℕ)} (hv : ValidIvs S ivs)
    (hc : containedB ivs' ivs = true) : ValidIvs S ivs' := by
  intro iv hiv t h1 h2
  obtain ⟨iv0, hiv0, h0⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc iv hiv)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
  exact hv iv0 hiv0 t (by omega) (by omega)

private lemma sum_div_split {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
  rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

private lemma combine {A q B : ℕ} (hA : 0 < A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hAB : A ∣ B)
    (hB : 0 < B) {U V : Finset ℕ} (hU : U ⊆ A.divisors) (hV : V ⊆ B.properDivisors) :
    ∃ T ⊆ (q * B).properDivisors, ∑ d ∈ T, d = ∑ d ∈ U, d + q * ∑ d ∈ V, d := by
  refine ⟨U ∪ V.image (fun v => q * v), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have hxA := Nat.mem_divisors.mp (hU hx)
      have h1 := Nat.le_of_dvd hA hxA.1
      have h2 := Nat.le_of_dvd hB hAB
      have h3 := hq.two_le
      rw [Nat.mem_properDivisors]
      refine ⟨dvd_trans hxA.1 (dvd_trans hAB (dvd_mul_left B q)), ?_⟩
      nlinarith
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      have hv' := Nat.mem_properDivisors.mp (hV hv)
      rw [Nat.mem_properDivisors]
      exact ⟨Nat.mul_dvd_mul_left q hv'.1, Nat.mul_lt_mul_of_pos_left hv'.2 hq.pos⟩
  · have hdisj : Disjoint U (V.image (fun v => q * v)) := by
      rw [Finset.disjoint_left]
      intro x hxU hxV
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hxV
      exact hqA (dvd_trans (dvd_mul_right q v) (Nat.mem_divisors.mp (hU hxU)).1)
    rw [Finset.sum_union hdisj, Finset.sum_image
      (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq.pos h), Finset.mul_sum]

private lemma sig_mul_pow {A q : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (j : ℕ) :
    ∑ d ∈ (A * q ^ j).divisors, d = (∑ d ∈ A.divisors, d) * sigmaPE q j := by
  rw [sum_divisors_mul_coprime
    (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqA).symm),
    sum_divisors_prime_pow_eq_sigmaPE hq]


private lemma sigmaPE_one (q : ℕ) : sigmaPE q 1 = q + 1 := by
  simp only [sigmaPE]; ring

/- ### Subset sums grow along a coprime prime power (threshold 19) -/


private lemma sigmaPE_mul_sub_add_one {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    simp only [sigmaPE]
    have h1 : (sigmaPE p e + p ^ (e + 1)) * (p - 1) + 1 =
        (sigmaPE p e * (p - 1) + 1) + p ^ (e + 1) * (p - 1) := by ring
    rw [h1, ih]
    have h2 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h2, show 1 + (p - 1) = p by omega, ← pow_succ]

private lemma sigmaPE_mul_sub_lt_of_le {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigmaPE p e * (b - 1) < p ^ e * b := by
  have hp1 : 1 ≤ p := by omega
  have h1 : sigmaPE p e * (p - 1) < p * p ^ e := by
    have h := sigmaPE_mul_sub_add_one hp1 e
    rw [pow_succ'] at h
    omega
  have h2 : (b - 1) * p ≤ b * (p - 1) := by
    have ha : (b - 1) * p + p = b * p := by
      have : b - 1 + 1 = b := by omega
      calc (b - 1) * p + p = (b - 1 + 1) * p := by ring
        _ = b * p := by rw [this]
    have hc : b * (p - 1) + b = b * p := by
      have : p - 1 + 1 = p := by omega
      calc b * (p - 1) + b = b * (p - 1 + 1) := by ring
        _ = b * p := by rw [this]
    omega
  have h3 : (sigmaPE p e * (b - 1)) * p < (p ^ e * b) * p := by
    calc (sigmaPE p e * (b - 1)) * p
        = sigmaPE p e * ((b - 1) * p) := by ring
      _ ≤ sigmaPE p e * (b * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = b * (sigmaPE p e * (p - 1)) := by ring
      _ < b * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = (p ^ e * b) * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private def PP (A : ℕ) : Prop :=
  ∀ t, 31 ≤ t → t + 31 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 7, 10, 11, 12, 25, 30]

private def bad (b : ℕ) : Bool := holes.contains b

private def holesOK (g : ℕ) : Bool := holes.all (fun h => h % g != 0)

private def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 5 => [5]
  | 6 => [1, 5]
  | 8 => [3, 5]
  | 9 => [1, 3, 5]
  | 13 => [13]
  | 14 => [1, 13]
  | 15 => [15]
  | 16 => [3, 13]
  | 17 => [1, 3, 13]
  | 18 => [5, 13]
  | 19 => [1, 5, 13]
  | 20 => [5, 15]
  | 21 => [3, 5, 13]
  | 22 => [1, 3, 5, 13]
  | 23 => [3, 5, 15]
  | 24 => [1, 3, 5, 15]
  | 26 => [3, 23]
  | 27 => [1, 3, 23]
  | 28 => [13, 15]
  | 29 => [1, 13, 15]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 7 => 1
  | 10 => 1
  | 11 => 2
  | 12 => 3
  | 25 => 1
  | 30 => 1
  | _ => 0

private lemma rep_ok : ∀ b, b < 31 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 280989735 % x = 0 ∧ x < 280989735 := by decide

private lemma shift_ok : ∀ b, b < 31 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 3 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.mp hb
    have h2 := List.all_eq_true.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 280989735 ∣ B) (hB : 280989735 ≤ B) (hb : b < 31) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 280989735 ≤ A) (hP0 : 280989735 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 4 * q + 61 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 62 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 31 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 31) q
  have hml := Nat.mod_lt (t - 31) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 31 ≤ a ∧ a ≤ 4 * q + 30 ∧
      (b < 31 → bad b = false) ∧ q * b + 31 ≤ t := by
    by_cases hbad : (t - 31) / q < 31 ∧ bad ((t - 31) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 31) / q) ≤ q * 3 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 31) / q) ≤ q * ((t - 31) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 31) / q - shf ((t - 31) / q)) =
          q * ((t - 31) / q) - q * shf ((t - 31) / q) := Nat.mul_sub _ _ _
      exact ⟨31 + (t - 31) % q + q * shf ((t - 31) / q), (t - 31) / q - shf ((t - 31) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨31 + (t - 31) % q, (t - 31) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 31) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 31 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 31 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 280989735 ≤ A) (hP0 : 280989735 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 4 * q + 61 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 62 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
    ∀ j, PP (A * q ^ j) := by
  intro j
  induction j with
  | zero => simpa using hP
  | succ j ih =>
    have hq2 := hq.two_le
    have hX : 1 ≤ q ^ j := Nat.one_le_pow _ _ hq.pos
    have hXY := sigmaPE_ge_pow q j
    have hBpos : 0 < A * q ^ j := Nat.mul_pos (by omega) (by omega)
    have hAleB : A ≤ A * q ^ j := Nat.le_mul_of_pos_right A hX
    have hN : A * q ^ (j + 1) = q * (A * q ^ j) := by rw [pow_succ]; ring
    have hσB := sig_mul_pow hq hqA j
    have hσN : ∑ d ∈ (A * q ^ (j + 1)).divisors, d =
        (∑ d ∈ A.divisors, d) + q * ∑ d ∈ (A * q ^ j).divisors, d := by
      rw [sig_mul_pow hq hqA (j + 1), sigmaPE_succ_eq, hσB]; ring
    have hsA := sum_div_split (show 0 < A by omega)
    have hAσ : A ≤ ∑ d ∈ A.divisors, d := by omega
    have hmono : (∑ d ∈ A.divisors, d) + A * q ^ j ≤ (∑ d ∈ (A * q ^ j).divisors, d) + A := by
      rw [hσB]
      have k1 : (∑ d ∈ A.divisors, d) * q ^ j ≤ (∑ d ∈ A.divisors, d) * sigmaPE q j :=
        Nat.mul_le_mul_left _ hXY
      have k2 : ((∑ d ∈ A.divisors, d) - A) * 1 ≤ ((∑ d ∈ A.divisors, d) - A) * q ^ j :=
        Nat.mul_le_mul_left _ hX
      rw [Nat.sub_mul, Nat.sub_mul, mul_one] at k2
      have k3 : A * q ^ j ≤ (∑ d ∈ A.divisors, d) * q ^ j := Nat.mul_le_mul_right _ hAσ
      omega
    have hsN := sum_div_split (show 0 < A * q ^ (j + 1) by rw [hN]; exact Nat.mul_pos hq.pos hBpos)
    intro t ht3 htle
    rw [hσN] at htle hsN
    rw [hN] at htle hsN ⊢
    by_cases hh : 2 * t + q * (A * q ^ j) ≤
        (∑ d ∈ A.divisors, d) + q * ∑ d ∈ (A * q ^ j).divisors, d
    · exact half_core hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono t ht3 hh
    · obtain ⟨U, hU, hUs⟩ := half_core hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono
        ((∑ d ∈ A.divisors, d) + q * (∑ d ∈ (A * q ^ j).divisors, d) - q * (A * q ^ j) - t)
        (by omega) (by omega)
      refine ⟨(q * (A * q ^ j)).properDivisors \ U, Finset.sdiff_subset, ?_⟩
      have := Finset.sum_sdiff (f := fun d : ℕ => d) hU
      omega

private lemma grow' {A q : ℕ} (hA : 280989735 ≤ A) (hP0 : 280989735 ∣ A) (hP : PP A)
    (hr : 1939 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 61 ≤ q)
    (h1 : 4 * q + 61 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1939 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 62 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1939 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 61 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 280989735 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1939 * A) = 1939 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1939 * (A * q ^ e) = (1939 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 280989735 ≤ A) (hP0 : 280989735 ∣ A) (hP : PP A)
    (hr : 1939 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 61 ≤ q) (hs : 5 * q + 70 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1939 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 5 * QB + 70 ≤ M + 5) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 5 * q + 70 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

private lemma finish {A r e g : ℕ} (hA : 280989735 ≤ A) (hP0 : 280989735 ∣ A) (hP : PP A)
    (hr0 : 1939 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 63 ≤ r) (he : 0 < e)
    (hg1 : g ∣ ∑ d ∈ A.divisors, d) (hg2 : g ∣ 2 * A) (hgm : 31 ≤ g) (hho : holesOK g = true)
    (hab : (A * r ^ e).Abundant)
    (hdef : ∀ d ∈ (A * r ^ e).properDivisors, d.Deficient) :
    (A * r ^ e).Pseudoperfect := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have hr2 := hr.two_le
  have hX : 1 ≤ r ^ k := Nat.one_le_pow _ _ hr.pos
  have hApos : 0 < A := by omega
  have hBpos : 0 < A * r ^ k := Nat.mul_pos hApos (by omega)
  have hN : A * r ^ (k + 1) = r * (A * r ^ k) := by rw [pow_succ]; ring
  have hNpos : 0 < A * r ^ (k + 1) := by rw [hN]; exact Nat.mul_pos hr.pos hBpos
  have hBmem : A * r ^ k ∈ (A * r ^ (k + 1)).properDivisors := by
    rw [Nat.mem_properDivisors, hN]
    refine ⟨dvd_mul_left _ _, ?_⟩
    have := Nat.mul_le_mul_right (A * r ^ k) hr2
    omega
  have hBdef := hdef _ hBmem
  unfold Nat.Deficient at hBdef
  unfold Nat.Abundant at hab
  have hsB := sum_div_split hBpos
  have hsN := sum_div_split hNpos
  have hσB := sig_mul_pow hr hrA k
  have hσN : ∑ d ∈ (A * r ^ (k + 1)).divisors, d =
      (∑ d ∈ A.divisors, d) + r * ∑ d ∈ (A * r ^ k).divisors, d := by
    rw [sig_mul_pow hr hrA (k + 1), sigmaPE_succ_eq, hσB]; ring
  have gB := carry (e := k) hr hrA hg1 hg2
  have gN := carry (e := k + 1) hr hrA hg1 hg2
  have gD : g ∣ 2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d := Nat.dvd_sub gB.2 gB.1
  have hDg : g ≤ 2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d := Nat.le_of_dvd (by omega) gD
  have gG : g ∣ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1)) := Nat.dvd_sub gN.1 gN.2
  have hGg : g ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1)) :=
    Nat.le_of_dvd (by omega) gG
  have k1 : r * g ≤ r * (2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d) := Nat.mul_le_mul_left r hDg
  have k2 : r * (2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d) + r * ∑ d ∈ (A * r ^ k).divisors, d =
      r * (2 * (A * r ^ k)) := by
    rw [← Nat.mul_add]; congr 1; omega
  have k3 : r * 31 ≤ r * g := Nat.mul_le_mul_left r hgm
  have k4 : r * (2 * (A * r ^ k)) = 2 * (r * (A * r ^ k)) := by ring
  have h1 : 4 * r + 61 + A ≤ ∑ d ∈ A.divisors, d := by omega
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
  have hP0N : 280989735 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 280989735 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 31 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
  · obtain ⟨U, hU, hUs⟩ := hPN _ hbig (by omega)
    exact pseudoperfect_of_complement hNpos K1 hU hUs
  · obtain ⟨U, hU, hUs⟩ := small_rep hP0N hP0le (by omega) (holes_bad hho gG)
    exact pseudoperfect_of_complement hNpos K1 hU hUs

/- ### Base boxes: subset sums of the proper divisors by intervals -/

private def descB : List ℕ → Bool
  | x :: y :: ys => Nat.blt y x && descB (y :: ys)
  | _ => true

private lemma descB_lt : ∀ {x : ℕ} {l : List ℕ}, descB (x :: l) = true → ∀ z ∈ l, z < x
  | _, [], _, z, hz => by simp at hz
  | x, y :: ys, h, z, hz => by
    simp only [descB, Bool.and_eq_true, Nat.blt_eq] at h
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact lt_trans (descB_lt h.2 z hz) h.1

private lemma nodup_of_descB : ∀ {l : List ℕ}, descB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    refine List.nodup_cons.mpr ⟨fun hx => lt_irrefl x (descB_lt h x hx), ?_⟩
    cases l with
    | nil => exact List.nodup_nil
    | cons y ys =>
      simp only [descB, Bool.and_eq_true] at h
      exact nodup_of_descB h.2

private def mergeD : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, ys => ys.takeWhile (fun y => Nat.blt x y) ++ x :: mergeD xs (ys.dropWhile (fun y => Nat.blt x y))

private def ppowD (p : ℕ) (L : List ℕ) : ℕ → List ℕ
  | 0 => L
  | a + 1 => mergeD (L.map (fun d => d * p ^ (a + 1))) (ppowD p L a)

private def divsS (fs : List (ℕ × ℕ)) : List ℕ := fs.foldr (fun pe acc => ppowD pe.1 acc pe.2) [1]

private def gapRun : ℕ → ℕ → List ℕ → Bool
  | U, V, [] => decide (V ≤ U)
  | U, V, x :: xs => decide (x + 31 ≤ U + 1) && gapRun (U + x) V xs

private lemma validIvs_gapRun : ∀ (l : List ℕ) (S0 : Finset ℕ) (U V : ℕ), ValidIvs S0 [(31, U)] →
    l.Nodup → (∀ x ∈ l, x ∉ S0) → gapRun U V l = true → ValidIvs (S0 ∪ l.toFinset) [(31, V)]
  | [], S0, U, V, h, _, _, hg => by
    simp only [gapRun, decide_eq_true_eq] at hg
    intro iv hiv t h1 h2
    rw [List.mem_singleton] at hiv
    subst hiv
    obtain ⟨Q, hQ, hs⟩ := h _ (List.mem_singleton_self _) t h1 (by simp only at h2 ⊢; omega)
    exact ⟨Q, hQ.trans Finset.subset_union_left, hs⟩
  | x :: xs, S0, U, V, h, hnd, hdis, hg => by
    simp only [gapRun, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    have hx0 : x ∉ S0 := hdis x List.mem_cons_self
    have hstep : ValidIvs (insert x S0) [(31, U + x)] := by
      intro iv hiv t h1 h2
      rw [List.mem_singleton] at hiv
      subst hiv
      simp only at h1 h2
      by_cases htU : t ≤ U
      · obtain ⟨Q, hQ, hs⟩ := h _ (List.mem_singleton_self _) t h1 htU
        exact ⟨Q, hQ.trans (Finset.subset_insert _ _), hs⟩
      · obtain ⟨Q, hQ, hs⟩ := h _ (List.mem_singleton_self _) (t - x) (by simp only; omega) (by simp only; omega)
        have hxQ : x ∉ Q := fun hm => hx0 (hQ hm)
        refine ⟨insert x Q, Finset.insert_subset_insert _ hQ, ?_⟩
        rw [Finset.sum_insert hxQ, hs]
        omega
    have hdis' : ∀ y ∈ xs, y ∉ insert x S0 := by
      intro y hy hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hx hy
      · exact hdis y (List.mem_cons_of_mem _ hy) hm
    refine validIvs_sub ?_ (validIvs_gapRun xs (insert x S0) (U + x) V hstep hnd' hdis' hg.2)
    intro y hy
    simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hy ⊢
    tauto

private def dsP (P : ℕ) (fs : List (ℕ × ℕ)) : List ℕ := (divsS fs).filter (fun d => decide (d < P))

private def dsLo (P : ℕ) (fs : List (ℕ × ℕ)) : List ℕ := (dsP P fs).filter (fun d => decide (d < 100))

private def dsHi (P : ℕ) (fs : List (ℕ × ℕ)) : List ℕ := (dsP P fs).filter (fun d => !decide (d < 100))

private def baseOK (P S : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  descB (divsS fs) &&
  (dsP P fs).all (fun d => decide (P % d = 0)) &&
  (decide (S < P + 62) ||
    (containedB [(31, (dsLo P fs).sum - 31)] (subsetSumIvs (dsLo P fs)) &&
      gapRun ((dsLo P fs).sum - 31) (S - P - 31) (dsHi P fs).reverse)) &&
  decide (1939 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1939 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
  unfold baseOK at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨hnd, hdv⟩, hc⟩, hr⟩ := hok
  refine ⟨?_, by rw [hS]; exact of_decide_eq_true hr⟩
  have hndP : (dsP P fs).Nodup := (nodup_of_descB hnd).filter _
  have hsub : ∀ d ∈ dsP P fs, d ∈ P.properDivisors := by
    intro d hd
    have h4 := of_decide_eq_true (List.all_eq_true.mp hdv d hd)
    have h5 := of_decide_eq_true (List.mem_filter.mp hd).2
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4, h5⟩
  intro t ht htle
  rw [hS] at htle
  rcases hc with hc | ⟨hc1, hc2⟩
  · have := of_decide_eq_true hc
    omega
  · have hndLo : (dsLo P fs).Nodup := hndP.filter _
    have hv0 : ValidIvs (dsLo P fs).toFinset [(31, (dsLo P fs).sum - 31)] :=
      validIvs_contained (validIvs_subsetSumIvs _ hndLo) hc1
    have hndHi : (dsHi P fs).reverse.Nodup := List.nodup_reverse.mpr (hndP.filter _)
    have hdis : ∀ x ∈ (dsHi P fs).reverse, x ∉ (dsLo P fs).toFinset := by
      intro x hx hx'
      have a1 := (List.mem_filter.mp (List.mem_reverse.mp hx)).2
      have a2 := (List.mem_filter.mp (List.mem_toFinset.mp hx')).2
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at a1 a2
      exact a1 a2
    have hv := validIvs_gapRun _ _ _ _ hv0 hndHi hdis hc2
    have hv' : ValidIvs P.properDivisors [(31, S - P - 31)] := by
      refine validIvs_sub ?_ hv
      intro d hd
      rcases Finset.mem_union.mp hd with hd | hd
      · exact hsub d (List.mem_filter.mp (List.mem_toFinset.mp hd)).1
      · exact hsub d (List.mem_filter.mp (List.mem_reverse.mp (List.mem_toFinset.mp hd))).1
    exact hv' _ (List.mem_singleton_self _) t ht (by simp only; omega)

private lemma nd_contra {N d : ℕ} (hdef : ∀ x ∈ N.properDivisors, x.Deficient) (hd : d ∣ N)
    (hlt : d < N) (h : 2 * d ≤ ∑ x ∈ d.divisors, x) : False := by
  have hdp : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have h1 := hdef d (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
  unfold Nat.Deficient at h1
  have := sum_div_split hdp
  omega

private def smallDiv (q : ℕ) : Bool := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59].any (fun d => decide (2 ≤ d) && decide (d < q) && q % d == 0)

private lemma smallDiv_false {q : ℕ} (hq : q.Prime) : smallDiv q = false := by
  unfold smallDiv
  rw [List.any_eq_false]
  intro d _ hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨hd2, hdq'⟩, hm⟩ := hc
  have hdq : d ∣ q := Nat.dvd_of_mod_eq_zero hm
  rcases hq.eq_one_or_self_of_dvd d hdq with h1 | h1 <;> omega

private lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  fun h => ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

private lemma ndvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

/- ### s199: small-gcd cases by a tree over the middle primes and a direct check on the last prime -/

private def sv (q : ℕ) : Bool :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun d => decide (d < q) && q % d == 0)

private lemma sv_false {q : ℕ} (hq : q.Prime) : sv q = false := by
  unfold sv
  rw [List.any_eq_false]
  intro d hd hc
  have h2 : 2 ≤ d := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨hdq', hm⟩ := hc
  have hdq : d ∣ q := Nat.dvd_of_mod_eq_zero hm
  rcases hq.eq_one_or_self_of_dvd d hdq with h1 | h1 <;> omega

private def gtest (num den : ℕ) : Bool :=
  decide (2 * den ≤ num) || (decide (31 ≤ Nat.gcd num (2 * den)) && holesOK (Nat.gcd num (2 * den)))

private def floop (S A r cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => decide (cap < pw) || (!bad (S * s - 2 * (A * pw)) && floop S A r cap n (pw * r) (1 + r * s))

private def leafD (lo cap S A d : ℕ) : Bool :=
  decide (2 * A ≤ S) || decide (cap < lo) || decide ((2 * A - 1) / d < lo) ||
  (decide (4 * min cap ((2 * A - 1) / d) + 61 + A ≤ S) &&
    holes.all (fun h => decide (S ≤ h) || (S - h) % d != 0 || decide ((S - h) / d < lo) ||
      decide (cap < (S - h) / d)) &&
    (S % d == 0 || decide (S / d + 1 < lo) ||
      floop S A (S / d + 1) cap 100 ((S / d + 1) ^ 2) (1 + (S / d + 1) * (S / d + 1 + 1))))

private def leafOK (lo cap S A : ℕ) : Bool := leafD lo cap S A (2 * A - S)

private def eloop (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j q cap num den : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => decide (cap < pw * q ^ j) ||
      ((gtest (num * s) (den * pw) || rec (q + 2) (cap / pw) (num * s) (den * pw)) &&
        eloop rec j q cap num den n (pw * q) (1 + q * s))

private def tN : ℕ → ℕ → ℕ
  | q, 0 => q
  | q, k + 1 => q * tN (q + 2) k

private def tD : ℕ → ℕ → ℕ
  | q, 0 => q - 1
  | q, k + 1 => (q - 1) * tD (q + 2) k

private def qloop (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | n + 1, q, cap, num, den => decide (cap < q ^ (j + 1)) || decide (num * tN q j ≤ 2 * den * tD q j) ||
      ((sv q || eloop rec j q cap num den 100 q (q + 1)) && qloop rec j n (q + 2) cap num den)

private def gBB : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, lo, cap, num, den => leafOK lo cap num den
  | k + 1, lo, cap, num, den => qloop (gBB k) (k + 1) 100000 lo cap num den

private def segQ (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j cap num den : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, q => (sv q || eloop rec j q cap num den 100 q (q + 1)) && segQ rec j cap num den n (q + 2)

private lemma qloop_seg (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j cap num den : ℕ) :
    ∀ n m q, segQ rec j cap num den n q = true →
      qloop rec j m (q + 2 * n) cap num den = true → qloop rec j (m + n) q cap num den = true
  | 0, m, q, _, h => by simpa using h
  | n + 1, m, q, hs, h => by
    simp only [segQ, Bool.and_eq_true] at hs
    have h' := qloop_seg rec j cap num den n m (q + 2) hs.2
      (by rwa [show q + 2 + 2 * n = q + 2 * (n + 1) by ring])
    rw [show m + (n + 1) = (m + n) + 1 by ring, qloop, h', hs.1]
    simp

private lemma qsg {rec : ℕ → ℕ → ℕ → ℕ → Bool} {j cap num den : ℕ} (n m q : ℕ)
    (hs : segQ rec j cap num den n q = true) (h : qloop rec j m (q + 2 * n) cap num den = true) :
    qloop rec j (m + n) q cap num den = true :=
  qloop_seg rec j cap num den n m q hs h

private lemma seg_one1 {rec : ℕ → ℕ → ℕ → ℕ → Bool} {j cap num den q : ℕ}
    (h : eloop rec j q cap num den 100 q (q + 1) = true) : segQ rec j cap num den 1 q = true := by
  simp [segQ, h]

private lemma eloop_cons {rec : ℕ → ℕ → ℕ → ℕ → Bool} {j q cap num den n pw s : ℕ}
    (h1 : (gtest (num * s) (den * pw) || rec (q + 2) (cap / pw) (num * s) (den * pw)) = true)
    (h2 : eloop rec j q cap num den n (pw * q) (1 + q * s) = true) :
    eloop rec j q cap num den (n + 1) pw s = true := by
  rw [eloop, h1, h2]
  simp

private lemma rec_ok {a b : Bool} (h : b = true) : (a || b) = true := by simp [h]

private lemma gBB_succ {k lo cap num den : ℕ} (h : qloop (gBB k) (k + 1) 100000 lo cap num den = true) :
    gBB (k + 1) lo cap num den = true := by
  rw [gBB]; exact h

private def tailC : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, lo, A, N => ∃ r f, N = A * r ^ f ∧ r.Prime ∧ lo ≤ r ∧ ¬ r ∣ A ∧ 0 < f ∧
      PP A ∧ 1939 * A ≤ 1000 * ∑ d ∈ A.divisors, d
  | k + 1, lo, A, N => ∃ q e, q.Prime ∧ lo ≤ q ∧ ¬ q ∣ A ∧ 0 < e ∧ tailC k (q + 2) (A * q ^ e) N

private lemma tail_low : ∀ (k lo A N : ℕ), tailC k lo A N → ∃ M, N = A * M ∧ lo ^ (k + 1) ≤ M
  | 0, lo, A, N, h => by
    obtain ⟨r, f, rfl, -, hlo, -, hf, -⟩ := h
    refine ⟨r ^ f, rfl, ?_⟩
    calc lo ^ (0 + 1) = lo := by ring
      _ ≤ r := hlo
      _ ≤ r ^ f := Nat.le_self_pow hf.ne' r
  | k + 1, lo, A, N, h => by
    obtain ⟨q, e, -, hlo, -, he, ht⟩ := h
    obtain ⟨M, rfl, hM⟩ := tail_low k (q + 2) (A * q ^ e) N ht
    refine ⟨q ^ e * M, by ring, ?_⟩
    have k1 : lo ^ (k + 1) ≤ (q + 2) ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
    have k2 : lo ≤ q ^ e := hlo.trans (Nat.le_self_pow he.ne' q)
    calc lo ^ (k + 1 + 1) = lo * lo ^ (k + 1) := by ring
      _ ≤ q ^ e * M := Nat.mul_le_mul k2 (k1.trans hM)

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 280989735 ≤ A → 280989735 ∣ A → 63 ≤ lo + 2 * k →
    g ∣ ∑ d ∈ A.divisors, d → g ∣ 2 * A → 31 ≤ g → holesOK g = true →
    N.Abundant → (∀ d ∈ N.properDivisors, d.Deficient) → N.Pseudoperfect
  | 0, lo, A, N, g, h, hA, hP0, hlo, hg1, hg2, hgm, hho, hab, hdef => by
    obtain ⟨r, f, rfl, hr, hrlo, hrA, hf, hPP, hr0⟩ := h
    exact finish hA hP0 hPP hr0 hr hrA (by omega) hf hg1 hg2 hgm hho hab hdef
  | k + 1, lo, A, N, g, h, hA, hP0, hlo, hg1, hg2, hgm, hho, hab, hdef => by
    obtain ⟨q, e, hq, hqlo, hqA, he, ht⟩ := h
    have c := carry (e := e) hq hqA hg1 hg2
    have hX : 1 ≤ q ^ e := Nat.one_le_pow _ _ hq.pos
    exact gcd_tail k (q + 2) (A * q ^ e) N g ht (le_trans hA (Nat.le_mul_of_pos_right A hX))
      (Dvd.dvd.mul_right hP0 _) (by omega) c.1 c.2 hgm hho hab hdef

private lemma geo_sig (s f : ℕ) : s * sigmaPE (s + 1) f + 1 = (s + 1) * (s + 1) ^ f := by
  induction f with
  | zero => simp [sigmaPE]
  | succ f ih => rw [sigmaPE_succ_eq, pow_succ', ← ih]; ring

private lemma abund_key {A S r f : ℕ} (hr : 2 ≤ r) (hS : S < 2 * A)
    (K1 : 2 * (A * r ^ f) < S * sigmaPE r f) : r * (2 * A - S) < 2 * A := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hg := geo_sig s f
  have hs : 0 < s := by omega
  have k1 : s * (2 * (A * (s + 1) ^ f)) < s * (S * sigmaPE (s + 1) f) := Nat.mul_lt_mul_of_pos_left K1 hs
  have k2 : s * (S * sigmaPE (s + 1) f) ≤ S * ((s + 1) * (s + 1) ^ f) := by
    rw [show s * (S * sigmaPE (s + 1) f) = S * (s * sigmaPE (s + 1) f) by ring]
    exact Nat.mul_le_mul_left S (by omega)
  have k3 : (2 * A * s) * (s + 1) ^ f < (S * (s + 1)) * (s + 1) ^ f := by
    calc (2 * A * s) * (s + 1) ^ f = s * (2 * (A * (s + 1) ^ f)) := by ring
      _ < s * (S * sigmaPE (s + 1) f) := k1
      _ ≤ S * ((s + 1) * (s + 1) ^ f) := k2
      _ = (S * (s + 1)) * (s + 1) ^ f := by ring
  have hkey := Nat.lt_of_mul_lt_mul_right k3
  have e1 : (s + 1) * (2 * A - S) + (s + 1) * S = 2 * A * s + 2 * A := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hS.le]; ring
  have e2 : S * (s + 1) = (s + 1) * S := by ring
  omega

private lemma floop_ok {S A r cap : ℕ} (hr : 1 ≤ r) : ∀ (n f F : ℕ),
    floop S A r cap n (r ^ f) (sigmaPE r f) = true → f ≤ F → r ^ F ≤ cap →
    bad (S * sigmaPE r F - 2 * (A * r ^ F)) = false
  | 0, f, F, h, _, _ => by simp [floop] at h
  | n + 1, f, F, h, hfF, hF => by
    simp only [floop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    rcases h with h | ⟨h1, h2⟩
    · exfalso
      have := Nat.pow_le_pow_right hr hfF
      omega
    · rcases Nat.eq_or_lt_of_le hfF with rfl | hlt
      · exact h1
      · rw [← pow_succ, ← sigmaPE_succ_eq] at h2
        exact floop_ok hr n (f + 1) F h2 hlt hF

private lemma leaf_bad {lo cap S A r f : ℕ} (hr2 : 2 ≤ r) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
    (hS : S < 2 * A) (K1 : 2 * (A * r ^ f) < S * sigmaPE r f) (K2 : 2 ≤ f → S * (r + 1) < 2 * (A * r))
    (hok : leafOK lo cap S A = true) :
    4 * r + 61 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
  have hkey := abund_key hr2 hS K1
  have hrf : r ≤ r ^ f := Nat.le_self_pow hf.ne' r
  unfold leafOK at hok
  generalize hdd : 2 * A - S = d at hok hkey
  have hd0 : 0 < d := by omega
  have hrd : r ≤ (2 * A - 1) / d := (Nat.le_div_iff_mul_le hd0).mpr (by omega)
  unfold leafD at hok
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with ((ha | hb) | hc) | ⟨⟨hD, hE⟩, hF⟩
  · omega
  · omega
  · omega
  have hmin : r ≤ min cap ((2 * A - 1) / d) := le_min (by omega) hrd
  have hJ := Nat.mul_le_mul_left 4 hmin
  refine ⟨by omega, ?_⟩
  have e3 : 2 * (A * r) = r * d + r * S := by
    rw [← Nat.mul_add, show d + S = 2 * A by omega]; ring
  have e4 : S * (r + 1) = r * S + S := by ring
  have hrd0 : 0 < r * d := Nat.mul_pos (by omega) hd0
  rcases Nat.lt_or_ge f 2 with hf1 | hf2
  · obtain rfl : f = 1 := by omega
    rw [pow_one, sigmaPE_one] at K1 ⊢
    rw [pow_one] at hcap
    generalize hg : S * (r + 1) - 2 * (A * r) = gap
    have hgS : gap + r * d = S := by omega
    cases hb : bad gap
    · rfl
    · exfalso
      have hm : gap ∈ holes := List.contains_iff_mem.mp hb
      have h2 := List.all_eq_true.mp hE gap hm
      rw [show S - gap = r * d by omega, Nat.mul_mod_left, Nat.mul_div_cancel r hd0] at h2
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_true_eq_false, or_false] at h2
      rcases h2 with (h | h) | h <;> omega
  · have k2 := K2 hf2
    have hSr : S < r * d := by omega
    have hm := Nat.mod_add_div S d
    have hml := Nat.mod_lt S hd0
    have hlt1 : S / d < r := (Nat.div_lt_iff_lt_mul hd0).mpr hSr
    have hreq : S / d + 1 = r := by
      by_contra hne
      have c1 : S / d + 2 ≤ r := by omega
      have c2 := Nat.mul_le_mul_right d c1
      have c3 : (S / d + 2) * d = d * (S / d) + 2 * d := by ring
      omega
    rcases hF with (hF | hF) | hF
    · have c1 : d * (S / d) < d * r := by rw [Nat.mul_comm d r]; omega
      have c2 : d * r < d * (S / d + 1) := by rw [Nat.mul_comm d r, Nat.mul_add, Nat.mul_one]; omega
      have := Nat.lt_of_mul_lt_mul_left c1
      have := Nat.lt_of_mul_lt_mul_left c2
      omega
    · omega
    · rw [hreq] at hF
      have hs2 : 1 + r * (r + 1) = sigmaPE r 2 := by rw [sigmaPE_succ_eq, sigmaPE_one]
      rw [hs2] at hF
      exact floop_ok (by omega) 100 2 f hF hf2 hcap

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 280989735 ≤ A) (hP0 : 280989735 ∣ A) (hP : PP A)
    (hr0 : 1939 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
    (hQ : 61 ≤ lo) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
    (hok : leafOK lo cap (∑ d ∈ A.divisors, d) A = true)
    (hab : (A * r ^ f).Abundant) (hdef : ∀ d ∈ (A * r ^ f).properDivisors, d.Deficient) :
    (A * r ^ f).Pseudoperfect := by
  have hr2 := hr.two_le
  have hApos : 0 < A := by omega
  have hrf : r ≤ r ^ f := Nat.le_self_pow hf.ne' r
  have hNpos : 0 < A * r ^ f := Nat.mul_pos hApos (by omega)
  have hAmem : A ∈ (A * r ^ f).properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨dvd_mul_right _ _, ?_⟩
    have := Nat.mul_le_mul_left A (show 2 ≤ r ^ f by omega)
    omega
  have hAdef := hdef _ hAmem
  unfold Nat.Deficient at hAdef
  have hsA := sum_div_split hApos
  have hσN := sig_mul_pow hr hrA f
  unfold Nat.Abundant at hab
  have hsN := sum_div_split hNpos
  have K1 : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by omega
  have K2 : 2 ≤ f → (∑ d ∈ A.divisors, d) * (r + 1) < 2 * (A * r) := by
    intro hf2
    have hBpos : 0 < A * r := Nat.mul_pos hApos (by omega)
    have hBmem : A * r ∈ (A * r ^ f).properDivisors := by
      rw [Nat.mem_properDivisors]
      have k1 : r ^ 2 ≤ r ^ f := Nat.pow_le_pow_right (by omega) hf2
      have k2 : r * 2 ≤ r ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left r hr2
      refine ⟨Nat.mul_dvd_mul_left A (dvd_pow_self r (by omega)), ?_⟩
      have := Nat.mul_le_mul_left A (show r * 2 ≤ r ^ f by omega)
      rw [show A * (r * 2) = A * r * 2 by ring] at this
      omega
    have hBdef := hdef _ hBmem
    unfold Nat.Deficient at hBdef
    have hsB := sum_div_split hBpos
    have hσB := sig_mul_pow hr hrA 1
    rw [pow_one, sigmaPE_one] at hσB
    omega
  rw [hσN] at K1
  obtain ⟨h1, hbad⟩ := leaf_bad hr2 hlo hf hcap (by omega) K1 K2 hok
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 f
  have hP0N : 280989735 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 280989735 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 31 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
  · obtain ⟨U, hU, hUs⟩ := hPN _ hbig (by omega)
    exact pseudoperfect_of_complement hNpos K1' hU hUs
  · rw [← hσN] at hbad
    obtain ⟨U, hU, hUs⟩ := small_rep hP0N hP0le (by omega) hbad
    exact pseudoperfect_of_complement hNpos K1' hU hUs

private lemma tD_pos : ∀ (k q : ℕ), 2 ≤ q → 0 < tD q k
  | 0, q, h => by simp only [tD]; omega
  | k + 1, q, h => by simp only [tD]; exact Nat.mul_pos (by omega) (tD_pos k (q + 2) (by omega))

private lemma sig_ratio {q l : ℕ} (e : ℕ) (hl : 2 ≤ l) (hlq : l ≤ q) :
    sigmaPE q e * (l - 1) ≤ q ^ e * l := by
  obtain ⟨s, rfl⟩ : ∃ s, q = s + 1 := ⟨q - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  have hg := geo_sig s e
  rw [Nat.add_sub_cancel]
  have hms : m * (s + 1) ≤ (m + 1) * s := by nlinarith
  have k1 : sigmaPE (s + 1) e * m * (s + 1) ≤ (m + 1) * (s * sigmaPE (s + 1) e) := by
    calc sigmaPE (s + 1) e * m * (s + 1) = sigmaPE (s + 1) e * (m * (s + 1)) := by ring
      _ ≤ sigmaPE (s + 1) e * ((m + 1) * s) := Nat.mul_le_mul_left _ hms
      _ = (m + 1) * (s * sigmaPE (s + 1) e) := by ring
  have k2 : (m + 1) * (s * sigmaPE (s + 1) e) < (m + 1) * ((s + 1) * (s + 1) ^ e) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have k3 : (sigmaPE (s + 1) e * m) * (s + 1) < ((s + 1) ^ e * (m + 1)) * (s + 1) := by
    calc (sigmaPE (s + 1) e * m) * (s + 1) ≤ (m + 1) * (s * sigmaPE (s + 1) e) := k1
      _ < (m + 1) * ((s + 1) * (s + 1) ^ e) := k2
      _ = ((s + 1) ^ e * (m + 1)) * (s + 1) := by ring
  exact (Nat.lt_of_mul_lt_mul_right k3).le

private lemma tail_sig : ∀ (k lo A N : ℕ), tailC k lo A N → 0 < A → ∀ l, 2 ≤ l → l ≤ lo →
    (∑ d ∈ N.divisors, d) * (A * tD l k) ≤ (∑ d ∈ A.divisors, d) * (N * tN l k)
  | 0, lo, A, N, h, hA, l, hl, hllo => by
    obtain ⟨r, f, rfl, hr, hlo, hrA, hf, -, -⟩ := h
    rw [sig_mul_pow hr hrA f]
    have kr := sig_ratio f hl (hllo.trans hlo)
    simp only [tD, tN]
    calc (∑ d ∈ A.divisors, d) * sigmaPE r f * (A * (l - 1))
        = (∑ d ∈ A.divisors, d) * A * (sigmaPE r f * (l - 1)) := by ring
      _ ≤ (∑ d ∈ A.divisors, d) * A * (r ^ f * l) := Nat.mul_le_mul_left _ kr
      _ = (∑ d ∈ A.divisors, d) * (A * r ^ f * l) := by ring
  | k + 1, lo, A, N, h, hA, l, hl, hllo => by
    obtain ⟨q, e, hq, hqlo, hqA, he, ht⟩ := h
    have hpos : 0 < q ^ e := pow_pos hq.pos e
    have ih := tail_sig k (q + 2) (A * q ^ e) N ht (Nat.mul_pos hA hpos) (l + 2) (by omega) (by omega)
    rw [sig_mul_pow hq hqA e] at ih
    have kr := sig_ratio e hl (hllo.trans hqlo)
    simp only [tD, tN]
    have k1 : (∑ d ∈ N.divisors, d) * (A * ((l - 1) * tD (l + 2) k)) * q ^ e ≤
        (∑ d ∈ A.divisors, d) * (N * (l * tN (l + 2) k)) * q ^ e := by
      calc (∑ d ∈ N.divisors, d) * (A * ((l - 1) * tD (l + 2) k)) * q ^ e
          = (∑ d ∈ N.divisors, d) * (A * q ^ e * tD (l + 2) k) * (l - 1) := by ring
        _ ≤ (∑ d ∈ A.divisors, d) * sigmaPE q e * (N * tN (l + 2) k) * (l - 1) := Nat.mul_le_mul_right _ ih
        _ = (∑ d ∈ A.divisors, d) * (N * tN (l + 2) k) * (sigmaPE q e * (l - 1)) := by ring
        _ ≤ (∑ d ∈ A.divisors, d) * (N * tN (l + 2) k) * (q ^ e * l) := Nat.mul_le_mul_left _ kr
        _ = (∑ d ∈ A.divisors, d) * (N * (l * tN (l + 2) k)) * q ^ e := by ring
    exact Nat.le_of_mul_le_mul_right k1 hpos

private lemma ab_cut {k lo A N : ℕ} (ht : tailC k lo A N) (hA : 0 < A) (hlo : 2 ≤ lo)
    (hc : (∑ d ∈ A.divisors, d) * tN lo k ≤ 2 * A * tD lo k) (hab : N.Abundant) : False := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Nat.Abundant] at hab
  have h1 := tail_sig k lo A N ht hA lo hlo le_rfl
  have hD := tD_pos k lo hlo
  have hs := sum_div_split hN
  unfold Nat.Abundant at hab
  have h2 : (∑ d ∈ N.divisors, d) * (A * tD lo k) ≤ (2 * N) * (A * tD lo k) := by
    calc (∑ d ∈ N.divisors, d) * (A * tD lo k) ≤ (∑ d ∈ A.divisors, d) * (N * tN lo k) := h1
      _ = N * ((∑ d ∈ A.divisors, d) * tN lo k) := by ring
      _ ≤ N * (2 * A * tD lo k) := Nat.mul_le_mul_left _ hc
      _ = (2 * N) * (A * tD lo k) := by ring
  have h3 := Nat.le_of_mul_le_mul_right h2 (Nat.mul_pos hA hD)
  omega

private def tailA : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, lo, A, N => ∃ r f, N = A * r ^ f ∧ r.Prime ∧ lo ≤ r ∧ ¬ r ∣ A ∧ 0 < f
  | k + 1, lo, A, N => ∃ q e, q.Prime ∧ lo ≤ q ∧ ¬ q ∣ A ∧ 0 < e ∧ tailA k (q + 2) (A * q ^ e) N

private lemma tail_sigA : ∀ (k lo A N : ℕ), tailA k lo A N → 0 < A → ∀ l, 2 ≤ l → l ≤ lo →
    (∑ d ∈ N.divisors, d) * (A * tD l k) ≤ (∑ d ∈ A.divisors, d) * (N * tN l k)
  | 0, lo, A, N, h, hA, l, hl, hllo => by
    obtain ⟨r, f, rfl, hr, hlo, hrA, hf⟩ := h
    rw [sig_mul_pow hr hrA f]
    have kr := sig_ratio f hl (hllo.trans hlo)
    simp only [tD, tN]
    calc (∑ d ∈ A.divisors, d) * sigmaPE r f * (A * (l - 1))
        = (∑ d ∈ A.divisors, d) * A * (sigmaPE r f * (l - 1)) := by ring
      _ ≤ (∑ d ∈ A.divisors, d) * A * (r ^ f * l) := Nat.mul_le_mul_left _ kr
      _ = (∑ d ∈ A.divisors, d) * (A * r ^ f * l) := by ring
  | k + 1, lo, A, N, h, hA, l, hl, hllo => by
    obtain ⟨q, e, hq, hqlo, hqA, he, ht⟩ := h
    have hpos : 0 < q ^ e := pow_pos hq.pos e
    have ih := tail_sigA k (q + 2) (A * q ^ e) N ht (Nat.mul_pos hA hpos) (l + 2) (by omega) (by omega)
    rw [sig_mul_pow hq hqA e] at ih
    have kr := sig_ratio e hl (hllo.trans hqlo)
    simp only [tD, tN]
    have k1 : (∑ d ∈ N.divisors, d) * (A * ((l - 1) * tD (l + 2) k)) * q ^ e ≤
        (∑ d ∈ A.divisors, d) * (N * (l * tN (l + 2) k)) * q ^ e := by
      calc (∑ d ∈ N.divisors, d) * (A * ((l - 1) * tD (l + 2) k)) * q ^ e
          = (∑ d ∈ N.divisors, d) * (A * q ^ e * tD (l + 2) k) * (l - 1) := by ring
        _ ≤ (∑ d ∈ A.divisors, d) * sigmaPE q e * (N * tN (l + 2) k) * (l - 1) := Nat.mul_le_mul_right _ ih
        _ = (∑ d ∈ A.divisors, d) * (N * tN (l + 2) k) * (sigmaPE q e * (l - 1)) := by ring
        _ ≤ (∑ d ∈ A.divisors, d) * (N * tN (l + 2) k) * (q ^ e * l) := Nat.mul_le_mul_left _ kr
        _ = (∑ d ∈ A.divisors, d) * (N * (l * tN (l + 2) k)) * q ^ e := by ring
    exact Nat.le_of_mul_le_mul_right k1 hpos

private lemma ab_cutA {k lo A N : ℕ} (ht : tailA k lo A N) (hA : 0 < A) (hlo : 2 ≤ lo)
    (hc : (∑ d ∈ A.divisors, d) * tN lo k ≤ 2 * A * tD lo k) (hab : N.Abundant) : False := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Nat.Abundant] at hab
  have h1 := tail_sigA k lo A N ht hA lo hlo le_rfl
  have hD := tD_pos k lo hlo
  have hs := sum_div_split hN
  unfold Nat.Abundant at hab
  have h2 : (∑ d ∈ N.divisors, d) * (A * tD lo k) ≤ (2 * N) * (A * tD lo k) := by
    calc (∑ d ∈ N.divisors, d) * (A * tD lo k) ≤ (∑ d ∈ A.divisors, d) * (N * tN lo k) := h1
      _ = N * ((∑ d ∈ A.divisors, d) * tN lo k) := by ring
      _ ≤ N * (2 * A * tD lo k) := Nat.mul_le_mul_left _ hc
      _ = (2 * N) * (A * tD lo k) := by ring
  have h3 := Nat.le_of_mul_le_mul_right h2 (Nat.mul_pos hA hD)
  omega

private lemma gBB_sound : ∀ (k lo cap A N : ℕ), gBB k lo cap (∑ d ∈ A.divisors, d) A = true →
    tailC k lo A N → N / A ≤ cap → 280989735 ≤ A → 280989735 ∣ A → 61 ≤ lo → 63 ≤ lo + 2 * k →
    lo % 2 = 1 → N.Abundant → (∀ d ∈ N.properDivisors, d.Deficient) → N.Pseudoperfect := by
  intro k
  induction k with
  | zero =>
    intro lo cap A N h ht hcap hA hP0 hQ hR hodd hab hdef
    obtain ⟨r, f, rfl, hr, hlo, hrA, hf, hPP, hr0⟩ := ht
    have hApos : 0 < A := by omega
    rw [Nat.mul_div_cancel_left _ hApos] at hcap
    rw [gBB] at h
    exact leaf_sound hA hP0 hPP hr0 hr hrA hQ hlo hf hcap h hab hdef
  | succ k ih =>
    intro lo cap A N h ht hcap hA hP0 hQ hR hodd hab hdef
    have hApos : 0 < A := by omega
    obtain ⟨q, e, hq, hqlo, hqA, he, ht'⟩ := ht
    obtain ⟨M, hNM, hM⟩ := tail_low k (q + 2) (A * q ^ e) N ht'
    have hpos : 0 < q ^ e := pow_pos hq.pos e
    have hNdiv : N / A = q ^ e * M := by rw [hNM, mul_assoc, Nat.mul_div_cancel_left _ hApos]
    rw [hNdiv] at hcap
    have hqk : q ^ (k + 1) ≤ M := le_trans (Nat.pow_le_pow_left (by omega) _) hM
    have hM2 : 2 ≤ M := le_trans (by omega) (le_trans (Nat.le_self_pow (Nat.succ_ne_zero k) (q + 2)) hM)
    have hσq := sig_mul_pow hq hqA e
    have hdvN : A * q ^ e ∣ N := ⟨M, hNM⟩
    have hltN : A * q ^ e < N := by
      have := Nat.mul_le_mul_left (A * q ^ e) hM2
      have := Nat.mul_pos hApos hpos
      rw [hNM]; omega
    have hqodd : q % 2 = 1 := by
      by_contra hc
      have h2 : 2 ∣ q := by omega
      rcases hq.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
    have hAq : 280989735 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
    have final_e : gtest ((∑ d ∈ A.divisors, d) * sigmaPE q e) (A * q ^ e) = true ∨
        gBB k (q + 2) (cap / q ^ e) ((∑ d ∈ A.divisors, d) * sigmaPE q e) (A * q ^ e) = true →
        N.Pseudoperfect := by
      intro hh
      rw [← hσq] at hh
      rcases hh with hg | hg
      · unfold gtest at hg
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hg
        rcases hg with hg | ⟨hgm, hho⟩
        · exact (nd_contra hdef hdvN hltN hg).elim
        · exact gcd_tail k (q + 2) (A * q ^ e) N _ ht' hAq (Dvd.dvd.mul_right hP0 _) (by omega)
            (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) hgm hho hab hdef
      · refine ih (q + 2) (cap / q ^ e) (A * q ^ e) N hg ht' ?_ hAq (Dvd.dvd.mul_right hP0 _)
          (by omega) (by omega) (by omega) hab hdef
        rw [hNM, Nat.mul_div_cancel_left _ (Nat.mul_pos hApos hpos), Nat.le_div_iff_mul_le hpos,
          Nat.mul_comm]
        exact hcap
    have keyE : ∀ (n e' pw s : ℕ), pw = q ^ e' → s = sigmaPE q e' → 0 < e' → e' ≤ e →
        eloop (gBB k) (k + 1) q cap (∑ d ∈ A.divisors, d) A n pw s = true → N.Pseudoperfect := by
      intro n
      induction n with
      | zero => intro e' pw s _ _ _ _ h; simp [eloop] at h
      | succ n ihn =>
        intro e' pw s hpw hs he0 hee h
        subst hpw hs
        simp only [eloop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with h | ⟨h1, h2⟩
        · exfalso
          have c1 : q ^ e' ≤ q ^ e := Nat.pow_le_pow_right hq.pos hee
          have c2 := Nat.mul_le_mul c1 hqk
          omega
        · rcases Nat.eq_or_lt_of_le hee with heq | hlt
          · subst heq
            exact final_e h1
          · exact ihn (e' + 1) _ _ (pow_succ q e').symm (sigmaPE_succ_eq q e').symm (by omega) hlt h2
    have keyQ : ∀ (n q' : ℕ), q' % 2 = 1 → lo ≤ q' → q' ≤ q →
        qloop (gBB k) (k + 1) n q' cap (∑ d ∈ A.divisors, d) A = true → N.Pseudoperfect := by
      intro n
      induction n with
      | zero => intro q' _ _ _ h; simp [qloop] at h
      | succ n ihn =>
        intro q' hq'o hlq' hq'q h
        simp only [qloop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with (h | hc) | ⟨h1, h2⟩
        · exfalso
          have c1 : q' ^ (k + 1 + 1) ≤ q ^ (k + 1 + 1) := Nat.pow_le_pow_left hq'q _
          have c2 : q ^ (k + 1 + 1) ≤ q ^ e * M := by
            rw [pow_succ']
            exact Nat.mul_le_mul (Nat.le_self_pow he.ne' q) hqk
          omega
        · exact (ab_cut (k := k + 1) (lo := q') ⟨q, e, hq, hq'q, hqA, he, ht'⟩ hApos (by omega) hc hab).elim
        · rcases Nat.eq_or_lt_of_le hq'q with heq | hlt
          · subst heq
            rcases h1 with h1 | h1
            · rw [sv_false hq] at h1; exact absurd h1 (by decide)
            · exact keyE 100 1 _ _ (pow_one _).symm (sigmaPE_one _).symm one_pos he h1
          · exact ihn (q' + 2) (by omega) (by omega) (by omega) h2
    rw [gBB] at h
    exact keyQ 100000 lo hodd le_rfl hqlo h

/- The link: n = 3^b0 * 7^b1 * 13^b2 * 19^b3 times 4 further primes, the first at least 33. -/

private def PF (b1 b2 b3 b4 b5 : ℕ) : ℕ := 15 * 13 ^ b1 * 23 ^ b2 * 31 ^ b3 * 43 ^ b4 * 47 ^ b5

private def SF (b1 b2 b3 b4 b5 : ℕ) : ℕ :=
  24 * sigmaPE 13 b1 * sigmaPE 23 b2 * sigmaPE 31 b3 * sigmaPE 43 b4 * sigmaPE 47 b5

private lemma sigPF (b1 b2 b3 b4 b5 : ℕ) : ∑ d ∈ (PF b1 b2 b3 b4 b5).divisors, d = SF b1 b2 b3 b4 b5 := by
  unfold PF SF
  rw [sig_mul_pow (A := 15 * 13 ^ b1 * 23 ^ b2 * 31 ^ b3 * 43 ^ b4) (q := 47) (by norm_num)
      (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (by norm_num)
        (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)))
        (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b5,
    sig_mul_pow (A := 15 * 13 ^ b1 * 23 ^ b2 * 31 ^ b3) (q := 43) (by norm_num)
      (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (by norm_num)
        (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)))
        (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b4,
    sig_mul_pow (A := 15 * 13 ^ b1 * 23 ^ b2) (q := 31) (by norm_num)
      (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (by norm_num)
        (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b3,
    sig_mul_pow (A := 15 * 13 ^ b1) (q := 23) (by norm_num)
      (ndvd_mul2 (by norm_num) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 15) (q := 13) (by norm_num) (by norm_num) b1,
    show ∑ d ∈ (15 : ℕ).divisors, d = 24 by decide]

private lemma ndvdPF {b1 b2 b3 b4 b5 q : ℕ} (hq : q.Prime) (h : 47 < q) : ¬ q ∣ PF b1 b2 b3 b4 b5 := by
  unfold PF
  exact ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq
    (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)
    (ndvd_pow hq (by norm_num) (by omega)))
    (ndvd_pow hq (by norm_num) (by omega)))
    (ndvd_pow hq (by norm_num) (by omega)))
    (ndvd_pow hq (by norm_num) (by omega)))
    (ndvd_pow hq (by norm_num) (by omega))

private lemma P0_le {b1 b2 b3 b4 b5 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hb5 : 1 ≤ b5) :
    280989735 ≤ PF b1 b2 b3 b4 b5 := by
  unfold PF
  calc (280989735 : ℕ) = 15 * 13 ^ 1 * 23 ^ 1 * 31 ^ 1 * 43 ^ 1 * 47 ^ 1 := by norm_num
    _ ≤ 15 * 13 ^ b1 * 23 ^ b2 * 31 ^ b3 * 43 ^ b4 * 47 ^ b5 := by gcongr; all_goals omega

private lemma P0_dvd {b1 b2 b3 b4 b5 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hb5 : 1 ≤ b5) :
    280989735 ∣ PF b1 b2 b3 b4 b5 := by
  unfold PF
  rw [show (280989735 : ℕ) = 15 * 13 ^ 1 * 23 ^ 1 * 31 ^ 1 * 43 ^ 1 * 47 ^ 1 by norm_num]
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _)
    (pow_dvd_pow 13 hb1)) (pow_dvd_pow 23 hb2)) (pow_dvd_pow 31 hb3))
    (pow_dvd_pow 43 hb4)) (pow_dvd_pow 47 hb5)

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def caseOK (b1 b2 b3 b4 b5 q e : ℕ) : Bool :=
  !decide (PF b1 b2 b3 b4 b5 * q ^ e * RQ q < 10 ^ 21) ||
  decide (SF b1 b2 b3 b4 b5 * sigmaPE q e * tN (q + 2) 1 ≤ 2 * (PF b1 b2 b3 b4 b5 * q ^ e) * tD (q + 2) 1) ||
  (decide (5 * q + 70 ≤ PF b1 b2 b3 b4 b5) && (
  (decide (31 ≤ Nat.gcd (SF b1 b2 b3 b4 b5 * sigmaPE q e) (2 * (PF b1 b2 b3 b4 b5 * q ^ e))) &&
    holesOK (Nat.gcd (SF b1 b2 b3 b4 b5 * sigmaPE q e) (2 * (PF b1 b2 b3 b4 b5 * q ^ e)))) ||
  gBB 1 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 b4 b5 * q ^ e)) (SF b1 b2 b3 b4 b5 * sigmaPE q e) (PF b1 b2 b3 b4 b5 * q ^ e)))

private def qsR (b1 b2 b3 b4 b5 lo cnt : ℕ) : Bool :=
  (List.range' lo cnt 2).all (fun q => smallDiv q || (List.range' 1 6).all (fun e => caseOK b1 b2 b3 b4 b5 q e))

private def qsOK (b1 b2 b3 b4 b5 : ℕ) : Bool :=
  [61, 73, 79].all (fun q => (List.range' 1 5).all (fun e => caseOK b1 b2 b3 b4 b5 q e))

private def boxOK (b1 b2 b3 b4 b5 : ℕ) : Bool :=
  !decide (PF b1 b2 b3 b4 b5 * 249795 < 10 ^ 21) || decide (2 * PF b1 b2 b3 b4 b5 ≤ SF b1 b2 b3 b4 b5) ||
    (baseOK (PF b1 b2 b3 b4 b5) (SF b1 b2 b3 b4 b5) [(3, 1), (5, 1), (13, b1), (23, b2), (31, b3), (43, b4), (47, b5)] && qsOK b1 b2 b3 b4 b5)

private def X0 : PLift (boxOK 1 1 1 1 1 = true) := ⟨by decide +kernel⟩
private def X1 : PLift (boxOK 1 1 1 1 2 = true) := ⟨by decide +kernel⟩
private def X2 : PLift (boxOK 1 1 1 1 3 = true) := ⟨by decide +kernel⟩
private def X3 : PLift (boxOK 1 1 1 1 4 = true) := ⟨by decide +kernel⟩
private def X4 : PLift (boxOK 1 1 1 1 5 = true) := ⟨by decide +kernel⟩
private def X5 : PLift (boxOK 1 1 1 2 1 = true) := ⟨by decide +kernel⟩
private def X6 : PLift (boxOK 1 1 1 2 2 = true) := ⟨by decide +kernel⟩
private def X7 : PLift (boxOK 1 1 1 2 3 = true) := ⟨by decide +kernel⟩
private def X8 : PLift (boxOK 1 1 1 2 4 = true) := ⟨by decide +kernel⟩
private def X9 : PLift (boxOK 1 1 1 3 1 = true) := ⟨by decide +kernel⟩
private def X10 : PLift (boxOK 1 1 1 3 2 = true) := ⟨by decide +kernel⟩
private def X11 : PLift (boxOK 1 1 1 3 3 = true) := ⟨by decide +kernel⟩
private def X12 : PLift (boxOK 1 1 1 4 1 = true) := ⟨by decide +kernel⟩
private def X13 : PLift (boxOK 1 1 1 4 2 = true) := ⟨by decide +kernel⟩
private def X14 : PLift (boxOK 1 1 1 5 1 = true) := ⟨by decide +kernel⟩
private def X15 : PLift (boxOK 1 1 2 1 1 = true) := ⟨by decide +kernel⟩
private def X16 : PLift (boxOK 1 1 2 1 2 = true) := ⟨by decide +kernel⟩
private def X17 : PLift (boxOK 1 1 2 1 3 = true) := ⟨by decide +kernel⟩
private def X18 : PLift (boxOK 1 1 2 1 4 = true) := ⟨by decide +kernel⟩
private def X19 : PLift (boxOK 1 1 2 2 1 = true) := ⟨by decide +kernel⟩
private def X20 : PLift (boxOK 1 1 2 2 2 = true) := ⟨by decide +kernel⟩
private def X21 : PLift (boxOK 1 1 2 2 3 = true) := ⟨by decide +kernel⟩
private def X22 : PLift (boxOK 1 1 2 3 1 = true) := ⟨by decide +kernel⟩
private def X23 : PLift (boxOK 1 1 2 3 2 = true) := ⟨by decide +kernel⟩
private def X24 : PLift (boxOK 1 1 2 4 1 = true) := ⟨by decide +kernel⟩
private def X25 : PLift (boxOK 1 1 3 1 1 = true) := ⟨by decide +kernel⟩
private def X26 : PLift (boxOK 1 1 3 1 2 = true) := ⟨by decide +kernel⟩
private def X27 : PLift (boxOK 1 1 3 1 3 = true) := ⟨by decide +kernel⟩
private def X28 : PLift (boxOK 1 1 3 2 1 = true) := ⟨by decide +kernel⟩
private def X29 : PLift (boxOK 1 1 3 2 2 = true) := ⟨by decide +kernel⟩
private def X30 : PLift (boxOK 1 1 3 3 1 = true) := ⟨by decide +kernel⟩
private def X31 : PLift (boxOK 1 1 4 1 1 = true) := ⟨by decide +kernel⟩
private def X32 : PLift (boxOK 1 1 4 1 2 = true) := ⟨by decide +kernel⟩
private def X33 : PLift (boxOK 1 1 4 2 1 = true) := ⟨by decide +kernel⟩
private def X34 : PLift (boxOK 1 1 5 1 1 = true) := ⟨by decide +kernel⟩
private def X35 : PLift (boxOK 1 2 1 1 1 = true) := ⟨by decide +kernel⟩
private def X36 : PLift (boxOK 1 2 1 1 2 = true) := ⟨by decide +kernel⟩
private def X37 : PLift (boxOK 1 2 1 1 3 = true) := ⟨by decide +kernel⟩
private def X38 : PLift (boxOK 1 2 1 1 4 = true) := ⟨by decide +kernel⟩
private def X39 : PLift (boxOK 1 2 1 2 1 = true) := ⟨by decide +kernel⟩
private def X40 : PLift (boxOK 1 2 1 2 2 = true) := ⟨by decide +kernel⟩
private def X41 : PLift (boxOK 1 2 1 2 3 = true) := ⟨by decide +kernel⟩
private def X42 : PLift (boxOK 1 2 1 3 1 = true) := ⟨by decide +kernel⟩
private def X43 : PLift (boxOK 1 2 1 3 2 = true) := ⟨by decide +kernel⟩
private def X44 : PLift (boxOK 1 2 1 4 1 = true) := ⟨by decide +kernel⟩
private def X45 : PLift (boxOK 1 2 2 1 1 = true) := ⟨by decide +kernel⟩
private def X46 : PLift (boxOK 1 2 2 1 2 = true) := ⟨by decide +kernel⟩
private def X47 : PLift (boxOK 1 2 2 1 3 = true) := ⟨by decide +kernel⟩
private def X48 : PLift (boxOK 1 2 2 2 1 = true) := ⟨by decide +kernel⟩
private def X49 : PLift (boxOK 1 2 2 2 2 = true) := ⟨by decide +kernel⟩
private def X50 : PLift (boxOK 1 2 2 3 1 = true) := ⟨by decide +kernel⟩
private def X51 : PLift (boxOK 1 2 3 1 1 = true) := ⟨by decide +kernel⟩
private def X52 : PLift (boxOK 1 2 3 1 2 = true) := ⟨by decide +kernel⟩
private def X53 : PLift (boxOK 1 2 3 2 1 = true) := ⟨by decide +kernel⟩
private def X54 : PLift (boxOK 1 2 4 1 1 = true) := ⟨by decide +kernel⟩
private def X55 : PLift (boxOK 1 3 1 1 1 = true) := ⟨by decide +kernel⟩
private def X56 : PLift (boxOK 1 3 1 1 2 = true) := ⟨by decide +kernel⟩
private def X57 : PLift (boxOK 1 3 1 1 3 = true) := ⟨by decide +kernel⟩
private def X58 : PLift (boxOK 1 3 1 2 1 = true) := ⟨by decide +kernel⟩
private def X59 : PLift (boxOK 1 3 1 2 2 = true) := ⟨by decide +kernel⟩
private def X60 : PLift (boxOK 1 3 1 3 1 = true) := ⟨by decide +kernel⟩
private def X61 : PLift (boxOK 1 3 2 1 1 = true) := ⟨by decide +kernel⟩
private def X62 : PLift (boxOK 1 3 2 1 2 = true) := ⟨by decide +kernel⟩
private def X63 : PLift (boxOK 1 3 2 2 1 = true) := ⟨by decide +kernel⟩
private def X64 : PLift (boxOK 1 3 3 1 1 = true) := ⟨by decide +kernel⟩
private def X65 : PLift (boxOK 1 4 1 1 1 = true) := ⟨by decide +kernel⟩
private def X66 : PLift (boxOK 1 4 1 1 2 = true) := ⟨by decide +kernel⟩
private def X67 : PLift (boxOK 1 4 1 2 1 = true) := ⟨by decide +kernel⟩
private def X68 : PLift (boxOK 1 4 2 1 1 = true) := ⟨by decide +kernel⟩
private def X69 : PLift (boxOK 1 4 3 1 1 = true) := ⟨by decide +kernel⟩
private def X70 : PLift (boxOK 1 5 1 1 1 = true) := ⟨by decide +kernel⟩
private def X71 : PLift (boxOK 1 5 1 1 2 = true) := ⟨by decide +kernel⟩
private def X72 : PLift (boxOK 1 5 1 2 1 = true) := ⟨by decide +kernel⟩
private def X73 : PLift (boxOK 1 5 2 1 1 = true) := ⟨by decide +kernel⟩
private def X74 : PLift (boxOK 1 6 1 1 1 = true) := ⟨by decide +kernel⟩
private def X75 : PLift (boxOK 2 1 1 1 1 = true) := ⟨by decide +kernel⟩
private def X76 : PLift (boxOK 2 1 1 1 2 = true) := ⟨by decide +kernel⟩
private def X77 : PLift (boxOK 2 1 1 1 3 = true) := ⟨by decide +kernel⟩
private def X78 : PLift (boxOK 2 1 1 1 4 = true) := ⟨by decide +kernel⟩
private def X79 : PLift (boxOK 2 1 1 2 1 = true) := ⟨by decide +kernel⟩
private def X80 : PLift (boxOK 2 1 1 2 2 = true) := ⟨by decide +kernel⟩
private def X81 : PLift (boxOK 2 1 1 2 3 = true) := ⟨by decide +kernel⟩
private def X82 : PLift (boxOK 2 1 1 3 1 = true) := ⟨by decide +kernel⟩
private def X83 : PLift (boxOK 2 1 1 3 2 = true) := ⟨by decide +kernel⟩
private def X84 : PLift (boxOK 2 1 1 4 1 = true) := ⟨by decide +kernel⟩
private def X85 : PLift (boxOK 2 1 2 1 1 = true) := ⟨by decide +kernel⟩
private def X86 : PLift (boxOK 2 1 2 1 2 = true) := ⟨by decide +kernel⟩
private def X87 : PLift (boxOK 2 1 2 1 3 = true) := ⟨by decide +kernel⟩
private def X88 : PLift (boxOK 2 1 2 2 1 = true) := ⟨by decide +kernel⟩
private def X89 : PLift (boxOK 2 1 2 2 2 = true) := ⟨by decide +kernel⟩
private def X90 : PLift (boxOK 2 1 2 3 1 = true) := ⟨by decide +kernel⟩
private def X91 : PLift (boxOK 2 1 3 1 1 = true) := ⟨by decide +kernel⟩
private def X92 : PLift (boxOK 2 1 3 1 2 = true) := ⟨by decide +kernel⟩
private def X93 : PLift (boxOK 2 1 3 2 1 = true) := ⟨by decide +kernel⟩
private def X94 : PLift (boxOK 2 1 4 1 1 = true) := ⟨by decide +kernel⟩
private def X95 : PLift (boxOK 2 1 5 1 1 = true) := ⟨by decide +kernel⟩
private def X96 : PLift (boxOK 2 2 1 1 1 = true) := ⟨by decide +kernel⟩
private def X97 : PLift (boxOK 2 2 1 1 2 = true) := ⟨by decide +kernel⟩
private def X98 : PLift (boxOK 2 2 1 1 3 = true) := ⟨by decide +kernel⟩
private def X99 : PLift (boxOK 2 2 1 2 1 = true) := ⟨by decide +kernel⟩
private def X100 : PLift (boxOK 2 2 1 2 2 = true) := ⟨by decide +kernel⟩
private def X101 : PLift (boxOK 2 2 1 3 1 = true) := ⟨by decide +kernel⟩
private def X102 : PLift (boxOK 2 2 2 1 1 = true) := ⟨by decide +kernel⟩
private def X103 : PLift (boxOK 2 2 2 1 2 = true) := ⟨by decide +kernel⟩
private def X104 : PLift (boxOK 2 2 2 2 1 = true) := ⟨by decide +kernel⟩
private def X105 : PLift (boxOK 2 2 3 1 1 = true) := ⟨by decide +kernel⟩
private def X106 : PLift (boxOK 2 2 3 1 2 = true) := ⟨by decide +kernel⟩
private def X107 : PLift (boxOK 2 2 3 2 1 = true) := ⟨by decide +kernel⟩
private def X108 : PLift (boxOK 2 2 4 1 1 = true) := ⟨by decide +kernel⟩
private def X109 : PLift (boxOK 2 3 1 1 1 = true) := ⟨by decide +kernel⟩
private def X110 : PLift (boxOK 2 3 1 1 2 = true) := ⟨by decide +kernel⟩
private def X111 : PLift (boxOK 2 3 1 2 1 = true) := ⟨by decide +kernel⟩
private def X112 : PLift (boxOK 2 3 1 2 2 = true) := ⟨by decide +kernel⟩
private def X113 : PLift (boxOK 2 3 1 3 1 = true) := ⟨by decide +kernel⟩
private def X114 : PLift (boxOK 2 3 2 1 1 = true) := ⟨by decide +kernel⟩
private def X115 : PLift (boxOK 2 3 2 1 2 = true) := ⟨by decide +kernel⟩
private def X116 : PLift (boxOK 2 3 2 2 1 = true) := ⟨by decide +kernel⟩
private def X117 : PLift (boxOK 2 3 3 1 1 = true) := ⟨by decide +kernel⟩
private def X118 : PLift (boxOK 2 4 1 1 1 = true) := ⟨by decide +kernel⟩
private def X119 : PLift (boxOK 2 4 1 1 2 = true) := ⟨by decide +kernel⟩
private def X120 : PLift (boxOK 2 4 1 2 1 = true) := ⟨by decide +kernel⟩
private def X121 : PLift (boxOK 2 4 2 1 1 = true) := ⟨by decide +kernel⟩
private def X122 : PLift (boxOK 2 5 1 1 1 = true) := ⟨by decide +kernel⟩
private def X123 : PLift (boxOK 3 1 1 1 1 = true) := ⟨by decide +kernel⟩
private def X124 : PLift (boxOK 3 1 1 1 2 = true) := ⟨by decide +kernel⟩
private def X125 : PLift (boxOK 3 1 1 1 3 = true) := ⟨by decide +kernel⟩
private def X126 : PLift (boxOK 3 1 1 2 1 = true) := ⟨by decide +kernel⟩
private def X127 : PLift (boxOK 3 1 1 2 2 = true) := ⟨by decide +kernel⟩
private def X128 : PLift (boxOK 3 1 1 3 1 = true) := ⟨by decide +kernel⟩
private def X129 : PLift (boxOK 3 1 1 4 1 = true) := ⟨by decide +kernel⟩
private def X130 : PLift (boxOK 3 1 2 1 1 = true) := ⟨by decide +kernel⟩
private def X131 : PLift (boxOK 3 1 2 1 2 = true) := ⟨by decide +kernel⟩
private def X132 : PLift (boxOK 3 1 2 1 3 = true) := ⟨by decide +kernel⟩
private def X133 : PLift (boxOK 3 1 2 2 1 = true) := ⟨by decide +kernel⟩
private def X134 : PLift (boxOK 3 1 2 2 2 = true) := ⟨by decide +kernel⟩
private def X135 : PLift (boxOK 3 1 2 3 1 = true) := ⟨by decide +kernel⟩
private def X136 : PLift (boxOK 3 1 3 1 1 = true) := ⟨by decide +kernel⟩
private def X137 : PLift (boxOK 3 1 3 1 2 = true) := ⟨by decide +kernel⟩
private def X138 : PLift (boxOK 3 1 3 2 1 = true) := ⟨by decide +kernel⟩
private def X139 : PLift (boxOK 3 1 4 1 1 = true) := ⟨by decide +kernel⟩
private def X140 : PLift (boxOK 3 2 1 1 1 = true) := ⟨by decide +kernel⟩
private def X141 : PLift (boxOK 3 2 1 1 2 = true) := ⟨by decide +kernel⟩
private def X142 : PLift (boxOK 3 2 1 1 3 = true) := ⟨by decide +kernel⟩
private def X143 : PLift (boxOK 3 2 1 2 1 = true) := ⟨by decide +kernel⟩
private def X144 : PLift (boxOK 3 2 1 2 2 = true) := ⟨by decide +kernel⟩
private def X145 : PLift (boxOK 3 2 1 3 1 = true) := ⟨by decide +kernel⟩
private def X146 : PLift (boxOK 3 2 2 1 1 = true) := ⟨by decide +kernel⟩
private def X147 : PLift (boxOK 3 2 2 1 2 = true) := ⟨by decide +kernel⟩
private def X148 : PLift (boxOK 3 2 2 2 1 = true) := ⟨by decide +kernel⟩
private def X149 : PLift (boxOK 3 2 3 1 1 = true) := ⟨by decide +kernel⟩
private def X150 : PLift (boxOK 3 3 1 1 1 = true) := ⟨by decide +kernel⟩
private def X151 : PLift (boxOK 3 3 1 1 2 = true) := ⟨by decide +kernel⟩
private def X152 : PLift (boxOK 3 3 1 2 1 = true) := ⟨by decide +kernel⟩
private def X153 : PLift (boxOK 3 3 2 1 1 = true) := ⟨by decide +kernel⟩
private def X154 : PLift (boxOK 3 4 1 1 1 = true) := ⟨by decide +kernel⟩
private def X155 : PLift (boxOK 4 1 1 1 1 = true) := ⟨by decide +kernel⟩
private def X156 : PLift (boxOK 4 1 1 1 2 = true) := ⟨by decide +kernel⟩
private def X157 : PLift (boxOK 4 1 1 1 3 = true) := ⟨by decide +kernel⟩
private def X158 : PLift (boxOK 4 1 1 2 1 = true) := ⟨by decide +kernel⟩
private def X159 : PLift (boxOK 4 1 1 2 2 = true) := ⟨by decide +kernel⟩
private def X160 : PLift (boxOK 4 1 1 3 1 = true) := ⟨by decide +kernel⟩
private def X161 : PLift (boxOK 4 1 2 1 1 = true) := ⟨by decide +kernel⟩
private def X162 : PLift (boxOK 4 1 2 1 2 = true) := ⟨by decide +kernel⟩
private def X163 : PLift (boxOK 4 1 2 2 1 = true) := ⟨by decide +kernel⟩
private def X164 : PLift (boxOK 4 1 3 1 1 = true) := ⟨by decide +kernel⟩
private def X165 : PLift (boxOK 4 2 1 1 1 = true) := ⟨by decide +kernel⟩
private def X166 : PLift (boxOK 4 2 1 1 2 = true) := ⟨by decide +kernel⟩
private def X167 : PLift (boxOK 4 2 1 2 1 = true) := ⟨by decide +kernel⟩
private def X168 : PLift (boxOK 4 2 2 1 1 = true) := ⟨by decide +kernel⟩
private def X169 : PLift (boxOK 4 3 1 1 1 = true) := ⟨by decide +kernel⟩
private def X170 : PLift (boxOK 5 1 1 1 1 = true) := ⟨by decide +kernel⟩
private def X171 : PLift (boxOK 5 1 1 1 2 = true) := ⟨by decide +kernel⟩
private def X172 : PLift (boxOK 5 1 1 2 1 = true) := ⟨by decide +kernel⟩
private def X173 : PLift (boxOK 5 1 2 1 1 = true) := ⟨by decide +kernel⟩
private def X174 : PLift (boxOK 5 2 1 1 1 = true) := ⟨by decide +kernel⟩
private def X175 : PLift (boxOK 6 1 1 1 1 = true) := ⟨by decide +kernel⟩
private def X176 : PLift (boxOK 6 1 2 1 1 = true) := ⟨by decide +kernel⟩
private def X177 : PLift (boxOK 6 2 1 1 1 = true) := ⟨by decide +kernel⟩
private def X178 : PLift (boxOK 7 1 1 1 1 = true) := ⟨by decide +kernel⟩

private def boxL : List ℕ → Bool
  | [b1, b2, b3, b4, b5] => boxOK b1 b2 b3 b4 b5
  | _ => false

private def liveP : List ℕ → Bool
  | [b1, b2, b3, b4, b5] => decide (PF b1 b2 b3 b4 b5 * 249795 < 10 ^ 21) && !decide (2 * PF b1 b2 b3 b4 b5 ≤ SF b1 b2 b3 b4 b5)
  | _ => false

private def liveL1 : List (List ℕ) := [[1, 1, 1, 1, 1], [1, 1, 1, 1, 2], [1, 1, 1, 1, 3], [1, 1, 1, 1, 4], [1, 1, 1, 1, 5], [1, 1, 1, 2, 1], [1, 1, 1, 2, 2], [1, 1, 1, 2, 3], [1, 1, 1, 2, 4], [1, 1, 1, 3, 1], [1, 1, 1, 3, 2], [1, 1, 1, 3, 3], [1, 1, 1, 4, 1], [1, 1, 1, 4, 2], [1, 1, 1, 5, 1], [1, 1, 2, 1, 1], [1, 1, 2, 1, 2], [1, 1, 2, 1, 3], [1, 1, 2, 1, 4], [1, 1, 2, 2, 1], [1, 1, 2, 2, 2], [1, 1, 2, 2, 3], [1, 1, 2, 3, 1], [1, 1, 2, 3, 2], [1, 1, 2, 4, 1], [1, 1, 3, 1, 1], [1, 1, 3, 1, 2], [1, 1, 3, 1, 3], [1, 1, 3, 2, 1], [1, 1, 3, 2, 2], [1, 1, 3, 3, 1], [1, 1, 4, 1, 1], [1, 1, 4, 1, 2], [1, 1, 4, 2, 1], [1, 1, 5, 1, 1], [1, 2, 1, 1, 1], [1, 2, 1, 1, 2], [1, 2, 1, 1, 3], [1, 2, 1, 1, 4], [1, 2, 1, 2, 1], [1, 2, 1, 2, 2], [1, 2, 1, 2, 3], [1, 2, 1, 3, 1], [1, 2, 1, 3, 2], [1, 2, 1, 4, 1], [1, 2, 2, 1, 1], [1, 2, 2, 1, 2], [1, 2, 2, 1, 3], [1, 2, 2, 2, 1], [1, 2, 2, 2, 2], [1, 2, 2, 3, 1], [1, 2, 3, 1, 1], [1, 2, 3, 1, 2], [1, 2, 3, 2, 1], [1, 2, 4, 1, 1], [1, 3, 1, 1, 1], [1, 3, 1, 1, 2], [1, 3, 1, 1, 3], [1, 3, 1, 2, 1], [1, 3, 1, 2, 2], [1, 3, 1, 3, 1], [1, 3, 2, 1, 1], [1, 3, 2, 1, 2], [1, 3, 2, 2, 1], [1, 3, 3, 1, 1], [1, 4, 1, 1, 1], [1, 4, 1, 1, 2], [1, 4, 1, 2, 1], [1, 4, 2, 1, 1], [1, 4, 3, 1, 1], [1, 5, 1, 1, 1], [1, 5, 1, 1, 2], [1, 5, 1, 2, 1], [1, 5, 2, 1, 1], [1, 6, 1, 1, 1]]
private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X0.down, List.forall_mem_cons.mpr ⟨X1.down, List.forall_mem_cons.mpr ⟨X2.down, List.forall_mem_cons.mpr ⟨X3.down, List.forall_mem_cons.mpr ⟨X4.down, List.forall_mem_cons.mpr ⟨X5.down, List.forall_mem_cons.mpr ⟨X6.down, List.forall_mem_cons.mpr ⟨X7.down, List.forall_mem_cons.mpr ⟨X8.down, List.forall_mem_cons.mpr ⟨X9.down, List.forall_mem_cons.mpr ⟨X10.down, List.forall_mem_cons.mpr ⟨X11.down, List.forall_mem_cons.mpr ⟨X12.down, List.forall_mem_cons.mpr ⟨X13.down, List.forall_mem_cons.mpr ⟨X14.down, List.forall_mem_cons.mpr ⟨X15.down, List.forall_mem_cons.mpr ⟨X16.down, List.forall_mem_cons.mpr ⟨X17.down, List.forall_mem_cons.mpr ⟨X18.down, List.forall_mem_cons.mpr ⟨X19.down, List.forall_mem_cons.mpr ⟨X20.down, List.forall_mem_cons.mpr ⟨X21.down, List.forall_mem_cons.mpr ⟨X22.down, List.forall_mem_cons.mpr ⟨X23.down, List.forall_mem_cons.mpr ⟨X24.down, List.forall_mem_cons.mpr ⟨X25.down, List.forall_mem_cons.mpr ⟨X26.down, List.forall_mem_cons.mpr ⟨X27.down, List.forall_mem_cons.mpr ⟨X28.down, List.forall_mem_cons.mpr ⟨X29.down, List.forall_mem_cons.mpr ⟨X30.down, List.forall_mem_cons.mpr ⟨X31.down, List.forall_mem_cons.mpr ⟨X32.down, List.forall_mem_cons.mpr ⟨X33.down, List.forall_mem_cons.mpr ⟨X34.down, List.forall_mem_cons.mpr ⟨X35.down, List.forall_mem_cons.mpr ⟨X36.down, List.forall_mem_cons.mpr ⟨X37.down, List.forall_mem_cons.mpr ⟨X38.down, List.forall_mem_cons.mpr ⟨X39.down, List.forall_mem_cons.mpr ⟨X40.down, List.forall_mem_cons.mpr ⟨X41.down, List.forall_mem_cons.mpr ⟨X42.down, List.forall_mem_cons.mpr ⟨X43.down, List.forall_mem_cons.mpr ⟨X44.down, List.forall_mem_cons.mpr ⟨X45.down, List.forall_mem_cons.mpr ⟨X46.down, List.forall_mem_cons.mpr ⟨X47.down, List.forall_mem_cons.mpr ⟨X48.down, List.forall_mem_cons.mpr ⟨X49.down, List.forall_mem_cons.mpr ⟨X50.down, List.forall_mem_cons.mpr ⟨X51.down, List.forall_mem_cons.mpr ⟨X52.down, List.forall_mem_cons.mpr ⟨X53.down, List.forall_mem_cons.mpr ⟨X54.down, List.forall_mem_cons.mpr ⟨X55.down, List.forall_mem_cons.mpr ⟨X56.down, List.forall_mem_cons.mpr ⟨X57.down, List.forall_mem_cons.mpr ⟨X58.down, List.forall_mem_cons.mpr ⟨X59.down, List.forall_mem_cons.mpr ⟨X60.down, List.forall_mem_cons.mpr ⟨X61.down, List.forall_mem_cons.mpr ⟨X62.down, List.forall_mem_cons.mpr ⟨X63.down, List.forall_mem_cons.mpr ⟨X64.down, List.forall_mem_cons.mpr ⟨X65.down, List.forall_mem_cons.mpr ⟨X66.down, List.forall_mem_cons.mpr ⟨X67.down, List.forall_mem_cons.mpr ⟨X68.down, List.forall_mem_cons.mpr ⟨X69.down, List.forall_mem_cons.mpr ⟨X70.down, List.forall_mem_cons.mpr ⟨X71.down, List.forall_mem_cons.mpr ⟨X72.down, List.forall_mem_cons.mpr ⟨X73.down, List.forall_mem_cons.mpr ⟨X74.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
private def allB1 : List (List ℕ) :=
  (List.range' 1 6).flatMap (fun b2 => (List.range' 1 5).flatMap (fun b3 => (List.range' 1 5).flatMap (fun b4 => (List.range' 1 5).map (fun b5 => [1, b2, b3, b4, b5]))))
private def cover1 : PLift ((allB1).filter liveP = liveL1) := ⟨by decide +kernel⟩
private lemma boxv1 {b2 b3 b4 b5 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hb5 : 1 ≤ b5)
    (hna : SF 1 b2 b3 b4 b5 < 2 * PF 1 b2 b3 b4 b5) (hs : PF 1 b2 b3 b4 b5 * 249795 < 10 ^ 21) : boxOK 1 b2 b3 b4 b5 = true := by
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 1 7 1 1 1 ≤ PF 1 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 1 7 1 1 1 * 249795 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 249795 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 1 1 6 1 1 ≤ PF 1 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 1 1 6 1 1 * 249795 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 249795 k1
    omega
  have u4 : b4 ≤ 5 := by
    by_contra hc
    have k1 : PF 1 1 1 6 1 ≤ PF 1 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 1 1 1 6 1 * 249795 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 249795 k1
    omega
  have u5 : b5 ≤ 5 := by
    by_contra hc
    have k1 : PF 1 1 1 1 6 ≤ PF 1 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 1 1 1 1 6 * 249795 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 249795 k1
    omega
  have hm : [1, b2, b3, b4, b5] ∈ allB1 :=
    List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩,
    List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩,
    List.mem_flatMap.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩,
    List.mem_map.mpr ⟨b5, List.mem_range'_1.mpr ⟨hb5, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [1, b2, b3, b4, b5] ∈ liveL1 := by
    rw [← cover1.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC1 [1, b2, b3, b4, b5] hlv
private def liveL2 : List (List ℕ) := [[2, 1, 1, 1, 1], [2, 1, 1, 1, 2], [2, 1, 1, 1, 3], [2, 1, 1, 1, 4], [2, 1, 1, 2, 1], [2, 1, 1, 2, 2], [2, 1, 1, 2, 3], [2, 1, 1, 3, 1], [2, 1, 1, 3, 2], [2, 1, 1, 4, 1], [2, 1, 2, 1, 1], [2, 1, 2, 1, 2], [2, 1, 2, 1, 3], [2, 1, 2, 2, 1], [2, 1, 2, 2, 2], [2, 1, 2, 3, 1], [2, 1, 3, 1, 1], [2, 1, 3, 1, 2], [2, 1, 3, 2, 1], [2, 1, 4, 1, 1], [2, 1, 5, 1, 1], [2, 2, 1, 1, 1], [2, 2, 1, 1, 2], [2, 2, 1, 1, 3], [2, 2, 1, 2, 1], [2, 2, 1, 2, 2], [2, 2, 1, 3, 1], [2, 2, 2, 1, 1], [2, 2, 2, 1, 2], [2, 2, 2, 2, 1], [2, 2, 3, 1, 1], [2, 2, 3, 1, 2], [2, 2, 3, 2, 1], [2, 2, 4, 1, 1], [2, 3, 1, 1, 1], [2, 3, 1, 1, 2], [2, 3, 1, 2, 1], [2, 3, 1, 2, 2], [2, 3, 1, 3, 1], [2, 3, 2, 1, 1], [2, 3, 2, 1, 2], [2, 3, 2, 2, 1], [2, 3, 3, 1, 1], [2, 4, 1, 1, 1], [2, 4, 1, 1, 2], [2, 4, 1, 2, 1], [2, 4, 2, 1, 1], [2, 5, 1, 1, 1]]
private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X75.down, List.forall_mem_cons.mpr ⟨X76.down, List.forall_mem_cons.mpr ⟨X77.down, List.forall_mem_cons.mpr ⟨X78.down, List.forall_mem_cons.mpr ⟨X79.down, List.forall_mem_cons.mpr ⟨X80.down, List.forall_mem_cons.mpr ⟨X81.down, List.forall_mem_cons.mpr ⟨X82.down, List.forall_mem_cons.mpr ⟨X83.down, List.forall_mem_cons.mpr ⟨X84.down, List.forall_mem_cons.mpr ⟨X85.down, List.forall_mem_cons.mpr ⟨X86.down, List.forall_mem_cons.mpr ⟨X87.down, List.forall_mem_cons.mpr ⟨X88.down, List.forall_mem_cons.mpr ⟨X89.down, List.forall_mem_cons.mpr ⟨X90.down, List.forall_mem_cons.mpr ⟨X91.down, List.forall_mem_cons.mpr ⟨X92.down, List.forall_mem_cons.mpr ⟨X93.down, List.forall_mem_cons.mpr ⟨X94.down, List.forall_mem_cons.mpr ⟨X95.down, List.forall_mem_cons.mpr ⟨X96.down, List.forall_mem_cons.mpr ⟨X97.down, List.forall_mem_cons.mpr ⟨X98.down, List.forall_mem_cons.mpr ⟨X99.down, List.forall_mem_cons.mpr ⟨X100.down, List.forall_mem_cons.mpr ⟨X101.down, List.forall_mem_cons.mpr ⟨X102.down, List.forall_mem_cons.mpr ⟨X103.down, List.forall_mem_cons.mpr ⟨X104.down, List.forall_mem_cons.mpr ⟨X105.down, List.forall_mem_cons.mpr ⟨X106.down, List.forall_mem_cons.mpr ⟨X107.down, List.forall_mem_cons.mpr ⟨X108.down, List.forall_mem_cons.mpr ⟨X109.down, List.forall_mem_cons.mpr ⟨X110.down, List.forall_mem_cons.mpr ⟨X111.down, List.forall_mem_cons.mpr ⟨X112.down, List.forall_mem_cons.mpr ⟨X113.down, List.forall_mem_cons.mpr ⟨X114.down, List.forall_mem_cons.mpr ⟨X115.down, List.forall_mem_cons.mpr ⟨X116.down, List.forall_mem_cons.mpr ⟨X117.down, List.forall_mem_cons.mpr ⟨X118.down, List.forall_mem_cons.mpr ⟨X119.down, List.forall_mem_cons.mpr ⟨X120.down, List.forall_mem_cons.mpr ⟨X121.down, List.forall_mem_cons.mpr ⟨X122.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
private def allB2 : List (List ℕ) :=
  (List.range' 1 5).flatMap (fun b2 => (List.range' 1 5).flatMap (fun b3 => (List.range' 1 4).flatMap (fun b4 => (List.range' 1 4).map (fun b5 => [2, b2, b3, b4, b5]))))
private def cover2 : PLift ((allB2).filter liveP = liveL2) := ⟨by decide +kernel⟩
private lemma boxv2 {b2 b3 b4 b5 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hb5 : 1 ≤ b5)
    (hna : SF 2 b2 b3 b4 b5 < 2 * PF 2 b2 b3 b4 b5) (hs : PF 2 b2 b3 b4 b5 * 249795 < 10 ^ 21) : boxOK 2 b2 b3 b4 b5 = true := by
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 2 6 1 1 1 ≤ PF 2 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 6 1 1 1 * 249795 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 249795 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 2 1 6 1 1 ≤ PF 2 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 1 6 1 1 * 249795 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 249795 k1
    omega
  have u4 : b4 ≤ 4 := by
    by_contra hc
    have k1 : PF 2 1 1 5 1 ≤ PF 2 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 1 1 5 1 * 249795 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 249795 k1
    omega
  have u5 : b5 ≤ 4 := by
    by_contra hc
    have k1 : PF 2 1 1 1 5 ≤ PF 2 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 1 1 1 5 * 249795 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 249795 k1
    omega
  have hm : [2, b2, b3, b4, b5] ∈ allB2 :=
    List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩,
    List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩,
    List.mem_flatMap.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩,
    List.mem_map.mpr ⟨b5, List.mem_range'_1.mpr ⟨hb5, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [2, b2, b3, b4, b5] ∈ liveL2 := by
    rw [← cover2.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC2 [2, b2, b3, b4, b5] hlv
private def liveL3 : List (List ℕ) := [[3, 1, 1, 1, 1], [3, 1, 1, 1, 2], [3, 1, 1, 1, 3], [3, 1, 1, 2, 1], [3, 1, 1, 2, 2], [3, 1, 1, 3, 1], [3, 1, 1, 4, 1], [3, 1, 2, 1, 1], [3, 1, 2, 1, 2], [3, 1, 2, 1, 3], [3, 1, 2, 2, 1], [3, 1, 2, 2, 2], [3, 1, 2, 3, 1], [3, 1, 3, 1, 1], [3, 1, 3, 1, 2], [3, 1, 3, 2, 1], [3, 1, 4, 1, 1], [3, 2, 1, 1, 1], [3, 2, 1, 1, 2], [3, 2, 1, 1, 3], [3, 2, 1, 2, 1], [3, 2, 1, 2, 2], [3, 2, 1, 3, 1], [3, 2, 2, 1, 1], [3, 2, 2, 1, 2], [3, 2, 2, 2, 1], [3, 2, 3, 1, 1], [3, 3, 1, 1, 1], [3, 3, 1, 1, 2], [3, 3, 1, 2, 1], [3, 3, 2, 1, 1], [3, 4, 1, 1, 1]]
private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X123.down, List.forall_mem_cons.mpr ⟨X124.down, List.forall_mem_cons.mpr ⟨X125.down, List.forall_mem_cons.mpr ⟨X126.down, List.forall_mem_cons.mpr ⟨X127.down, List.forall_mem_cons.mpr ⟨X128.down, List.forall_mem_cons.mpr ⟨X129.down, List.forall_mem_cons.mpr ⟨X130.down, List.forall_mem_cons.mpr ⟨X131.down, List.forall_mem_cons.mpr ⟨X132.down, List.forall_mem_cons.mpr ⟨X133.down, List.forall_mem_cons.mpr ⟨X134.down, List.forall_mem_cons.mpr ⟨X135.down, List.forall_mem_cons.mpr ⟨X136.down, List.forall_mem_cons.mpr ⟨X137.down, List.forall_mem_cons.mpr ⟨X138.down, List.forall_mem_cons.mpr ⟨X139.down, List.forall_mem_cons.mpr ⟨X140.down, List.forall_mem_cons.mpr ⟨X141.down, List.forall_mem_cons.mpr ⟨X142.down, List.forall_mem_cons.mpr ⟨X143.down, List.forall_mem_cons.mpr ⟨X144.down, List.forall_mem_cons.mpr ⟨X145.down, List.forall_mem_cons.mpr ⟨X146.down, List.forall_mem_cons.mpr ⟨X147.down, List.forall_mem_cons.mpr ⟨X148.down, List.forall_mem_cons.mpr ⟨X149.down, List.forall_mem_cons.mpr ⟨X150.down, List.forall_mem_cons.mpr ⟨X151.down, List.forall_mem_cons.mpr ⟨X152.down, List.forall_mem_cons.mpr ⟨X153.down, List.forall_mem_cons.mpr ⟨X154.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
private def allB3 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b2 => (List.range' 1 4).flatMap (fun b3 => (List.range' 1 4).flatMap (fun b4 => (List.range' 1 3).map (fun b5 => [3, b2, b3, b4, b5]))))
private def cover3 : PLift ((allB3).filter liveP = liveL3) := ⟨by decide +kernel⟩
private lemma boxv3 {b2 b3 b4 b5 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hb5 : 1 ≤ b5)
    (hna : SF 3 b2 b3 b4 b5 < 2 * PF 3 b2 b3 b4 b5) (hs : PF 3 b2 b3 b4 b5 * 249795 < 10 ^ 21) : boxOK 3 b2 b3 b4 b5 = true := by
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 3 5 1 1 1 ≤ PF 3 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 5 1 1 1 * 249795 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 249795 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 3 1 5 1 1 ≤ PF 3 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 1 5 1 1 * 249795 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 249795 k1
    omega
  have u4 : b4 ≤ 4 := by
    by_contra hc
    have k1 : PF 3 1 1 5 1 ≤ PF 3 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 1 1 5 1 * 249795 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 249795 k1
    omega
  have u5 : b5 ≤ 3 := by
    by_contra hc
    have k1 : PF 3 1 1 1 4 ≤ PF 3 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 1 1 1 4 * 249795 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 249795 k1
    omega
  have hm : [3, b2, b3, b4, b5] ∈ allB3 :=
    List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩,
    List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩,
    List.mem_flatMap.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩,
    List.mem_map.mpr ⟨b5, List.mem_range'_1.mpr ⟨hb5, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [3, b2, b3, b4, b5] ∈ liveL3 := by
    rw [← cover3.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC3 [3, b2, b3, b4, b5] hlv
private def liveL4 : List (List ℕ) := [[4, 1, 1, 1, 1], [4, 1, 1, 1, 2], [4, 1, 1, 1, 3], [4, 1, 1, 2, 1], [4, 1, 1, 2, 2], [4, 1, 1, 3, 1], [4, 1, 2, 1, 1], [4, 1, 2, 1, 2], [4, 1, 2, 2, 1], [4, 1, 3, 1, 1], [4, 2, 1, 1, 1], [4, 2, 1, 1, 2], [4, 2, 1, 2, 1], [4, 2, 2, 1, 1], [4, 3, 1, 1, 1]]
private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X155.down, List.forall_mem_cons.mpr ⟨X156.down, List.forall_mem_cons.mpr ⟨X157.down, List.forall_mem_cons.mpr ⟨X158.down, List.forall_mem_cons.mpr ⟨X159.down, List.forall_mem_cons.mpr ⟨X160.down, List.forall_mem_cons.mpr ⟨X161.down, List.forall_mem_cons.mpr ⟨X162.down, List.forall_mem_cons.mpr ⟨X163.down, List.forall_mem_cons.mpr ⟨X164.down, List.forall_mem_cons.mpr ⟨X165.down, List.forall_mem_cons.mpr ⟨X166.down, List.forall_mem_cons.mpr ⟨X167.down, List.forall_mem_cons.mpr ⟨X168.down, List.forall_mem_cons.mpr ⟨X169.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
private def allB4 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b2 => (List.range' 1 3).flatMap (fun b3 => (List.range' 1 3).flatMap (fun b4 => (List.range' 1 3).map (fun b5 => [4, b2, b3, b4, b5]))))
private def cover4 : PLift ((allB4).filter liveP = liveL4) := ⟨by decide +kernel⟩
private lemma boxv4 {b2 b3 b4 b5 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hb5 : 1 ≤ b5)
    (hna : SF 4 b2 b3 b4 b5 < 2 * PF 4 b2 b3 b4 b5) (hs : PF 4 b2 b3 b4 b5 * 249795 < 10 ^ 21) : boxOK 4 b2 b3 b4 b5 = true := by
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 4 4 1 1 1 ≤ PF 4 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 4 1 1 1 * 249795 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 249795 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 4 1 4 1 1 ≤ PF 4 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 1 4 1 1 * 249795 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 249795 k1
    omega
  have u4 : b4 ≤ 3 := by
    by_contra hc
    have k1 : PF 4 1 1 4 1 ≤ PF 4 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 1 1 4 1 * 249795 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 249795 k1
    omega
  have u5 : b5 ≤ 3 := by
    by_contra hc
    have k1 : PF 4 1 1 1 4 ≤ PF 4 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 1 1 1 4 * 249795 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 249795 k1
    omega
  have hm : [4, b2, b3, b4, b5] ∈ allB4 :=
    List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩,
    List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩,
    List.mem_flatMap.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩,
    List.mem_map.mpr ⟨b5, List.mem_range'_1.mpr ⟨hb5, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [4, b2, b3, b4, b5] ∈ liveL4 := by
    rw [← cover4.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC4 [4, b2, b3, b4, b5] hlv
private def liveL5 : List (List ℕ) := [[5, 1, 1, 1, 1], [5, 1, 1, 1, 2], [5, 1, 1, 2, 1], [5, 1, 2, 1, 1], [5, 2, 1, 1, 1]]
private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X170.down, List.forall_mem_cons.mpr ⟨X171.down, List.forall_mem_cons.mpr ⟨X172.down, List.forall_mem_cons.mpr ⟨X173.down, List.forall_mem_cons.mpr ⟨X174.down, fun _ h => nomatch h⟩⟩⟩⟩⟩
private def allB5 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b2 => (List.range' 1 2).flatMap (fun b3 => (List.range' 1 2).flatMap (fun b4 => (List.range' 1 2).map (fun b5 => [5, b2, b3, b4, b5]))))
private def cover5 : PLift ((allB5).filter liveP = liveL5) := ⟨by decide +kernel⟩
private lemma boxv5 {b2 b3 b4 b5 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hb5 : 1 ≤ b5)
    (hna : SF 5 b2 b3 b4 b5 < 2 * PF 5 b2 b3 b4 b5) (hs : PF 5 b2 b3 b4 b5 * 249795 < 10 ^ 21) : boxOK 5 b2 b3 b4 b5 = true := by
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 5 3 1 1 1 ≤ PF 5 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 3 1 1 1 * 249795 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 249795 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 5 1 3 1 1 ≤ PF 5 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 1 3 1 1 * 249795 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 249795 k1
    omega
  have u4 : b4 ≤ 2 := by
    by_contra hc
    have k1 : PF 5 1 1 3 1 ≤ PF 5 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 1 1 3 1 * 249795 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 249795 k1
    omega
  have u5 : b5 ≤ 2 := by
    by_contra hc
    have k1 : PF 5 1 1 1 3 ≤ PF 5 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 1 1 1 3 * 249795 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 249795 k1
    omega
  have hm : [5, b2, b3, b4, b5] ∈ allB5 :=
    List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩,
    List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩,
    List.mem_flatMap.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩,
    List.mem_map.mpr ⟨b5, List.mem_range'_1.mpr ⟨hb5, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [5, b2, b3, b4, b5] ∈ liveL5 := by
    rw [← cover5.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC5 [5, b2, b3, b4, b5] hlv
private def liveL6 : List (List ℕ) := [[6, 1, 1, 1, 1], [6, 1, 2, 1, 1], [6, 2, 1, 1, 1]]
private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X175.down, List.forall_mem_cons.mpr ⟨X176.down, List.forall_mem_cons.mpr ⟨X177.down, fun _ h => nomatch h⟩⟩⟩
private def allB6 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b2 => (List.range' 1 2).flatMap (fun b3 => (List.range' 1 1).flatMap (fun b4 => (List.range' 1 1).map (fun b5 => [6, b2, b3, b4, b5]))))
private def cover6 : PLift ((allB6).filter liveP = liveL6) := ⟨by decide +kernel⟩
private lemma boxv6 {b2 b3 b4 b5 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hb5 : 1 ≤ b5)
    (hna : SF 6 b2 b3 b4 b5 < 2 * PF 6 b2 b3 b4 b5) (hs : PF 6 b2 b3 b4 b5 * 249795 < 10 ^ 21) : boxOK 6 b2 b3 b4 b5 = true := by
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 6 3 1 1 1 ≤ PF 6 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 3 1 1 1 * 249795 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 249795 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 6 1 3 1 1 ≤ PF 6 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 1 3 1 1 * 249795 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 249795 k1
    omega
  have u4 : b4 ≤ 1 := by
    by_contra hc
    have k1 : PF 6 1 1 2 1 ≤ PF 6 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 1 1 2 1 * 249795 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 249795 k1
    omega
  have u5 : b5 ≤ 1 := by
    by_contra hc
    have k1 : PF 6 1 1 1 2 ≤ PF 6 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 1 1 1 2 * 249795 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 249795 k1
    omega
  have hm : [6, b2, b3, b4, b5] ∈ allB6 :=
    List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩,
    List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩,
    List.mem_flatMap.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩,
    List.mem_map.mpr ⟨b5, List.mem_range'_1.mpr ⟨hb5, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [6, b2, b3, b4, b5] ∈ liveL6 := by
    rw [← cover6.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC6 [6, b2, b3, b4, b5] hlv
private def liveL7 : List (List ℕ) := [[7, 1, 1, 1, 1]]
private lemma LC7 : ∀ l ∈ liveL7, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X178.down, fun _ h => nomatch h⟩
private def allB7 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).flatMap (fun b3 => (List.range' 1 1).flatMap (fun b4 => (List.range' 1 1).map (fun b5 => [7, b2, b3, b4, b5]))))
private def cover7 : PLift ((allB7).filter liveP = liveL7) := ⟨by decide +kernel⟩
private lemma boxv7 {b2 b3 b4 b5 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hb5 : 1 ≤ b5)
    (hna : SF 7 b2 b3 b4 b5 < 2 * PF 7 b2 b3 b4 b5) (hs : PF 7 b2 b3 b4 b5 * 249795 < 10 ^ 21) : boxOK 7 b2 b3 b4 b5 = true := by
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 7 2 1 1 1 ≤ PF 7 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 2 1 1 1 * 249795 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 249795 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 7 1 2 1 1 ≤ PF 7 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 1 2 1 1 * 249795 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 249795 k1
    omega
  have u4 : b4 ≤ 1 := by
    by_contra hc
    have k1 : PF 7 1 1 2 1 ≤ PF 7 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 1 1 2 1 * 249795 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 249795 k1
    omega
  have u5 : b5 ≤ 1 := by
    by_contra hc
    have k1 : PF 7 1 1 1 2 ≤ PF 7 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 1 1 1 2 * 249795 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 249795 k1
    omega
  have hm : [7, b2, b3, b4, b5] ∈ allB7 :=
    List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩,
    List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩,
    List.mem_flatMap.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩,
    List.mem_map.mpr ⟨b5, List.mem_range'_1.mpr ⟨hb5, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [7, b2, b3, b4, b5] ∈ liveL7 := by
    rw [← cover7.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC7 [7, b2, b3, b4, b5] hlv

private lemma box_all {b1 b2 b3 b4 b5 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hb5 : 1 ≤ b5)
    (hs : PF b1 b2 b3 b4 b5 * 249795 < 10 ^ 21) : boxOK b1 b2 b3 b4 b5 = true := by
  have u1 : b1 ≤ 7 := by
    by_contra hc
    have k1 : PF 8 1 1 1 1 ≤ PF b1 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 1 1 1 1 * 249795 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 249795 k1
    omega
  rcases Nat.lt_or_ge (SF b1 b2 b3 b4 b5) (2 * PF b1 b2 b3 b4 b5) with hna | hab
  · interval_cases b1
    · exact boxv1 hb2 hb3 hb4 hb5 hna hs
    · exact boxv2 hb2 hb3 hb4 hb5 hna hs
    · exact boxv3 hb2 hb3 hb4 hb5 hna hs
    · exact boxv4 hb2 hb3 hb4 hb5 hna hs
    · exact boxv5 hb2 hb3 hb4 hb5 hna hs
    · exact boxv6 hb2 hb3 hb4 hb5 hna hs
    · exact boxv7 hb2 hb3 hb4 hb5 hna hs
  · simp only [boxOK, decide_eq_true hab, Bool.or_true, Bool.true_or]

private lemma qs_dec {b1 b2 b3 b4 b5 q e : ℕ} (h : qsOK b1 b2 b3 b4 b5 = true)
    (hqmem : q ∈ [61, 73, 79]) (hlo : 61 ≤ q)
    (he : 0 < e) (hs : PF b1 b2 b3 b4 b5 * q ^ e * RQ q < 10 ^ 21) (hP : 280989735 ≤ PF b1 b2 b3 b4 b5) :
    caseOK b1 b2 b3 b4 b5 q e = true := by
  have heq : e ≤ 5 := by
    by_contra hc
    have k1 : 61 ^ 6 ≤ q ^ e := (Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have k2 : 280989735 * 61 ^ 6 * RQ 61 ≤ PF b1 b2 b3 b4 b5 * q ^ e * RQ q :=
      Nat.mul_le_mul (Nat.mul_le_mul hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 280989735 * 61 ^ 6 * RQ 61 := by norm_num [RQ]
    omega
  have h1 := List.all_eq_true.mp h q hqmem
  exact List.all_eq_true.mp h1 e (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

private lemma case_dec {b1 b2 b3 b4 b5 q e : ℕ} (h : caseOK b1 b2 b3 b4 b5 q e = true)
    (hs : PF b1 b2 b3 b4 b5 * q ^ e * RQ q < 10 ^ 21) :
    SF b1 b2 b3 b4 b5 * sigmaPE q e * tN (q + 2) 1 ≤ 2 * (PF b1 b2 b3 b4 b5 * q ^ e) * tD (q + 2) 1 ∨
    (5 * q + 70 ≤ PF b1 b2 b3 b4 b5 ∧ (
    (31 ≤ Nat.gcd (SF b1 b2 b3 b4 b5 * sigmaPE q e) (2 * (PF b1 b2 b3 b4 b5 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b1 b2 b3 b4 b5 * sigmaPE q e) (2 * (PF b1 b2 b3 b4 b5 * q ^ e))) = true) ∨
    gBB 1 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 b4 b5 * q ^ e)) (SF b1 b2 b3 b4 b5 * sigmaPE q e) (PF b1 b2 b3 b4 b5 * q ^ e) = true)) := by
  unfold caseOK at h
  rw [decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma box_dec {b1 b2 b3 b4 b5 : ℕ} (h : boxOK b1 b2 b3 b4 b5 = true) (hs : PF b1 b2 b3 b4 b5 * 249795 < 10 ^ 21) :
    2 * PF b1 b2 b3 b4 b5 ≤ SF b1 b2 b3 b4 b5 ∨
    (baseOK (PF b1 b2 b3 b4 b5) (SF b1 b2 b3 b4 b5) [(3, 1), (5, 1), (13, b1), (23, b2), (31, b3), (43, b4), (47, b5)] = true ∧ qsOK b1 b2 b3 b4 b5 = true) := by
  unfold boxOK at h
  rw [decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma forall₂_append {α β : Type} {R : α → β → Prop} :
    ∀ {l1 l2 : List α} {r1 r2 : List β}, List.Forall₂ R l1 r1 → List.Forall₂ R l2 r2 → List.Forall₂ R (l1 ++ l2) (r1 ++ r2)
  | [], _, [], _, .nil, h2 => h2
  | _ :: _, _, _ :: _, _, .cons h h1, h2 => .cons h (forall₂_append h1 h2)

private lemma main61 {b1 b2 b3 b4 b5 q1 q2 q3 f1 f2 f3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hb5 : 1 ≤ b5)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime)
    (hqmem : q1 ∈ [61, 73, 79]) (hodd : q1 % 2 = 1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3)
    (hlt : PF b1 b2 b3 b4 b5 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 < 10 ^ 21) (hw : (PF b1 b2 b3 b4 b5 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3).Weird)
    (hdef : ∀ d ∈ (PF b1 b2 b3 b4 b5 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3).properDivisors, d.Deficient) : False := by
  have l1 : 61 ≤ q1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl | rfl <;> omega
  have k1 := Nat.le_self_pow hf1.ne' q1
  have z1 := hp1.pos
  have k2 := Nat.le_self_pow hf2.ne' q2
  have z2 := hp2.pos
  have l2 : 63 ≤ q2 := by omega
  have k3 := Nat.le_self_pow hf3.ne' q3
  have z3 := hp3.pos
  have l3 : 65 ≤ q3 := by omega
  have hP := P0_le hb1 hb2 hb3 hb4 hb5
  have hPd := P0_dvd hb1 hb2 hb3 hb4 hb5
  have hPpos : 0 < PF b1 b2 b3 b4 b5 := by omega
  have nd1 : ¬ q1 ∣ PF b1 b2 b3 b4 b5 := ndvdPF hp1 (by omega)
  have nd2 : ¬ q2 ∣ PF b1 b2 b3 b4 b5 * q1 ^ f1 := ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ PF b1 b2 b3 b4 b5 * q1 ^ f1 * q2 ^ f2 := ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  have s0 : PF b1 b2 b3 b4 b5 * 249795 < 10 ^ 21 := by
    calc PF b1 b2 b3 b4 b5 * 249795 = PF b1 b2 b3 b4 b5 * (61 * 63 * 65) := by norm_num
      _ ≤ PF b1 b2 b3 b4 b5 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (show 61 ≤ q1 ^ f1 by omega) (show 63 ≤ q2 ^ f2 by omega)) (show 65 ≤ q3 ^ f3 by omega))
      _ = PF b1 b2 b3 b4 b5 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by ring
      _ < 10 ^ 21 := hlt
  have s1 : PF b1 b2 b3 b4 b5 * q1 ^ f1 * RQ q1 < 10 ^ 21 := by
    calc PF b1 b2 b3 b4 b5 * q1 ^ f1 * RQ q1 = PF b1 b2 b3 b4 b5 * q1 ^ f1 * ((q1 + 2) * (q1 + 4)) := by rfl
      _ ≤ PF b1 b2 b3 b4 b5 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (show q1 + 2 ≤ q2 ^ f2 by omega) (show q1 + 4 ≤ q3 ^ f3 by omega))
      _ = PF b1 b2 b3 b4 b5 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by ring
      _ < 10 ^ 21 := hlt
  have sz1 : PF b1 b2 b3 b4 b5 * q1 ^ f1 * q2 ^ 2 < 10 ^ 21 := by
    calc PF b1 b2 b3 b4 b5 * q1 ^ f1 * q2 ^ 2 = PF b1 b2 b3 b4 b5 * q1 ^ f1 * (q2 * q2) := by ring
      _ ≤ PF b1 b2 b3 b4 b5 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (show q2 ≤ q2 ^ f2 by omega) (show q2 ≤ q3 ^ f3 by omega))
      _ = PF b1 b2 b3 b4 b5 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by ring
      _ < 10 ^ 21 := hlt
  have M1 : 280989735 * 61 ≤ PF b1 b2 b3 b4 b5 * q1 ^ f1 := Nat.mul_le_mul hP (show 61 ≤ q1 ^ f1 by omega)
  have hApos : 0 < PF b1 b2 b3 b4 b5 * q1 ^ f1 * q2 ^ f2 := Nat.mul_pos (Nat.mul_pos hPpos (pow_pos z1 _)) (pow_pos z2 _)
  have hlt2 : PF b1 b2 b3 b4 b5 * q1 ^ f1 * q2 ^ f2 * 2 ≤ PF b1 b2 b3 b4 b5 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul_left _ (by omega)
  have hPA : PF b1 b2 b3 b4 b5 ∣ PF b1 b2 b3 b4 b5 * q1 ^ f1 * q2 ^ f2 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _
  rcases box_dec (box_all hb1 hb2 hb3 hb4 hb5 s0) s0 with hab0 | ⟨hbase, hqs⟩
  · have := Nat.le_of_dvd hApos hPA
    exact nd_contra hdef (d := PF b1 b2 b3 b4 b5) (Dvd.dvd.mul_right hPA _) (by omega) (by rw [sigPF]; exact hab0)
  obtain ⟨PB, RB⟩ := pp_of_baseOK (sigPF b1 b2 b3 b4 b5) hbase
  have hcase := case_dec (qs_dec hqs hqmem l1 hf1 s1 hP) s1
  have hσ1 : ∑ d ∈ (PF b1 b2 b3 b4 b5 * q1 ^ f1).divisors, d = SF b1 b2 b3 b4 b5 * sigmaPE q1 f1 := by rw [sig_mul_pow hp1 nd1 f1, sigPF]
  rcases hcase with hcut | ⟨hk1, hcase⟩
  · have ht : tailA 1 (q1 + 2) (PF b1 b2 b3 b4 b5 * q1 ^ f1) (PF b1 b2 b3 b4 b5 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) := by
      simp only [tailA]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, rfl, hp3, hc3, nd3, hf3⟩
    rw [← hσ1] at hcut
    exact (ab_cutA ht (Nat.mul_pos hPpos (pow_pos z1 _)) (by omega) hcut hw.1).elim
  rcases hcase with ⟨hgm, hho⟩ | hbb
  · have g1 : Nat.gcd (SF b1 b2 b3 b4 b5 * sigmaPE q1 f1) (2 * (PF b1 b2 b3 b4 b5 * q1 ^ f1)) ∣ ∑ d ∈ (PF b1 b2 b3 b4 b5 * q1 ^ f1).divisors, d := by
      rw [hσ1]; exact Nat.gcd_dvd_left _ _
    have g2 : Nat.gcd (SF b1 b2 b3 b4 b5 * sigmaPE q1 f1) (2 * (PF b1 b2 b3 b4 b5 * q1 ^ f1)) ∣ 2 * (PF b1 b2 b3 b4 b5 * q1 ^ f1) := Nat.gcd_dvd_right _ _
    have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 hk1 f1
    have c1 := carry (e := f2) hp2 nd2 g1 g2
    have G2 := grow (by omega) (Dvd.dvd.mul_right hPd _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 241541) sz1 M1 (by norm_num) (by norm_num)) f2
    exact hw.2 (finish (le_trans hP (le_trans (Nat.le_mul_of_pos_right _ (pow_pos z1 _)) (Nat.le_mul_of_pos_right _ (pow_pos z2 _)))) (Dvd.dvd.mul_right (Dvd.dvd.mul_right hPd _) _) G2.1 G2.2 hp3 nd3 (by omega) hf3 c1.1 c1.2 hgm hho hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 hk1 f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right hPd _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 241541) sz1 M1 (by norm_num) (by norm_num)) f2
    rw [← hσ1] at hbb
    have ht : tailC 1 (q1 + 2) (PF b1 b2 b3 b4 b5 * q1 ^ f1) (PF b1 b2 b3 b4 b5 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) := by
      simp only [tailC]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, rfl, hp3, hc3, nd3, hf3, G2.1, G2.2⟩
    have hNle : PF b1 b2 b3 b4 b5 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 1 (q1 + 2) _ _ _ hbb ht (Nat.div_le_div_right hNle)
      (le_trans hP (Nat.le_mul_of_pos_right _ (pow_pos z1 _))) (Dvd.dvd.mul_right hPd _)
      (by omega) (by omega) (by omega) hw.1 hdef)

end Erdos470S154

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1]
  rintro ⟨h53, h59, h67, h71, h81⟩ xs ys hm hpw hlt hw hdef
  have hxs := hm.1
  have hys := hm.2.1
  have hlen := hm.2.2
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨y4, ys⟩⟩⟩⟩ <;> simp at hlen
  have hys_copy := hys
  simp only [List.foldr_cons, List.foldr_nil] at hys_copy
  obtain ⟨hc1, -, hp1, hodd1, hf1, hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, -⟩ := hys_copy
  by_cases h81_le : 81 ≤ q1
  · exact h81 xs [(q1, f1), (q2, f2), (q3, f3)] ⟨hxs, by
      simp only [List.foldr_cons, List.foldr_nil] at hys ⊢
      exact ⟨h81_le, hys.2⟩, rfl⟩ hpw hlt hw hdef
  · have hq_odd := Nat.odd_iff.mp hodd1
    by_cases h53_eq : q1 = 53
    · subst h53_eq
      refine h53 (xs ++ [(53, f1)]) [(q2, f2), (q3, f3)] ⟨?_, ?_, rfl⟩ ?_ ?_ ?_ ?_
      · exact Erdos470S154.forall₂_append hxs (List.Forall₂.cons ⟨hp1, rfl, hf1, fun h => absurd h (by decide)⟩ List.Forall₂.nil)
      · simp only [List.foldr_cons, List.foldr_nil] at hys ⊢
        exact ⟨hc2, hys.2.2.2.2.2.2⟩
      · simpa only [List.append_assoc, List.cons_append, List.nil_append] using hpw
      · simpa only [List.append_assoc, List.cons_append, List.nil_append] using hlt
      · simpa only [List.append_assoc, List.cons_append, List.nil_append] using hw
      · simpa only [List.append_assoc, List.cons_append, List.nil_append] using hdef
    by_cases h59_eq : q1 = 59
    · subst h59_eq
      refine h59 (xs ++ [(59, f1)]) [(q2, f2), (q3, f3)] ⟨?_, ?_, rfl⟩ ?_ ?_ ?_ ?_
      · exact Erdos470S154.forall₂_append hxs (List.Forall₂.cons ⟨hp1, rfl, hf1, fun h => absurd h (by decide)⟩ List.Forall₂.nil)
      · simp only [List.foldr_cons, List.foldr_nil] at hys ⊢
        exact ⟨hc2, hys.2.2.2.2.2.2⟩
      · simpa only [List.append_assoc, List.cons_append, List.nil_append] using hpw
      · simpa only [List.append_assoc, List.cons_append, List.nil_append] using hlt
      · simpa only [List.append_assoc, List.cons_append, List.nil_append] using hw
      · simpa only [List.append_assoc, List.cons_append, List.nil_append] using hdef
    by_cases h67_eq : q1 = 67
    · subst h67_eq
      refine h67 (xs ++ [(67, f1)]) [(q2, f2), (q3, f3)] ⟨?_, ?_, rfl⟩ ?_ ?_ ?_ ?_
      · exact Erdos470S154.forall₂_append hxs (List.Forall₂.cons ⟨hp1, rfl, hf1, fun h => absurd h (by decide)⟩ List.Forall₂.nil)
      · simp only [List.foldr_cons, List.foldr_nil] at hys ⊢
        exact ⟨hc2, hys.2.2.2.2.2.2⟩
      · simpa only [List.append_assoc, List.cons_append, List.nil_append] using hpw
      · simpa only [List.append_assoc, List.cons_append, List.nil_append] using hlt
      · simpa only [List.append_assoc, List.cons_append, List.nil_append] using hw
      · simpa only [List.append_assoc, List.cons_append, List.nil_append] using hdef
    by_cases h71_eq : q1 = 71
    · subst h71_eq
      refine h71 (xs ++ [(71, f1)]) [(q2, f2), (q3, f3)] ⟨?_, ?_, rfl⟩ ?_ ?_ ?_ ?_
      · exact Erdos470S154.forall₂_append hxs (List.Forall₂.cons ⟨hp1, rfl, hf1, fun h => absurd h (by decide)⟩ List.Forall₂.nil)
      · simp only [List.foldr_cons, List.foldr_nil] at hys ⊢
        exact ⟨hc2, hys.2.2.2.2.2.2⟩
      · simpa only [List.append_assoc, List.cons_append, List.nil_append] using hpw
      · simpa only [List.append_assoc, List.cons_append, List.nil_append] using hlt
      · simpa only [List.append_assoc, List.cons_append, List.nil_append] using hw
      · simpa only [List.append_assoc, List.cons_append, List.nil_append] using hdef
    have hqmem : q1 ∈ [61, 73, 79] := by
      have h_all : q1 = 49 ∨ q1 = 51 ∨ q1 = 53 ∨ q1 = 55 ∨ q1 = 57 ∨ q1 = 59 ∨ q1 = 61 ∨ q1 = 63 ∨
          q1 = 65 ∨ q1 = 67 ∨ q1 = 69 ∨ q1 = 71 ∨ q1 = 73 ∨ q1 = 75 ∨ q1 = 77 ∨ q1 = 79 := by omega
      rcases h_all with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hp1 (by decide)
      · exact absurd hp1 (by decide)
      · exact absurd rfl h53_eq
      · exact absurd hp1 (by decide)
      · exact absurd hp1 (by decide)
      · exact absurd rfl h59_eq
      · simp
      · exact absurd hp1 (by decide)
      · exact absurd hp1 (by decide)
      · exact absurd rfl h67_eq
      · exact absurd hp1 (by decide)
      · exact absurd rfl h71_eq
      · simp
      · exact absurd hp1 (by decide)
      · exact absurd hp1 (by decide)
      · simp
    rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a4, b4⟩, _ | ⟨⟨a5, b5⟩, _ | ⟨⟨a6, b6⟩, _ | ⟨x7, xs'⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hxs
    obtain ⟨⟨_, rfl, _, hb0eq⟩, ⟨_, rfl, _, hb3eq⟩, ⟨_, rfl, hb1⟩, ⟨_, rfl, hb2⟩, ⟨_, rfl, hb4⟩, ⟨_, rfl, hb5⟩, ⟨_, rfl, hb6⟩⟩ := hxs
    obtain rfl : 1 = b0 := hb0eq
    obtain rfl : 1 = b3 := hb3eq
    suffices H : ∀ N : ℕ, N = Erdos470S154.PF b1 b2 b4 b5 b6 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S154.PF, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring) hlt hw hdef
    rintro N rfl hlt' hw' hdef'
    exact Erdos470S154.main61 hb1 hb2 hb4 hb5 hb6 hp1 hp2 hp3 hqmem hq_odd hc2 hc3 hf1 hf2 hf3 hlt' hw' hdef'
