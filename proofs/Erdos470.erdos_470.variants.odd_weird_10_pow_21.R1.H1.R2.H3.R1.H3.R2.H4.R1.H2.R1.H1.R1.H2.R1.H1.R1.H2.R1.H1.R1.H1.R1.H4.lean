import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

-- Credit: @para1lel

/-!
Divisor subset sums of 106029 cover [7,96390]. Lift to the full number,
so only excesses 2,5,6 need attention. Deficiency of the proper divisors
and divisibility of σ force single 7 and 11, 17² and a ≥ 6 for the
exponent of 3, unless one of the supplied cases already applies.
The remaining excess is 6. For a prefix A and B = σ(A), the product z
of the remaining powers must satisfy B ∣ 2Az+6. Euclidean descent tests
this congruence first with three factors left and then with two.
-/

namespace FourPrimes

open Finset ArithmeticFunction

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton,
    add_comm]

private def Limited (m cap hi : ℕ) : Prop :=
  ∀ t : ℕ, 7 ≤ t → t ≤ hi →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ d ≤ cap) ∧ ∑ d ∈ s, d = t

private def seed (i : Fin 25) : List ℕ :=
  [[], [1], [], [3], [1,3], [], [], [7], [1,7], [9], [3,7], [1,3,7], [3,9], [1,3,9], [3,11], [1,3,11],
    [7,9], [1,7,9], [7,11], [3,7,9], [1,3,7,9], [3,7,11], [1,3,7,11], [3,9,11], [1,3,9,11]][i.val]!

private lemma seed_cover (t : ℕ) (ht : t ≤ 24) (hg : t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 106029 ∧ d ≤ 11) ∧ ∑ d ∈ s, d = t := by
  have check : ∀ i : Fin 25, (i.val ≠ 2 ∧ i.val ≠ 5 ∧ i.val ≠ 6) →
      (seed i).Nodup ∧ (∀ d ∈ seed i, d ∣ 106029 ∧ d ≤ 11) ∧ (seed i).sum = i.val := by
    decide +kernel
  let i : Fin 25 := ⟨t, by omega⟩
  obtain ⟨hn, hd, hs⟩ := check i hg
  refine ⟨(seed i).toFinset, fun d h => hd d (List.mem_toFinset.mp h), ?_⟩
  change (seed i).toFinset.sum id = t
  rw [List.sum_toFinset id hn, List.map_id, hs]

private lemma extend {m cap hi : ℕ} (h : Limited m cap hi) (a : ℕ)
    (ha : a ∣ m ∧ cap < a ∧ a + 6 ≤ hi) : Limited m a (hi + a) := by
  intro t hlo hhi
  by_cases ht : t ≤ hi
  · obtain ⟨s, hd, hs⟩ := h t hlo ht
    exact ⟨s, fun d hds => ⟨(hd d hds).1, (hd d hds).2.trans ha.2.1.le⟩, hs⟩
  obtain ⟨s, hd, hs⟩ := h (t - a) (by omega) (by omega)
  have hnot : a ∉ s := fun hm => ha.2.1.not_ge (hd a hm).2
  refine ⟨insert a s, ?_, ?_⟩
  · intro d hds
    rcases mem_insert.mp hds with rfl | hm
    · exact ⟨ha.1, le_rfl⟩
    · exact ⟨(hd d hm).1, (hd d hm).2.trans ha.2.1.le⟩
  · rw [sum_insert hnot, hs]
    omega

private def Represents (m t : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m) ∧ ∑ d ∈ s, d = t

private def Covers (m hi : ℕ) : Prop :=
  ∀ t : ℕ, 7 ≤ t → t ≤ hi → Represents m t

private lemma base_cover : Covers 106029 96390 := by
  have h : Limited 106029 11 24 := fun t hl hu => seed_cover t hu (by omega)
  have h := extend h 17 (by decide)
  have h := extend h 21 (by decide)
  have h := extend h 27 (by decide)
  have h := extend h 33 (by decide)
  have h := extend h 51 (by decide)
  have h := extend h 63 (by decide)
  have h := extend h 77 (by decide)
  have h := extend h 81 (by decide)
  have h := extend h 99 (by decide)
  have h := extend h 119 (by decide)
  have h := extend h 153 (by decide)
  have h := extend h 187 (by decide)
  have h := extend h 189 (by decide)
  have h := extend h 231 (by decide)
  have h := extend h 297 (by decide)
  have h := extend h 357 (by decide)
  have h := extend h 459 (by decide)
  have h := extend h 561 (by decide)
  have h := extend h 567 (by decide)
  have h := extend h 693 (by decide)
  have h := extend h 891 (by decide)
  have h := extend h 1071 (by decide)
  have h := extend h 1309 (by decide)
  have h := extend h 1377 (by decide)
  have h := extend h 1683 (by decide)
  have h := extend h 2079 (by decide)
  have h := extend h 3213 (by decide)
  have h := extend h 3927 (by decide)
  have h := extend h 5049 (by decide)
  have h := extend h 6237 (by decide)
  have h := extend h 9639 (by decide)
  have h := extend h 11781 (by decide)
  have h := extend h 15147 (by decide)
  have h := extend h 35343 (by decide)
  intro t hl hu
  obtain ⟨s, hd, hs⟩ := h t hl (le_trans hu (by decide))
  exact ⟨s, fun d hds => (hd d hds).1, hs⟩

private lemma Represents.lift {m n t : ℕ} (ht : Represents m t) (hd : m ∣ n) :
    Represents n t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, fun d hds => (hs d hds).trans hd, he⟩

private lemma small {m t : ℕ} (hm : 106029 ∣ m) (ht : t ≤ 24) (hg : t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6) :
    Represents m t := by
  obtain ⟨s, hd, hs⟩ := seed_cover t ht hg
  exact ⟨s, fun d hds => (hd d hds).1.trans hm, hs⟩

private lemma combine {m v p x y : ℕ} (hp : 0 < p) (hv : v ∣ m) (hvp : ¬p ∣ v)
    (hx : Represents v x) (hy : Represents m y) : Represents (m*p) (x+p*y) := by
  obtain ⟨s, hd, hs⟩ := hx
  obtain ⟨u, hu, ht⟩ := hy
  have hdisj : Disjoint s (u.image (· * p)) := by
    refine disjoint_left.mpr fun d hds hdu => ?_
    obtain ⟨a, _, rfl⟩ := mem_image.mp hdu
    exact hvp (dvd_trans (dvd_mul_left _ _) (hd _ hds))
  refine ⟨s ∪ u.image (· * p), ?_, ?_⟩
  · intro d hds
    rcases mem_union.mp hds with hm | hm
    · exact dvd_mul_of_dvd_left ((hd d hm).trans hv) _
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hm
    exact Nat.mul_dvd_mul_right (hu a ha) p
  · rw [sum_union hdisj, sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right hp hab),
      ← sum_mul, ht, hs, mul_comm y]

private def Digits (p m : ℕ) : Prop :=
  ∀ t : ℕ, ∃ d, d ≤ 73 ∧ d % p = t % p ∧ Represents m d

private lemma digits3 : Digits 3 1309 := by
  let f : Fin 3 → List ℕ := fun i =>
    [[], [1], [1,7]][i.val]!
  have h : ∀ i : Fin 3, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 1309) ∧
      (f i).sum ≤ 73 ∧ (f i).sum % 3 = i.val := by decide +kernel
  intro t
  let i : Fin 3 := ⟨t % 3, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits7 : Digits 7 15147 := by
  let f : Fin 7 → List ℕ := fun i =>
    [[], [1], [9], [3], [1,3], [3,9], [1,3,9]][i.val]!
  have h : ∀ i : Fin 7, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 15147) ∧
      (f i).sum ≤ 73 ∧ (f i).sum % 7 = i.val := by decide +kernel
  intro t
  let i : Fin 7 := ⟨t % 7, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits11 : Digits 11 9639 := by
  let f : Fin 11 → List ℕ := fun i =>
    [[], [1], [1,3,9], [3], [1,3], [7,9], [1,7,9], [7], [1,7], [9], [3,7]][i.val]!
  have h : ∀ i : Fin 11, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 9639) ∧
      (f i).sum ≤ 73 ∧ (f i).sum % 11 = i.val := by decide +kernel
  intro t
  let i : Fin 11 := ⟨t % 11, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits17 : Digits 17 6237 := by
  let f : Fin 17 → List ℕ := fun i =>
    [[], [1], [3,7,9], [3], [1,3], [1,3,7,11], [3,9,11], [7], [1,7], [9], [3,7], [1,3,7], [3,9], [1,3,9],
    [3,11], [1,3,11], [7,9]][i.val]!
  have h : ∀ i : Fin 17, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 6237) ∧
      (f i).sum ≤ 73 ∧ (f i).sum % 17 = i.val := by decide +kernel
  intro t
  let i : Fin 17 := ⟨t % 17, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma scale_initial {m hi p v : ℕ} (h : Covers m hi) (hp : 0 < p)
    (hd : Digits p v) (hv : v ∣ m) (hvp : ¬ p ∣ v) (hl : 7*p + 73 ≤ hi) (e : ℕ) :
    Covers (m * p^e) (hi * p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro t lo hu
    by_cases sm : t ≤ hi
    · exact (h t lo sm).lift (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    obtain ⟨d,dl,de,ds⟩ := hd t
    obtain ⟨u,he⟩ := (Nat.modEq_iff_dvd' (by omega : d ≤ t)).mp de
    have ht : d + p*u = t := by omega
    have low : 7 ≤ u := Nat.le_of_mul_le_mul_left (by rw [mul_comm p 7]; omega) hp
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    rw [← ht]
    exact combine hp (dvd_mul_of_dvd_left hv _) hvp ds (ih u low high)

private lemma scale {m hi p : ℕ} (h : Covers m hi) (hm : 106029 ∣ m)
    (hp : 0 < p) (hm' : ¬ p ∣ m) (hl : 3*p + 7 ≤ hi) (e : ℕ) :
    Covers (m * p^e) (hi * p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro t lo hu
    by_cases sm : t ≤ hi
    · exact (h t lo sm).lift (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    let u := (t-7)/p
    let d := (t-7)%p + 7
    have hd : d < p+7 := Nat.add_lt_add_right (Nat.mod_lt _ hp) _
    have ld : 7 ≤ d := by unfold d; omega
    have ht : d + p*u = t := by
      unfold d u
      have := Nat.mod_add_div (t-7) p
      omega
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    have step {w : ℕ} (hw : w ≤ u) (hg : w ≠ 2 ∧ w ≠ 5 ∧ w ≠ 6) :
        Represents (m*p^e) w := by
      by_cases low : 7 ≤ w
      · exact ih w low (hw.trans high)
      exact small (dvd_mul_of_dvd_left hm _) (by omega) hg
    by_cases hg : u ≠ 2 ∧ u ≠ 5 ∧ u ≠ 6
    · rw [← ht]
      exact combine hp (dvd_mul_right _ _) hm' (h d ld (by omega)) (step le_rfl hg)
    · let a := if u = 6 then 2 else 1
      have ha : a ≤ 2 ∧ a ≤ u := by unfold a; split <;> omega
      have he : d + p*a + p*(u-a) = t := by
        rw [add_assoc, ← mul_add, Nat.add_sub_of_le ha.2]
        exact ht
      have hpa : p*a ≤ p*2 := Nat.mul_le_mul_left _ ha.1
      rw [← he]
      exact combine hp (dvd_mul_right _ _) hm' (h (d+p*a) (by omega) (by omega))
        (step (Nat.sub_le _ _) (by unfold a; split <;> omega))

private def Good (m : ℕ) := 106029 ∣ m ∧ ∃ hi, Covers m hi ∧ 11 * hi = 10 * m

private lemma Good.mul {m p : ℕ} (h : Good m) (hp : p.Prime) (cp : p.Coprime m)
    (hl : 11*(3*p + 7) ≤ 10*m) (e : ℕ) : Good (m*p^e) := by
  obtain ⟨hm,hi,h,he⟩ := h
  refine ⟨dvd_mul_of_dvd_left hm _, hi*p^e,
    scale h hm hp.pos (hp.coprime_iff_not_dvd.mp cp) (by omega) e, ?_⟩
  rw [← mul_assoc, he, mul_assoc]

private def core (a b c d : ℕ) := 3^a*7^b*11^c*17^d

private lemma prefix_good {a b c d : ℕ} (ha : 4 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    Good (core a b c d) := by
  have h₃ := scale_initial base_cover (by decide : 0 < 3) digits3 (by decide) (by decide)
    (by decide) (a-4)
  have h₇ := scale_initial h₃ (by decide : 0 < 7) digits7
    (dvd_mul_of_dvd_left (by decide) _) (by decide)
    (le_trans (by decide : 7*7+73 ≤ 96390) (Nat.le_mul_of_pos_right _ (by positivity))) (b-1)
  have h₁₁ := scale_initial h₇ (by decide : 0 < 11) digits11
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) (by decide)
    (le_trans (by decide : 7*11+73 ≤ 96390) (le_trans (Nat.le_mul_of_pos_right _ (by positivity))
      (Nat.le_mul_of_pos_right _ (by positivity)))) (c-1)
  have h₁₇ := scale_initial h₁₁ (by decide : 0 < 17) digits17
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) (by decide)
    (le_trans (by decide : 7*17+73 ≤ 96390)
      (le_trans (le_trans (le_trans (le_refl 96390) (Nat.le_mul_of_pos_right _ (by positivity)))
        (Nat.le_mul_of_pos_right _ (by positivity))) (Nat.le_mul_of_pos_right _ (by positivity)))) (d-1)
  have hm : 106029*3^(a-4)*7^(b-1)*11^(c-1)*17^(d-1) = core a b c d := by
    have e₃ : 3^a = 3^4*3^(a-4) := by rw [← pow_add,Nat.add_sub_of_le ha]
    have e₇ : 7^b = 7^1*7^(b-1) := by rw [← pow_add,Nat.add_sub_of_le hb]
    have e₁₁ : 11^c = 11^1*11^(c-1) := by rw [← pow_add,Nat.add_sub_of_le hc]
    have e₁₇ : 17^d = 17^1*17^(d-1) := by rw [← pow_add,Nat.add_sub_of_le hd]
    unfold core
    rw [e₃,e₇,e₁₁,e₁₇]; ring
  rw [hm] at h₁₇
  refine ⟨?_,_,h₁₇,by rw [← hm]; ring⟩
  rw [← hm]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _

private lemma prefix_coprime {p : ℕ} (hp : p.Prime) (hl : 17 < p) (a b c d : ℕ) :
    p.Coprime (core a b c d) := by
  apply hp.coprime_iff_not_dvd.mpr
  unfold core
  simp only [hp.dvd_mul]
  rintro (((h|h)|h)|h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)

private lemma sigma_core (a b c d : ℕ) : sigma 1 (core a b c d) =
    sigma 1 (3^a)*sigma 1 (7^b)*sigma 1 (11^c)*sigma 1 (17^d) := by
  have c₇ := ((by decide : Nat.Coprime 3 7).pow_left a).pow_right b
  have c₁₁ := (((by decide : Nat.Coprime 3 11).pow_left a).mul_left
    ((by decide : Nat.Coprime 7 11).pow_left b)).pow_right c
  have c₁₇ := (((by decide : Nat.Coprime 3 17).pow_left a).mul_left
    ((by decide : Nat.Coprime 7 17).pow_left b)).mul_left
    ((by decide : Nat.Coprime 11 17).pow_left c)
  unfold core
  rw [isMultiplicative_sigma.map_mul_of_coprime (c₁₇.pow_right d),
    isMultiplicative_sigma.map_mul_of_coprime c₁₁,
    isMultiplicative_sigma.map_mul_of_coprime c₇]

private lemma represented_excess {n t : ℕ} (hn : n.Weird) (h : sigma 1 n = 2 * n + t)
    {s : Finset ℕ} (hd : s ⊆ n.properDivisors) (hs : ∑ d ∈ s, d = t) : False := by
  apply hn.2
  refine ⟨hn.1.pos, n.properDivisors \ s, sdiff_subset, ?_⟩
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  have := sum_sdiff (f := fun d => d) hd
  omega

private lemma upper_one {p : ℕ} (hp : p.Prime) (u : ℕ) (pl : u + 1 ≤ p) (e : ℕ) :
    u * sigma 1 (p ^ e) ≤ (u+1) * p ^ e := by
  have bound : sigma 1 (p ^ e) * (p - 1) ≤ p ^ e * p := by
    rw [sigma_one_apply_prime_pow hp, geom_sum_mul_of_one_le hp.one_le, pow_succ]
    exact Nat.sub_le _ _
  apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt hp.one_lt)
  have coeff : u * p ≤ (u+1) * (p - 1) := by
    have : p - 1 + 1 = p := by omega
    nlinarith [congrArg (fun x => u*x) this]
  calc
    _ = u * (sigma 1 (p ^ e) * (p - 1)) := by ring
    _ ≤ u * (p ^ e * p) := Nat.mul_le_mul_left _ bound
    _ = u * p * p ^ e := by ring
    _ ≤ (u+1) * (p - 1) * p ^ e := Nat.mul_le_mul_right _ coeff
    _ = _ := by ring

private lemma deficient_bound {n x : ℕ} (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hx : x ∣ n) (lt : x < n) : sigma 1 x < 2*x := by
  have hs : ∑ i ∈ x.properDivisors, i < x := hd x (Nat.mem_properDivisors.mpr ⟨hx,lt⟩)
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private def smallmod (M L : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_,_ => false
  | fuel+1,u,v,a,b =>
    decide (0 < b ∧ b + v*L < M) ||
      smallmod M L fuel v (u%v) b ((a+M-(u/v*b)%M)%M)

private lemma smallmod_sound {M L z : ℕ} (hm : 0 < M) (hz : z ≤ L) (k u v a b : ℕ)
    (hu : M ∣ u*z+a) (hv : M ∣ v*z+b) (hc : smallmod M L k u v a b = true) : False := by
  induction k generalizing u v a b with
  | zero => simp [smallmod] at hc
  | succ k ih =>
    rw [smallmod,Bool.or_eq_true,decide_eq_true_eq] at hc
    rcases hc with ⟨bp,lt⟩|h
    · have hl := Nat.le_of_dvd (Nat.add_pos_right _ bp) hv
      exact lt.not_ge (hl.trans (by rw [add_comm]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hz) _))
    refine ih _ _ _ _ hv ?_ h
    let w := (u/v*b)%M
    have wl : w ≤ a+M := (Nat.mod_lt _ hm).le.trans (by omega)
    have hw : M ∣ u%v*z+(a+M-w) := by
      apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hv (u/v))).mpr
      have h₁ := congrArg (fun t => t*z) (Nat.mod_add_div u v)
      have h₂ : w+M*(u/v*b/M) = u/v*b := Nat.mod_add_div _ _
      have h₃ := Nat.sub_add_cancel wl
      have h₄ : u%v*z+(a+M-w)+u/v*(v*z+b) = u*z+a + M*(1+u/v*b/M) := by
        linarith only [h₁,h₂,h₃]
      rw [h₄]
      exact dvd_add hu (dvd_mul_right _ _)
    rw [Nat.dvd_iff_mod_eq_zero] at hw ⊢
    rw [Nat.add_mod,Nat.mod_mod]
    rw [Nat.add_mod] at hw
    exact hw

private def geom (p e : ℕ) := (p^(e+1)-1)/(p-1)

private lemma geom_eq {p : ℕ} (hp : p.Prime) (e : ℕ) : geom p e = sigma 1 (p^e) := by
  rw [sigma_one_apply_prime_pow hp, geom, ← geom_sum_mul_of_one_le hp.one_le,
    Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hp.one_lt)]

private lemma eval_core (a b c d : ℕ) : sigma 1 (core a b c d) =
    geom 3 a * geom 7 b * geom 11 c * geom 17 d := by
  rw [sigma_core,geom_eq (by decide : Nat.Prime 3),geom_eq (by decide : Nat.Prime 7),
    geom_eq (by decide : Nat.Prime 11),geom_eq (by decide : Nat.Prime 17)]

private lemma core_dvd {a b c d u v w z : ℕ}
    (ha : u ≤ a) (hb : v ≤ b) (hc : w ≤ c) (hd : z ≤ d) :
    core u v w z ∣ core a b c d :=
  Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow _ ha) (pow_dvd_pow _ hb))
    (pow_dvd_pow _ hc)) (pow_dvd_pow _ hd)

private lemma small_prefix {a b c d x f : ℕ}
    (ha : 4 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 2 ≤ d)
    (hx : x.Prime) (hl : 29 ≤ x) (hf : 0 < f)
    (defic : ∀ v, v ∣ core a b c d * x^f → sigma 1 v < 2*v) :
    b = 1 ∧ 47 ≤ x := by
  have single : b = 1 := by
    by_contra! h
    have lt := defic _ (dvd_mul_of_dvd_left (core_dvd ha (by omega : 2 ≤ b) hc hd) _)
    rw [eval_core] at lt
    exact (by decide : ¬ geom 3 4*geom 7 2*geom 11 1*geom 17 2 < 2*core 4 2 1 2) lt
  have lt := defic _ (Nat.mul_dvd_mul (core_dvd ha hb hc hd) (dvd_pow_self x hf.ne'))
  have cp := (prefix_coprime hx (by omega) 4 1 1 2).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime cp,eval_core,sigma_prime hx] at lt
  change 3566112*(x+1) < 2*(1802493*x) at lt
  exact ⟨single,by omega⟩

private lemma high_prefix {a c d x f : ℕ}
    (ha : 6 ≤ a) (hc : 1 ≤ c) (hd : 2 ≤ d)
    (hx : x.Prime) (hl : 29 ≤ x) (hf : 0 < f)
    (defic : ∀ v, v ∣ core a 1 c d * x^f → sigma 1 v < 2*v) :
    c = 1 ∧ 139 ≤ x := by
  have single : c = 1 := by
    by_contra! h
    have lt := defic _ (dvd_mul_of_dvd_left (core_dvd ha le_rfl (by omega : 2 ≤ c) hd) _)
    rw [eval_core] at lt
    exact (by decide : ¬ geom 3 6*geom 7 1*geom 11 2*geom 17 2 < 2*core 6 1 2 2) lt
  have lt := defic _ (Nat.mul_dvd_mul (core_dvd ha le_rfl hc hd) (dvd_pow_self x hf.ne'))
  have cp := (prefix_coprime hx (by omega) 6 1 1 2).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime cp,eval_core,sigma_prime hx] at lt
  change 32212896*(x+1) < 2*(16222437*x) at lt
  exact ⟨single,by omega⟩

private lemma gap_excess {n t : ℕ} (hwrd : n.Weird) (ht : 0 < t)
    (hs : sigma 1 n = 2*n+t) (gr : Good n) (hu : 3*t ≤ n) :
    t = 2 ∨ t = 5 ∨ t = 6 := by
  by_contra! h
  have hrep : Represents n t := by
    by_cases ge : 7 ≤ t
    · obtain ⟨_,hi',cover,hhi⟩ := gr
      exact cover t ge (by linarith only [hu,hhi,Nat.zero_le n])
    exact small gr.1 (by omega) h
  obtain ⟨z,dz,st⟩ := hrep
  apply represented_excess hwrd hs _ st
  intro u h
  have ul : u ≤ t := by
    rw [← st]
    exact single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) h
  exact Nat.mem_properDivisors.mpr ⟨dz u h, lt_of_le_of_lt ul (by omega : t < n)⟩

private lemma narrow {a c d t w y : ℕ} (ha : 4 ≤ a) (hc : 1 ≤ c) (hd : 2 ≤ d)
    (gap : t = 2 ∨ t = 5 ∨ t = 6)
    (eq : sigma 1 (core a 1 c d)*w = 2*(core a 1 c d*y)+t) :
    6 ≤ a ∧ d ≠ 3 ∧ (c = 1 → t = 6) := by
  have common (v : ℕ) (h : v ∣ core a 1 c d) (s : v ∣ sigma 1 (core a 1 c d)) : v ∣ t := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h y) 2)).mpr
    rw [← eq]
    exact dvd_mul_of_dvd_left s _
  have div : 106029 ∣ core a 1 c d := core_dvd ha le_rfl hc (by omega : 1 ≤ d)
  have high : 6 ≤ a := by
    by_contra! h
    interval_cases a
    · have z := common 11 (dvd_trans (by decide : 11 ∣ 106029) div) (by
        rw [eval_core]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (by decide : 11 ∣ geom 3 4) _) _) _)
      omega
    · have z := common 7 (dvd_trans (by decide : 7 ∣ 106029) div) (by
        rw [eval_core]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (by decide : 7 ∣ geom 3 5) _) _) _)
      omega
  refine ⟨high,?_,?_⟩
  · intro e
    have z := common 9 (dvd_trans (by decide : 9 ∣ 106029) div) (by
      rw [eval_core,e]
      exact dvd_mul_of_dvd_right (by decide : 9 ∣ geom 17 3) _)
    omega
  · intro e
    have z := common 3 (dvd_trans (by decide : 3 ∣ 106029) div) (by
      rw [eval_core,e]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 3 ∣ geom 11 1) _) _)
    omega

private def X := [139,149,151,157]

private def stage (A B : ℕ) :=
  decide (2*A ≤ B) || smallmod B (10^21/A) 48 B (2*A) 0 6

private def second (A B : ℕ) :=
  (List.range 80).all fun j => (List.range 100).all fun k =>
    let p := 100*j+k
    decide (p < 139 ∨ p % 2 = 0 ∨ p % 3 = 0 ∨ p % 7 = 0) ||
    [1,2,3].all fun i =>
      decide (10^21 ≤ A*p^i*p*p) || stage (A*p^i) (B*geom p i)

private def checkedCases :=
  (List.range 17).all fun a => decide (a < 6) ||
    X.all fun x => [1,2,3].all fun f =>
      let A := 3^a*7*11*17^2*x^f
      let B := geom 3 a*8*12*307*geom x f
      decide (10^21 ≤ A*139^3) || stage A B || second A B

private lemma checked : checkedCases = true := by decide +kernel

private lemma stage_false {A B z : ℕ} (ha : 0 < A) (hb : 0 < B) (hs : A*z < 10^21)
    (hd : B < 2*A) (hdiv : B ∣ 2*A*z + 6) (hc : stage A B = true) : False := by
  rw [stage,Bool.or_eq_true,decide_eq_true_eq] at hc
  have hz : z ≤ 10^21/A := by
    rw [Nat.le_div_iff_mul_le ha,mul_comm]
    exact hs.le
  exact smallmod_sound hb hz _ _ _ _ _ (by rw [add_zero]; exact dvd_mul_right _ _) hdiv
    (hc.resolve_left hd.not_ge)

private lemma check_second {A B p q r i j k : ℕ}
    (hc : second A B = true) (ha : 0 < A)
    (hp : p.Prime) (pl : 139 ≤ p) (pq : p < q) (qr : q < r)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (pi : p < 8000) (ui : i ≤ 3)
    (hn : A*p^i*q^j*r^k < 10^21) (hd : B*sigma 1 (p^i) < 2*(A*p^i))
    (eq : B*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k) = 2*(A*p^i*q^j*r^k)+6) : False := by
  have mem : p/100 ∈ List.range 80 := List.mem_range.mpr (by omega)
  have rem : p%100 ∈ List.range 100 := List.mem_range.mpr (by omega)
  have cert := List.all_eq_true.mp (List.all_eq_true.mp hc _ mem) _ rem
  dsimp only at cert
  rw [show 100*(p/100)+p%100 = p by omega, Bool.or_eq_true,decide_eq_true_eq] at cert
  have nm {v : ℕ} (small : v ≤ 7) (large : 1 < v) : p%v ≠ 0 := by
    intro h
    have d := Nat.dvd_iff_mod_eq_zero.mpr h
    rcases (Nat.dvd_prime hp).mp d with h|h <;> omega
  have h := cert.resolve_left (by
    have := nm (v:=2) (by decide) (by decide)
    have := nm (v:=3) (by decide) (by decide)
    have := nm (v:=7) (by decide) (by decide)
    omega)
  have ii : i ∈ ([1,2,3] : List ℕ) := by simp; omega
  have hh := List.all_eq_true.mp h _ ii
  rw [Bool.or_eq_true,decide_eq_true_eq,geom_eq hp] at hh
  have lt := (Nat.mul_le_mul (Nat.mul_le_mul_left (A*p^i) (pq.le.trans (Nat.le_self_pow hj.ne' q)))
    ((pq.trans qr).le.trans (Nat.le_self_pow hk.ne' r))).trans_lt hn
  have bp : 0 < B*sigma 1 (p^i) := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,zero_mul,zero_mul] at eq
    omega
  refine stage_false (z:=q^j*r^k) (by have := hp.pos; positivity) bp
    (by rw [← mul_assoc]; exact hn) hd ?_ (hh.resolve_left lt.not_ge)
  rw [mul_assoc 2,← mul_assoc (A*p^i),← eq]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

private lemma arithmetic {a x p q r f i j k : ℕ}
    (ha : 6 ≤ a) (hx : x.Prime) (hp : p.Prime) (xl : 139 ≤ x) (xu : x < 159)
    (xp : x < p) (pq : p < q) (qr : q < r)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hn : 3^a*7*11*17^2*x^f*p^i*q^j*r^k < 10^21)
    (hd : sigma 1 (3^a)*8*12*307*sigma 1 (x^f) < 2*(3^a*7*11*17^2*x^f))
    (he : sigma 1 (3^a)*8*12*307*sigma 1 (x^f)*sigma 1 (p^i) < 2*(3^a*7*11*17^2*x^f*p^i))
    (eq : sigma 1 (3^a)*8*12*307*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k) =
      2*(3^a*7*11*17^2*x^f*p^i*q^j*r^k)+6) : False := by
  let A := 3^a*7*11*17^2*x^f
  let B := sigma 1 (3^a)*8*12*307*sigma 1 (x^f)
  have mn : 16222437 ≤ 3^a*7*11*17^2 := Nat.mul_le_mul_right (17^2)
    (Nat.mul_le_mul_right 11 (Nat.mul_le_mul_right 7 (Nat.pow_le_pow_right (by decide : 0 < 3) ha)))
  have xf := xl.trans (Nat.le_self_pow hf.ne' x)
  have pl := xl.trans xp.le
  have pp := pl.trans (Nat.le_self_pow hi.ne' p)
  have qq := (pl.trans pq.le).trans (Nat.le_self_pow hj.ne' q)
  have rr := (pl.trans (pq.trans qr).le).trans (Nat.le_self_pow hk.ne' r)
  have small : A*139^3 < 10^21 := by
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left A pp) qq) rr).trans_lt hn
    rw [show (139:ℕ)^3 = 139*139*139 by decide, ← mul_assoc, ← mul_assoc]
    exact h
  have ua : a < 17 := by
    by_contra! h
    have ma : 2873756047239 ≤ 3^a*7*11*17^2 := Nat.mul_le_mul_right (17^2)
      (Nat.mul_le_mul_right 11 (Nat.mul_le_mul_right 7 (Nat.pow_le_pow_right (by decide : 0 < 3) h)))
    exact (by decide : ¬ 2873756047239*139*139^3 < 10^21)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul ma xf)).trans_lt small)
  have uf : f ≤ 3 := by
    by_contra! h
    have fx := (Nat.pow_le_pow_right (by decide : 0 < 139) h).trans (Nat.pow_le_pow_left xl f)
    exact (by decide : ¬ 16222437*139^4*139^3 < 10^21)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul mn fx)).trans_lt small)
  have mx : x ∈ X := by
    have h : ∀ y : Fin 159, 139 ≤ y.val → y.val.Prime → y.val ∈ X := by decide +kernel
    exact h ⟨x,xu⟩ xl hx
  have mf : f ∈ ([1,2,3] : List ℕ) := by simp; omega
  have ca := List.all_eq_true.mp checked a (List.mem_range.mpr ua)
  rw [Bool.or_eq_true,decide_eq_true_eq] at ca
  have cf := List.all_eq_true.mp (List.all_eq_true.mp (ca.resolve_left ha.not_gt) _ mx) _ mf
  dsimp only at cf
  rw [Bool.or_eq_true,Bool.or_eq_true,decide_eq_true_eq,geom_eq hx,
    geom_eq (by decide : Nat.Prime 3)] at cf
  have cert : stage A B = true ∨ second A B = true := by
    rcases cf with (h|h)|h
    · exact (small.not_ge h).elim
    · exact .inl h
    · exact .inr h
  have ap : 0 < A := by unfold A; have := hx.pos; positivity
  change B*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k) = 2*(A*p^i*q^j*r^k)+6 at eq
  rcases cert with s|s
  · have bp : 0 < B := by
      by_contra! h0
      rw [Nat.eq_zero_of_le_zero h0,zero_mul,zero_mul,zero_mul] at eq
      omega
    refine stage_false (z:=p^i*q^j*r^k) ap bp (by simp only [← mul_assoc]; exact hn) hd ?_ s
    rw [mul_assoc 2,← mul_assoc A,← mul_assoc A,← eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have ml := Nat.mul_le_mul mn xf
  have ui : i ≤ 3 := by
    by_contra! h
    have px := (Nat.pow_le_pow_right (by decide : 0 < 139) h).trans (Nat.pow_le_pow_left pl i)
    exact (by decide : ¬ 16222437*139*139^4*139*139 < 10^21)
      ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ml px) qq) rr).trans_lt hn)
  have pu : p < 8000 := by
    by_contra! h
    exact (by decide : ¬ 16222437*139*8000*8000*8000 < 10^21)
      ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ml (h.trans (Nat.le_self_pow hi.ne' p)))
        ((h.trans pq.le).trans (Nat.le_self_pow hj.ne' q)))
        ((h.trans (pq.trans qr).le).trans (Nat.le_self_pow hk.ne' r))).trans_lt hn)
  exact check_second s ap hp pl pq qr hi hj hk pu ui hn he eq

private lemma exclude {a b c d x p q r f i j k : ℕ}
    (ha : 4 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 2 ≤ d)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 29 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hn : core a b c d * x^f * p^i * q^j * r^k < 10^21)
    (hwrd : (core a b c d * x^f * p^i * q^j * r^k).Weird)
    (hdef : ∀ u ∈ (core a b c d * x^f * p^i * q^j * r^k).properDivisors, u.Deficient)
    (big17 : 4 ≤ d → 45 ≤ x → False) (bigX : b = 1 → c = 1 → d = 2 → 159 ≤ x → False) : False := by
  have cx := prefix_coprime hx (by omega) a b c d
  have cp := (prefix_coprime hp (by omega) a b c d).mul_right
    (((Nat.coprime_primes hp hx).mpr xp.ne').pow_right f)
  have cq := ((prefix_coprime hq (by omega) a b c d).mul_right
    (((Nat.coprime_primes hq hx).mpr (xp.trans pq).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := (((prefix_coprime hr (by omega) a b c d).mul_right
    (((Nat.coprime_primes hr hx).mpr (xp.trans (pq.trans qr)).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  let m := core a b c d * x^f * p^i * q^j
  have ab : m*r^k < ∑ u ∈ (m*r^k).properDivisors, u := hwrd.1
  obtain ⟨t, ht, hs⟩ : ∃ t, 0 < t ∧ sigma 1 (m*r^k) = 2*(m*r^k)+t := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact ⟨(∑ u ∈ (m*r^k).properDivisors, u) - m*r^k, by omega, by omega⟩
  have eq := hs
  rw [isMultiplicative_sigma.map_mul_of_coprime (cr.symm.pow_right k)] at eq
  have g := prefix_good ha hb hc (by omega : 1 ≤ d)
  have u : 1802493 ≤ core a b c d := Nat.le_of_dvd (by unfold core; positivity)
    (core_dvd ha hb hc hd)
  have mpos : 0 < m := by unfold m core; have := hx.pos; have := hp.pos; have := hq.pos; positivity
  have ms := deficient_bound hdef (dvd_mul_right m (r^k))
    (lt_mul_of_one_lt_right mpos (hr.one_lt.trans_le (Nat.le_self_pow hk.ne' r)))
  have defic (v : ℕ) (dv : v ∣ core a b c d * x^f * p^i) : sigma 1 v < 2*v := by
    have vm : v ∣ m := dvd_mul_of_dvd_left dv _
    exact deficient_bound hdef (dvd_mul_of_dvd_left vm _) ((Nat.le_of_dvd mpos vm).trans_lt
      (lt_mul_of_one_lt_right mpos (hr.one_lt.trans_le (Nat.le_self_pow hk.ne' r))))
  have defx (v : ℕ) (dv : v ∣ core a b c d * x^f) : sigma 1 v < 2*v :=
    defic _ (dvd_mul_of_dvd_left dv _)
  obtain ⟨one,high⟩ := small_prefix ha hb hc hd hx xl hf defx
  have dl : d < 4 := lt_of_not_ge (fun h => big17 h (by omega))
  have xu : x < 10000 := by
    by_contra! bad
    have step := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul u
      (bad.trans (Nat.le_self_pow hf.ne' x)))
      ((bad.trans xp.le).trans (Nat.le_self_pow hi.ne' p)))
      ((bad.trans (xp.trans pq).le).trans (Nat.le_self_pow hj.ne' q)))
      ((bad.trans (xp.trans (pq.trans qr)).le).trans (Nat.le_self_pow hk.ne' r))
    exact (by decide : ¬ 1802493*10000*10000*10000*10000 < 10^21) (step.trans_lt hn)
  have ux := Nat.mul_le_mul u (high.trans (Nat.le_self_pow hf.ne' x))
  have up := Nat.mul_le_mul ux ((high.trans xp.le).trans (Nat.le_self_pow hi.ne' p))
  have pu : p < 100000 := by
    by_contra! h
    have step := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ux (h.trans (Nat.le_self_pow hi.ne' p)))
      ((h.trans pq.le).trans (Nat.le_self_pow hj.ne' q)))
      ((h.trans (pq.trans qr).le).trans (Nat.le_self_pow hk.ne' r))
    exact (by decide : ¬ 1802493*47*100000*100000*100000 < 10^21) (step.trans_lt hn)
  have qu : q < 6000000 := by
    by_contra! h
    have step := Nat.mul_le_mul (Nat.mul_le_mul up (h.trans (Nat.le_self_pow hj.ne' q)))
      ((h.trans qr.le).trans (Nat.le_self_pow hk.ne' r))
    exact (by decide : ¬ 1802493*47*47*6000000*6000000 < 10^21) (step.trans_lt hn)
  have gx := g.mul hx cx (by omega) f
  have gp := gx.mul hp cp (by omega) i
  have gq := gp.mul hq cq (by omega) j
  have ml : 187140230739 ≤ m := Nat.mul_le_mul up
    ((high.trans (xp.trans pq).le).trans (Nat.le_self_pow hj.ne' q))
  have ru : r < 6000000000 := by
    by_contra! h
    exact (by decide : ¬ 187140230739*6000000000 < 10^21)
      ((Nat.mul_le_mul ml (h.trans (Nat.le_self_pow hk.ne' r))).trans_lt hn)
  have gr : Good (m*r^k) := gq.mul hr cr (by omega) k
  have hu : 3*t ≤ m*r^k := by
    have upper := Nat.mul_le_mul ms.le (upper_one hr 28 (by omega) k)
    change sigma 1 m * (28*sigma 1 (r^k)) ≤ 2*m*(29*r^k) at upper
    linarith only [eq,upper,Nat.zero_le (m*r^k)]
  have gap := gap_excess hwrd ht hs gr hu
  subst b
  unfold m at eq
  rw [isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j),
    isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i),
    isMultiplicative_sigma.map_mul_of_coprime (cx.symm.pow_right f)] at eq
  have prod : sigma 1 (core a 1 c d) *
      (sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)) =
      2*(core a 1 c d*(x^f*p^i*q^j*r^k))+t := by
    simp only [← mul_assoc (sigma 1 (core a 1 c d)), ← mul_assoc (core a 1 c d)]
    exact eq
  obtain ⟨ahi,nd,force⟩ := narrow ha hc hd gap prod
  obtain ⟨single,lo⟩ := high_prefix ahi hc hd hx xl hf defx
  have two : d = 2 := by omega
  have tx := force single
  have xu' : x < 159 := lt_of_not_ge (bigX rfl single two)
  subst c d t
  have s1 := defx _ (dvd_refl _)
  have s2 := defic _ (dvd_refl _)
  rw [isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i)] at s2
  rw [isMultiplicative_sigma.map_mul_of_coprime (cx.symm.pow_right f)] at s1 s2
  have sh : sigma 1 (core a 1 1 2) = sigma 1 (3^a)*8*12*307 := by
    rw [eval_core,geom_eq (by decide : Nat.Prime 3)]
    rfl
  rw [sh] at s1 s2 eq
  unfold core at hn s1 s2 eq
  simp only [pow_one] at hn s1 s2 eq
  exact arithmetic ahi hx hp lo xu' xp pq qr hf hi hj hk hn s1 s2 eq

end FourPrimes

open FourPrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro given xs ys h primes
  obtain ⟨b17,_,_,_,bX,_⟩ := given
  obtain ⟨slot,hy,hl⟩ := h
  rcases ys with _ | ⟨⟨x,f⟩,ys⟩
  · simp at hl
  have hlen : ys.length = 3 := by simpa using hl
  obtain ⟨⟨p,i⟩,⟨q,j⟩,⟨r,k⟩,rfl⟩ := List.length_eq_three.mp hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨xl,xl',hx,ox,hf,xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩ := hy
  obtain ⟨⟨a,u⟩,xs,ha,s₁,rfl⟩ := List.forall₂_cons_left_iff.mp slot
  obtain ⟨⟨v,b⟩,xs,hb,s₂,rfl⟩ := List.forall₂_cons_left_iff.mp s₁
  obtain ⟨⟨w,c⟩,xs,hc,s₃,rfl⟩ := List.forall₂_cons_left_iff.mp s₂
  obtain ⟨⟨y,d⟩,xs,hd,s₄,rfl⟩ := List.forall₂_cons_left_iff.mp s₃
  obtain rfl := List.forall₂_nil_left_iff.mp s₄
  obtain rfl : 3 = a := ha.2.1
  obtain rfl : 7 = v := hb.2.1
  obtain rfl : 11 = w := hc.2.1
  obtain rfl : 17 = y := hd.2.1
  intro n hn hw hdef
  have hn' : n = core u b c d * x^f * p^i * q^j * r^k := by
    simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    rfl
  have nn := hn
  have nw := hw
  have nd := hdef
  rw [hn'] at nn nw nd
  refine exclude ha.2.2.1 hb.2.2.1 hc.2.2.1 hd.2.2.1 hf hi hj hk hx hp hq hr xl
    (by omega) (by omega) (by omega) nn nw nd ?_ ?_
  · intro dh xh
    refine b17 [(3,u),(7,b),(11,c),(17,d)] [(x,f),(p,i),(q,j),(r,k)]
      ⟨?_,?_,rfl⟩ primes hn hw hdef
    · exact .cons ⟨ha.1,rfl,Nat.le_trans (by decide : 3 ≤ 4) ha.2.2.1,by simp⟩ (.cons hb (.cons hc
        (.cons ⟨hd.1,rfl,dh,by simp⟩ .nil)))
    · exact ⟨xh,xl',hx,ox,hf,xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩
  · intro h₁ h₂ h₃ xh
    refine bX [(3,u),(7,b),(11,c),(17,d)] [(x,f),(p,i),(q,j),(r,k)]
      ⟨?_,?_,rfl⟩ primes hn hw hdef
    · exact .cons ha (.cons ⟨hb.1,rfl,hb.2.2.1,fun _ => h₁.symm⟩
        (.cons ⟨hc.1,rfl,hc.2.2.1,fun _ => h₂.symm⟩ (.cons ⟨hd.1,rfl,hd.2.2.1,fun _ => h₃.symm⟩ .nil)))
    · exact ⟨xh,xl',hx,ox,hf,xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩
