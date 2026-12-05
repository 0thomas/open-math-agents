import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.GCD.Prime
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Finite intervals in the prime and Egyptian-fraction variants of Erdős 287

The modular-squaring certificate is adapted from the merged Egyptian-fraction
reduction `Erdos287.erdos_287.R1.H2.R1.H1.R1.H1.R1`, commit
81f748601260a6b9b71ad1f7aabe89ae5bc82b8d. The prime pairs, the range
beginning at 79, and the common coverage argument below are new certificates.
-/

namespace Erdos287CertifiedIntervals

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private theorem iterated_squaring_mod (p a s : ℕ) :
    Nat.rec (a % p) (fun _ x => x ^ 2 % p) s = a ^ (2 ^ s) % p := by
  induction s with
  | zero => simp
  | succ s ih =>
    change (Nat.rec (a % p) (fun _ x => x ^ 2 % p) s) ^ 2 % p = a ^ (2 ^ (s+1)) % p
    rw [ih, pow_succ 2, pow_mul, ← Nat.pow_mod]

private theorem prime_from_squares {n k s a : ℕ} (hk : 0 < k) (hlarge : k < (1 <<< (s+1)))
    (hn : n = k * (1 <<< (s+1)) + 1)
    (hres : Nat.rec (a % n) (fun _ x => x ^ 2 % n) s = n - 1) : n.Prime := by
  simp only [Nat.shiftLeft_eq, one_mul] at hlarge hn
  let Q : ℕ := 2 ^ (s+1)
  have hQ : 0 < Q := Nat.two_pow_pos _
  have hQ2 : 2 ≤ Q := by dsimp [Q]; rw [pow_succ]; have := Nat.two_pow_pos s; omega
  have hn3 : 3 ≤ n := by
    have hmul := Nat.mul_le_mul_right Q (show 1 ≤ k by omega)
    change n = k*Q+1 at hn
    simp only [one_mul] at hmul
    omega
  have n_odd : ¬ 2 ∣ n := by
    have two_dvd : 2 ∣ k * Q := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) k
    change n = k*Q+1 at hn
    omega
  have hmod : a ^ (2 ^ s) ≡ n-1 [MOD n] := by
    unfold Nat.ModEq
    rw [← iterated_squaring_mod n a s, hres, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
  by_contra hcomp
  let r := n.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrn : r ∣ n := Nat.minFac_dvd n
  have hr2 : r ≠ 2 := fun h => n_odd (h ▸ hrn)
  have : Fact r.Prime := ⟨hr⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnz : (n : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff n r).mpr hrn
  have hrpow : (a : ZMod r) ^ (2 ^ s) = -1 := by
    have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hmod.of_dvd hrn)
    simpa [Nat.cast_sub (show 1 ≤ n by omega), hnz] using he
  have hnot : (-1 : ZMod r) ≠ 1 := by
    intro h
    have he : (2 : ZMod r) = 0 := by linear_combination -h
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 r).mp (by exact_mod_cast he)))
  have ha : (a : ZMod r) ≠ 0 := by
    intro h
    rw [h, zero_pow (Nat.two_pow_pos s).ne'] at hrpow
    exact neg_ne_zero.mpr one_ne_zero hrpow.symm
  have hfull : (a : ZMod r) ^ (2 ^ (s+1)) = 1 := by
    rw [pow_succ 2, pow_mul, hrpow]
    norm_num
  have hord : orderOf (a : ZMod r) = Q :=
    orderOf_eq_prime_pow (by simpa [hrpow] using hnot) hfull
  have hlittle : (a : ZMod r) ^ (r-1) = 1 := by
    let u : (ZMod r)ˣ := Units.mk0 _ ha
    have hcard : Fintype.card (ZMod r)ˣ = r-1 := by rw [ZMod.card_units_eq_totient, Nat.totient_prime hr]
    have he := congrArg (fun x : (ZMod r)ˣ => (x : ZMod r)) (pow_card_eq_one (x := u))
    simpa [hcard, u] using he
  have hdiv : Q ∣ r - 1 := hord ▸ orderOf_dvd_of_pow_eq_one hlittle
  have hqr : Q < r := by
    have := hr.two_le
    have := Nat.le_of_dvd (by omega : 0 < r - 1) hdiv
    omega
  have hr_sq : r ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hcomp
  change k < Q at hlarge
  change n = k * Q + 1 at hn
  nlinarith [Nat.mul_lt_mul_of_pos_right hlarge hQ, Nat.pow_lt_pow_left hqr (by decide : 2 ≠ 0)]

private def primePair (p : ℕ) : Prop := 3 < p ∧ p.Prime ∧ (2*p-1).Prime

-- Thirty-two squarings recover the initial residue from a small stored base.
private def seed (n k g : ℕ) : ℕ :=
  Nat.rec (1 % n) (fun i a => (a * a * (if k.testBit (31-i) then g else 1)) % n) 32

private abbrev Certificate := ℕ × ℕ × ℕ × ℕ

private def candidate (c : Certificate) : ℕ := c.1 * (1 <<< (c.2.1+1)) + 1

private def verifyPair (c : Certificate) : Bool :=
  let ⟨k,s,a,b⟩ := c
  let scale := 1 <<< (s+1)
  let p := candidate c
  let r := 2*p-1
  let a := seed p k a
  let b := seed r k b
  decide (0 < k ∧ k < scale ∧ 3 < p) &&
    (Nat.rec (a % p) (fun _ x => x^2 % p) s == p-1) &&
    (Nat.rec (b % r) (fun _ x => x^2 % r) (s+1) == r-1)

private theorem verifyPair_sound (c : Certificate) (h : verifyPair c = true) :
    primePair (candidate c) := by
  rcases c with ⟨k,s,a,b⟩
  let scale := 1 <<< (s+1)
  let p := k*scale+1
  let r := 2*p-1
  change (decide (0 < k ∧ k < scale ∧ 3 < p) &&
    (Nat.rec (seed p k a % p) (fun _ x => x^2 % p) s == p-1) &&
    (Nat.rec (seed r k b % r) (fun _ x => x^2 % r) (s+1) == r-1)) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hk,hscale,hbig⟩,ha⟩,hb⟩ := h
  change primePair p
  refine ⟨hbig, prime_from_squares hk hscale rfl ha, ?_⟩
  have hscale2 : 1 <<< ((s+1)+1) = 2 * scale := by
    simp [scale, Nat.shiftLeft_eq, pow_succ, mul_comm]
  apply prime_from_squares (s := s+1) (k := k) hk
  · rw [hscale2]
    omega
  · rw [hscale2]
    dsimp only [p]
    rw [Nat.mul_add]
    have : 2 * (k*scale) = k * (2*scale) := by ring
    omega
  · exact hb

/-- The witness required by the prime variant at a single integer. -/
def DyadicWitness (N : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ N ≤ p ∧ p ≤ 2*N ∧ ((p+1)/2).Prime

private theorem pair_witness {p N : ℕ} (h : primePair p) (hlo : p ≤ N) (hhi : N < 2*p) :
    DyadicWitness N := by
  obtain ⟨hp3, hp, hr⟩ := h
  refine ⟨2*p-1, hr, by omega, by omega, ?_⟩
  rwa [show (2*p-1+1)/2 = p by omega]

private def Covers (a b : ℕ) : Prop := ∀ N : ℕ, a ≤ N → N < b → DyadicWitness N

private theorem extend {a b p : ℕ} (old : Covers a b) (hp : primePair p) (hu : p ≤ b) :
    Covers a (2*p) := by
  intro N hlow hup
  by_cases hn : N < b
  · exact old N hlow hn
  · exact pair_witness hp (by omega) hup

private def Windows (e : ℕ) : Prop :=
  let q := 2^e
  ∃ low high : ℕ, primePair low ∧ primePair high ∧ low < q ∧ q < high ∧
    2*high < 3*low ∧ 4*q < 3*high

private def verifyRow (e : ℕ) (row : Certificate × Certificate) : Bool :=
  let q := 1 <<< e
  let low := candidate row.1
  let high := candidate row.2
  decide (low < q ∧ q < high ∧ 2*high < 3*low ∧ 4*q < 3*high) &&
    verifyPair row.1 && verifyPair row.2

private theorem verifyBlock_sound (first : ℕ) (rows : List (Certificate × Certificate))
    (verified : (rows.zipIdx first).all (fun (row, i) => verifyRow i row) = true)
    (i : ℕ) (hi : first ≤ i) (hi' : i < first + rows.length) : Windows i := by
  have hn : i-first < rows.length := by omega
  let row := rows[i-first]
  have hm : (row, first + (i-first)) ∈ rows.zipIdx first := by
    rw [List.mk_add_mem_zipIdx_iff_getElem?]
    exact List.getElem?_eq_getElem hn
  rw [Nat.add_sub_of_le hi] at hm
  have h := List.all_eq_true.mp verified _ hm
  change verifyRow i row = true at h
  simp only [verifyRow, Bool.and_eq_true, decide_eq_true_eq, Nat.shiftLeft_eq, one_mul] at h
  exact ⟨_,_,verifyPair_sound _ h.1.2,verifyPair_sound _ h.2,h.1.1⟩

private theorem band_covers {e N : ℕ} (hw : Windows e) (hN : 2^e ≤ N) (hN' : N ≤ 2^(e+1)) :
    DyadicWitness N := by
  obtain ⟨low,high,hl,hh,hlq,hqh,hsep,hend⟩ := hw
  rw [pow_succ] at hN'
  by_cases h : N < 2*low
  · exact pair_witness hl (by omega) h
  · exact pair_witness hh (by omega) (by omega)

/-- The two types of prime witness in the eight Egyptian-fraction leaves. -/
def EgyptianWindows (e : ℕ) : Prop :=
  let q := 2^e
  (∀ B : ℕ, 2*q+1 ≤ B → B < 4*q →
    ∃ p : ℕ, 3 < p ∧ p.Prime ∧ (2*p-1).Prime ∧ 2*p < B ∧ B < 3*p) ∧
  (∃ p : ℕ, 3 < p ∧ p.Prime ∧ (2*p-1).Prime ∧ q < p ∧ 2*p < 3*q ∧ 4*q ≤ 3*p)

private theorem window_obstructions {e : ℕ} (hw : Windows e) : EgyptianWindows e := by
  obtain ⟨low,high,⟨hl3,hl,hl'⟩,⟨hh3,hh,hh'⟩,hlq,hqh,hs,hhq⟩ := hw
  constructor
  · intro B hlo hhi
    by_cases h : B < 3*low
    · exact ⟨low,hl3,hl,hl',by omega,h⟩
    · exact ⟨high,hh3,hh,hh',by omega,by omega⟩
  · exact ⟨high,hh3,hh,hh',hqh,by omega,hhq.le⟩
private theorem initial_prime_range : Covers 79 (2^55) := by
  have b0 : Covers 79 79 := fun _ h h' => (by omega : False).elim
  have p1 : primePair 79 := by norm_num [primePair]
  have b1 : Covers 79 158 := extend b0 p1 (by decide)
  have p2 : primePair 157 := by norm_num [primePair]
  have b2 : Covers 79 314 := extend b1 p2 (by decide)
  have p3 : primePair 307 := by norm_num [primePair]
  have b3 : Covers 79 614 := extend b2 p3 (by decide)
  have p4 : primePair 607 := by norm_num [primePair]
  have b4 : Covers 79 1214 := extend b3 p4 (by decide)
  have p5 : primePair 1171 := by norm_num [primePair]
  have b5 : Covers 79 2342 := extend b4 p5 (by decide)
  have p6 : primePair 2311 := by norm_num [primePair]
  have b6 : Covers 79 4622 := extend b5 p6 (by decide)
  have p7 : primePair 4621 := by norm_num [primePair]
  have b7 : Covers 79 9242 := extend b6 p7 (by decide)
  have p8 : primePair 9241 := by norm_num [primePair]
  have b8 : Covers 79 18482 := extend b7 p8 (by decide)
  have p9 : primePair 18457 := by norm_num [primePair]
  have b9 : Covers 79 36914 := extend b8 p9 (by decide)
  have p10 : primePair 36847 := by norm_num [primePair]
  have b10 : Covers 79 73694 := extend b9 p10 (by decide)
  have p11 : primePair 73477 := by norm_num [primePair]
  have b11 : Covers 79 146954 := extend b10 p11 (by decide)
  have p12 : primePair 146389 := by norm_num [primePair]
  have b12 : Covers 79 292778 := extend b11 p12 (by decide)
  have p13 : primePair 292759 := by norm_num [primePair]
  have b13 : Covers 79 585518 := extend b12 p13 (by decide)
  have p14 : primePair 585517 := by norm_num [primePair]
  have b14 : Covers 79 1171034 := extend b13 p14 (by decide)
  have p15 : primePair 1170727 := by norm_num [primePair]
  have b15 : Covers 79 2341454 := extend b14 p15 (by decide)
  have p16 : primePair 2297857 := verifyPair_sound (1122, 10, 5, 5) (by decide +kernel)
  have b16 : Covers 79 4595714 := extend b15 p16 (by decide)
  have p17 : primePair 4263937 := verifyPair_sound (1041, 11, 5, 5) (by decide +kernel)
  have b17 : Covers 79 8527874 := extend b16 p17 (by decide)
  have p18 : primePair 8380417 := verifyPair_sound (2046, 11, 5, 5) (by decide +kernel)
  have b18 : Covers 79 16760834 := extend b17 p18 (by decide)
  have p19 : primePair 16674817 := verifyPair_sound (4071, 11, 5, 5) (by decide +kernel)
  have b19 : Covers 79 33349634 := extend b18 p19 (by decide)
  have p20 : primePair 33005569 := verifyPair_sound (4029, 12, 23, 5) (by decide +kernel)
  have b20 : Covers 79 66011138 := extend b19 p20 (by decide)
  have p21 : primePair 65028097 := verifyPair_sound (7938, 12, 5, 5) (by decide +kernel)
  have b21 : Covers 79 130056194 := extend b20 p21 (by decide)
  have p22 : primePair 125534209 := verifyPair_sound (7662, 13, 7, 5) (by decide +kernel)
  have b22 : Covers 79 251068418 := extend b21 p22 (by decide)
  have p23 : primePair 249593857 := verifyPair_sound (15234, 13, 5, 5) (by decide +kernel)
  have b23 : Covers 79 499187714 := extend b22 p23 (by decide)
  have p24 : primePair 497123329 := verifyPair_sound (15171, 14, 7, 5) (by decide +kernel)
  have b24 : Covers 79 994246658 := extend b23 p24 (by decide)
  have p25 : primePair 988446721 := verifyPair_sound (30165, 14, 7, 7) (by decide +kernel)
  have b25 : Covers 79 1976893442 := extend b24 p25 (by decide)
  have p26 : primePair 1971978241 := verifyPair_sound (30090, 15, 11, 7) (by decide +kernel)
  have b26 : Covers 79 3943956482 := extend b25 p26 (by decide)
  have p27 : primePair 3941203969 := verifyPair_sound (60138, 15, 7, 5) (by decide +kernel)
  have b27 : Covers 79 7882407938 := extend b26 p27 (by decide)
  have p28 : primePair 7847804929 := verifyPair_sound (59874, 16, 7, 5) (by decide +kernel)
  have b28 : Covers 79 15695609858 := extend b27 p28 (by decide)
  have p29 : primePair 15636234241 := verifyPair_sound (119295, 16, 7, 13) (by decide +kernel)
  have b29 : Covers 79 31272468482 := extend b28 p29 (by decide)
  have p30 : primePair 31235506177 := verifyPair_sound (119154, 17, 5, 5) (by decide +kernel)
  have b30 : Covers 79 62471012354 := extend b29 p30 (by decide)
  have p31 : primePair 62456856577 := verifyPair_sound (238254, 17, 5, 5) (by decide +kernel)
  have b31 : Covers 79 124913713154 := extend b30 p31 (by decide)
  have p32 : primePair 124809904129 := verifyPair_sound (238056, 18, 17, 5) (by decide +kernel)
  have b32 : Covers 79 249619808258 := extend b31 p32 (by decide)
  have p33 : primePair 249542737921 := verifyPair_sound (475965, 18, 17, 11) (by decide +kernel)
  have b33 : Covers 79 499085475842 := extend b32 p33 (by decide)
  have p34 : primePair 498821234689 := verifyPair_sound (475713, 19, 11, 5) (by decide +kernel)
  have b34 : Covers 79 997642469378 := extend b33 p34 (by decide)
  have p35 : primePair 997642469377 := verifyPair_sound (951426, 19, 5, 5) (by decide +kernel)
  have b35 : Covers 79 1995284938754 := extend b34 p35 (by decide)
  have p36 : primePair 1994272014337 := verifyPair_sound (950943, 20, 5, 5) (by decide +kernel)
  have b36 : Covers 79 3988544028674 := extend b35 p36 (by decide)
  have p37 : primePair 3988443365377 := verifyPair_sound (1901838, 20, 5, 5) (by decide +kernel)
  have b37 : Covers 79 7976886730754 := extend b36 p37 (by decide)
  have p38 : primePair 7975792017409 := verifyPair_sound (1901577, 21, 7, 5) (by decide +kernel)
  have b38 : Covers 79 15951584034818 := extend b37 p38 (by decide)
  have p39 : primePair 15951533703169 := verifyPair_sound (3803142, 21, 19, 5) (by decide +kernel)
  have b39 : Covers 79 31903067406338 := extend b38 p39 (by decide)
  have p40 : primePair 31902262099969 := verifyPair_sound (3803046, 22, 11, 5) (by decide +kernel)
  have b40 : Covers 79 63804524199938 := extend b39 p40 (by decide)
  have p41 : primePair 63799264542721 := verifyPair_sound (7605465, 22, 13, 11) (by decide +kernel)
  have b41 : Covers 79 127598529085442 := extend b40 p41 (by decide)
  have p42 : primePair 127582926274561 := verifyPair_sound (7604535, 23, 11, 7) (by decide +kernel)
  have b42 : Covers 79 255165852549122 := extend b41 p42 (by decide)
  have p43 : primePair 255159913414657 := verifyPair_sound (15208716, 23, 5, 5) (by decide +kernel)
  have b43 : Covers 79 510319826829314 := extend b42 p43 (by decide)
  have p44 : primePair 510319625502721 := verifyPair_sound (15208710, 24, 7, 13) (by decide +kernel)
  have b44 : Covers 79 1020639251005442 := extend b43 p44 (by decide)
  have p45 : primePair 1020633513197569 := verifyPair_sound (30417249, 24, 7, 5) (by decide +kernel)
  have b45 : Covers 79 2041267026395138 := extend b44 p45 (by decide)
  have p46 : primePair 2041248303022081 := verifyPair_sound (30416970, 25, 7, 11) (by decide +kernel)
  have b46 : Covers 79 4082496606044162 := extend b45 p46 (by decide)
  have p47 : primePair 4082492176859137 := verifyPair_sound (60833874, 25, 5, 5) (by decide +kernel)
  have b47 : Covers 79 8164984353718274 := extend b46 p47 (by decide)
  have p48 : primePair 8164949725544449 := verifyPair_sound (60833616, 26, 7, 5) (by decide +kernel)
  have b48 : Covers 79 16329899451088898 := extend b47 p48 (by decide)
  have p49 : primePair 16329849119440897 := verifyPair_sound (121666857, 26, 5, 5) (by decide +kernel)
  have b49 : Covers 79 32659698238881794 := extend b48 p49 (by decide)
  have p50 : primePair 32659505770659841 := verifyPair_sound (121666140, 27, 7, 7) (by decide +kernel)
  have b50 : Covers 79 65319011541319682 := extend b49 p50 (by decide)
  exact fun N hlo hhi => b50 N hlo (hhi.trans_le (by decide))

private theorem blocks_55_71 (e : ℕ) (hl : 55 ≤ e) (hr : e < 71) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63082680, 28, 7, 11), (89925924, 28, 7, 5)),
    ((63083244, 29, 5, 5), (89925924, 29, 5, 5)),
    ((63082905, 30, 11, 7), (89926491, 30, 11, 5)),
    ((63082506, 31, 5, 5), (89926113, 31, 7, 5)),
    ((63082773, 32, 5, 5), (89926134, 32, 7, 5)),
    ((63082530, 33, 13, 11), (89927049, 33, 5, 5)),
    ((63082737, 34, 5, 5), (89927100, 34, 7, 7)),
    ((63083046, 35, 5, 5), (89926716, 35, 5, 5)),
    ((63083175, 36, 7, 7), (89926263, 36, 5, 5)),
    ((63083454, 37, 5, 5), (89926620, 37, 11, 11)),
    ((63082665, 38, 7, 7), (89925990, 38, 13, 13)),
    ((63083160, 39, 13, 11), (89926593, 39, 7, 5)),
    ((63082545, 40, 7, 13), (89927253, 40, 5, 5)),
    ((63082824, 41, 5, 5), (89926464, 41, 5, 5)),
    ((63083301, 42, 7, 5), (89927205, 42, 11, 7)),
    ((63083085, 43, 11, 7), (89926173, 43, 7, 5))]
  exact verifyBlock_sound 55 rows (by decide +kernel) e hl (by change e < 55 + 16; omega)

private theorem blocks_71_87 (e : ℕ) (hl : 71 ≤ e) (hr : e < 87) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63083085, 44, 7, 7), (89925885, 44, 11, 11)),
    ((63083049, 45, 5, 5), (89928717, 45, 23, 5)),
    ((63082701, 46, 7, 5), (89925930, 46, 7, 11)),
    ((63083781, 47, 5, 5), (89927346, 47, 5, 5)),
    ((63082494, 48, 7, 5), (89926314, 48, 7, 5)),
    ((63083799, 49, 5, 5), (89926389, 49, 5, 5)),
    ((63082902, 50, 5, 5), (89928021, 50, 23, 5)),
    ((63082548, 51, 13, 5), (89927040, 51, 11, 11)),
    ((63082524, 52, 7, 5), (89927118, 52, 5, 5)),
    ((63083694, 53, 5, 5), (89925900, 53, 11, 7)),
    ((63082656, 54, 11, 5), (89928045, 54, 29, 7)),
    ((63088683, 55, 13, 5), (89928456, 55, 5, 5)),
    ((63082383, 56, 5, 5), (89926278, 56, 5, 5)),
    ((63082440, 57, 7, 7), (89926242, 57, 13, 5)),
    ((63082401, 58, 7, 5), (89928792, 58, 5, 5)),
    ((63082908, 59, 11, 5), (89926326, 59, 5, 5))]
  exact verifyBlock_sound 71 rows (by decide +kernel) e hl (by change e < 71 + 16; omega)

private theorem blocks_87_103 (e : ℕ) (hl : 87 ≤ e) (hr : e < 103) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63083085, 60, 7, 11), (89926059, 60, 7, 5)),
    ((63083085, 61, 11, 7), (89926575, 61, 7, 7)),
    ((63083160, 62, 11, 11), (89926800, 62, 7, 13)),
    ((63083283, 63, 11, 5), (89926950, 63, 7, 7)),
    ((63082569, 64, 7, 5), (89925984, 64, 7, 5)),
    ((63082920, 65, 7, 13), (89927649, 65, 5, 5)),
    ((63083427, 66, 5, 5), (89927187, 66, 5, 5)),
    ((63082383, 67, 17, 5), (89925993, 67, 7, 5)),
    ((63082968, 68, 5, 5), (89929050, 68, 11, 7)),
    ((63083724, 69, 5, 5), (89926410, 69, 13, 13)),
    ((63089910, 70, 17, 7), (89925942, 70, 5, 5)),
    ((63082563, 71, 7, 5), (89929368, 71, 7, 5)),
    ((63082509, 72, 13, 5), (89925999, 72, 7, 5)),
    ((63085962, 73, 17, 5), (89925900, 73, 7, 13)),
    ((63083526, 74, 7, 5), (89927286, 74, 13, 5)),
    ((63082401, 75, 5, 5), (89926383, 75, 7, 5))]
  exact verifyBlock_sound 87 rows (by decide +kernel) e hl (by change e < 87 + 16; omega)

private theorem blocks_103_119 (e : ℕ) (hl : 103 ≤ e) (hr : e < 119) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63082845, 76, 11, 13), (89929785, 76, 7, 17)),
    ((63083862, 77, 7, 5), (89927472, 77, 7, 5)),
    ((63083685, 78, 37, 11), (89926551, 78, 7, 5)),
    ((63085611, 79, 5, 5), (89928021, 79, 5, 5)),
    ((63082944, 80, 13, 5), (89926419, 80, 7, 5)),
    ((63084714, 81, 5, 5), (89926437, 81, 7, 5)),
    ((63086745, 82, 7, 13), (89926662, 82, 5, 5)),
    ((63083841, 83, 5, 5), (89928375, 83, 7, 19)),
    ((63083199, 84, 13, 5), (89930838, 84, 5, 5)),
    ((63083220, 85, 7, 7), (89927757, 85, 7, 5)),
    ((63086436, 86, 11, 5), (89926482, 86, 5, 5)),
    ((63083496, 87, 5, 5), (89927613, 87, 7, 5)),
    ((63088305, 88, 17, 11), (89927790, 88, 7, 11)),
    ((63083265, 89, 23, 11), (89932887, 89, 7, 5)),
    ((63083631, 90, 7, 5), (89931507, 90, 5, 5)),
    ((63083580, 91, 11, 13), (89926503, 91, 11, 5))]
  exact verifyBlock_sound 103 rows (by decide +kernel) e hl (by change e < 103 + 16; omega)

private theorem blocks_119_135 (e : ℕ) (hl : 119 ≤ e) (hr : e < 135) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63086844, 92, 7, 5), (89926848, 92, 5, 5)),
    ((63086379, 93, 5, 5), (89929620, 93, 13, 7)),
    ((63084717, 94, 5, 5), (89927895, 94, 7, 11)),
    ((63088320, 95, 17, 7), (89926746, 95, 5, 5)),
    ((63086904, 96, 7, 5), (89926878, 96, 5, 5)),
    ((63086592, 97, 13, 5), (89933154, 97, 5, 5)),
    ((63083595, 98, 11, 7), (89932257, 98, 5, 5)),
    ((63085320, 99, 11, 7), (89929326, 99, 5, 5)),
    ((63082524, 100, 7, 5), (89937429, 100, 7, 5)),
    ((63086430, 101, 17, 7), (89926044, 101, 5, 5)),
    ((63086325, 102, 7, 7), (89926176, 102, 17, 5)),
    ((63087126, 103, 5, 5), (89926071, 103, 5, 5)),
    ((63084375, 104, 7, 11), (89926440, 104, 7, 7)),
    ((63084897, 105, 7, 5), (89926440, 105, 7, 29)),
    ((63084561, 106, 7, 5), (89926545, 106, 13, 7)),
    ((63085506, 107, 5, 5), (89926170, 107, 7, 13))]
  exact verifyBlock_sound 119 rows (by decide +kernel) e hl (by change e < 119 + 16; omega)

private theorem blocks_135_151 (e : ℕ) (hl : 135 ≤ e) (hr : e < 151) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63085485, 108, 7, 7), (89927994, 108, 7, 5)),
    ((63094824, 109, 5, 5), (89926614, 109, 5, 5)),
    ((63082980, 110, 7, 7), (89926491, 110, 7, 5)),
    ((63086916, 111, 5, 5), (89927838, 111, 19, 5)),
    ((63082863, 112, 5, 5), (89929233, 112, 5, 5)),
    ((63085152, 113, 7, 5), (89927772, 113, 7, 5)),
    ((63082635, 114, 19, 13), (89929650, 114, 7, 11)),
    ((63090441, 115, 5, 5), (89926761, 115, 5, 5)),
    ((63097155, 116, 7, 7), (89926104, 116, 7, 5)),
    ((63089877, 117, 11, 5), (89932044, 117, 5, 5)),
    ((63082560, 118, 11, 7), (89927085, 118, 7, 11)),
    ((63083895, 119, 11, 11), (89927301, 119, 5, 5)),
    ((63082770, 120, 7, 11), (89931633, 120, 5, 5)),
    ((63082770, 121, 11, 7), (89931264, 121, 5, 5)),
    ((63087417, 122, 5, 5), (89928900, 122, 7, 13)),
    ((63085740, 123, 17, 7), (89928876, 123, 5, 5))]
  exact verifyBlock_sound 135 rows (by decide +kernel) e hl (by change e < 135 + 16; omega)

private theorem blocks_151_167 (e : ℕ) (hl : 151 ≤ e) (hr : e < 167) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63082530, 124, 11, 11), (89926323, 124, 5, 5)),
    ((63084042, 125, 13, 5), (89936925, 125, 11, 7)),
    ((63084615, 126, 7, 19), (89927847, 126, 5, 5)),
    ((63082548, 127, 7, 5), (89928651, 127, 5, 5)),
    ((63090099, 128, 7, 5), (89926083, 128, 5, 5)),
    ((63090630, 129, 7, 7), (89926734, 129, 5, 5)),
    ((63091686, 130, 11, 5), (89929455, 130, 17, 13)),
    ((63082860, 131, 11, 7), (89928963, 131, 7, 5)),
    ((63087360, 132, 17, 13), (89959254, 132, 17, 5)),
    ((63083640, 133, 7, 7), (89930190, 133, 11, 13)),
    ((63082671, 134, 23, 5), (89934111, 134, 13, 5)),
    ((63085161, 135, 5, 5), (89931465, 135, 7, 7)),
    ((63084723, 136, 5, 5), (89933790, 136, 11, 7)),
    ((63084324, 137, 5, 5), (89929194, 137, 5, 5)),
    ((63083826, 138, 7, 5), (89928117, 138, 5, 5)),
    ((63086271, 139, 5, 5), (89931585, 139, 11, 7))]
  exact verifyBlock_sound 151 rows (by decide +kernel) e hl (by change e < 151 + 16; omega)

private theorem blocks_167_183 (e : ℕ) (hl : 167 ≤ e) (hr : e < 183) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63092979, 140, 7, 5), (89927244, 140, 13, 5)),
    ((63083862, 141, 7, 5), (89939970, 141, 7, 7)),
    ((63091737, 142, 5, 5), (89933376, 142, 7, 5)),
    ((63086973, 143, 7, 5), (89927871, 143, 5, 5)),
    ((63084714, 144, 23, 5), (89932005, 144, 7, 17)),
    ((63086157, 145, 7, 5), (89931132, 145, 7, 5)),
    ((63088365, 146, 7, 13), (89941500, 146, 7, 13)),
    ((63086358, 147, 7, 5), (89928273, 147, 7, 5)),
    ((63083940, 148, 7, 11), (89928273, 148, 5, 5)),
    ((63090969, 149, 5, 5), (89928207, 149, 7, 5)),
    ((63083715, 150, 7, 17), (89928246, 150, 7, 5)),
    ((63096750, 151, 7, 11), (89927091, 151, 5, 5)),
    ((63083283, 152, 5, 5), (89927520, 152, 7, 11)),
    ((63088305, 153, 13, 11), (89937177, 153, 7, 5)),
    ((63085296, 154, 7, 5), (89929317, 154, 5, 5)),
    ((63109548, 155, 7, 5), (89931840, 155, 7, 17))]
  exact verifyBlock_sound 167 rows (by decide +kernel) e hl (by change e < 167 + 16; omega)

private theorem blocks_183_199 (e : ℕ) (hl : 183 ≤ e) (hr : e < 199) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63087915, 156, 7, 19), (89932653, 156, 5, 5)),
    ((63084912, 157, 17, 5), (89926644, 157, 5, 5)),
    ((63089061, 158, 11, 5), (89926491, 158, 7, 5)),
    ((63083040, 159, 7, 11), (89926851, 159, 5, 5)),
    ((63099138, 160, 5, 5), (89929224, 160, 23, 5)),
    ((63083979, 161, 5, 5), (89943219, 161, 5, 5)),
    ((63094476, 162, 11, 5), (89928561, 162, 7, 5)),
    ((63098226, 163, 5, 5), (89932698, 163, 11, 5)),
    ((63094239, 164, 7, 5), (89933793, 164, 5, 5)),
    ((63092877, 165, 7, 5), (89937450, 165, 7, 7)),
    ((63083286, 166, 17, 5), (89934120, 166, 7, 17)),
    ((63103296, 167, 5, 5), (89926176, 167, 5, 5)),
    ((63090885, 168, 43, 7), (89927853, 168, 5, 5)),
    ((63086877, 169, 11, 5), (89931354, 169, 5, 5)),
    ((63085905, 170, 11, 7), (89926422, 170, 5, 5)),
    ((63092406, 171, 5, 5), (89950476, 171, 5, 5))]
  exact verifyBlock_sound 183 rows (by decide +kernel) e hl (by change e < 183 + 16; omega)

private theorem blocks_199_215 (e : ℕ) (hl : 199 ≤ e) (hr : e < 215) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63087759, 172, 11, 5), (89927184, 172, 7, 5)),
    ((63094707, 173, 7, 5), (89969502, 173, 13, 5)),
    ((63092652, 174, 5, 5), (89928000, 174, 7, 7)),
    ((63088356, 175, 5, 5), (89926320, 175, 7, 37)),
    ((63082530, 176, 13, 13), (89925999, 176, 7, 5)),
    ((63090819, 177, 5, 5), (89927445, 177, 7, 11)),
    ((63087501, 178, 7, 5), (89929302, 178, 5, 5)),
    ((63105453, 179, 7, 5), (89931795, 179, 7, 7)),
    ((63100569, 180, 17, 5), (89929575, 180, 7, 7)),
    ((63085032, 181, 7, 5), (89930205, 181, 7, 11)),
    ((63084876, 182, 11, 5), (89930226, 182, 13, 5)),
    ((63083796, 183, 5, 5), (89957970, 183, 13, 7)),
    ((63090735, 184, 7, 13), (89934348, 184, 5, 5)),
    ((63083784, 185, 5, 5), (89930904, 185, 5, 5)),
    ((63083712, 186, 5, 5), (89930940, 186, 7, 7)),
    ((63109761, 187, 5, 5), (89933118, 187, 13, 5))]
  exact verifyBlock_sound 199 rows (by decide +kernel) e hl (by change e < 199 + 16; omega)

private theorem blocks_215_231 (e : ℕ) (hl : 215 ≤ e) (hr : e < 231) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63091014, 188, 17, 5), (89931363, 188, 5, 5)),
    ((63082842, 189, 11, 5), (89929167, 189, 7, 5)),
    ((63117057, 190, 5, 5), (89946516, 190, 13, 5)),
    ((63083085, 191, 7, 7), (89935500, 191, 7, 13)),
    ((63085248, 192, 5, 5), (89930250, 192, 13, 7)),
    ((63101532, 193, 7, 5), (89929032, 193, 7, 5)),
    ((63083421, 194, 7, 5), (89931420, 194, 7, 23)),
    ((63089328, 195, 7, 5), (89926131, 195, 5, 5)),
    ((63083748, 196, 5, 5), (89932119, 196, 7, 5)),
    ((63099240, 197, 11, 7), (89951610, 197, 13, 11)),
    ((63084660, 198, 7, 11), (89939205, 198, 7, 13)),
    ((63105225, 199, 7, 13), (89929101, 199, 5, 5)),
    ((63084228, 200, 5, 5), (89931819, 200, 7, 5)),
    ((63123885, 201, 7, 17), (89932479, 201, 5, 5)),
    ((63113892, 202, 5, 5), (89933862, 202, 5, 5)),
    ((63100956, 203, 5, 5), (89944905, 203, 17, 7))]
  exact verifyBlock_sound 215 rows (by decide +kernel) e hl (by change e < 215 + 16; omega)

private theorem blocks_231_247 (e : ℕ) (hl : 231 ≤ e) (hr : e < 247) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63083568, 204, 5, 5), (89926305, 204, 19, 13)),
    ((63087054, 205, 5, 5), (89939349, 205, 5, 5)),
    ((63082446, 206, 13, 5), (89928147, 206, 5, 5)),
    ((63082740, 207, 11, 13), (89929800, 207, 7, 13)),
    ((63104580, 208, 13, 13), (89935113, 208, 5, 5)),
    ((63090339, 209, 5, 5), (89926335, 209, 7, 7)),
    ((63092772, 210, 5, 5), (89926995, 210, 23, 7)),
    ((63085185, 211, 17, 7), (89931915, 211, 7, 11)),
    ((63094788, 212, 5, 5), (89937915, 212, 7, 11)),
    ((63085359, 213, 5, 5), (89928399, 213, 5, 5)),
    ((63096021, 214, 11, 5), (89953416, 214, 13, 5)),
    ((63092400, 215, 11, 11), (89926188, 215, 7, 5)),
    ((63082908, 216, 5, 5), (89941314, 216, 7, 5)),
    ((63083100, 217, 7, 11), (89926467, 217, 7, 5)),
    ((63099492, 218, 5, 5), (89926491, 218, 7, 5)),
    ((63088740, 219, 7, 7), (89945571, 219, 5, 5))]
  exact verifyBlock_sound 231 rows (by decide +kernel) e hl (by change e < 231 + 16; omega)

private theorem blocks_247_263 (e : ℕ) (hl : 247 ≤ e) (hr : e < 263) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63093888, 220, 5, 5), (89975844, 220, 17, 5)),
    ((63084585, 221, 7, 31), (89927607, 221, 13, 5)),
    ((63109221, 222, 13, 5), (89948166, 222, 17, 5)),
    ((63114951, 223, 5, 5), (89958345, 223, 7, 11)),
    ((63094185, 224, 17, 13), (89977314, 224, 17, 5)),
    ((63096147, 225, 7, 5), (89928579, 225, 5, 5)),
    ((63102582, 226, 5, 5), (89935947, 226, 5, 5)),
    ((63107991, 227, 5, 5), (89928876, 227, 5, 5)),
    ((63087579, 228, 7, 5), (89946429, 228, 7, 5)),
    ((63085752, 229, 17, 5), (89950380, 229, 29, 7)),
    ((63091830, 230, 7, 11), (89929530, 230, 7, 13)),
    ((63095748, 231, 7, 5), (89955273, 231, 7, 5)),
    ((63102099, 232, 7, 5), (89939754, 232, 17, 5)),
    ((63092502, 233, 7, 5), (89928195, 233, 13, 11)),
    ((63086025, 234, 7, 11), (89933040, 234, 7, 7)),
    ((63112491, 235, 5, 5), (89935680, 235, 13, 7))]
  exact verifyBlock_sound 247 rows (by decide +kernel) e hl (by change e < 247 + 16; omega)

private theorem blocks_263_279 (e : ℕ) (hl : 263 ≤ e) (hr : e < 279) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63086394, 236, 11, 5), (89955423, 236, 5, 5)),
    ((63086394, 237, 5, 5), (89926995, 237, 11, 7)),
    ((63110385, 238, 17, 7), (89941566, 238, 7, 5)),
    ((63083763, 239, 11, 5), (89961258, 239, 7, 5)),
    ((63103803, 240, 5, 5), (89948958, 240, 5, 5)),
    ((63097470, 241, 11, 7), (89934324, 241, 5, 5)),
    ((63083085, 242, 7, 7), (89932326, 242, 17, 5)),
    ((63089931, 243, 5, 5), (89940561, 243, 5, 5)),
    ((63091269, 244, 7, 5), (89934618, 244, 5, 5)),
    ((63119592, 245, 7, 5), (89928525, 245, 11, 7)),
    ((63092367, 246, 5, 5), (89931396, 246, 7, 5)),
    ((63091206, 247, 5, 5), (89927043, 247, 7, 5)),
    ((63087795, 248, 11, 7), (89928465, 248, 7, 13)),
    ((63086694, 249, 5, 5), (89973645, 249, 7, 11)),
    ((63092421, 250, 13, 5), (89930235, 250, 7, 11)),
    ((63082425, 251, 11, 13), (89929770, 251, 11, 11))]
  exact verifyBlock_sound 263 rows (by decide +kernel) e hl (by change e < 263 + 16; omega)

private theorem blocks_279_295 (e : ℕ) (hl : 279 ≤ e) (hr : e < 295) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63083328, 252, 5, 5), (89935728, 252, 5, 5)),
    ((63119694, 253, 5, 5), (89939175, 253, 7, 7)),
    ((63097032, 254, 5, 5), (89927730, 254, 7, 11)),
    ((63085383, 255, 13, 5), (89928771, 255, 5, 5)),
    ((63084375, 256, 7, 7), (89934429, 256, 7, 5)),
    ((63091077, 257, 17, 5), (89937234, 257, 5, 5)),
    ((63094947, 258, 5, 5), (89928462, 258, 5, 5)),
    ((63093426, 259, 5, 5), (89947908, 259, 7, 5)),
    ((63092115, 260, 7, 7), (89960883, 260, 5, 5)),
    ((63110625, 261, 29, 7), (89950860, 261, 7, 13)),
    ((63092442, 262, 5, 5), (89987226, 262, 17, 5)),
    ((63092013, 263, 7, 5), (89928771, 263, 5, 5)),
    ((63154365, 264, 7, 7), (89936163, 264, 5, 5)),
    ((63127179, 265, 5, 5), (89927259, 265, 5, 5)),
    ((63082896, 266, 7, 5), (89931402, 266, 5, 5)),
    ((63106155, 267, 11, 11), (89979876, 267, 5, 5))]
  exact verifyBlock_sound 279 rows (by decide +kernel) e hl (by change e < 279 + 16; omega)

private theorem blocks_295_311 (e : ℕ) (hl : 295 ≤ e) (hr : e < 311) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63101214, 268, 7, 5), (89938878, 268, 5, 5)),
    ((63109110, 269, 11, 7), (89926575, 269, 7, 13)),
    ((63131376, 270, 37, 5), (89926851, 270, 11, 5)),
    ((63096918, 271, 7, 5), (89936718, 271, 7, 5)),
    ((63097959, 272, 13, 5), (89927244, 272, 13, 5)),
    ((63085224, 273, 5, 5), (89928750, 273, 7, 11)),
    ((63099387, 274, 5, 5), (89977281, 274, 23, 5)),
    ((63083280, 275, 23, 7), (89929770, 275, 17, 11)),
    ((63101658, 276, 5, 5), (89933853, 276, 5, 5)),
    ((63090324, 277, 5, 5), (89928462, 277, 7, 5)),
    ((63085110, 278, 7, 13), (89933400, 278, 7, 11)),
    ((63116781, 279, 5, 5), (89946156, 279, 5, 5)),
    ((63093360, 280, 7, 19), (89955495, 280, 11, 11)),
    ((63125610, 281, 7, 7), (89939442, 281, 7, 5)),
    ((63087627, 282, 5, 5), (89943246, 282, 7, 5)),
    ((63092886, 283, 5, 5), (89928171, 283, 5, 5))]
  exact verifyBlock_sound 295 rows (by decide +kernel) e hl (by change e < 295 + 16; omega)

private theorem blocks_311_327 (e : ℕ) (hl : 311 ≤ e) (hr : e < 327) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63091233, 284, 5, 5), (89932554, 284, 7, 5)),
    ((63090120, 285, 7, 13), (89928810, 285, 7, 11)),
    ((63088260, 286, 7, 7), (89941926, 286, 7, 5)),
    ((63097218, 287, 7, 5), (89937465, 287, 7, 7)),
    ((63093003, 288, 5, 5), (89926794, 288, 7, 5)),
    ((63082569, 289, 5, 5), (89929092, 289, 7, 5)),
    ((63093426, 290, 7, 5), (89951052, 290, 5, 5)),
    ((63108198, 291, 7, 5), (89932758, 291, 7, 5)),
    ((63093348, 292, 5, 5), (89958978, 292, 5, 5)),
    ((63094290, 293, 13, 11), (89979222, 293, 7, 5)),
    ((63085005, 294, 11, 7), (89935290, 294, 11, 7)),
    ((63130056, 295, 5, 5), (89930295, 295, 17, 11)),
    ((63131409, 296, 7, 5), (89939514, 296, 13, 5)),
    ((63092205, 297, 7, 7), (89967255, 297, 11, 13)),
    ((63086391, 298, 7, 5), (89942580, 298, 11, 29)),
    ((63107073, 299, 11, 5), (89987415, 299, 11, 17))]
  exact verifyBlock_sound 311 rows (by decide +kernel) e hl (by change e < 311 + 16; omega)

private theorem blocks_327_343 (e : ℕ) (hl : 327 ≤ e) (hr : e < 343) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63103068, 300, 5, 5), (89936799, 300, 7, 5)),
    ((63103749, 301, 5, 5), (89952237, 301, 7, 5)),
    ((63114210, 302, 7, 17), (89929221, 302, 7, 5)),
    ((63137391, 303, 5, 5), (89961855, 303, 13, 7)),
    ((63094980, 304, 7, 7), (89939250, 304, 11, 7)),
    ((63104232, 305, 7, 5), (89940522, 305, 11, 5)),
    ((63163491, 306, 7, 5), (89965215, 306, 17, 7)),
    ((63116406, 307, 5, 5), (89940876, 307, 5, 5)),
    ((63123093, 308, 5, 5), (89970645, 308, 7, 7)),
    ((63085017, 309, 7, 5), (89947452, 309, 11, 5)),
    ((63086817, 310, 5, 5), (89949696, 310, 7, 5)),
    ((63098841, 311, 5, 5), (89931090, 311, 7, 11)),
    ((63083493, 312, 5, 5), (89950905, 312, 7, 13)),
    ((63099045, 313, 11, 7), (89926635, 313, 7, 29)),
    ((63085932, 314, 5, 5), (89951136, 314, 7, 5)),
    ((63093048, 315, 17, 5), (89930841, 315, 5, 5))]
  exact verifyBlock_sound 327 rows (by decide +kernel) e hl (by change e < 327 + 16; omega)

private theorem blocks_343_359 (e : ℕ) (hl : 343 ≤ e) (hr : e < 359) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63086055, 316, 7, 7), (89954673, 316, 5, 5)),
    ((63091392, 317, 17, 5), (89993412, 317, 7, 5)),
    ((63082551, 318, 17, 5), (90002271, 318, 7, 5)),
    ((63087483, 319, 7, 5), (89933523, 319, 7, 5)),
    ((63110733, 320, 5, 5), (89935995, 320, 7, 7)),
    ((63088620, 321, 23, 13), (89954067, 321, 11, 5)),
    ((63084381, 322, 7, 5), (89941791, 322, 11, 5)),
    ((63088881, 323, 5, 5), (89940183, 323, 7, 5)),
    ((63103230, 324, 7, 7), (89975220, 324, 7, 11)),
    ((63120729, 325, 5, 5), (89934954, 325, 5, 5)),
    ((63106542, 326, 5, 5), (89956227, 326, 5, 5)),
    ((63099135, 327, 7, 7), (89929113, 327, 7, 5)),
    ((63130959, 328, 7, 5), (89940708, 328, 5, 5)),
    ((63115635, 329, 7, 7), (89931282, 329, 11, 5)),
    ((63106017, 330, 5, 5), (89926752, 330, 5, 5)),
    ((63102375, 331, 17, 19), (89959128, 331, 13, 5))]
  exact verifyBlock_sound 343 rows (by decide +kernel) e hl (by change e < 343 + 16; omega)

private theorem blocks_359_375 (e : ℕ) (hl : 359 ≤ e) (hr : e < 375) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63106365, 332, 17, 17), (89959455, 332, 7, 13)),
    ((63086694, 333, 5, 5), (89964519, 333, 5, 5)),
    ((63088671, 334, 17, 5), (89932941, 334, 11, 5)),
    ((63137733, 335, 17, 5), (89956260, 335, 7, 7)),
    ((63092583, 336, 5, 5), (89942763, 336, 5, 5)),
    ((63095124, 337, 5, 5), (89940210, 337, 7, 13)),
    ((63115110, 338, 7, 7), (90000372, 338, 5, 5)),
    ((63158598, 339, 7, 5), (89927643, 339, 7, 5)),
    ((63135453, 340, 5, 5), (89950185, 340, 7, 17)),
    ((63116547, 341, 7, 5), (89933439, 341, 5, 5)),
    ((63106626, 342, 7, 5), (89972640, 342, 7, 11)),
    ((63091638, 343, 7, 5), (89938275, 343, 11, 17)),
    ((63105009, 344, 7, 5), (89936799, 344, 13, 5)),
    ((63092997, 345, 7, 5), (90002889, 345, 5, 5)),
    ((63092682, 346, 5, 5), (89949237, 346, 5, 5)),
    ((63106761, 347, 5, 5), (90006876, 347, 5, 5))]
  exact verifyBlock_sound 359 rows (by decide +kernel) e hl (by change e < 359 + 16; omega)

private theorem blocks_375_391 (e : ℕ) (hl : 375 ≤ e) (hr : e < 391) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63146640, 348, 11, 7), (89928489, 348, 11, 5)),
    ((63145299, 349, 5, 5), (89932272, 349, 7, 5)),
    ((63090771, 350, 7, 5), (89945427, 350, 5, 5)),
    ((63082938, 351, 7, 5), (89933568, 351, 11, 5)),
    ((63088314, 352, 13, 5), (89928834, 352, 19, 5)),
    ((63085755, 353, 7, 17), (89928834, 353, 5, 5)),
    ((63097176, 354, 7, 5), (89928462, 354, 5, 5)),
    ((63086493, 355, 7, 5), (89927565, 355, 11, 23)),
    ((63134139, 356, 7, 5), (89989704, 356, 23, 5)),
    ((63091470, 357, 7, 7), (89940984, 357, 5, 5)),
    ((63151272, 358, 5, 5), (89977176, 358, 11, 5)),
    ((63106041, 359, 5, 5), (89958003, 359, 7, 5)),
    ((63135384, 360, 17, 5), (89935638, 360, 5, 5)),
    ((63101175, 361, 7, 7), (89936505, 361, 7, 13)),
    ((63090972, 362, 5, 5), (89947236, 362, 11, 5)),
    ((63130473, 363, 11, 5), (89993073, 363, 7, 5))]
  exact verifyBlock_sound 375 rows (by decide +kernel) e hl (by change e < 375 + 16; omega)

private theorem blocks_391_407 (e : ℕ) (hl : 391 ≤ e) (hr : e < 407) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63167190, 364, 23, 7), (89941533, 364, 5, 5)),
    ((63116124, 365, 5, 5), (89931552, 365, 7, 5)),
    ((63092631, 366, 11, 5), (89927700, 366, 7, 13)),
    ((63105960, 367, 7, 13), (89953878, 367, 11, 5)),
    ((63089160, 368, 11, 7), (89995368, 368, 5, 5)),
    ((63157899, 369, 5, 5), (89929197, 369, 7, 5)),
    ((63089247, 370, 5, 5), (89959356, 370, 7, 5)),
    ((63109701, 371, 5, 5), (89967735, 371, 7, 17)),
    ((63094350, 372, 13, 7), (89931498, 372, 5, 5)),
    ((63083289, 373, 5, 5), (89926305, 373, 13, 19)),
    ((63092652, 374, 5, 5), (89988606, 374, 11, 5)),
    ((63090381, 375, 5, 5), (89975241, 375, 5, 5)),
    ((63093348, 376, 5, 5), (89929875, 376, 17, 11)),
    ((63092100, 377, 13, 7), (89948682, 377, 7, 5)),
    ((63120567, 378, 5, 5), (89970510, 378, 11, 29)),
    ((63097443, 379, 7, 5), (89940153, 379, 11, 5))]
  exact verifyBlock_sound 391 rows (by decide +kernel) e hl (by change e < 391 + 16; omega)

private theorem blocks_407_423 (e : ℕ) (hl : 407 ≤ e) (hr : e < 423) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63097029, 380, 7, 5), (89940153, 380, 5, 5)),
    ((63108150, 381, 13, 13), (89951154, 381, 5, 5)),
    ((63181800, 382, 7, 13), (89939322, 382, 5, 5)),
    ((63122745, 383, 11, 11), (90015486, 383, 5, 5)),
    ((63110448, 384, 5, 5), (89927823, 384, 5, 5)),
    ((63144657, 385, 17, 5), (89931270, 385, 19, 7)),
    ((63141612, 386, 5, 5), (89960166, 386, 7, 5)),
    ((63116736, 387, 5, 5), (89952480, 387, 7, 11)),
    ((63105729, 388, 7, 5), (89950674, 388, 17, 5)),
    ((63222852, 389, 23, 5), (90097830, 389, 7, 11)),
    ((63083532, 390, 5, 5), (89948331, 390, 17, 5)),
    ((63089526, 391, 5, 5), (89982603, 391, 7, 5)),
    ((63101544, 392, 7, 5), (89990220, 392, 7, 11)),
    ((63135132, 393, 23, 5), (89932929, 393, 5, 5)),
    ((63173526, 394, 7, 5), (89940102, 394, 5, 5)),
    ((63086541, 395, 5, 5), (89939298, 395, 13, 5))]
  exact verifyBlock_sound 407 rows (by decide +kernel) e hl (by change e < 407 + 16; omega)

private theorem blocks_423_439 (e : ℕ) (hl : 423 ≤ e) (hr : e < 439) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63134115, 396, 7, 13), (89951889, 396, 7, 5)),
    ((63082524, 397, 5, 5), (89989134, 397, 5, 5)),
    ((63106257, 398, 5, 5), (89950866, 398, 7, 5)),
    ((63130521, 399, 5, 5), (89955966, 399, 5, 5)),
    ((63133443, 400, 5, 5), (90028344, 400, 11, 5)),
    ((63085650, 401, 7, 13), (89943207, 401, 7, 5)),
    ((63090360, 402, 13, 7), (90062001, 402, 7, 5)),
    ((63091560, 403, 11, 11), (89932725, 403, 7, 19)),
    ((63120093, 404, 5, 5), (89934825, 404, 11, 7)),
    ((63125922, 405, 7, 5), (89942484, 405, 5, 5)),
    ((63116700, 406, 7, 11), (90024720, 406, 19, 7)),
    ((63084156, 407, 5, 5), (89934273, 407, 7, 5)),
    ((63148695, 408, 7, 7), (89936550, 408, 13, 7)),
    ((63094374, 409, 5, 5), (89938515, 409, 11, 7)),
    ((63127797, 410, 5, 5), (89929410, 410, 7, 11)),
    ((63102396, 411, 5, 5), (90009843, 411, 17, 5))]
  exact verifyBlock_sound 423 rows (by decide +kernel) e hl (by change e < 423 + 16; omega)

private theorem blocks_439_455 (e : ℕ) (hl : 439 ≤ e) (hr : e < 455) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63112770, 412, 13, 13), (89936430, 412, 7, 11)),
    ((63086142, 413, 11, 5), (89927985, 413, 11, 11)),
    ((63101430, 414, 59, 13), (89960577, 414, 5, 5)),
    ((63109068, 415, 7, 5), (89995941, 415, 5, 5)),
    ((63183708, 416, 5, 5), (89961480, 416, 11, 11)),
    ((63240522, 417, 7, 5), (89977239, 417, 5, 5)),
    ((63111231, 418, 7, 5), (89931591, 418, 7, 5)),
    ((63102663, 419, 17, 5), (89937783, 419, 7, 5)),
    ((63166884, 420, 31, 5), (89943294, 420, 19, 5)),
    ((63104220, 421, 7, 7), (90051732, 421, 7, 5)),
    ((63116505, 422, 7, 11), (89977251, 422, 17, 5)),
    ((63085080, 423, 7, 13), (90012138, 423, 7, 5)),
    ((63122328, 424, 5, 5), (89938704, 424, 13, 5)),
    ((63126060, 425, 7, 11), (89994384, 425, 5, 5)),
    ((63120630, 426, 7, 17), (89929851, 426, 13, 5)),
    ((63082608, 427, 7, 5), (89941086, 427, 5, 5))]
  exact verifyBlock_sound 439 rows (by decide +kernel) e hl (by change e < 439 + 16; omega)

private theorem blocks_455_471 (e : ℕ) (hl : 455 ≤ e) (hr : e < 471) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63160494, 428, 7, 5), (89927853, 428, 5, 5)),
    ((63087222, 429, 7, 5), (89941404, 429, 5, 5)),
    ((63093642, 430, 5, 5), (89937705, 430, 7, 7)),
    ((63089016, 431, 5, 5), (89928441, 431, 5, 5)),
    ((63124749, 432, 7, 5), (89947683, 432, 5, 5)),
    ((63094434, 433, 5, 5), (89960529, 433, 5, 5)),
    ((63164241, 434, 19, 5), (89927670, 434, 17, 11)),
    ((63123453, 435, 7, 5), (90014145, 435, 11, 7)),
    ((63102939, 436, 7, 5), (89939598, 436, 5, 5)),
    ((63088095, 437, 11, 19), (89953374, 437, 5, 5)),
    ((63095895, 438, 7, 11), (90008976, 438, 7, 5)),
    ((63182211, 439, 5, 5), (90077535, 439, 11, 7)),
    ((63114273, 440, 5, 5), (90049593, 440, 5, 5)),
    ((63158139, 441, 5, 5), (90069162, 441, 7, 5)),
    ((63166467, 442, 5, 5), (89963127, 442, 5, 5)),
    ((63121788, 443, 7, 5), (89927016, 443, 5, 5))]
  exact verifyBlock_sound 455 rows (by decide +kernel) e hl (by change e < 455 + 16; omega)

private theorem blocks_471_487 (e : ℕ) (hl : 471 ≤ e) (hr : e < 487) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63147933, 444, 5, 5), (89964048, 444, 5, 5)),
    ((63102984, 445, 5, 5), (90046734, 445, 5, 5)),
    ((63108567, 446, 5, 5), (89963091, 446, 17, 5)),
    ((63128346, 447, 5, 5), (90046401, 447, 5, 5)),
    ((63098898, 448, 5, 5), (89960424, 448, 7, 5)),
    ((63115269, 449, 5, 5), (89980140, 449, 7, 11)),
    ((63141012, 450, 5, 5), (89944050, 450, 11, 17)),
    ((63090888, 451, 11, 5), (89931096, 451, 5, 5)),
    ((63095508, 452, 5, 5), (89998158, 452, 5, 5)),
    ((63239934, 453, 5, 5), (90076050, 453, 7, 7)),
    ((63166317, 454, 5, 5), (89932326, 454, 7, 5)),
    ((63092940, 455, 13, 7), (89954268, 455, 7, 5)),
    ((63115689, 456, 29, 5), (90006333, 456, 5, 5)),
    ((63257040, 457, 19, 19), (89943507, 457, 7, 5)),
    ((63090591, 458, 7, 5), (89955030, 458, 7, 13)),
    ((63103818, 459, 7, 5), (89943240, 459, 7, 17))]
  exact verifyBlock_sound 471 rows (by decide +kernel) e hl (by change e < 471 + 16; omega)

private theorem blocks_487_503 (e : ℕ) (hl : 487 ≤ e) (hr : e < 503) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63128838, 460, 5, 5), (89963988, 460, 5, 5)),
    ((63164460, 461, 7, 7), (90058215, 461, 7, 7)),
    ((63103695, 462, 17, 7), (89949231, 462, 7, 5)),
    ((63143613, 463, 7, 5), (89962905, 463, 7, 7)),
    ((63175029, 464, 11, 5), (89963865, 464, 7, 11)),
    ((63087252, 465, 11, 5), (90013755, 465, 7, 11)),
    ((63102645, 466, 7, 7), (89954427, 466, 5, 5)),
    ((63177576, 467, 5, 5), (89938860, 467, 7, 17)),
    ((63115914, 468, 7, 5), (89949663, 468, 5, 5)),
    ((63162072, 469, 7, 5), (89933715, 469, 7, 7)),
    ((63104601, 470, 11, 5), (89966592, 470, 5, 5)),
    ((63300006, 471, 5, 5), (89965008, 471, 17, 5)),
    ((63096534, 472, 7, 5), (89931144, 472, 17, 5)),
    ((63290550, 473, 11, 7), (89981502, 473, 7, 5)),
    ((63096390, 474, 11, 11), (89999406, 474, 11, 5)),
    ((63093186, 475, 5, 5), (89935485, 475, 7, 29))]
  exact verifyBlock_sound 487 rows (by decide +kernel) e hl (by change e < 487 + 16; omega)

private theorem blocks_503_519 (e : ℕ) (hl : 503 ≤ e) (hr : e < 519) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63083169, 476, 7, 5), (90010530, 476, 19, 7)),
    ((63160902, 477, 11, 5), (89967882, 477, 11, 5)),
    ((63108936, 478, 13, 5), (89939256, 478, 7, 5)),
    ((63105348, 479, 7, 5), (89943648, 479, 7, 5)),
    ((63110853, 480, 5, 5), (90019353, 480, 5, 5)),
    ((63086094, 481, 5, 5), (89943204, 481, 5, 5)),
    ((63109071, 482, 7, 5), (89957880, 482, 7, 11)),
    ((63196548, 483, 7, 5), (90085521, 483, 5, 5)),
    ((63244848, 484, 5, 5), (89967144, 484, 7, 5)),
    ((63154770, 485, 11, 11), (89945322, 485, 7, 5)),
    ((63089130, 486, 7, 17), (90033906, 486, 11, 5)),
    ((63140595, 487, 17, 11), (89975526, 487, 5, 5)),
    ((63134460, 488, 7, 19), (89948685, 488, 11, 7)),
    ((63146670, 489, 7, 13), (89933715, 489, 13, 7)),
    ((63094110, 490, 13, 7), (89931912, 490, 5, 5)),
    ((63104076, 491, 5, 5), (89947926, 491, 5, 5))]
  exact verifyBlock_sound 503 rows (by decide +kernel) e hl (by change e < 503 + 16; omega)

private theorem blocks_519_535 (e : ℕ) (hl : 519 ≤ e) (hr : e < 535) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63111414, 492, 7, 5), (89977299, 492, 7, 5)),
    ((63106515, 493, 7, 11), (89966052, 493, 7, 5)),
    ((63222807, 494, 5, 5), (90029427, 494, 5, 5)),
    ((63098001, 495, 5, 5), (89937453, 495, 11, 5)),
    ((63101685, 496, 7, 11), (89950284, 496, 7, 5)),
    ((63277284, 497, 5, 5), (89949612, 497, 7, 5)),
    ((63094917, 498, 5, 5), (89981217, 498, 5, 5)),
    ((63098256, 499, 5, 5), (90013143, 499, 7, 5)),
    ((63083889, 500, 29, 5), (89935680, 500, 7, 7)),
    ((63121827, 501, 7, 5), (90071157, 501, 7, 5)),
    ((63118395, 502, 7, 7), (89929770, 502, 11, 29)),
    ((63094248, 503, 11, 5), (90108786, 503, 5, 5)),
    ((63099423, 504, 5, 5), (89961039, 504, 17, 5)),
    ((63177552, 505, 7, 5), (89940435, 505, 7, 7)),
    ((63098271, 506, 7, 5), (89971047, 506, 5, 5)),
    ((63126615, 507, 7, 11), (89927916, 507, 5, 5))]
  exact verifyBlock_sound 519 rows (by decide +kernel) e hl (by change e < 519 + 16; omega)

private theorem blocks_535_551 (e : ℕ) (hl : 535 ≤ e) (hr : e < 551) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63149835, 508, 11, 11), (90069870, 508, 23, 7)),
    ((63083259, 509, 5, 5), (89968065, 509, 7, 37)),
    ((63111642, 510, 5, 5), (90058632, 510, 5, 5)),
    ((63096135, 511, 7, 7), (89966391, 511, 5, 5)),
    ((63083895, 512, 13, 13), (89994564, 512, 7, 5)),
    ((63159447, 513, 7, 5), (90013230, 513, 7, 11)),
    ((63170220, 514, 7, 11), (90037287, 514, 5, 5)),
    ((63094428, 515, 7, 5), (89951253, 515, 31, 5)),
    ((63111708, 516, 5, 5), (89932215, 516, 7, 13)),
    ((63108255, 517, 19, 11), (89931705, 517, 7, 17)),
    ((63084060, 518, 7, 11), (89933676, 518, 17, 5)),
    ((63099108, 519, 7, 5), (89950968, 519, 7, 5)),
    ((63126498, 520, 5, 5), (89936865, 520, 7, 7)),
    ((63090315, 521, 19, 7), (89940555, 521, 7, 13)),
    ((63268395, 522, 7, 7), (90002241, 522, 13, 5)),
    ((63083106, 523, 5, 5), (89982936, 523, 5, 5))]
  exact verifyBlock_sound 535 rows (by decide +kernel) e hl (by change e < 535 + 16; omega)

private theorem blocks_551_567 (e : ℕ) (hl : 551 ≤ e) (hr : e < 567) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63106383, 524, 5, 5), (90016809, 524, 23, 5)),
    ((63168315, 525, 11, 11), (89989197, 525, 11, 5)),
    ((63119100, 526, 17, 7), (89946822, 526, 5, 5)),
    ((63192651, 527, 5, 5), (89935080, 527, 7, 17)),
    ((63209460, 528, 7, 11), (89926389, 528, 11, 5)),
    ((63103107, 529, 7, 5), (90059097, 529, 11, 5)),
    ((63093336, 530, 7, 5), (90053772, 530, 5, 5)),
    ((63174393, 531, 7, 5), (89948118, 531, 7, 5)),
    ((63099738, 532, 5, 5), (89974629, 532, 7, 5)),
    ((63105609, 533, 5, 5), (89937534, 533, 5, 5)),
    ((63109596, 534, 13, 5), (89972556, 534, 7, 5)),
    ((63100830, 535, 11, 7), (89954595, 535, 7, 17)),
    ((63097878, 536, 5, 5), (89946990, 536, 11, 13)),
    ((63174357, 537, 7, 5), (89945934, 537, 5, 5)),
    ((63239415, 538, 7, 13), (89977455, 538, 7, 11)),
    ((63109971, 539, 5, 5), (89938020, 539, 7, 13))]
  exact verifyBlock_sound 551 rows (by decide +kernel) e hl (by change e < 551 + 16; omega)

private theorem blocks_567_583 (e : ℕ) (hl : 567 ≤ e) (hr : e < 583) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63146745, 540, 23, 7), (89933958, 540, 5, 5)),
    ((63104079, 541, 5, 5), (89972712, 541, 7, 5)),
    ((63103986, 542, 17, 5), (89972880, 542, 7, 11)),
    ((63092220, 543, 7, 11), (89959020, 543, 11, 7)),
    ((63298785, 544, 7, 7), (89964855, 544, 7, 11)),
    ((63092577, 545, 7, 5), (89926992, 545, 11, 5)),
    ((63342486, 546, 19, 5), (89958492, 546, 5, 5)),
    ((63221643, 547, 13, 5), (90016203, 547, 7, 5)),
    ((63202029, 548, 7, 5), (90086565, 548, 7, 7)),
    ((63138837, 549, 7, 5), (89927685, 549, 7, 7)),
    ((63146232, 550, 5, 5), (89984121, 550, 7, 5)),
    ((63171441, 551, 5, 5), (89958111, 551, 5, 5)),
    ((63104640, 552, 11, 7), (90007005, 552, 13, 7)),
    ((63141687, 553, 11, 5), (89943312, 553, 7, 5)),
    ((63122865, 554, 17, 7), (89955147, 554, 5, 5)),
    ((63093150, 555, 7, 7), (89989635, 555, 7, 7))]
  exact verifyBlock_sound 567 rows (by decide +kernel) e hl (by change e < 567 + 16; omega)

private theorem blocks_583_599 (e : ℕ) (hl : 583 ≤ e) (hr : e < 599) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63108369, 556, 13, 5), (89993388, 556, 5, 5)),
    ((63235149, 557, 5, 5), (89956209, 557, 5, 5)),
    ((63097752, 558, 5, 5), (89961447, 558, 5, 5)),
    ((63082716, 559, 5, 5), (89976405, 559, 7, 19)),
    ((63131490, 560, 7, 7), (90045720, 560, 7, 7)),
    ((63359052, 561, 7, 5), (89989362, 561, 7, 5)),
    ((63104190, 562, 19, 7), (89928372, 562, 5, 5)),
    ((63120813, 563, 11, 5), (89985396, 563, 5, 5)),
    ((63084624, 564, 7, 5), (89928414, 564, 7, 5)),
    ((63103155, 565, 7, 13), (89974872, 565, 7, 5)),
    ((63183087, 566, 5, 5), (89943792, 566, 5, 5)),
    ((63095526, 567, 5, 5), (90063630, 567, 7, 29)),
    ((63143895, 568, 7, 11), (89970993, 568, 5, 5)),
    ((63162114, 569, 5, 5), (89941779, 569, 5, 5)),
    ((63158127, 570, 5, 5), (89993280, 570, 7, 11)),
    ((63099261, 571, 5, 5), (89933175, 571, 7, 11))]
  exact verifyBlock_sound 583 rows (by decide +kernel) e hl (by change e < 583 + 16; omega)

private theorem blocks_599_615 (e : ℕ) (hl : 599 ≤ e) (hr : e < 615) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63101859, 572, 7, 5), (89958933, 572, 5, 5)),
    ((63134805, 573, 7, 17), (89996187, 573, 7, 5)),
    ((63147891, 574, 11, 5), (90028257, 574, 5, 5)),
    ((63112956, 575, 5, 5), (89929266, 575, 5, 5)),
    ((63095769, 576, 7, 5), (90017298, 576, 5, 5)),
    ((63110097, 577, 7, 5), (89936220, 577, 7, 19)),
    ((63144660, 578, 7, 11), (89953152, 578, 5, 5)),
    ((63105900, 579, 17, 7), (89956365, 579, 7, 13)),
    ((63116349, 580, 11, 5), (89947398, 580, 5, 5)),
    ((63135084, 581, 5, 5), (89965590, 581, 19, 7)),
    ((63196431, 582, 23, 5), (90052410, 582, 11, 11)),
    ((63109140, 583, 7, 11), (89940561, 583, 5, 5)),
    ((63186909, 584, 7, 5), (89934465, 584, 7, 11)),
    ((63103044, 585, 5, 5), (89933097, 585, 7, 5)),
    ((63095106, 586, 7, 5), (90104595, 586, 17, 11)),
    ((63110541, 587, 5, 5), (90080025, 587, 11, 11))]
  exact verifyBlock_sound 599 rows (by decide +kernel) e hl (by change e < 599 + 16; omega)

private theorem blocks_615_631 (e : ℕ) (hl : 615 ≤ e) (hr : e < 631) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63082629, 588, 7, 5), (89997900, 588, 7, 13)),
    ((63170712, 589, 7, 5), (90123180, 589, 19, 13)),
    ((63180405, 590, 19, 7), (90001650, 590, 7, 13)),
    ((63189681, 591, 5, 5), (89962893, 591, 7, 5)),
    ((63166425, 592, 17, 17), (90003165, 592, 13, 11)),
    ((63096135, 593, 7, 13), (90029475, 593, 7, 13)),
    ((63146577, 594, 5, 5), (89976495, 594, 11, 31)),
    ((63098766, 595, 5, 5), (89946138, 595, 19, 5)),
    ((63179265, 596, 7, 7), (90339183, 596, 5, 5)),
    ((63112965, 597, 7, 11), (89958642, 597, 11, 5)),
    ((63183057, 598, 5, 5), (90021870, 598, 7, 17)),
    ((63166656, 599, 5, 5), (90027600, 599, 7, 11)),
    ((63127140, 600, 7, 11), (89997453, 600, 5, 5)),
    ((63111339, 601, 5, 5), (90100374, 601, 5, 5)),
    ((63133995, 602, 17, 7), (90035601, 602, 7, 5)),
    ((63128568, 603, 7, 5), (89995815, 603, 11, 19))]
  exact verifyBlock_sound 615 rows (by decide +kernel) e hl (by change e < 615 + 16; omega)

private theorem blocks_631_647 (e : ℕ) (hl : 631 ≤ e) (hr : e < 647) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63129459, 604, 7, 5), (89960595, 604, 7, 7)),
    ((63221664, 605, 5, 5), (89944887, 605, 7, 5)),
    ((63088641, 606, 17, 5), (89958591, 606, 7, 5)),
    ((63105336, 607, 5, 5), (90105135, 607, 7, 11)),
    ((63108168, 608, 5, 5), (89927838, 608, 5, 5)),
    ((63172272, 609, 7, 5), (90054570, 609, 11, 7)),
    ((63116841, 610, 7, 5), (89960451, 610, 11, 5)),
    ((63132795, 611, 7, 17), (89962308, 611, 7, 5)),
    ((63109005, 612, 7, 7), (89957118, 612, 5, 5)),
    ((63131160, 613, 7, 11), (89996202, 613, 11, 5)),
    ((63123102, 614, 5, 5), (90040965, 614, 23, 11)),
    ((63144300, 615, 7, 13), (89948856, 615, 5, 5)),
    ((63109935, 616, 13, 11), (89987544, 616, 7, 5)),
    ((63096429, 617, 5, 5), (89938815, 617, 17, 7)),
    ((63186720, 618, 7, 13), (90090321, 618, 7, 5)),
    ((63116211, 619, 5, 5), (89974203, 619, 7, 5))]
  exact verifyBlock_sound 631 rows (by decide +kernel) e hl (by change e < 631 + 16; omega)

private theorem blocks_647_663 (e : ℕ) (hl : 647 ≤ e) (hr : e < 663) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63195858, 620, 5, 5), (90277485, 620, 7, 23)),
    ((63109932, 621, 13, 5), (90154917, 621, 7, 5)),
    ((63244626, 622, 7, 5), (89932557, 622, 5, 5)),
    ((63140238, 623, 13, 5), (89956806, 623, 5, 5)),
    ((63118770, 624, 7, 7), (90029058, 624, 5, 5)),
    ((63302340, 625, 7, 29), (89991189, 625, 5, 5)),
    ((63092937, 626, 5, 5), (89928150, 626, 7, 11)),
    ((63089265, 627, 7, 7), (89928150, 627, 11, 7)),
    ((63161358, 628, 5, 5), (89951358, 628, 5, 5)),
    ((63110259, 629, 5, 5), (90048330, 629, 11, 7)),
    ((63156081, 630, 7, 5), (89963916, 630, 11, 5)),
    ((63098346, 631, 5, 5), (89959221, 631, 5, 5)),
    ((63090783, 632, 5, 5), (90025983, 632, 5, 5)),
    ((63089004, 633, 5, 5), (89952360, 633, 7, 7)),
    ((63093915, 634, 7, 11), (89970531, 634, 11, 5)),
    ((63164040, 635, 7, 7), (90334755, 635, 11, 17))]
  exact verifyBlock_sound 647 rows (by decide +kernel) e hl (by change e < 647 + 16; omega)

private theorem blocks_663_679 (e : ℕ) (hl : 663 ≤ e) (hr : e < 679) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63192588, 636, 5, 5), (90157020, 636, 7, 13)),
    ((63132339, 637, 5, 5), (89947509, 637, 5, 5)),
    ((63157932, 638, 5, 5), (89937015, 638, 11, 13)),
    ((63191961, 639, 5, 5), (89937885, 639, 7, 13)),
    ((63118353, 640, 5, 5), (89928738, 640, 5, 5)),
    ((63126039, 641, 5, 5), (89993097, 641, 7, 5)),
    ((63109470, 642, 13, 7), (90044721, 642, 11, 5)),
    ((63110385, 643, 11, 7), (90026826, 643, 5, 5)),
    ((63092205, 644, 17, 7), (89952189, 644, 7, 5)),
    ((63255249, 645, 5, 5), (89937474, 645, 5, 5)),
    ((63140841, 646, 7, 5), (90076875, 646, 17, 11)),
    ((63161625, 647, 7, 7), (90055728, 647, 11, 5)),
    ((63162855, 648, 13, 17), (90015234, 648, 7, 5)),
    ((63092472, 649, 13, 5), (89940657, 649, 13, 5)),
    ((63105357, 650, 5, 5), (90273090, 650, 7, 13)),
    ((63117765, 651, 11, 7), (89993196, 651, 5, 5))]
  exact verifyBlock_sound 663 rows (by decide +kernel) e hl (by change e < 663 + 16; omega)

private theorem blocks_679_695 (e : ℕ) (hl : 679 ≤ e) (hr : e < 695) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63148830, 652, 7, 11), (90532998, 652, 5, 5)),
    ((63127215, 653, 7, 13), (90008760, 653, 7, 7)),
    ((63089070, 654, 7, 13), (90014595, 654, 7, 13)),
    ((63120765, 655, 7, 11), (89965443, 655, 7, 5)),
    ((63140445, 656, 7, 13), (90072525, 656, 7, 11)),
    ((63151209, 657, 5, 5), (90041715, 657, 7, 7)),
    ((63102342, 658, 5, 5), (90160815, 658, 7, 13)),
    ((63234861, 659, 5, 5), (89959431, 659, 5, 5)),
    ((63151740, 660, 7, 7), (89968878, 660, 5, 5)),
    ((63185382, 661, 7, 5), (90087054, 661, 5, 5)),
    ((63087222, 662, 5, 5), (90252915, 662, 7, 13)),
    ((63163785, 663, 7, 17), (89930478, 663, 7, 5)),
    ((63531720, 664, 11, 19), (90138840, 664, 7, 13)),
    ((63252672, 665, 17, 5), (90050367, 665, 17, 5)),
    ((63120765, 666, 7, 7), (89926512, 666, 5, 5)),
    ((63109215, 667, 7, 19), (89936751, 667, 5, 5))]
  exact verifyBlock_sound 679 rows (by decide +kernel) e hl (by change e < 679 + 16; omega)

private theorem blocks_695_711 (e : ℕ) (hl : 695 ≤ e) (hr : e < 711) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63130545, 668, 7, 7), (89996919, 668, 7, 5)),
    ((63241884, 669, 5, 5), (90110715, 669, 7, 17)),
    ((63109452, 670, 5, 5), (90015411, 670, 7, 5)),
    ((63097440, 671, 11, 13), (89931975, 671, 19, 13)),
    ((63089049, 672, 7, 5), (89961858, 672, 5, 5)),
    ((63190794, 673, 5, 5), (89991129, 673, 5, 5)),
    ((63098922, 674, 5, 5), (90003165, 674, 11, 19)),
    ((63118110, 675, 7, 13), (89972850, 675, 7, 13)),
    ((63240453, 676, 5, 5), (89930304, 676, 17, 5)),
    ((63119079, 677, 5, 5), (90009417, 677, 11, 5)),
    ((63181680, 678, 7, 11), (89975496, 678, 7, 5)),
    ((63175770, 679, 11, 11), (89962653, 679, 7, 5)),
    ((63113373, 680, 5, 5), (90045663, 680, 5, 5)),
    ((63201705, 681, 19, 13), (89994972, 681, 13, 5)),
    ((63168267, 682, 5, 5), (89931342, 682, 5, 5)),
    ((63118686, 683, 5, 5), (89965773, 683, 7, 5))]
  exact verifyBlock_sound 695 rows (by decide +kernel) e hl (by change e < 695 + 16; omega)

private theorem blocks_711_727 (e : ℕ) (hl : 711 ≤ e) (hr : e < 727) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63211920, 684, 7, 11), (90132618, 684, 5, 5)),
    ((63177765, 685, 11, 31), (90251322, 685, 13, 5)),
    ((63143040, 686, 7, 7), (89997996, 686, 7, 5)),
    ((63131076, 687, 5, 5), (90288090, 687, 11, 7)),
    ((63354225, 688, 7, 7), (89989638, 688, 5, 5)),
    ((63174504, 689, 5, 5), (89994630, 689, 7, 13)),
    ((63396216, 690, 7, 5), (89945550, 690, 7, 17)),
    ((63157140, 691, 7, 7), (89998428, 691, 11, 5)),
    ((63115248, 692, 5, 5), (89991150, 692, 7, 13)),
    ((63271692, 693, 7, 5), (90042915, 693, 13, 7)),
    ((63140550, 694, 7, 7), (89974977, 694, 5, 5)),
    ((63144228, 695, 13, 5), (89959263, 695, 7, 5)),
    ((63149064, 696, 7, 5), (90018420, 696, 7, 13)),
    ((63142725, 697, 13, 7), (90262719, 697, 5, 5)),
    ((63149622, 698, 5, 5), (90026211, 698, 7, 5)),
    ((63120708, 699, 19, 5), (90061101, 699, 5, 5))]
  exact verifyBlock_sound 711 rows (by decide +kernel) e hl (by change e < 711 + 16; omega)

private theorem blocks_727_743 (e : ℕ) (hl : 727 ≤ e) (hr : e < 743) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63101454, 700, 7, 5), (89931030, 700, 19, 13)),
    ((63114699, 701, 5, 5), (89956995, 701, 7, 7)),
    ((63249381, 702, 7, 5), (90150351, 702, 11, 5)),
    ((63157578, 703, 7, 5), (90029751, 703, 5, 5)),
    ((63172215, 704, 13, 7), (89994903, 704, 5, 5)),
    ((63215922, 705, 13, 5), (89926239, 705, 5, 5)),
    ((63082986, 706, 7, 5), (90061272, 706, 5, 5)),
    ((63141768, 707, 7, 5), (90012036, 707, 5, 5)),
    ((63082770, 708, 7, 13), (89972913, 708, 5, 5)),
    ((63094035, 709, 7, 7), (89995887, 709, 19, 5)),
    ((63099432, 710, 5, 5), (90007590, 710, 43, 7)),
    ((63242190, 711, 13, 7), (90320070, 711, 7, 7)),
    ((63092838, 712, 5, 5), (90086949, 712, 7, 5)),
    ((63140652, 713, 13, 5), (90055779, 713, 5, 5)),
    ((63095421, 714, 11, 5), (90279372, 714, 5, 5)),
    ((63193116, 715, 5, 5), (89940888, 715, 17, 5))]
  exact verifyBlock_sound 727 rows (by decide +kernel) e hl (by change e < 727 + 16; omega)

private theorem blocks_743_759 (e : ℕ) (hl : 743 ≤ e) (hr : e < 759) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63157929, 716, 7, 5), (90051099, 716, 7, 5)),
    ((63273372, 717, 7, 5), (90091749, 717, 5, 5)),
    ((63290517, 718, 5, 5), (89927370, 718, 7, 11)),
    ((63083535, 719, 7, 11), (89975271, 719, 5, 5)),
    ((63259323, 720, 5, 5), (89959923, 720, 5, 5)),
    ((63106737, 721, 7, 5), (89957589, 721, 5, 5)),
    ((63146631, 722, 7, 5), (89930127, 722, 5, 5)),
    ((63091683, 723, 17, 5), (89950428, 723, 7, 5)),
    ((63514434, 724, 7, 5), (89989365, 724, 7, 7)),
    ((63233430, 725, 23, 7), (90192975, 725, 7, 11)),
    ((63167376, 726, 7, 5), (89928852, 726, 5, 5)),
    ((63194385, 727, 17, 7), (90071445, 727, 11, 7)),
    ((63127278, 728, 5, 5), (89952819, 728, 7, 5)),
    ((63372612, 729, 7, 5), (89956407, 729, 7, 5)),
    ((63371067, 730, 5, 5), (90012867, 730, 5, 5)),
    ((63220320, 731, 7, 7), (89944065, 731, 17, 7))]
  exact verifyBlock_sound 743 rows (by decide +kernel) e hl (by change e < 743 + 16; omega)

private theorem blocks_759_775 (e : ℕ) (hl : 759 ≤ e) (hr : e < 775) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63139164, 732, 13, 5), (90081135, 732, 19, 7)),
    ((63082839, 733, 5, 5), (90013977, 733, 7, 5)),
    ((63140946, 734, 13, 5), (90075300, 734, 17, 23)),
    ((63315498, 735, 7, 5), (90022563, 735, 7, 5)),
    ((63161289, 736, 11, 5), (89937834, 736, 11, 5)),
    ((63145209, 737, 5, 5), (89938497, 737, 7, 5)),
    ((63427497, 738, 5, 5), (89977350, 738, 7, 7)),
    ((63189816, 739, 5, 5), (89965473, 739, 7, 5)),
    ((63104223, 740, 5, 5), (89987913, 740, 5, 5)),
    ((63153579, 741, 5, 5), (89928489, 741, 5, 5)),
    ((63105996, 742, 11, 5), (90025800, 742, 7, 7)),
    ((63086688, 743, 17, 5), (89994738, 743, 11, 5)),
    ((63089964, 744, 13, 5), (90011019, 744, 11, 5)),
    ((63143847, 745, 7, 5), (89957175, 745, 13, 13)),
    ((63173076, 746, 13, 5), (89959860, 746, 7, 17)),
    ((63245835, 747, 7, 13), (89955471, 747, 5, 5))]
  exact verifyBlock_sound 759 rows (by decide +kernel) e hl (by change e < 759 + 16; omega)

private theorem blocks_775_791 (e : ℕ) (hl : 775 ≤ e) (hr : e < 791) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63113505, 748, 17, 17), (90039945, 748, 17, 7)),
    ((63154905, 749, 7, 7), (90035799, 749, 5, 5)),
    ((63114996, 750, 11, 5), (90254541, 750, 7, 5)),
    ((63083793, 751, 7, 5), (89968158, 751, 11, 5)),
    ((63126519, 752, 11, 5), (89938863, 752, 5, 5)),
    ((63101364, 753, 5, 5), (89996055, 753, 7, 11)),
    ((63090840, 754, 7, 13), (90091257, 754, 5, 5)),
    ((63178785, 755, 7, 13), (89931195, 755, 7, 13)),
    ((63132594, 756, 11, 5), (90111084, 756, 11, 5)),
    ((63192474, 757, 5, 5), (90215400, 757, 29, 7)),
    ((63094935, 758, 11, 7), (89967771, 758, 7, 5)),
    ((63093615, 759, 17, 7), (90011826, 759, 5, 5)),
    ((63111015, 760, 13, 7), (90006000, 760, 13, 11)),
    ((63271434, 761, 5, 5), (90147297, 761, 7, 5)),
    ((63117495, 762, 17, 11), (89962005, 762, 13, 11)),
    ((63093468, 763, 7, 5), (90059316, 763, 5, 5))]
  exact verifyBlock_sound 775 rows (by decide +kernel) e hl (by change e < 775 + 16; omega)

private theorem blocks_791_807 (e : ℕ) (hl : 791 ≤ e) (hr : e < 807) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63167298, 764, 5, 5), (90008979, 764, 7, 5)),
    ((63302379, 765, 5, 5), (90092772, 765, 13, 5)),
    ((63108636, 766, 7, 5), (90049485, 766, 7, 11)),
    ((63121335, 767, 7, 11), (90098808, 767, 7, 5)),
    ((63687033, 768, 5, 5), (90297384, 768, 7, 5)),
    ((63156822, 769, 7, 5), (89935989, 769, 5, 5)),
    ((63354687, 770, 5, 5), (90026946, 770, 7, 5)),
    ((63681951, 771, 5, 5), (90293700, 771, 23, 11)),
    ((63219429, 772, 11, 5), (90222903, 772, 5, 5)),
    ((63187374, 773, 5, 5), (89946270, 773, 17, 7)),
    ((63147330, 774, 7, 7), (90188256, 774, 11, 5)),
    ((63127278, 775, 7, 5), (89997330, 775, 7, 19)),
    ((63261924, 776, 7, 5), (90274149, 776, 13, 5)),
    ((63121482, 777, 11, 5), (90048729, 777, 5, 5)),
    ((63103197, 778, 5, 5), (90310710, 778, 17, 11)),
    ((63185148, 779, 7, 5), (89932323, 779, 7, 5))]
  exact verifyBlock_sound 791 rows (by decide +kernel) e hl (by change e < 791 + 16; omega)

private theorem blocks_807_823 (e : ℕ) (hl : 807 ≤ e) (hr : e < 823) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63203448, 780, 5, 5), (89971998, 780, 5, 5)),
    ((63129000, 781, 7, 7), (90046779, 781, 5, 5)),
    ((63168201, 782, 7, 5), (89947170, 782, 7, 23)),
    ((63107205, 783, 17, 13), (90222141, 783, 5, 5)),
    ((63198159, 784, 7, 5), (90108900, 784, 11, 11)),
    ((63286899, 785, 5, 5), (89961195, 785, 7, 7)),
    ((63121872, 786, 5, 5), (90157005, 786, 7, 7)),
    ((63104661, 787, 5, 5), (89951526, 787, 5, 5)),
    ((63253323, 788, 5, 5), (90026640, 788, 7, 13)),
    ((63179304, 789, 5, 5), (90248199, 789, 5, 5)),
    ((63296892, 790, 5, 5), (90281010, 790, 7, 13)),
    ((63106050, 791, 11, 11), (89961246, 791, 5, 5)),
    ((63155775, 792, 13, 7), (89958705, 792, 13, 7)),
    ((63374265, 793, 7, 17), (90123897, 793, 7, 5)),
    ((63420585, 794, 7, 11), (89966865, 794, 7, 7)),
    ((63153735, 795, 7, 7), (89995770, 795, 19, 7))]
  exact verifyBlock_sound 807 rows (by decide +kernel) e hl (by change e < 807 + 16; omega)

private theorem blocks_823_839 (e : ℕ) (hl : 823 ≤ e) (hr : e < 839) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63090378, 796, 5, 5), (89932749, 796, 7, 5)),
    ((63207330, 797, 7, 11), (89962335, 797, 13, 7)),
    ((63094332, 798, 5, 5), (89992602, 798, 5, 5)),
    ((63212376, 799, 5, 5), (89967741, 799, 5, 5)),
    ((63252954, 800, 7, 5), (90072630, 800, 7, 11)),
    ((63214839, 801, 5, 5), (89935824, 801, 5, 5)),
    ((63249426, 802, 11, 5), (90041592, 802, 5, 5)),
    ((63333330, 803, 7, 11), (89998248, 803, 7, 5)),
    ((63137694, 804, 11, 5), (90019983, 804, 5, 5)),
    ((63124665, 805, 17, 7), (89927700, 805, 11, 7)),
    ((63120552, 806, 5, 5), (89992005, 806, 7, 11)),
    ((63114855, 807, 7, 11), (89945211, 807, 5, 5)),
    ((63102960, 808, 7, 7), (90011253, 808, 5, 5)),
    ((63125724, 809, 5, 5), (89959920, 809, 11, 7)),
    ((63233487, 810, 5, 5), (89940426, 810, 7, 5)),
    ((63097353, 811, 7, 5), (90017736, 811, 5, 5))]
  exact verifyBlock_sound 823 rows (by decide +kernel) e hl (by change e < 823 + 16; omega)

private theorem blocks_839_855 (e : ℕ) (hl : 839 ≤ e) (hr : e < 855) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63357729, 812, 13, 5), (90015174, 812, 7, 5)),
    ((63252849, 813, 5, 5), (89939259, 813, 5, 5)),
    ((63619257, 814, 5, 5), (89966865, 814, 11, 7)),
    ((63242370, 815, 7, 7), (90115068, 815, 13, 5)),
    ((63138018, 816, 5, 5), (90103743, 816, 5, 5)),
    ((63116400, 817, 7, 7), (90101505, 817, 7, 7)),
    ((63250686, 818, 7, 5), (89988966, 818, 7, 5)),
    ((63136455, 819, 19, 7), (90049716, 819, 5, 5)),
    ((63365760, 820, 7, 11), (90078390, 820, 7, 13)),
    ((63085002, 821, 13, 5), (90130107, 821, 7, 5)),
    ((63194601, 822, 7, 5), (90022191, 822, 23, 5)),
    ((63217128, 823, 17, 5), (89953410, 823, 7, 13)),
    ((63277443, 824, 5, 5), (90154278, 824, 5, 5)),
    ((63090279, 825, 5, 5), (90063087, 825, 7, 5)),
    ((63309171, 826, 23, 5), (89939661, 826, 17, 5)),
    ((63213543, 827, 17, 5), (89939715, 827, 7, 23))]
  exact verifyBlock_sound 839 rows (by decide +kernel) e hl (by change e < 839 + 16; omega)

private theorem blocks_855_871 (e : ℕ) (hl : 855 ≤ e) (hr : e < 871) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63188400, 828, 7, 19), (90008289, 828, 13, 5)),
    ((63293205, 829, 7, 11), (89950287, 829, 11, 5)),
    ((63372762, 830, 5, 5), (90639042, 830, 5, 5)),
    ((63134415, 831, 7, 7), (90259005, 831, 17, 7)),
    ((63148080, 832, 19, 7), (90011415, 832, 7, 7)),
    ((63156924, 833, 5, 5), (89940492, 833, 7, 5)),
    ((63377262, 834, 5, 5), (89977626, 834, 11, 5)),
    ((63135033, 835, 7, 5), (90201021, 835, 5, 5)),
    ((63117429, 836, 7, 5), (90016623, 836, 5, 5)),
    ((63091560, 837, 11, 13), (90075804, 837, 5, 5)),
    ((63129426, 838, 7, 5), (89962296, 838, 7, 5)),
    ((63084030, 839, 7, 7), (89972766, 839, 5, 5)),
    ((63109848, 840, 5, 5), (89942019, 840, 7, 5)),
    ((63450594, 841, 5, 5), (90141075, 841, 7, 11)),
    ((63212490, 842, 7, 17), (89954316, 842, 7, 5)),
    ((63087360, 843, 13, 11), (90059880, 843, 7, 7))]
  exact verifyBlock_sound 855 rows (by decide +kernel) e hl (by change e < 855 + 16; omega)

private theorem blocks_871_887 (e : ℕ) (hl : 871 ≤ e) (hr : e < 887) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63284103, 844, 5, 5), (89938809, 844, 11, 5)),
    ((63092040, 845, 7, 13), (90564705, 845, 17, 13)),
    ((63159615, 846, 7, 7), (89926386, 846, 13, 5)),
    ((63388368, 847, 7, 5), (89981346, 847, 5, 5)),
    ((63086193, 848, 5, 5), (90294255, 848, 7, 7)),
    ((63305295, 849, 11, 7), (89966982, 849, 11, 5)),
    ((63148296, 850, 7, 5), (90352137, 850, 5, 5)),
    ((63236850, 851, 7, 17), (90047916, 851, 5, 5)),
    ((63141765, 852, 7, 7), (90478299, 852, 7, 5)),
    ((63238359, 853, 5, 5), (90127524, 853, 5, 5)),
    ((63157365, 854, 7, 13), (89931552, 854, 5, 5)),
    ((63370833, 855, 7, 5), (90176886, 855, 5, 5)),
    ((63203865, 856, 7, 7), (89975580, 856, 13, 7)),
    ((63197199, 857, 5, 5), (90280845, 857, 7, 17)),
    ((63114801, 858, 7, 5), (89968125, 858, 7, 11)),
    ((63094851, 859, 5, 5), (90353586, 859, 5, 5))]
  exact verifyBlock_sound 871 rows (by decide +kernel) e hl (by change e < 871 + 16; omega)

private theorem blocks_887_903 (e : ℕ) (hl : 887 ≤ e) (hr : e < 903) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63172509, 860, 17, 5), (90013308, 860, 5, 5)),
    ((63347445, 861, 11, 11), (90019959, 861, 5, 5)),
    ((63436545, 862, 7, 7), (89958885, 862, 11, 7)),
    ((63490320, 863, 7, 13), (90172740, 863, 11, 17)),
    ((63127815, 864, 7, 11), (90089490, 864, 7, 7)),
    ((63096324, 865, 5, 5), (90046530, 865, 11, 17)),
    ((63107262, 866, 5, 5), (90097602, 866, 5, 5)),
    ((63196650, 867, 7, 23), (90066675, 867, 7, 17)),
    ((63123144, 868, 11, 5), (89929518, 868, 5, 5)),
    ((63084390, 869, 7, 11), (90088167, 869, 17, 5)),
    ((63090360, 870, 11, 7), (90259092, 870, 5, 5)),
    ((63168150, 871, 7, 13), (90069981, 871, 5, 5)),
    ((63130200, 872, 17, 11), (89965359, 872, 19, 5)),
    ((63168000, 873, 29, 11), (89948250, 873, 13, 13)),
    ((63112092, 874, 5, 5), (89970132, 874, 5, 5)),
    ((63313371, 875, 5, 5), (90009528, 875, 19, 5))]
  exact verifyBlock_sound 887 rows (by decide +kernel) e hl (by change e < 887 + 16; omega)

private theorem blocks_903_919 (e : ℕ) (hl : 903 ≤ e) (hr : e < 919) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63233829, 876, 7, 5), (89981199, 876, 13, 5)),
    ((63087069, 877, 5, 5), (90050835, 877, 11, 13)),
    ((63173292, 878, 5, 5), (90120210, 878, 7, 13)),
    ((63108828, 879, 7, 5), (90040545, 879, 11, 17)),
    ((63259563, 880, 5, 5), (90067050, 880, 7, 11)),
    ((63110070, 881, 7, 7), (90187224, 881, 5, 5)),
    ((63308991, 882, 11, 5), (90030102, 882, 5, 5)),
    ((63214410, 883, 13, 11), (90062961, 883, 5, 5)),
    ((63307365, 884, 7, 7), (89940729, 884, 7, 5)),
    ((63107730, 885, 17, 11), (90367215, 885, 7, 7)),
    ((63158442, 886, 5, 5), (89991951, 886, 13, 5)),
    ((63666780, 887, 7, 7), (89972535, 887, 7, 7)),
    ((63162723, 888, 5, 5), (89932725, 888, 7, 7)),
    ((63135009, 889, 5, 5), (89947050, 889, 7, 7)),
    ((63378537, 890, 5, 5), (90506211, 890, 7, 5)),
    ((63164850, 891, 17, 29), (90033528, 891, 17, 5))]
  exact verifyBlock_sound 903 rows (by decide +kernel) e hl (by change e < 903 + 16; omega)

private theorem blocks_919_935 (e : ℕ) (hl : 919 ≤ e) (hr : e < 935) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63332160, 892, 7, 11), (90859854, 892, 7, 5)),
    ((63350985, 893, 7, 11), (90000720, 893, 7, 13)),
    ((63169026, 894, 13, 5), (90471282, 894, 5, 5)),
    ((63482148, 895, 13, 5), (90146085, 895, 7, 11)),
    ((63084768, 896, 5, 5), (90158838, 896, 5, 5)),
    ((63315714, 897, 5, 5), (90197802, 897, 7, 5)),
    ((63262326, 898, 7, 5), (89983107, 898, 5, 5)),
    ((63111813, 899, 7, 5), (89996421, 899, 5, 5)),
    ((63113595, 900, 7, 17), (90004389, 900, 7, 5)),
    ((63194142, 901, 7, 5), (90206244, 901, 5, 5)),
    ((63241320, 902, 7, 7), (90022095, 902, 7, 7)),
    ((63736275, 903, 7, 7), (89969391, 903, 5, 5)),
    ((63205179, 904, 11, 5), (89966535, 904, 7, 13)),
    ((63339144, 905, 5, 5), (90108960, 905, 7, 11)),
    ((63103896, 906, 7, 5), (89927340, 906, 7, 19)),
    ((63083811, 907, 5, 5), (89956476, 907, 5, 5))]
  exact verifyBlock_sound 919 rows (by decide +kernel) e hl (by change e < 919 + 16; omega)

private theorem blocks_935_951 (e : ℕ) (hl : 935 ≤ e) (hr : e < 951) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63260535, 908, 7, 7), (89977179, 908, 7, 5)),
    ((63330609, 909, 5, 5), (89936394, 909, 5, 5)),
    ((63344271, 910, 7, 5), (90077760, 910, 7, 11)),
    ((63235491, 911, 5, 5), (90088938, 911, 7, 5)),
    ((63155220, 912, 7, 13), (90102999, 912, 11, 5)),
    ((63096384, 913, 5, 5), (90120789, 913, 5, 5)),
    ((63101970, 914, 13, 7), (90064830, 914, 7, 7)),
    ((63283683, 915, 7, 5), (89931381, 915, 5, 5)),
    ((63410874, 916, 47, 5), (90177273, 916, 5, 5)),
    ((63226332, 917, 11, 5), (90421380, 917, 31, 13)),
    ((63443307, 918, 5, 5), (89964711, 918, 11, 5)),
    ((63108390, 919, 17, 7), (90211200, 919, 19, 7)),
    ((63158688, 920, 5, 5), (90755814, 920, 7, 5)),
    ((63162582, 921, 11, 5), (90012567, 921, 7, 5)),
    ((63223482, 922, 5, 5), (90254385, 922, 7, 7)),
    ((63203826, 923, 5, 5), (90036636, 923, 5, 5))]
  exact verifyBlock_sound 935 rows (by decide +kernel) e hl (by change e < 935 + 16; omega)

private theorem blocks_951_967 (e : ℕ) (hl : 951 ≤ e) (hr : e < 967) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63163380, 924, 11, 11), (89985783, 924, 5, 5)),
    ((63090960, 925, 13, 7), (90007950, 925, 7, 7)),
    ((63111405, 926, 17, 13), (89944575, 926, 11, 11)),
    ((63127290, 927, 7, 13), (90049521, 927, 5, 5)),
    ((63360678, 928, 5, 5), (90127404, 928, 7, 5)),
    ((63154512, 929, 23, 5), (90126072, 929, 17, 5)),
    ((63125526, 930, 7, 5), (89963631, 930, 7, 5)),
    ((63091053, 931, 7, 5), (89942196, 931, 5, 5)),
    ((63148020, 932, 7, 11), (90096315, 932, 17, 7)),
    ((63177855, 933, 7, 11), (89952312, 933, 7, 5)),
    ((63347805, 934, 7, 13), (89957856, 934, 11, 5)),
    ((63120933, 935, 13, 5), (90553713, 935, 7, 5)),
    ((63214029, 936, 17, 5), (90097944, 936, 7, 5)),
    ((63085059, 937, 5, 5), (90080694, 937, 5, 5)),
    ((63094647, 938, 5, 5), (90065565, 938, 7, 7)),
    ((63210573, 939, 7, 5), (90304815, 939, 7, 13))]
  exact verifyBlock_sound 951 rows (by decide +kernel) e hl (by change e < 951 + 16; omega)

private theorem blocks_967_983 (e : ℕ) (hl : 967 ≤ e) (hr : e < 983) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63140388, 940, 5, 5), (89984070, 940, 7, 13)),
    ((63363855, 941, 7, 7), (90014787, 941, 7, 5)),
    ((63590697, 942, 5, 5), (90033021, 942, 7, 5)),
    ((63560595, 943, 11, 11), (90010470, 943, 7, 7)),
    ((63090108, 944, 5, 5), (90070290, 944, 7, 7)),
    ((63344379, 945, 5, 5), (90021864, 945, 5, 5)),
    ((63334722, 946, 5, 5), (90031497, 946, 5, 5)),
    ((63129690, 947, 19, 7), (89970006, 947, 5, 5)),
    ((63103308, 948, 5, 5), (90193503, 948, 5, 5)),
    ((63122775, 949, 11, 7), (90289515, 949, 7, 11)),
    ((63284676, 950, 19, 5), (90107670, 950, 7, 7)),
    ((63203490, 951, 13, 11), (90046146, 951, 5, 5)),
    ((63489213, 952, 5, 5), (90124878, 952, 5, 5)),
    ((63228624, 953, 5, 5), (89936730, 953, 7, 7)),
    ((63251265, 954, 19, 13), (90098406, 954, 7, 5)),
    ((63293223, 955, 17, 5), (90433596, 955, 5, 5))]
  exact verifyBlock_sound 967 rows (by decide +kernel) e hl (by change e < 967 + 16; omega)

private theorem blocks_983_999 (e : ℕ) (hl : 983 ≤ e) (hr : e < 999) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63138000, 956, 7, 7), (90080739, 956, 11, 5)),
    ((63224505, 957, 7, 7), (89944044, 957, 5, 5)),
    ((63103161, 958, 23, 5), (89947446, 958, 7, 5)),
    ((63108840, 959, 7, 11), (90135498, 959, 7, 5)),
    ((63108249, 960, 7, 5), (89954124, 960, 7, 5)),
    ((63240564, 961, 5, 5), (90260982, 961, 17, 5)),
    ((63254955, 962, 11, 7), (90237852, 962, 5, 5)),
    ((63105321, 963, 5, 5), (90124293, 963, 13, 5)),
    ((63292260, 964, 7, 17), (90369015, 964, 23, 7)),
    ((63212844, 965, 5, 5), (90026430, 965, 7, 19)),
    ((64249590, 966, 7, 11), (89931162, 966, 5, 5)),
    ((63086556, 967, 5, 5), (90416391, 967, 5, 5)),
    ((63090078, 968, 5, 5), (90085074, 968, 7, 5)),
    ((63308127, 969, 7, 5), (90002334, 969, 5, 5)),
    ((63296235, 970, 13, 7), (89964567, 970, 5, 5)),
    ((63407895, 971, 7, 13), (90005853, 971, 11, 5))]
  exact verifyBlock_sound 983 rows (by decide +kernel) e hl (by change e < 983 + 16; omega)

private theorem blocks_999_1015 (e : ℕ) (hl : 999 ≤ e) (hr : e < 1015) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63243210, 972, 7, 11), (90011163, 972, 5, 5)),
    ((63185565, 973, 13, 7), (89976807, 973, 7, 5)),
    ((63259410, 974, 7, 11), (90183276, 974, 17, 5)),
    ((63184491, 975, 5, 5), (89947500, 975, 7, 13)),
    ((63095055, 976, 11, 7), (90323100, 976, 23, 17)),
    ((63820404, 977, 5, 5), (90442545, 977, 7, 13)),
    ((63147771, 978, 7, 5), (90220851, 978, 13, 5)),
    ((63739371, 979, 5, 5), (90150666, 979, 5, 5)),
    ((63420393, 980, 5, 5), (89953038, 980, 5, 5)),
    ((63383109, 981, 5, 5), (90255432, 981, 7, 5)),
    ((63211191, 982, 7, 5), (89983377, 982, 5, 5)),
    ((63096636, 983, 5, 5), (90133773, 983, 7, 5)),
    ((63329154, 984, 13, 5), (90063549, 984, 7, 5)),
    ((63447840, 985, 7, 29), (90009264, 985, 5, 5)),
    ((63298377, 986, 5, 5), (90070866, 986, 7, 5)),
    ((63203445, 987, 13, 7), (90222378, 987, 7, 5))]
  exact verifyBlock_sound 999 rows (by decide +kernel) e hl (by change e < 999 + 16; omega)

private theorem blocks_1015_1025 (e : ℕ) (hl : 1015 ≤ e) (hr : e < 1025) : Windows e := by
  let rows : List (Certificate × Certificate) := [
    ((63233628, 988, 5, 5), (90003909, 988, 29, 5)),
    ((64027944, 989, 5, 5), (89957964, 989, 5, 5)),
    ((63232437, 990, 5, 5), (89968872, 990, 5, 5)),
    ((63463383, 991, 7, 5), (90386328, 991, 7, 5)),
    ((63590703, 992, 5, 5), (90057888, 992, 5, 5)),
    ((63170424, 993, 5, 5), (90307860, 993, 7, 11)),
    ((63169710, 994, 11, 7), (89968887, 994, 5, 5)),
    ((63164571, 995, 5, 5), (89954856, 995, 5, 5)),
    ((63121335, 996, 17, 7), (90209730, 996, 7, 11)),
    ((63121335, 997, 7, 7), (89945514, 997, 5, 5))]
  exact verifyBlock_sound 1015 rows (by decide +kernel) e hl (by change e < 1015 + 10; omega)

private theorem blocks_71_103 (e : ℕ) (hl : 71 ≤ e) (hr : e < 103) : Windows e := by
  by_cases h : e < 87
  · exact blocks_71_87 e hl h
  · exact blocks_87_103 e (by omega) hr

private theorem blocks_55_103 (e : ℕ) (hl : 55 ≤ e) (hr : e < 103) : Windows e := by
  by_cases h : e < 71
  · exact blocks_55_71 e hl h
  · exact blocks_71_103 e (by omega) hr

private theorem blocks_103_135 (e : ℕ) (hl : 103 ≤ e) (hr : e < 135) : Windows e := by
  by_cases h : e < 119
  · exact blocks_103_119 e hl h
  · exact blocks_119_135 e (by omega) hr

private theorem blocks_135_167 (e : ℕ) (hl : 135 ≤ e) (hr : e < 167) : Windows e := by
  by_cases h : e < 151
  · exact blocks_135_151 e hl h
  · exact blocks_151_167 e (by omega) hr

private theorem blocks_103_167 (e : ℕ) (hl : 103 ≤ e) (hr : e < 167) : Windows e := by
  by_cases h : e < 135
  · exact blocks_103_135 e hl h
  · exact blocks_135_167 e (by omega) hr

private theorem blocks_55_167 (e : ℕ) (hl : 55 ≤ e) (hr : e < 167) : Windows e := by
  by_cases h : e < 103
  · exact blocks_55_103 e hl h
  · exact blocks_103_167 e (by omega) hr

private theorem blocks_167_199 (e : ℕ) (hl : 167 ≤ e) (hr : e < 199) : Windows e := by
  by_cases h : e < 183
  · exact blocks_167_183 e hl h
  · exact blocks_183_199 e (by omega) hr

private theorem blocks_199_231 (e : ℕ) (hl : 199 ≤ e) (hr : e < 231) : Windows e := by
  by_cases h : e < 215
  · exact blocks_199_215 e hl h
  · exact blocks_215_231 e (by omega) hr

private theorem blocks_167_231 (e : ℕ) (hl : 167 ≤ e) (hr : e < 231) : Windows e := by
  by_cases h : e < 199
  · exact blocks_167_199 e hl h
  · exact blocks_199_231 e (by omega) hr

private theorem blocks_231_263 (e : ℕ) (hl : 231 ≤ e) (hr : e < 263) : Windows e := by
  by_cases h : e < 247
  · exact blocks_231_247 e hl h
  · exact blocks_247_263 e (by omega) hr

private theorem blocks_263_295 (e : ℕ) (hl : 263 ≤ e) (hr : e < 295) : Windows e := by
  by_cases h : e < 279
  · exact blocks_263_279 e hl h
  · exact blocks_279_295 e (by omega) hr

private theorem blocks_231_295 (e : ℕ) (hl : 231 ≤ e) (hr : e < 295) : Windows e := by
  by_cases h : e < 263
  · exact blocks_231_263 e hl h
  · exact blocks_263_295 e (by omega) hr

private theorem blocks_167_295 (e : ℕ) (hl : 167 ≤ e) (hr : e < 295) : Windows e := by
  by_cases h : e < 231
  · exact blocks_167_231 e hl h
  · exact blocks_231_295 e (by omega) hr

private theorem blocks_55_295 (e : ℕ) (hl : 55 ≤ e) (hr : e < 295) : Windows e := by
  by_cases h : e < 167
  · exact blocks_55_167 e hl h
  · exact blocks_167_295 e (by omega) hr

private theorem blocks_311_343 (e : ℕ) (hl : 311 ≤ e) (hr : e < 343) : Windows e := by
  by_cases h : e < 327
  · exact blocks_311_327 e hl h
  · exact blocks_327_343 e (by omega) hr

private theorem blocks_295_343 (e : ℕ) (hl : 295 ≤ e) (hr : e < 343) : Windows e := by
  by_cases h : e < 311
  · exact blocks_295_311 e hl h
  · exact blocks_311_343 e (by omega) hr

private theorem blocks_343_375 (e : ℕ) (hl : 343 ≤ e) (hr : e < 375) : Windows e := by
  by_cases h : e < 359
  · exact blocks_343_359 e hl h
  · exact blocks_359_375 e (by omega) hr

private theorem blocks_375_407 (e : ℕ) (hl : 375 ≤ e) (hr : e < 407) : Windows e := by
  by_cases h : e < 391
  · exact blocks_375_391 e hl h
  · exact blocks_391_407 e (by omega) hr

private theorem blocks_343_407 (e : ℕ) (hl : 343 ≤ e) (hr : e < 407) : Windows e := by
  by_cases h : e < 375
  · exact blocks_343_375 e hl h
  · exact blocks_375_407 e (by omega) hr

private theorem blocks_295_407 (e : ℕ) (hl : 295 ≤ e) (hr : e < 407) : Windows e := by
  by_cases h : e < 343
  · exact blocks_295_343 e hl h
  · exact blocks_343_407 e (by omega) hr

private theorem blocks_407_439 (e : ℕ) (hl : 407 ≤ e) (hr : e < 439) : Windows e := by
  by_cases h : e < 423
  · exact blocks_407_423 e hl h
  · exact blocks_423_439 e (by omega) hr

private theorem blocks_439_471 (e : ℕ) (hl : 439 ≤ e) (hr : e < 471) : Windows e := by
  by_cases h : e < 455
  · exact blocks_439_455 e hl h
  · exact blocks_455_471 e (by omega) hr

private theorem blocks_407_471 (e : ℕ) (hl : 407 ≤ e) (hr : e < 471) : Windows e := by
  by_cases h : e < 439
  · exact blocks_407_439 e hl h
  · exact blocks_439_471 e (by omega) hr

private theorem blocks_471_503 (e : ℕ) (hl : 471 ≤ e) (hr : e < 503) : Windows e := by
  by_cases h : e < 487
  · exact blocks_471_487 e hl h
  · exact blocks_487_503 e (by omega) hr

private theorem blocks_503_535 (e : ℕ) (hl : 503 ≤ e) (hr : e < 535) : Windows e := by
  by_cases h : e < 519
  · exact blocks_503_519 e hl h
  · exact blocks_519_535 e (by omega) hr

private theorem blocks_471_535 (e : ℕ) (hl : 471 ≤ e) (hr : e < 535) : Windows e := by
  by_cases h : e < 503
  · exact blocks_471_503 e hl h
  · exact blocks_503_535 e (by omega) hr

private theorem blocks_407_535 (e : ℕ) (hl : 407 ≤ e) (hr : e < 535) : Windows e := by
  by_cases h : e < 471
  · exact blocks_407_471 e hl h
  · exact blocks_471_535 e (by omega) hr

private theorem blocks_295_535 (e : ℕ) (hl : 295 ≤ e) (hr : e < 535) : Windows e := by
  by_cases h : e < 407
  · exact blocks_295_407 e hl h
  · exact blocks_407_535 e (by omega) hr

private theorem blocks_55_535 (e : ℕ) (hl : 55 ≤ e) (hr : e < 535) : Windows e := by
  by_cases h : e < 295
  · exact blocks_55_295 e hl h
  · exact blocks_295_535 e (by omega) hr

private theorem blocks_551_583 (e : ℕ) (hl : 551 ≤ e) (hr : e < 583) : Windows e := by
  by_cases h : e < 567
  · exact blocks_551_567 e hl h
  · exact blocks_567_583 e (by omega) hr

private theorem blocks_535_583 (e : ℕ) (hl : 535 ≤ e) (hr : e < 583) : Windows e := by
  by_cases h : e < 551
  · exact blocks_535_551 e hl h
  · exact blocks_551_583 e (by omega) hr

private theorem blocks_583_615 (e : ℕ) (hl : 583 ≤ e) (hr : e < 615) : Windows e := by
  by_cases h : e < 599
  · exact blocks_583_599 e hl h
  · exact blocks_599_615 e (by omega) hr

private theorem blocks_615_647 (e : ℕ) (hl : 615 ≤ e) (hr : e < 647) : Windows e := by
  by_cases h : e < 631
  · exact blocks_615_631 e hl h
  · exact blocks_631_647 e (by omega) hr

private theorem blocks_583_647 (e : ℕ) (hl : 583 ≤ e) (hr : e < 647) : Windows e := by
  by_cases h : e < 615
  · exact blocks_583_615 e hl h
  · exact blocks_615_647 e (by omega) hr

private theorem blocks_535_647 (e : ℕ) (hl : 535 ≤ e) (hr : e < 647) : Windows e := by
  by_cases h : e < 583
  · exact blocks_535_583 e hl h
  · exact blocks_583_647 e (by omega) hr

private theorem blocks_647_679 (e : ℕ) (hl : 647 ≤ e) (hr : e < 679) : Windows e := by
  by_cases h : e < 663
  · exact blocks_647_663 e hl h
  · exact blocks_663_679 e (by omega) hr

private theorem blocks_679_711 (e : ℕ) (hl : 679 ≤ e) (hr : e < 711) : Windows e := by
  by_cases h : e < 695
  · exact blocks_679_695 e hl h
  · exact blocks_695_711 e (by omega) hr

private theorem blocks_647_711 (e : ℕ) (hl : 647 ≤ e) (hr : e < 711) : Windows e := by
  by_cases h : e < 679
  · exact blocks_647_679 e hl h
  · exact blocks_679_711 e (by omega) hr

private theorem blocks_711_743 (e : ℕ) (hl : 711 ≤ e) (hr : e < 743) : Windows e := by
  by_cases h : e < 727
  · exact blocks_711_727 e hl h
  · exact blocks_727_743 e (by omega) hr

private theorem blocks_743_775 (e : ℕ) (hl : 743 ≤ e) (hr : e < 775) : Windows e := by
  by_cases h : e < 759
  · exact blocks_743_759 e hl h
  · exact blocks_759_775 e (by omega) hr

private theorem blocks_711_775 (e : ℕ) (hl : 711 ≤ e) (hr : e < 775) : Windows e := by
  by_cases h : e < 743
  · exact blocks_711_743 e hl h
  · exact blocks_743_775 e (by omega) hr

private theorem blocks_647_775 (e : ℕ) (hl : 647 ≤ e) (hr : e < 775) : Windows e := by
  by_cases h : e < 711
  · exact blocks_647_711 e hl h
  · exact blocks_711_775 e (by omega) hr

private theorem blocks_535_775 (e : ℕ) (hl : 535 ≤ e) (hr : e < 775) : Windows e := by
  by_cases h : e < 647
  · exact blocks_535_647 e hl h
  · exact blocks_647_775 e (by omega) hr

private theorem blocks_775_807 (e : ℕ) (hl : 775 ≤ e) (hr : e < 807) : Windows e := by
  by_cases h : e < 791
  · exact blocks_775_791 e hl h
  · exact blocks_791_807 e (by omega) hr

private theorem blocks_807_839 (e : ℕ) (hl : 807 ≤ e) (hr : e < 839) : Windows e := by
  by_cases h : e < 823
  · exact blocks_807_823 e hl h
  · exact blocks_823_839 e (by omega) hr

private theorem blocks_775_839 (e : ℕ) (hl : 775 ≤ e) (hr : e < 839) : Windows e := by
  by_cases h : e < 807
  · exact blocks_775_807 e hl h
  · exact blocks_807_839 e (by omega) hr

private theorem blocks_839_871 (e : ℕ) (hl : 839 ≤ e) (hr : e < 871) : Windows e := by
  by_cases h : e < 855
  · exact blocks_839_855 e hl h
  · exact blocks_855_871 e (by omega) hr

private theorem blocks_871_903 (e : ℕ) (hl : 871 ≤ e) (hr : e < 903) : Windows e := by
  by_cases h : e < 887
  · exact blocks_871_887 e hl h
  · exact blocks_887_903 e (by omega) hr

private theorem blocks_839_903 (e : ℕ) (hl : 839 ≤ e) (hr : e < 903) : Windows e := by
  by_cases h : e < 871
  · exact blocks_839_871 e hl h
  · exact blocks_871_903 e (by omega) hr

private theorem blocks_775_903 (e : ℕ) (hl : 775 ≤ e) (hr : e < 903) : Windows e := by
  by_cases h : e < 839
  · exact blocks_775_839 e hl h
  · exact blocks_839_903 e (by omega) hr

private theorem blocks_903_935 (e : ℕ) (hl : 903 ≤ e) (hr : e < 935) : Windows e := by
  by_cases h : e < 919
  · exact blocks_903_919 e hl h
  · exact blocks_919_935 e (by omega) hr

private theorem blocks_935_967 (e : ℕ) (hl : 935 ≤ e) (hr : e < 967) : Windows e := by
  by_cases h : e < 951
  · exact blocks_935_951 e hl h
  · exact blocks_951_967 e (by omega) hr

private theorem blocks_903_967 (e : ℕ) (hl : 903 ≤ e) (hr : e < 967) : Windows e := by
  by_cases h : e < 935
  · exact blocks_903_935 e hl h
  · exact blocks_935_967 e (by omega) hr

private theorem blocks_967_999 (e : ℕ) (hl : 967 ≤ e) (hr : e < 999) : Windows e := by
  by_cases h : e < 983
  · exact blocks_967_983 e hl h
  · exact blocks_983_999 e (by omega) hr

private theorem blocks_999_1025 (e : ℕ) (hl : 999 ≤ e) (hr : e < 1025) : Windows e := by
  by_cases h : e < 1015
  · exact blocks_999_1015 e hl h
  · exact blocks_1015_1025 e (by omega) hr

private theorem blocks_967_1025 (e : ℕ) (hl : 967 ≤ e) (hr : e < 1025) : Windows e := by
  by_cases h : e < 999
  · exact blocks_967_999 e hl h
  · exact blocks_999_1025 e (by omega) hr

private theorem blocks_903_1025 (e : ℕ) (hl : 903 ≤ e) (hr : e < 1025) : Windows e := by
  by_cases h : e < 967
  · exact blocks_903_967 e hl h
  · exact blocks_967_1025 e (by omega) hr

private theorem blocks_775_1025 (e : ℕ) (hl : 775 ≤ e) (hr : e < 1025) : Windows e := by
  by_cases h : e < 903
  · exact blocks_775_903 e hl h
  · exact blocks_903_1025 e (by omega) hr

private theorem blocks_535_1025 (e : ℕ) (hl : 535 ≤ e) (hr : e < 1025) : Windows e := by
  by_cases h : e < 775
  · exact blocks_535_775 e hl h
  · exact blocks_775_1025 e (by omega) hr

private theorem blocks_55_1025 (e : ℕ) (hl : 55 ≤ e) (hr : e < 1025) : Windows e := by
  by_cases h : e < 535
  · exact blocks_55_535 e hl h
  · exact blocks_535_1025 e (by omega) hr

/-- The prime conjecture holds at every endpoint in this finite interval. -/
theorem prime_variant_through_two_pow_1025 (N : ℕ) (hlo : 79 ≤ N) (hhi : N ≤ 2^1025) :
    DyadicWitness N := by
  by_cases hs : N < 2^55
  · exact initial_prime_range N hlo hs
  by_cases ht : N = 2^1025
  · exact band_covers (blocks_55_1025 1024 (by decide) (by decide))
      (ht ▸ (by decide : 2^1024 ≤ 2^1025)) hhi
  have hn : N ≠ 0 := by omega
  have he : 55 ≤ N.log2 := (Nat.le_log2 hn).mpr (by omega)
  have he' : N.log2 < 1025 := (Nat.log2_lt hn).mpr (by omega)
  exact band_covers (blocks_55_1025 N.log2 he he') (Nat.log2_self_le hn) Nat.lt_log2_self.le

/-- These witnesses contradict the prime-free-window premises in the Egyptian-fraction leaves. -/
theorem egyptian_windows_through_1024 (e : ℕ) (hlo : 55 ≤ e) (hhi : e ≤ 1024) :
    EgyptianWindows e := window_obstructions (blocks_55_1025 e hlo (by omega))

/-- The lower endpoint 79 in the uniform interval cannot be decreased. -/
theorem fails_at_78 : ¬ DyadicWitness 78 := by
  rintro ⟨p,hp,hlo,hhi,hq⟩
  let S := (Finset.Icc 78 156).filter (fun k : ℕ => k.Prime ∧ ((k+1)/2).Prime)
  have hx : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo,hhi⟩,hp,hq⟩
  have hem : S = ∅ := by decide +kernel
  rw [hem] at hx
  exact Finset.notMem_empty p hx

open Finset

/-- The gap condition written for a finite set of denominators. -/
def Dense (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ x : ℕ, a ≤ x → x < b → x ∈ S ∨ x+1 ∈ S

private abbrev commonDen : ℕ := 5342931457063200

private def stride (i : ℕ) : ℕ :=
  [0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,23,23,115,1495,4485,4485,
    130065,130065,4032015,32256120,354817320,6031894440,211116305400,3800093497200,
    140603459396400].getD i 1

private lemma stride_dvd (i d : ℕ) (hi : 2 ≤ i) (hd : i ≤ d) (hd' : d ≤ 38) :
    stride i ∣ commonDen / d := by
  have h : ∀ i ∈ Icc 2 38, ∀ d ∈ Icc i 38, stride i ∣ commonDen / d := by decide +kernel
  exact h i (mem_Icc.mpr ⟨hi,hd.trans hd'⟩) d (mem_Icc.mpr ⟨hd,hd'⟩)

private def walk : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, a, r =>
    let w := commonDen/a
    if a ≤ 38 ∧ r % stride a = 0 ∧ w ≤ r then
      if w = r then true else walk fuel (a+1) (r-w) || walk fuel (a+2) (r-w)
    else false

private lemma walk_accept (fuel a : ℕ) (S : Finset ℕ) (ha : a ∈ S) (hlo : 2 ≤ a)
    (bounds : ∀ d ∈ S, a ≤ d ∧ d ≤ 38) (dense : Dense S) (len : S.card ≤ fuel) :
    walk fuel a (∑ d ∈ S, commonDen / d) = true := by
  induction fuel generalizing a S with
  | zero =>
    have hp := card_pos.mpr (show S.Nonempty from ⟨a,ha⟩)
    omega
  | succ f ih =>
    let T := S.erase a
    let r := ∑ d ∈ S, commonDen/d
    let w := commonDen/a
    have hs : w + (∑ d ∈ T, commonDen/d) = r := add_sum_erase S (fun d => commonDen/d) ha
    have hrmod : r % stride a = 0 := Nat.mod_eq_zero_of_dvd (dvd_sum fun d hd =>
      stride_dvd a d hlo (bounds d hd).1 (bounds d hd).2)
    change walk (f+1) a r = true
    rw [walk, if_pos ⟨(bounds a ha).2,hrmod,(by omega : w ≤ r)⟩]
    by_cases hw : w = r
    · exact if_pos hw
    rw [if_neg hw]
    have ht : T.Nonempty := by
      by_contra hn
      have he : T = ∅ := not_nonempty_iff_eq_empty.mp hn
      simp [he] at hs
      exact hw hs
    let b := T.min' ht
    have hb : b ∈ T := min'_mem _ _
    have hbs : b ∈ S := mem_of_mem_erase hb
    have hstrict : ∀ d ∈ T, a < d := fun d hd =>
      lt_of_le_of_ne (bounds d (mem_of_mem_erase hd)).1 (ne_of_mem_erase hd).symm
    have hmin : ∀ d ∈ T, b ≤ d := fun d hd => Finset.min'_le _ _ hd
    have hnext : b = a+1 ∨ b = a+2 := by
      have hab := hstrict b hb
      by_contra! h
      rcases dense a ha b hbs (a+1) (by omega) (by omega) with h1 | h2
      · have htt : a+1 ∈ T := mem_erase.mpr ⟨by omega,h1⟩
        have := hmin _ htt
        omega
      · have htt : a+1+1 ∈ T := mem_erase.mpr ⟨by omega,h2⟩
        have := hmin _ htt
        omega
    have hdT : Dense T := by
      intro i hi j hj x hix hxj
      have hig := hstrict i hi
      rcases dense i (mem_of_mem_erase hi) j (mem_of_mem_erase hj) x hix hxj with h | h
      · exact Or.inl (mem_erase.mpr ⟨by omega,h⟩)
      · exact Or.inr (mem_erase.mpr ⟨by omega,h⟩)
    have hlen : T.card ≤ f := by
      rw [show T = S.erase a from rfl, card_erase_of_mem ha]
      omega
    have hrec := ih b T hb (hlo.trans (hstrict b hb).le)
      (fun d hd => ⟨hmin d hd,(bounds d (mem_of_mem_erase hd)).2⟩) hdT hlen
    have hwt : (∑ d ∈ T, commonDen/d) = r-w := by omega
    rw [hwt] at hrec
    rcases hnext with h | h
    · rw [h] at hrec
      simp only [← show w=commonDen/a from rfl,hrec,Bool.true_or]
    · rw [h] at hrec
      simp only [← show w=commonDen/a from rfl,hrec,Bool.or_true]

private lemma small_denominators (S : Finset ℕ) (hne : S.Nonempty)
    (bounds : ∀ d ∈ S, 2 ≤ d ∧ d ≤ 38) (dense : Dense S) :
    ∑ d ∈ S, 1/(d:ℝ) ≠ 1 := by
  intro hsum
  have divides : ∀ d ∈ Icc 2 38, d ∣ commonDen := by decide +kernel
  have clear : (∑ d ∈ S, commonDen/d) = commonDen := by
    apply Nat.cast_injective (R := ℝ)
    push_cast
    have he : (∑ d ∈ S, ((commonDen/d : ℕ) : ℝ)) = (commonDen : ℝ)*∑ d ∈ S, 1/(d:ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d hd
      have hd' : d ≠ 0 := by have := (bounds d hd).1; omega
      rw [Nat.cast_div (divides d (mem_Icc.mpr (bounds d hd))) (by exact_mod_cast hd')]
      ring
    rw [hsum, mul_one] at he
    exact he
  let a := S.min' hne
  have ha : a ∈ S := min'_mem _ _
  have sub : S ⊆ Icc 2 38 := fun d hd => mem_Icc.mpr (bounds d hd)
  have hsize : S.card ≤ 38 := (card_le_card sub).trans (by decide)
  have ok := walk_accept 38 a S ha (bounds a ha).1
    (fun d hd => ⟨Finset.min'_le _ _ hd,(bounds d hd).2⟩) dense hsize
  rw [clear] at ok
  have none : ∀ i ∈ Icc 2 38, walk 38 i commonDen = false := by decide +kernel
  rw [none a (sub ha)] at ok
  contradiction

/- The finite-set obstruction in the next four lemmas is from the merged Egyptian-fraction reduction credited above. -/
private theorem prime_cannot_be_unique {T : Finset ℕ} {p x : ℕ}
    (hp : p.Prime) (hx : x ∈ T) (hpx : p ∣ x)
    (positive : ∀ d ∈ T, 0 < d)
    (others : ∀ d ∈ T, d ≠ x → ¬ p ∣ d)
    (hsum : ∑ d ∈ T, 1 / (d : ℝ) = 1) : False := by
  let B := T.erase x
  let L := ∏ d ∈ B, d
  have hsplit : 1 / (x : ℝ) + ∑ d ∈ B, 1 / (d : ℝ) = 1 :=
    (add_sum_erase T (fun d : ℕ => 1 / (d : ℝ)) hx).trans hsum
  have hclear : L + x * (∑ d ∈ B, L / d) = x * L := by
    apply Nat.cast_injective (R := ℝ)
    push_cast
    have h := congrArg (fun z : ℝ => (x : ℝ) * L * z) hsplit
    rw [mul_add, mul_one, mul_assoc, mul_comm (L : ℝ), ← mul_assoc,
      mul_one_div, div_self (by exact_mod_cast (positive x hx).ne'), one_mul] at h
    rw [← h, add_right_inj, Finset.mul_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro d hd
    have hdiv : d ∣ L := dvd_prod_of_mem id hd
    rw [Nat.cast_div hdiv (by exact_mod_cast (positive d (mem_of_mem_erase hd)).ne')]
    ring
  have hL : x ∣ L := (Nat.dvd_add_left (dvd_mul_right x _)).mp
    (hclear ▸ dvd_mul_right x L)
  obtain ⟨d, hd, hpd⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff id).mp (hpx.trans hL)
  exact others d (mem_of_mem_erase hd) (ne_of_mem_erase hd) hpd


private theorem prime_not_dvd_lcm {p : ℕ} (hp : p.Prime) (S : Finset ℕ)
    (h : ∀ d ∈ S, ¬ p ∣ d) : ¬ p ∣ S.lcm id := by
  induction S using Finset.induction_on with
  | empty => simpa using hp.not_dvd_one
  | @insert d S hd ih =>
    rw [Finset.lcm_insert, id_eq]
    change ¬ p ∣ Nat.lcm d (S.lcm id)
    rw [hp.dvd_lcm]
    exact not_or.mpr ⟨h d (mem_insert_self _ _), ih (fun x hx => h x (mem_insert_of_mem hx))⟩

private theorem prime_obstruction (p : ℕ) (hp : p.Prime) (hp3 : 3 < p)
    (S : Finset ℕ) (hm : p ∈ S) (hb : ∀ d ∈ S, 0 < d ∧ d < 3*p) :
    ∑ d ∈ S, 1/(d:ℝ) ≠ 1 := by
  intro hsum
  let B := (S.erase p).erase (2*p)
  let L := B.lcm id
  let k : ℕ := if 2*p ∈ S then 3 else 2
  have hsub : ∀ d ∈ B, d ∈ S := fun d hd => mem_of_mem_erase (mem_of_mem_erase hd)
  have hL : ¬ p ∣ L := prime_not_dvd_lcm hp B (by
    intro d hd hpd
    obtain ⟨i, rfl⟩ := hpd
    have hbounds := hb (p*i) (hsub _ hd)
    have hi1 : 0 < i := by
      by_contra! h
      have : i = 0 := by omega
      simp [this] at hbounds
    have hi3 : i < 3 := by
      by_contra! h
      have hh := Nat.mul_le_mul_left p h
      omega
    have hc : i = 1 ∨ i = 2 := by omega
    rcases hc with rfl | rfl
    · have hn := (mem_erase.mp (mem_of_mem_erase hd)).1
      simp at hn
    · have hn := (mem_erase.mp hd).1
      exact hn (Nat.mul_comm _ _))
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hsplit : (k:ℝ)/(2*(p:ℝ)) + (∑ d ∈ B, 1/(d:ℝ)) = 1 := by
    have hfirst := add_sum_erase S (fun d : ℕ => 1/(d:ℝ)) hm
    rw [hsum] at hfirst
    by_cases hmem : 2*p ∈ S
    · have hne : 2*p ≠ p := by omega
      have hsecond := add_sum_erase (S.erase p) (fun d : ℕ => 1/(d:ℝ))
        (mem_erase.mpr ⟨hne,hmem⟩)
      rw [← hsecond] at hfirst
      simp only [k, if_pos hmem, Nat.cast_ofNat]
      have heq : (3:ℝ)/(2*(p:ℝ)) = 1/(p:ℝ) + 1/((2*p:ℕ):ℝ) := by
        push_cast
        field_simp
        <;> ring
      rw [heq, add_assoc]
      exact hfirst
    · have he : B = S.erase p := erase_eq_of_notMem (fun h => hmem (mem_of_mem_erase h))
      have heq : (2:ℝ)/(2*(p:ℝ)) = 1/(p:ℝ) := by field_simp
      simp only [k, if_neg hmem, Nat.cast_ofNat]
      rw [heq, he]
      exact hfirst
  have clear : k*L + (2*p)*(∑ d ∈ B, L/d) = (2*p)*L := by
    apply Nat.cast_injective (R := ℝ)
    push_cast
    have he := congrArg (fun z : ℝ => (2*(p:ℝ))*(L:ℝ)*z) hsplit
    rw [mul_add, mul_one, show (2*(p:ℝ))*(L:ℝ)*((k:ℝ)/(2*(p:ℝ))) =
      (k:ℝ)*(L:ℝ) by field_simp] at he
    rw [← he, add_right_inj]
    simp only [Finset.mul_sum]
    apply sum_congr rfl
    intro d hd
    have hdiv : d ∣ L := dvd_lcm hd
    rw [Nat.cast_div hdiv (by exact_mod_cast (hb d (hsub d hd)).1.ne')]
    ring
  have hdv : p ∣ k*L + (2*p)*(∑ d ∈ B, L/d) := clear ▸ dvd_mul_of_dvd_left (dvd_mul_left p 2) L
  have hterm : p ∣ (2*p)*(∑ d ∈ B, L/d) := dvd_mul_of_dvd_left (dvd_mul_left p 2) _
  have hd := (Nat.dvd_add_left hterm).mp hdv
  rcases hp.dvd_mul.mp hd with hk | hl
  · have hk0 : 0 < k := by dsimp [k]; split <;> omega
    have hk3 : k ≤ 3 := by dsimp [k]; split <;> omega
    have := Nat.le_of_dvd hk0 hk
    omega
  · exact hL hl


private theorem minimum_bound (R : Finset ℕ) {A B : ℕ}
    (hA : ∀ d ∈ R, A ≤ d) (hB : ∀ d ∈ R, d ≤ B) (hpos : ∀ d ∈ R, 0 < d)
    (hs : ∑ d ∈ R, 1/(d:ℝ) = 1) : 2*A ≤ B+1 := by
  have hR : (A:ℝ) ≤ R.card := calc
    (A:ℝ) = (A:ℝ) * ∑ d ∈ R, 1/(d:ℝ) := by rw [hs, mul_one]
    _ ≤ ∑ _ ∈ R, (1:ℝ) := by
      rw [mul_sum]
      apply sum_le_sum
      intro d hd
      have hd0 : (0:ℝ) < d := by exact_mod_cast hpos d hd
      rw [mul_one_div, div_le_one hd0]
      exact_mod_cast hA d hd
    _ = R.card := by simp
  have ha : A ≤ R.card := by exact_mod_cast hR
  have hc : R.card ≤ (Icc A B).card := card_le_card
    (fun d hd => mem_Icc.mpr ⟨hA d hd,hB d hd⟩)
  rw [Nat.card_Icc] at hc
  omega

private theorem pair_obstruction (R : Finset ℕ) {A B p : ℕ}
    (hAR : A ∈ R) (hBR : B ∈ R) (hmax : ∀ d ∈ R, d ≤ B)
    (hpos : ∀ d ∈ R, 0 < d) (hAB : 2*A ≤ B+1)
    (hbig : 3 < p) (h2pB : 2*p < B) (hBp3 : B < 3*p)
    (hp : p.Prime) (hr : (2*p-1).Prime ∨ (2*p+1).Prime)
    (hdense : ∀ a ∈ R, ∀ b ∈ R, ∀ x, a ≤ x → x < b → x ∈ R ∨ x+1 ∈ R)
    (hs : ∑ d ∈ R, 1/(d:ℝ) = 1) : False := by
  have prime_missing (r : ℕ) (hrp : r.Prime) (hr3 : 3 < r)
      (hrB : B < 3*r) : r ∉ R := by
    intro hrR
    exact prime_obstruction r hrp hr3 R hrR
      (fun d hd => ⟨hpos d hd,(hmax d hd).trans_lt hrB⟩) hs
  have hpR : p ∉ R := prime_missing p hp hbig hBp3
  have h2pR : 2*p ∉ R := by
    intro h
    apply prime_cannot_be_unique hp h (dvd_mul_left _ _) hpos ?_ hs
    intro d hd hne hdiv
    obtain ⟨k,rfl⟩ := hdiv
    have hgt := hpos _ hd
    have hle := hmax _ hd
    have hk : k < 3 := by
      by_contra! hk
      have : 3*p ≤ p*k := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left p hk
      omega
    interval_cases k
    · simp at hgt
    · exact hpR (by simpa using hd)
    · exact hne (by omega)
  rcases hr with hr | hr
  · have hnot := prime_missing (2*p-1) hr (by omega) (by omega)
    rcases hdense A hAR B hBR (2*p-1) (by omega) (by omega) with h | h
    · exact hnot h
    · rw [show 2*p-1+1=2*p by omega] at h
      exact h2pR h
  · have hnot := prime_missing (2*p+1) hr (by omega) (by omega)
    exact (hdense A hAR B hBR (2*p) (by omega) h2pB).elim h2pR hnot

private def Neighbour (p : ℕ) : Prop := 3 < p ∧ p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime)
private def WindowCover (lo hi : ℕ) : Prop := ∀ B : ℕ, lo ≤ B → B < hi →
  ∃ p : ℕ, Neighbour p ∧ 2*p < B ∧ B < 3*p

private theorem more_windows {lo hi p : ℕ} (hc : WindowCover lo hi) (hp : Neighbour p)
    (hoverlap : 2*p < hi) : WindowCover lo (3*p) := by
  intro B hB hB'
  by_cases h : B < hi
  · exact hc B hB h
  · exact ⟨p,hp,by omega,hB'⟩

private theorem minus_neighbour {p : ℕ} (h : primePair p) : Neighbour p :=
  ⟨h.1,h.2.1,Or.inl h.2.2⟩

private theorem early_windows : WindowCover 39 (2^56+1) := by
  have b0 : WindowCover 39 39 := fun _ h h' => (by omega : False).elim
  have p1 : Neighbour 19 := ⟨by decide, by norm_num, Or.inl (by norm_num)⟩
  have b1 : WindowCover 39 57 := more_windows b0 p1 (by decide)
  have p2 : Neighbour 23 := ⟨by decide, by norm_num, Or.inr (by norm_num)⟩
  have b2 : WindowCover 39 69 := more_windows b1 p2 (by decide)
  have p3 : Neighbour 31 := ⟨by decide, by norm_num, Or.inl (by norm_num)⟩
  have b3 : WindowCover 39 93 := more_windows b2 p3 (by decide)
  have p4 : Neighbour 41 := ⟨by decide, by norm_num, Or.inr (by norm_num)⟩
  have b4 : WindowCover 39 123 := more_windows b3 p4 (by decide)
  have p5 : Neighbour 53 := ⟨by decide, by norm_num, Or.inr (by norm_num)⟩
  have b5 : WindowCover 39 159 := more_windows b4 p5 (by decide)
  have p6 : Neighbour 79 := ⟨by decide, by norm_num, Or.inl (by norm_num)⟩
  have b6 : WindowCover 39 237 := more_windows b5 p6 (by decide)
  have p7 : Neighbour 113 := ⟨by decide, by norm_num, Or.inr (by norm_num)⟩
  have b7 : WindowCover 39 339 := more_windows b6 p7 (by decide)
  have p8 : Neighbour 157 := ⟨by decide, by norm_num, Or.inl (by norm_num)⟩
  have b8 : WindowCover 39 471 := more_windows b7 p8 (by decide)
  have p9 : Neighbour 233 := ⟨by decide, by norm_num, Or.inr (by norm_num)⟩
  have b9 : WindowCover 39 699 := more_windows b8 p9 (by decide)
  have p10 : Neighbour 337 := ⟨by decide, by norm_num, Or.inl (by norm_num)⟩
  have b10 : WindowCover 39 1011 := more_windows b9 p10 (by decide)
  have p11 : Neighbour 499 := ⟨by decide, by norm_num, Or.inl (by norm_num)⟩
  have b11 : WindowCover 39 1497 := more_windows b10 p11 (by decide)
  have p12 : Neighbour 743 := ⟨by decide, by norm_num, Or.inr (by norm_num)⟩
  have b12 : WindowCover 39 2229 := more_windows b11 p12 (by decide)
  have p13 : Neighbour 1103 := ⟨by decide, by norm_num, Or.inr (by norm_num)⟩
  have b13 : WindowCover 39 3309 := more_windows b12 p13 (by decide)
  have p14 : Neighbour 1627 := ⟨by decide, by norm_num, Or.inl (by norm_num)⟩
  have b14 : WindowCover 39 4881 := more_windows b13 p14 (by decide)
  have p15 : Neighbour 2399 := ⟨by decide, by norm_num, Or.inr (by norm_num)⟩
  have b15 : WindowCover 39 7197 := more_windows b14 p15 (by decide)
  have p16 : Neighbour 3593 := ⟨by decide, by norm_num, Or.inr (by norm_num)⟩
  have b16 : WindowCover 39 10779 := more_windows b15 p16 (by decide)
  have p17 : Neighbour 5333 := ⟨by decide, by norm_num, Or.inr (by norm_num)⟩
  have b17 : WindowCover 39 15999 := more_windows b16 p17 (by decide)
  have p18 : Neighbour 7951 := ⟨by decide, by norm_num, Or.inl (by norm_num)⟩
  have b18 : WindowCover 39 23853 := more_windows b17 p18 (by decide)
  have p19 : Neighbour 11909 := ⟨by decide, by norm_num, Or.inr (by norm_num)⟩
  have b19 : WindowCover 39 35727 := more_windows b18 p19 (by decide)
  have p20 : Neighbour 17839 := ⟨by decide, by norm_num, Or.inl (by norm_num)⟩
  have b20 : WindowCover 39 53517 := more_windows b19 p20 (by decide)
  have p21 : Neighbour 26701 := ⟨by decide, by norm_num, Or.inl (by norm_num)⟩
  have b21 : WindowCover 39 80103 := more_windows b20 p21 (by decide)
  have p22 : Neighbour 40039 := ⟨by decide, by norm_num, Or.inl (by norm_num)⟩
  have b22 : WindowCover 39 120117 := more_windows b21 p22 (by decide)
  have p23 : Neighbour 59981 := ⟨by decide, by norm_num, Or.inr (by norm_num)⟩
  have b23 : WindowCover 39 179943 := more_windows b22 p23 (by decide)
  have p24 : Neighbour 89959 := ⟨by decide, by norm_num, Or.inl (by norm_num)⟩
  have b24 : WindowCover 39 269877 := more_windows b23 p24 (by decide)
  have p25 : Neighbour 134857 := ⟨by decide, by norm_num, Or.inl (by norm_num)⟩
  have b25 : WindowCover 39 404571 := more_windows b24 p25 (by decide)
  have p26 : Neighbour 202231 := ⟨by decide, by norm_num, Or.inl (by norm_num)⟩
  have b26 : WindowCover 39 606693 := more_windows b25 p26 (by decide)
  have p27 : Neighbour 303337 := ⟨by decide, by norm_num, Or.inl (by norm_num)⟩
  have b27 : WindowCover 39 910011 := more_windows b26 p27 (by decide)
  have p28 : Neighbour 454931 := ⟨by decide, by norm_num, Or.inr (by norm_num)⟩
  have b28 : WindowCover 39 1364793 := more_windows b27 p28 (by decide)
  have p29 : Neighbour 682373 := ⟨by decide, by norm_num, Or.inr (by norm_num)⟩
  have b29 : WindowCover 39 2047119 := more_windows b28 p29 (by decide)
  have p30 : Neighbour 1023521 := ⟨by decide, by norm_num, Or.inr (by norm_num)⟩
  have b30 : WindowCover 39 3070563 := more_windows b29 p30 (by decide)
  have p31 : Neighbour 1535279 := ⟨by decide, by norm_num, Or.inr (by norm_num)⟩
  have b31 : WindowCover 39 4605837 := more_windows b30 p31 (by decide)
  have p32 : primePair 2297857 := verifyPair_sound (1122, 10, 5, 5) (by decide +kernel)
  have b32 : WindowCover 39 6893571 := more_windows b31 (minus_neighbour p32) (by decide)
  have p33 : primePair 3391489 := verifyPair_sound (1656, 10, 7, 5) (by decide +kernel)
  have b33 : WindowCover 39 10174467 := more_windows b32 (minus_neighbour p33) (by decide)
  have p34 : primePair 4866049 := verifyPair_sound (1188, 11, 7, 5) (by decide +kernel)
  have b34 : WindowCover 39 14598147 := more_windows b33 (minus_neighbour p34) (by decide)
  have p35 : primePair 6782977 := verifyPair_sound (1656, 11, 5, 5) (by decide +kernel)
  have b35 : WindowCover 39 20348931 := more_windows b34 (minus_neighbour p35) (by decide)
  have p36 : primePair 10039297 := verifyPair_sound (2451, 11, 5, 5) (by decide +kernel)
  have b36 : WindowCover 39 30117891 := more_windows b35 (minus_neighbour p36) (by decide)
  have p37 : primePair 15052801 := verifyPair_sound (3675, 11, 19, 13) (by decide +kernel)
  have b37 : WindowCover 39 45158403 := more_windows b36 (minus_neighbour p37) (by decide)
  have p38 : primePair 22142977 := verifyPair_sound (2703, 12, 5, 5) (by decide +kernel)
  have b38 : WindowCover 39 66428931 := more_windows b37 (minus_neighbour p38) (by decide)
  have p39 : primePair 33005569 := verifyPair_sound (4029, 12, 23, 5) (by decide +kernel)
  have b39 : WindowCover 39 99016707 := more_windows b38 (minus_neighbour p39) (by decide)
  have p40 : primePair 49274881 := verifyPair_sound (6015, 12, 7, 11) (by decide +kernel)
  have b40 : WindowCover 39 147824643 := more_windows b39 (minus_neighbour p40) (by decide)
  have p41 : primePair 73678849 := verifyPair_sound (4497, 13, 7, 5) (by decide +kernel)
  have b41 : WindowCover 39 221036547 := more_windows b40 (minus_neighbour p41) (by decide)
  have p42 : primePair 109019137 := verifyPair_sound (6654, 13, 5, 5) (by decide +kernel)
  have b42 : WindowCover 39 327057411 := more_windows b41 (minus_neighbour p42) (by decide)
  have p43 : primePair 162889729 := verifyPair_sound (9942, 13, 11, 5) (by decide +kernel)
  have b43 : WindowCover 39 488669187 := more_windows b42 (minus_neighbour p43) (by decide)
  have p44 : primePair 243204097 := verifyPair_sound (14844, 13, 5, 5) (by decide +kernel)
  have b44 : WindowCover 39 729612291 := more_windows b43 (minus_neighbour p44) (by decide)
  have p45 : primePair 362938369 := verifyPair_sound (11076, 14, 7, 5) (by decide +kernel)
  have b45 : WindowCover 39 1088815107 := more_windows b44 (minus_neighbour p45) (by decide)
  have p46 : primePair 537133057 := verifyPair_sound (16392, 14, 5, 5) (by decide +kernel)
  have b46 : WindowCover 39 1611399171 := more_windows b45 (minus_neighbour p46) (by decide)
  have p47 : primePair 805109761 := verifyPair_sound (24570, 14, 17, 17) (by decide +kernel)
  have b47 : WindowCover 39 2415329283 := more_windows b46 (minus_neighbour p47) (by decide)
  have p48 : primePair 1203437569 := verifyPair_sound (18363, 15, 7, 5) (by decide +kernel)
  have b48 : WindowCover 39 3610312707 := more_windows b47 (minus_neighbour p48) (by decide)
  have p49 : primePair 1797980161 := verifyPair_sound (27435, 15, 7, 11) (by decide +kernel)
  have b49 : WindowCover 39 5393940483 := more_windows b48 (minus_neighbour p49) (by decide)
  have p50 : primePair 2678784001 := verifyPair_sound (40875, 15, 7, 13) (by decide +kernel)
  have b50 : WindowCover 39 8036352003 := more_windows b49 (minus_neighbour p50) (by decide)
  have p51 : primePair 4007264257 := verifyPair_sound (61146, 15, 5, 5) (by decide +kernel)
  have b51 : WindowCover 39 12021792771 := more_windows b50 (minus_neighbour p51) (by decide)
  have p52 : primePair 5985140737 := verifyPair_sound (45663, 16, 5, 5) (by decide +kernel)
  have b52 : WindowCover 39 17955422211 := more_windows b51 (minus_neighbour p52) (by decide)
  have p53 : primePair 8926003201 := verifyPair_sound (68100, 16, 7, 7) (by decide +kernel)
  have b53 : WindowCover 39 26778009603 := more_windows b52 (minus_neighbour p53) (by decide)
  have p54 : primePair 13351649281 := verifyPair_sound (101865, 16, 7, 17) (by decide +kernel)
  have b54 : WindowCover 39 40054947843 := more_windows b53 (minus_neighbour p54) (by decide)
  have p55 : primePair 20010762241 := verifyPair_sound (76335, 17, 11, 17) (by decide +kernel)
  have b55 : WindowCover 39 60032286723 := more_windows b54 (minus_neighbour p55) (by decide)
  have p56 : primePair 29945757697 := verifyPair_sound (114234, 17, 5, 5) (by decide +kernel)
  have b56 : WindowCover 39 89837273091 := more_windows b55 (minus_neighbour p56) (by decide)
  have p57 : primePair 44895830017 := verifyPair_sound (171264, 17, 5, 5) (by decide +kernel)
  have b57 : WindowCover 39 134687490051 := more_windows b56 (minus_neighbour p57) (by decide)
  have p58 : primePair 67309928449 := verifyPair_sound (256767, 17, 17, 5) (by decide +kernel)
  have b58 : WindowCover 39 201929785347 := more_windows b57 (minus_neighbour p58) (by decide)
  have p59 : primePair 100933828609 := verifyPair_sound (192516, 18, 7, 5) (by decide +kernel)
  have b59 : WindowCover 39 302801485827 := more_windows b58 (minus_neighbour p59) (by decide)
  have p60 : primePair 151391305729 := verifyPair_sound (288756, 18, 7, 5) (by decide +kernel)
  have b60 : WindowCover 39 454173917187 := more_windows b59 (minus_neighbour p60) (by decide)
  have p61 : primePair 226829008897 := verifyPair_sound (432642, 18, 5, 5) (by decide +kernel)
  have b61 : WindowCover 39 680487026691 := more_windows b60 (minus_neighbour p61) (by decide)
  have p62 : primePair 339949387777 := verifyPair_sound (324201, 19, 5, 5) (by decide +kernel)
  have b62 : WindowCover 39 1019848163331 := more_windows b61 (minus_neighbour p62) (by decide)
  have p63 : primePair 508903292929 := verifyPair_sound (485328, 19, 7, 5) (by decide +kernel)
  have b63 : WindowCover 39 1526709878787 := more_windows b62 (minus_neighbour p63) (by decide)
  have p64 : primePair 762666024961 := verifyPair_sound (727335, 19, 17, 31) (by decide +kernel)
  have b64 : WindowCover 39 2287998074883 := more_windows b63 (minus_neighbour p64) (by decide)
  have p65 : primePair 1143566499841 := verifyPair_sound (545295, 20, 7, 7) (by decide +kernel)
  have b65 : WindowCover 39 3430699499523 := more_windows b64 (minus_neighbour p65) (by decide)
  have p66 : primePair 1715308855297 := verifyPair_sound (817923, 20, 5, 5) (by decide +kernel)
  have b66 : WindowCover 39 5145926565891 := more_windows b65 (minus_neighbour p66) (by decide)
  have p67 : primePair 2571632640001 := verifyPair_sound (1226250, 20, 7, 11) (by decide +kernel)
  have b67 : WindowCover 39 7714897920003 := more_windows b66 (minus_neighbour p67) (by decide)
  have p68 : primePair 3856064839681 := verifyPair_sound (1838715, 20, 7, 11) (by decide +kernel)
  have b68 : WindowCover 39 11568194519043 := more_windows b67 (minus_neighbour p68) (by decide)
  have p69 : primePair 5778513592321 := verifyPair_sound (1377705, 21, 11, 17) (by decide +kernel)
  have b69 : WindowCover 39 17335540776963 := more_windows b68 (minus_neighbour p69) (by decide)
  have p70 : primePair 8667361443841 := verifyPair_sound (2066460, 21, 17, 7) (by decide +kernel)
  have b70 : WindowCover 39 26002084331523 := more_windows b69 (minus_neighbour p70) (by decide)
  have p71 : primePair 13000601763841 := verifyPair_sound (3099585, 21, 7, 11) (by decide +kernel)
  have b71 : WindowCover 39 39001805291523 := more_windows b70 (minus_neighbour p71) (by decide)
  have p72 : primePair 19498706927617 := verifyPair_sound (2324427, 22, 5, 5) (by decide +kernel)
  have b72 : WindowCover 39 58496120782851 := more_windows b71 (minus_neighbour p72) (by decide)
  have p73 : primePair 29244826583041 := verifyPair_sound (3486255, 22, 7, 13) (by decide +kernel)
  have b73 : WindowCover 39 87734479749123 := more_windows b72 (minus_neighbour p73) (by decide)
  have p74 : primePair 43866799472641 := verifyPair_sound (5229330, 22, 7, 17) (by decide +kernel)
  have b74 : WindowCover 39 131600398417923 := more_windows b73 (minus_neighbour p74) (by decide)
  have p75 : primePair 65798865420289 := verifyPair_sound (7843836, 22, 23, 5) (by decide +kernel)
  have b75 : WindowCover 39 197396596260867 := more_windows b74 (minus_neighbour p75) (by decide)
  have p76 : primePair 98692811980801 := verifyPair_sound (5882550, 23, 7, 7) (by decide +kernel)
  have b76 : WindowCover 39 296078435942403 := more_windows b75 (minus_neighbour p76) (by decide)
  have p77 : primePair 148008012349441 := verifyPair_sound (8821965, 23, 7, 13) (by decide +kernel)
  have b77 : WindowCover 39 444024037048323 := more_windows b76 (minus_neighbour p77) (by decide)
  have p78 : primePair 221998051491841 := verifyPair_sound (13232115, 23, 19, 7) (by decide +kernel)
  have b78 : WindowCover 39 665994154475523 := more_windows b77 (minus_neighbour p78) (by decide)
  have p79 : primePair 332996699750401 := verifyPair_sound (9924075, 24, 13, 13) (by decide +kernel)
  have b79 : WindowCover 39 998990099251203 := more_windows b78 (minus_neighbour p79) (by decide)
  have p80 : primePair 499492583374849 := verifyPair_sound (14886039, 24, 23, 5) (by decide +kernel)
  have b80 : WindowCover 39 1498477750124547 := more_windows b79 (minus_neighbour p80) (by decide)
  have p81 : primePair 749227449778177 := verifyPair_sound (22328718, 24, 5, 5) (by decide +kernel)
  have b81 : WindowCover 39 2247682349334531 := more_windows b80 (minus_neighbour p81) (by decide)
  have p82 : primePair 1123823457927169 := verifyPair_sound (33492549, 24, 7, 5) (by decide +kernel)
  have b82 : WindowCover 39 3371470373781507 := more_windows b81 (minus_neighbour p82) (by decide)
  have p83 : primePair 1685725271556097 := verifyPair_sound (25119264, 25, 5, 5) (by decide +kernel)
  have b83 : WindowCover 39 5057175814668291 := more_windows b82 (minus_neighbour p83) (by decide)
  have p84 : primePair 2528587504680961 := verifyPair_sound (37678890, 25, 7, 7) (by decide +kernel)
  have b84 : WindowCover 39 7585762514042883 := more_windows b83 (minus_neighbour p84) (by decide)
  have p85 : primePair 3792854681911297 := verifyPair_sound (56517939, 25, 5, 5) (by decide +kernel)
  have b85 : WindowCover 39 11378564045733891 := more_windows b84 (minus_neighbour p85) (by decide)
  have p86 : primePair 5689140792262657 := verifyPair_sound (42387402, 26, 5, 5) (by decide +kernel)
  have b86 : WindowCover 39 17067422376787971 := more_windows b85 (minus_neighbour p86) (by decide)
  have p87 : primePair 8533550529773569 := verifyPair_sound (63579906, 26, 7, 5) (by decide +kernel)
  have b87 : WindowCover 39 25600651589320707 := more_windows b86 (minus_neighbour p87) (by decide)
  have p88 : primePair 12800325392007169 := verifyPair_sound (95369856, 26, 17, 5) (by decide +kernel)
  have b88 : WindowCover 39 38400976176021507 := more_windows b87 (minus_neighbour p88) (by decide)
  have p89 : primePair 19200418026356737 := verifyPair_sound (71527131, 27, 5, 5) (by decide +kernel)
  have b89 : WindowCover 39 57601254079070211 := more_windows b88 (minus_neighbour p89) (by decide)
  have p90 : primePair 28800277939224577 := verifyPair_sound (107289396, 27, 5, 5) (by decide +kernel)
  have b90 : WindowCover 39 86400833817673731 := more_windows b89 (minus_neighbour p90) (by decide)
  exact fun B lo hi => b90 B lo (hi.trans_le (by decide))

private lemma closed_windows {e B : ℕ} (hw : Windows e) (hlo : 2*2^e ≤ B) (hhi : B ≤ 4*2^e) :
    ∃ p : ℕ, Neighbour p ∧ 2*p < B ∧ B < 3*p := by
  obtain ⟨u,v,hu,hv,hl,hr,hov,hend⟩ := hw
  by_cases h : B < 3*u
  · exact ⟨u,minus_neighbour hu,by omega,h⟩
  · exact ⟨v,minus_neighbour hv,by omega,by omega⟩
private theorem denominator_windows (B : ℕ) (hlo : 39 ≤ B) (hhi : B ≤ 2^1026) :
    ∃ p : ℕ, Neighbour p ∧ 2*p < B ∧ B < 3*p := by
  by_cases hsmall : B < 2^56+1
  · exact early_windows B hlo hsmall
  by_cases top : B = 2^1026
  · exact closed_windows (blocks_55_1025 1024 (by decide) (by decide))
      (top ▸ (by decide : 2*2^1024 ≤ 2^1026)) (top ▸ (by decide : 2^1026 ≤ 4*2^1024))
  have hb : B ≠ 0 := by omega
  have hk : 56 ≤ B.log2 := (Nat.le_log2 hb).mpr (by omega)
  have hk' : B.log2 < 1026 := (Nat.log2_lt hb).mpr (by omega)
  let e := B.log2-1
  have he : e+1=B.log2 := by dsimp [e]; omega
  have hleft := Nat.log2_self_le hb
  have hright : B < 2^(B.log2+1) := Nat.lt_log2_self
  rw [← he,pow_succ] at hleft
  rw [← he,pow_succ,pow_succ] at hright
  apply closed_windows (blocks_55_1025 e (by dsimp [e]; omega) (by dsimp [e]; omega)) <;> omega

/-- The gap condition in the Egyptian-fraction problem fails for every such set
whose largest denominator is at most the stated power of two. -/
theorem bounded_denominators (S : Finset ℕ) (hne : S.Nonempty)
    (bounds : ∀ d ∈ S, 2 ≤ d ∧ d ≤ 2^1026) (dense : Dense S) :
    ∑ d ∈ S, 1/(d:ℝ) ≠ 1 := by
  let B := S.max' hne
  have hb : B ∈ S := max'_mem _ _
  have hmax : ∀ d ∈ S, d ≤ B := fun d hd => le_max' _ _ hd
  by_cases hs : B ≤ 38
  · exact small_denominators S hne (fun d hd => ⟨(bounds d hd).1,(hmax d hd).trans hs⟩) dense
  intro hsum
  obtain ⟨p,⟨h3,hp,hn⟩,hl,hr⟩ := denominator_windows B (by omega) (bounds B hb).2
  let A := S.min' hne
  have ha : A ∈ S := min'_mem _ _
  have hpos : ∀ d ∈ S, 0 < d := fun d hd => by have h := (bounds d hd).1; omega
  have hab := minimum_bound (A := A) (B := B) S (fun d hd => min'_le S d hd) hmax hpos hsum
  exact pair_obstruction S ha hb hmax hpos hab h3 hl hr hp hn dense hsum

private theorem dense_image {k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ) (inc : StrictMono s)
    (gaps : ∀ i : Fin (k-1), s ⟨i.val+1, by omega⟩ ≤ s ⟨i.val, by omega⟩ + 2) :
    Dense (Finset.univ.image s) := by
  intro a ha b hb x hax hxb
  by_cases hx : x ∈ Finset.univ.image s
  · exact Or.inl hx
  right
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ha
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hb
  let above := Finset.univ.filter (fun t : Fin k => x < s t)
  have nh : above.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj ▸ hxb⟩⟩
  let t := above.min' nh
  have ht : t ∈ above := Finset.min'_mem _ _
  have hxt := (Finset.mem_filter.mp ht).2
  have ht0 : 0 < t.val := by
    by_contra! h
    have hti : t ≤ i := by change t.val ≤ i.val; omega
    have hle := inc.monotone hti
    omega
  let prev : Fin k := ⟨t.val-1, by omega⟩
  have hprev : prev < t := by change t.val-1 < t.val; omega
  have hpx : s prev ≤ x := by
    by_contra! hh
    have hm : prev ∈ above := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩
    exact (not_le_of_gt hprev) (Finset.min'_le above prev hm)
  have hne : s prev ≠ x := fun h => hx (Finset.mem_image.mpr ⟨prev,Finset.mem_univ _,h⟩)
  let z : Fin (k-1) := ⟨t.val-1, by omega⟩
  have hdiff := gaps z
  have h1 : (⟨z.val+1, by omega⟩ : Fin k) = t := by apply Fin.ext; dsimp [z]; omega
  have h2 : (⟨z.val, by omega⟩ : Fin k) = prev := rfl
  rw [h1,h2] at hdiff
  exact Finset.mem_image.mpr ⟨t,Finset.mem_univ _,by omega⟩

private def lowerIndex {k : ℕ} (i : Fin (k-1)) : Fin k := ⟨i.val, by have := i.isLt; omega⟩
private def upperIndex {k : ℕ} (i : Fin (k-1)) : Fin k := ⟨i.val+1, by have := i.isLt; omega⟩
private def denominatorGap {k : ℕ} (s : Fin k → ℕ) (i : Fin (k-1)) : ℕ :=
  s (upperIndex i) - s (lowerIndex i)

/-- The maximum-gap conclusion of Erdős 287 for every number of terms,
provided all denominators lie below the proven bound. -/
theorem bounded_erdos_287 (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (inc : StrictMono s) (hfirst : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin k, 1/(s i : ℝ) = 1) (bound : ∀ i, s i ≤ 2^1026) :
    3 ≤ Finset.sup Finset.univ (fun i : Fin (k-1) => s ⟨i.val+1, by omega⟩ - s ⟨i.val, by omega⟩) := by
  by_contra! h
  change Finset.sup Finset.univ (denominatorGap s) < 3 at h
  have hg (i : Fin (k-1)) : s (upperIndex i) ≤ s (lowerIndex i) + 2 := by
    have H : denominatorGap s i < 3 := lt_of_le_of_lt
      (Finset.le_sup (f := denominatorGap s) (Finset.mem_univ i)) h
    unfold denominatorGap at H
    omega
  let R := Finset.univ.image s
  have hr : R.Nonempty := ⟨s ⟨0,by omega⟩, Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩
  have hb : ∀ d ∈ R, 2 ≤ d ∧ d ≤ 2^1026 := by
    intro d hd
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hd
    have hm := inc.monotone (show (⟨0,by omega⟩ : Fin k) ≤ i from Nat.zero_le _)
    exact ⟨by omega,bound i⟩
  apply bounded_denominators R hr hb (dense_image hk s inc hg)
  change ∑ d ∈ Finset.univ.image s, 1/(d:ℝ) = 1
  rw [Finset.sum_image (fun _ _ _ _ he => inc.injective he)]
  exact hsum

#print axioms bounded_erdos_287
/-- The gap conclusion also holds uniformly for all sets with this many terms,
without an a priori assumption on the largest denominator. -/
theorem bounded_term_count (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ) (inc : StrictMono s)
    (hfirst : 1 < s ⟨0, by omega⟩) (hsum : ∑ i : Fin k, 1/(s i : ℝ) = 1)
    (bound : 3*k ≤ 2^1026+2) :
    3 ≤ Finset.sup Finset.univ (fun i : Fin (k-1) => s ⟨i.val+1, by omega⟩ - s ⟨i.val, by omega⟩) := by
  by_contra! h
  change Finset.sup Finset.univ (denominatorGap s) < 3 at h
  let first : Fin k := ⟨0,by omega⟩
  have hmin (i : Fin k) : s first ≤ s i := inc.monotone (show first ≤ i from Nat.zero_le _)
  have hAK : s first ≤ k := by
    have H : (s first : ℝ) ≤ k := calc
      (s first : ℝ) = (s first : ℝ) * ∑ i : Fin k, 1/(s i : ℝ) := by rw [hsum,mul_one]
      _ ≤ ∑ _i : Fin k, (1:ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        have h0 : 0 < (s i : ℝ) := by
          have hp : 0 < s first := by have H := hfirst; change 1 < s first at H; omega
          exact_mod_cast hp.trans_le (hmin i)
        rw [mul_one_div, div_le_one h0]
        exact_mod_cast hmin i
      _ = k := by simp
    exact_mod_cast H
  have step (i : Fin (k-1)) : s (upperIndex i) ≤ s (lowerIndex i) + 2 := by
    have H := lt_of_le_of_lt (Finset.le_sup (f := denominatorGap s) (Finset.mem_univ i)) h
    unfold denominatorGap at H
    omega
  have point (n : ℕ) (hn : n < k) : s ⟨n,hn⟩ ≤ s first + 2*n := by
    induction n with
    | zero => simp [first]
    | succ n ih =>
      have hn' : n < k := by omega
      have hi := ih hn'
      let j : Fin (k-1) := ⟨n,by omega⟩
      have H := step j
      change s ⟨n+1,hn⟩ ≤ s ⟨n,hn'⟩ + 2 at H
      omega
  have upper (i : Fin k) : s i ≤ 2^1026 := by
    have hi := point i.val i.isLt
    change s i ≤ s first+2*i.val at hi
    have := i.isLt
    omega
  exact (not_le_of_gt h) (bounded_erdos_287 k hk s inc hfirst hsum upper)

#print axioms bounded_term_count

#print axioms bounded_denominators
#print axioms prime_variant_through_two_pow_1025
#print axioms egyptian_windows_through_1024
#print axioms fails_at_78

end Erdos287CertifiedIntervals
