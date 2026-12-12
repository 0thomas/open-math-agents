import OMAReductions.R_oeis_a154727_R1_H2_R2

-- Proof of oeis-a154727.R1.H2.R2.H1
-- Credit: @0thomas
-- A segmented bit sieve for every row through 100000000.
-- The least possible uniform bound is attained at row 93926431.


/-!
A segmented certificate for A154727. A bit at index i represents 2*(A+i)+1
in an interval starting at index A. The larger prime is shifted to its
row index only after removing all candidates at or below the smaller one.
All numerals are reduced by the kernel.
-/

namespace RowSieve

def full (w : ℕ) := (1 <<< w) - 1

def geom (d k : ℕ) := full (d * k) / full d

lemma full_bit (w i : ℕ) : (full w).testBit i = decide (i < w) := by
  simp only [full, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

lemma geom_step {d : ℕ} (hd : 0 < d) (k : ℕ) :
    geom d (k+1) = 2^d * geom d k + 1 := by
  have hp := Nat.one_lt_two_pow (n := d) (by omega)
  have he (m : ℕ) : full m = 2^m - 1 := by simp [full, Nat.shiftLeft_eq]
  have hm (r : ℕ) : full (d*(r+1)) = 2^d * full (d*r) + full d := by
    rw [he, he, he, Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2^(d*r)), Nat.mul_sub_one]
    have hl := Nat.mul_le_mul_left (2^d) (Nat.two_pow_pos (d*r))
    rw [Nat.mul_one] at hl
    omega
  have hx (r : ℕ) : full d ∣ full (d*r) := by
    induction r with
    | zero => simp [full, Nat.shiftLeft_eq]
    | succ r ih =>
      rw [hm]
      exact Nat.dvd_add (dvd_mul_of_dvd_right ih _) (Nat.dvd_refl _)
  have hpos : 0 < full d := by rw [he]; omega
  unfold geom
  rw [hm, ← Nat.div_mul_cancel (hx k), ← Nat.mul_assoc, ← Nat.succ_mul,
    Nat.mul_div_cancel _ hpos, Nat.mul_div_cancel _ hpos]

lemma geom_bit {d : ℕ} (hd : 0 < d) (k i : ℕ) :
    (geom d k).testBit i = true ↔ d ∣ i ∧ i < d*k := by
  induction k generalizing i with
  | zero => simp [geom, full, Nat.shiftLeft_eq]
  | succ k ih =>
    rw [geom_step hd, Nat.testBit_two_pow_mul_add _ (Nat.one_lt_two_pow (by omega)), Nat.mul_succ]
    split
    next hi =>
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro rfl
        exact ⟨dvd_zero _, by omega⟩
      · rintro ⟨h, _⟩
        by_contra hn
        have := Nat.le_of_dvd (by omega : 0 < i) h
        omega
    next hi =>
      rw [ih]
      constructor
      · rintro ⟨h, hlt⟩
        have he := Nat.dvd_add h (Nat.dvd_refl d)
        rw [Nat.sub_add_cancel (by omega)] at he
        exact ⟨he, by omega⟩
      · rintro ⟨h, hlt⟩
        exact ⟨Nat.dvd_sub h (Nat.dvd_refl _), by omega⟩

/-- Double a run of evenly spaced bits by appending an equally long copy.
    This keeps the division in geom short even on large windows. -/
def dupl (d k : ℕ) : ℕ → ℕ
  | 0 => geom d k
  | r+1 =>
    let t := dupl d k r
    t + (t <<< (d * (k * 2^r)))

lemma geom_add {d : ℕ} (hd : 0 < d) (m k : ℕ) :
    geom d (m+k) = geom d k + 2^(d*k) * geom d m := by
  induction k with
  | zero => simp [geom, full, Nat.shiftLeft_eq]
  | succ k ih =>
    rw [← Nat.add_assoc, geom_step hd, geom_step hd, ih, Nat.mul_succ,
        Nat.pow_add, Nat.mul_add, Nat.mul_comm (2^(d*k)) (2^d), Nat.mul_assoc (2^d) (2^(d*k))]
    omega

lemma dupl_eq {d : ℕ} (hd : 0 < d) (k r : ℕ) :
    dupl d k r = geom d (k * 2^r) := by
  induction r with
  | zero => simp [dupl]
  | succ r ih =>
    rw [dupl, Nat.pow_succ, ← Nat.mul_assoc k (2^r) 2, Nat.mul_two, geom_add hd, ih,
        Nat.shiftLeft_eq, Nat.mul_comm (geom _ _)]

/-- Strike odd multiples of d = 2j+3. At origin zero skip d itself.
    Later windows can conservatively strike d too. -/
def mark (A W j : ℕ) :=
  let d := 2*j+3
  let g := dupl d (W/d/8+2) 3
  if A = 0 then g <<< (3*j+4) else g >>> ((A+j+2)%d)

lemma cover_mark {A W j i : ℕ} (hw : i < W) (hp : (2*j+3).Prime)
    (hd : 2*j+3 ∣ 2*(A+i)+1) (hlt : 2*j+3 < 2*(A+i)+1) :
    (mark A W j).testBit i = true := by
  have hx : 2*j+3 ∣ A+i+j+2 := by
    have h := Nat.dvd_add hd (Nat.dvd_refl (2*j+3))
    rw [show 2*(A+i)+1+(2*j+3) = 2*(A+i+j+2) by omega] at h
    exact (hp.dvd_mul.mp h).resolve_left (fun h => by
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega)
  have hdpos : 0 < 2*j+3 := by omega
  have hlim : W+(2*j+3) < (2*j+3)*((W/(2*j+3)/8+2)*2^3) := by
    refine lt_of_lt_of_le (b := (2*j+3)*(W/(2*j+3)+2)) ?_
      (Nat.mul_le_mul_left _ (by omega))
    have h := Nat.mod_add_div W (2*j+3)
    have h' := Nat.mod_lt W hdpos
    rw [Nat.mul_add, Nat.mul_comm (2*j+3) 2]
    omega
  simp only [mark, dupl_eq hdpos]
  split
  next hA =>
    have hlow : 3*j+4 ≤ i := by
      have he := Nat.dvd_sub hx (Nat.dvd_refl (2*j+3))
      have := Nat.le_of_dvd (by omega : 0 < A+i+j+2-(2*j+3)) he
      omega
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, geom_bit hdpos]
    have hh := Nat.dvd_sub hx (Nat.dvd_add (Nat.dvd_refl (2*j+3)) (Nat.dvd_refl (2*j+3)))
    rw [show A+i+j+2-(2*j+3+(2*j+3)) = i-(3*j+4) by omega] at hh
    exact ⟨hlow, hh, by omega⟩
  next hA =>
    rw [Nat.testBit_shiftRight, geom_bit hdpos]
    refine ⟨?_, by have := Nat.mod_lt (A+j+2) hdpos; omega⟩
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod, show A+j+2+i = A+i+j+2 by omega]
    exact Nat.mod_eq_zero_of_dvd hx

lemma mark_composite {W j i : ℕ} (h : (mark 0 W j).testBit i = true) :
    ¬ (2*i+1).Prime := by
  simp only [mark, dupl_eq (show 0 < 2*j+3 by omega), if_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    geom_bit (show 0 < 2*j+3 by omega)] at h
  have hdiv := Nat.dvd_add (Nat.dvd_add h.2.1 h.2.1)
    (Nat.dvd_add (Nat.dvd_refl (2*j+3)) (Nat.dvd_add (Nat.dvd_refl _) (Nat.dvd_refl _)))
  rw [show i-(3*j+4)+(i-(3*j+4))+(2*j+3+(2*j+3+(2*j+3))) = 2*i+1 by omega] at hdiv
  exact Nat.not_prime_of_dvd_of_lt hdiv (by omega) (by omega)

/-- B tells which odd divisors to consider. We only need all prime ones. -/
def struck (A W B : ℕ) : ℕ → ℕ
  | 0 => if A = 0 then 1 else 0
  | j+1 => if B.testBit (j+1) then struck A W B j ||| mark A W j else struck A W B j

def sieve (A W B K : ℕ) :=
  full W ^^^ (full W &&& struck A W B K)

lemma sieve_bit {A W B K i : ℕ} : (sieve A W B K).testBit i = true ↔
    i < W ∧ (struck A W B K).testBit i = false := by
  rw [sieve, Nat.testBit_xor, Nat.testBit_and, full_bit]
  by_cases h : i < W <;> cases (struck A W B K).testBit i <;> simp [h]

lemma includes_prime {W B K i : ℕ} (hi : i < W) (hp : (2*i+1).Prime) :
    (sieve 0 W B K).testBit i = true := by
  refine sieve_bit.mpr ⟨hi, ?_⟩
  induction K with
  | zero =>
    have hn : i ≠ 0 := by have := hp.two_le; omega
    simpa [struck] using mt Nat.testBit_one_eq_true_iff_self_eq_zero.mp hn
  | succ j ih =>
    rw [struck]
    split
    · have h : (mark 0 W j).testBit i ≠ true := fun h => mark_composite h hp
      simp [Nat.testBit_or, ih, h]
    · exact ih

lemma struck_already {A W B K j i : ℕ} (hj : j < K)
    (hb : B.testBit (j+1) = true) (hm : (mark A W j).testBit i = true) :
    (struck A W B K).testBit i = true := by
  induction K with
  | zero => omega
  | succ k ih =>
    rw [struck]
    by_cases h : j = k
    · subst k
      rw [if_pos hb, Nat.testBit_or, hm, Bool.or_true]
    · have hprev := ih (by omega)
      split
      · rw [Nat.testBit_or, hprev, Bool.true_or]
      · exact hprev

lemma strike_one {W B K : ℕ} : (struck 0 W B K).testBit 0 = true := by
  induction K with
  | zero => simp [struck]
  | succ k ih =>
    rw [struck]
    split
    · rw [Nat.testBit_or, ih, Bool.true_or]
    · exact ih

lemma sieve_sound {A W B K i : ℕ} (hlim : 2*(A+W) ≤ (2*K+3)^2)
    (hB : ∀ j < K, (2*j+3).Prime → B.testBit (j+1) = true)
    (h : (sieve A W B K).testBit i = true) : (2*(A+i)+1).Prime := by
  obtain ⟨hi, he⟩ := sieve_bit.mp h
  have hn : 2 ≤ 2*(A+i)+1 := by
    by_contra ht
    have ha : A = 0 := by omega
    have hv : i = 0 := by omega
    rw [ha, hv, strike_one] at he
    contradiction
  by_contra hnp
  let d := (2*(A+i)+1).minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have heq : d ∣ 2*(A+i)+1 := Nat.minFac_dvd _
  have hsq : d^2 ≤ 2*(A+i)+1 := Nat.minFac_sq_le_self (by omega) hnp
  have hlt : d < 2*(A+i)+1 := by
    have h2 := Nat.mul_le_mul_right d hd.two_le
    rw [Nat.pow_two] at hsq
    omega
  have hbound : d < 2*K+3 := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 2
    omega
  have ho : d%2 = 1 := hd.eq_two_or_odd.resolve_left (by rintro h'; rw [h'] at heq; omega)
  have h2 := hd.two_le
  obtain ⟨j, hj⟩ : ∃ j, d = 2*j+3 := ⟨(d-3)/2, by omega⟩
  rw [hj] at hd heq hlt
  have hjk : j < K := by omega
  have hh := struck_already hjk (hB j hjk hd) (cover_mark hi hd heq hlt)
  rw [hh] at he
  contradiction

/-- A small initial sieve, used both to select divisors and to select
    the smaller prime. -/
def small := sieve 0 7100 (full 101) 100

lemma small_sound {i : ℕ} (hi : small.testBit i = true) : (2*i+1).Prime := by
  have hb (j : ℕ) (hj : j < 100) (_ : (2*j+3).Prime) :
      (full 101).testBit (j+1) = true := by
    rw [full_bit, decide_eq_true_eq]
    omega
  have h := sieve_sound (A := 0) (W := 7100) (by decide) hb hi
  rwa [Nat.zero_add] at h

lemma large_sound {A W K i : ℕ} (hk : K < 7100)
    (hl : 2*(A+W) ≤ (2*K+3)^2) (hi : (sieve A W small K).testBit i = true) :
    (2*(A+i)+1).Prime := by
  refine sieve_sound hl ?_ hi
  intro j hj hp
  exact includes_prime (by omega) (by rw [show 2*(j+1)+1 = 2*j+3 by omega]; exact hp)

/-- The row index relative to A is i+j+1 for primes 2*(A+i)+1 and 2*j+1.
    First discard all i for which A+i ≤ j. -/
def shifted (A P j : ℕ) :=
  let t := j+1-A
  (P >>> t) <<< (t+j+1)

def rowBits (A P : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => rowBits A P k ||| (if small.testBit (k+1) then shifted A P (k+1) else 0)

def Row (n L : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p+q = 2*n ∧ p ≤ 2*L+1

lemma bits_sound {A P L r : ℕ}
    (hp : ∀ i, P.testBit i = true → (2*(A+i)+1).Prime)
    (hr : (rowBits A P L).testBit r = true) :
    Row (A+r) L := by
  induction L with
  | zero => simp [rowBits] at hr
  | succ k ih =>
    rw [rowBits, Nat.testBit_or, Bool.or_eq_true] at hr
    rcases hr with h | h
    · obtain ⟨p, q, h1, h2, h3, h4, h5, h6⟩ := ih h
      exact ⟨p, q, h1, h2, h3, h4, h5, by omega⟩
    · split at h
      next hsmall =>
        simp only [shifted, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
          Bool.and_eq_true, decide_eq_true_eq] at h
        have hq := hp _ h.2
        exact ⟨_, _, small_sound hsmall, hq, by omega, by omega, by omega, by omega⟩
      next => simp at h

/-- Kernel-evaluated test for the interval [first, first+w). -/
def check (first w K L : ℕ) : Bool :=
  let A := first-(L+1)
  let W := first+w-A
  let P := sieve A W small K
  (rowBits A P L >>> (first-A)) &&& full w == full w

lemma check_sound {first w K L : ℕ} (hk : K < 7100)
    (hl : 2*(first+w) ≤ (2*K+3)^2) (h : check first w K L = true)
    (n : ℕ) (hlo : first ≤ n) (hhi : n < first+w) : Row n L := by
  let A := first-(L+1)
  let W := first+w-A
  let P := sieve A W small K
  have hi : n-first < w := by omega
  have he : (rowBits A P L >>> (first-A)) &&& full w = full w := beq_iff_eq.mp h
  have hu := congrArg (fun x => Nat.testBit x (n-first)) he
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, full_bit, decide_eq_true hi,
    Bool.and_true] at hu
  have hh : 2*(A+W) ≤ (2*K+3)^2 := by dsimp [A, W]; omega
  have hx := bits_sound (fun _ hb => large_sound hk hh hb) hu
  rwa [show A+(first-A+(n-first)) = n by dsimp [A]; omega] at hx

end RowSieve

/-!
Verification of all the blocks in the specified range. The only witnesses
in the source are the sizes of the sieve and the upper bound on the smaller
prime. The kernel checks the arithmetic, including primality, for every row.
-/

namespace RowSieve

def Covered (a b : ℕ) : Prop := ∀ n : ℕ, a ≤ n → n < b → Row n 660

lemma paste {a b c : ℕ} (u : Covered a b) (v : Covered b c) : Covered a c := by
  intro n ha hc
  by_cases hb : n < b
  · exact u n ha hb
  · exact v n (by omega) hc

lemma block {a w K : ℕ} (hk : K < 7100) (hl : 2*(a+w) ≤ (2*K+3)^2)
    (hx : check a w K 660 = true) : Covered a (a+w) := check_sound hk hl hx

end RowSieve

namespace RowSieve

-- Check the intervals in sequence in a single proof, so that each call to the
-- kernel can discard its large intermediate masks before the next interval.
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
theorem bounded : Covered 4 100000001 := by
  have rows000 : Covered 4 800001 :=
    block (a := 4) (w := 799997) (K := 632) (by decide) (by decide) (by decide +kernel)
  have rows001 : Covered 800001 1600001 :=
    block (a := 800001) (w := 800000) (K := 894) (by decide) (by decide) (by decide +kernel)
  have rows002 : Covered 1600001 2400001 :=
    block (a := 1600001) (w := 800000) (K := 1095) (by decide) (by decide) (by decide +kernel)
  have rows003 : Covered 2400001 3200001 :=
    block (a := 2400001) (w := 800000) (K := 1264) (by decide) (by decide) (by decide +kernel)
  have rows004 : Covered 3200001 4000001 :=
    block (a := 3200001) (w := 800000) (K := 1414) (by decide) (by decide) (by decide +kernel)
  have rows005 : Covered 4000001 4800001 :=
    block (a := 4000001) (w := 800000) (K := 1549) (by decide) (by decide) (by decide +kernel)
  have rows006 : Covered 4800001 5600001 :=
    block (a := 4800001) (w := 800000) (K := 1673) (by decide) (by decide) (by decide +kernel)
  have rows007 : Covered 5600001 6400001 :=
    block (a := 5600001) (w := 800000) (K := 1788) (by decide) (by decide) (by decide +kernel)
  have rows008 : Covered 6400001 7200001 :=
    block (a := 6400001) (w := 800000) (K := 1897) (by decide) (by decide) (by decide +kernel)
  have rows009 : Covered 7200001 8000001 :=
    block (a := 7200001) (w := 800000) (K := 2000) (by decide) (by decide) (by decide +kernel)
  have rows010 : Covered 8000001 8800001 :=
    block (a := 8000001) (w := 800000) (K := 2097) (by decide) (by decide) (by decide +kernel)
  have rows011 : Covered 8800001 9600001 :=
    block (a := 8800001) (w := 800000) (K := 2190) (by decide) (by decide) (by decide +kernel)
  have rows012 : Covered 9600001 10400001 :=
    block (a := 9600001) (w := 800000) (K := 2280) (by decide) (by decide) (by decide +kernel)
  have rows013 : Covered 10400001 11200001 :=
    block (a := 10400001) (w := 800000) (K := 2366) (by decide) (by decide) (by decide +kernel)
  have rows014 : Covered 11200001 12000001 :=
    block (a := 11200001) (w := 800000) (K := 2449) (by decide) (by decide) (by decide +kernel)
  have rows015 : Covered 12000001 12800001 :=
    block (a := 12000001) (w := 800000) (K := 2529) (by decide) (by decide) (by decide +kernel)
  have rows016 : Covered 12800001 13600001 :=
    block (a := 12800001) (w := 800000) (K := 2607) (by decide) (by decide) (by decide +kernel)
  have rows017 : Covered 13600001 14400001 :=
    block (a := 13600001) (w := 800000) (K := 2683) (by decide) (by decide) (by decide +kernel)
  have rows018 : Covered 14400001 15200001 :=
    block (a := 14400001) (w := 800000) (K := 2756) (by decide) (by decide) (by decide +kernel)
  have rows019 : Covered 15200001 16000001 :=
    block (a := 15200001) (w := 800000) (K := 2828) (by decide) (by decide) (by decide +kernel)
  have rows020 : Covered 16000001 16800001 :=
    block (a := 16000001) (w := 800000) (K := 2898) (by decide) (by decide) (by decide +kernel)
  have rows021 : Covered 16800001 17600001 :=
    block (a := 16800001) (w := 800000) (K := 2966) (by decide) (by decide) (by decide +kernel)
  have rows022 : Covered 17600001 18400001 :=
    block (a := 17600001) (w := 800000) (K := 3033) (by decide) (by decide) (by decide +kernel)
  have rows023 : Covered 18400001 19200001 :=
    block (a := 18400001) (w := 800000) (K := 3098) (by decide) (by decide) (by decide +kernel)
  have rows024 : Covered 19200001 20000001 :=
    block (a := 19200001) (w := 800000) (K := 3162) (by decide) (by decide) (by decide +kernel)
  have rows025 : Covered 20000001 20800001 :=
    block (a := 20000001) (w := 800000) (K := 3224) (by decide) (by decide) (by decide +kernel)
  have rows026 : Covered 20800001 21600001 :=
    block (a := 20800001) (w := 800000) (K := 3286) (by decide) (by decide) (by decide +kernel)
  have rows027 : Covered 21600001 22400001 :=
    block (a := 21600001) (w := 800000) (K := 3346) (by decide) (by decide) (by decide +kernel)
  have rows028 : Covered 22400001 23200001 :=
    block (a := 22400001) (w := 800000) (K := 3405) (by decide) (by decide) (by decide +kernel)
  have rows029 : Covered 23200001 24000001 :=
    block (a := 23200001) (w := 800000) (K := 3464) (by decide) (by decide) (by decide +kernel)
  have rows030 : Covered 24000001 24800001 :=
    block (a := 24000001) (w := 800000) (K := 3521) (by decide) (by decide) (by decide +kernel)
  have rows031 : Covered 24800001 25600001 :=
    block (a := 24800001) (w := 800000) (K := 3577) (by decide) (by decide) (by decide +kernel)
  have rows032 : Covered 25600001 26400001 :=
    block (a := 25600001) (w := 800000) (K := 3633) (by decide) (by decide) (by decide +kernel)
  have rows033 : Covered 26400001 27200001 :=
    block (a := 26400001) (w := 800000) (K := 3687) (by decide) (by decide) (by decide +kernel)
  have rows034 : Covered 27200001 28000001 :=
    block (a := 27200001) (w := 800000) (K := 3741) (by decide) (by decide) (by decide +kernel)
  have rows035 : Covered 28000001 28800001 :=
    block (a := 28000001) (w := 800000) (K := 3794) (by decide) (by decide) (by decide +kernel)
  have rows036 : Covered 28800001 29600001 :=
    block (a := 28800001) (w := 800000) (K := 3847) (by decide) (by decide) (by decide +kernel)
  have rows037 : Covered 29600001 30400001 :=
    block (a := 29600001) (w := 800000) (K := 3898) (by decide) (by decide) (by decide +kernel)
  have rows038 : Covered 30400001 31200001 :=
    block (a := 30400001) (w := 800000) (K := 3949) (by decide) (by decide) (by decide +kernel)
  have rows039 : Covered 31200001 32000001 :=
    block (a := 31200001) (w := 800000) (K := 4000) (by decide) (by decide) (by decide +kernel)
  have rows040 : Covered 32000001 32800001 :=
    block (a := 32000001) (w := 800000) (K := 4049) (by decide) (by decide) (by decide +kernel)
  have rows041 : Covered 32800001 33600001 :=
    block (a := 32800001) (w := 800000) (K := 4098) (by decide) (by decide) (by decide +kernel)
  have rows042 : Covered 33600001 34400001 :=
    block (a := 33600001) (w := 800000) (K := 4147) (by decide) (by decide) (by decide +kernel)
  have rows043 : Covered 34400001 35200001 :=
    block (a := 34400001) (w := 800000) (K := 4195) (by decide) (by decide) (by decide +kernel)
  have rows044 : Covered 35200001 36000001 :=
    block (a := 35200001) (w := 800000) (K := 4242) (by decide) (by decide) (by decide +kernel)
  have rows045 : Covered 36000001 36800001 :=
    block (a := 36000001) (w := 800000) (K := 4289) (by decide) (by decide) (by decide +kernel)
  have rows046 : Covered 36800001 37600001 :=
    block (a := 36800001) (w := 800000) (K := 4335) (by decide) (by decide) (by decide +kernel)
  have rows047 : Covered 37600001 38400001 :=
    block (a := 37600001) (w := 800000) (K := 4381) (by decide) (by decide) (by decide +kernel)
  have rows048 : Covered 38400001 39200001 :=
    block (a := 38400001) (w := 800000) (K := 4427) (by decide) (by decide) (by decide +kernel)
  have rows049 : Covered 39200001 40000001 :=
    block (a := 39200001) (w := 800000) (K := 4472) (by decide) (by decide) (by decide +kernel)
  have rows050 : Covered 40000001 40800001 :=
    block (a := 40000001) (w := 800000) (K := 4516) (by decide) (by decide) (by decide +kernel)
  have rows051 : Covered 40800001 41600001 :=
    block (a := 40800001) (w := 800000) (K := 4560) (by decide) (by decide) (by decide +kernel)
  have rows052 : Covered 41600001 42400001 :=
    block (a := 41600001) (w := 800000) (K := 4604) (by decide) (by decide) (by decide +kernel)
  have rows053 : Covered 42400001 43200001 :=
    block (a := 42400001) (w := 800000) (K := 4647) (by decide) (by decide) (by decide +kernel)
  have rows054 : Covered 43200001 44000001 :=
    block (a := 43200001) (w := 800000) (K := 4690) (by decide) (by decide) (by decide +kernel)
  have rows055 : Covered 44000001 44800001 :=
    block (a := 44000001) (w := 800000) (K := 4732) (by decide) (by decide) (by decide +kernel)
  have rows056 : Covered 44800001 45600001 :=
    block (a := 44800001) (w := 800000) (K := 4774) (by decide) (by decide) (by decide +kernel)
  have rows057 : Covered 45600001 46400001 :=
    block (a := 45600001) (w := 800000) (K := 4816) (by decide) (by decide) (by decide +kernel)
  have rows058 : Covered 46400001 47200001 :=
    block (a := 46400001) (w := 800000) (K := 4857) (by decide) (by decide) (by decide +kernel)
  have rows059 : Covered 47200001 48000001 :=
    block (a := 47200001) (w := 800000) (K := 4898) (by decide) (by decide) (by decide +kernel)
  have rows060 : Covered 48000001 48800001 :=
    block (a := 48000001) (w := 800000) (K := 4939) (by decide) (by decide) (by decide +kernel)
  have rows061 : Covered 48800001 49600001 :=
    block (a := 48800001) (w := 800000) (K := 4979) (by decide) (by decide) (by decide +kernel)
  have rows062 : Covered 49600001 50400001 :=
    block (a := 49600001) (w := 800000) (K := 5019) (by decide) (by decide) (by decide +kernel)
  have rows063 : Covered 50400001 51200001 :=
    block (a := 50400001) (w := 800000) (K := 5059) (by decide) (by decide) (by decide +kernel)
  have rows064 : Covered 51200001 52000001 :=
    block (a := 51200001) (w := 800000) (K := 5099) (by decide) (by decide) (by decide +kernel)
  have rows065 : Covered 52000001 52800001 :=
    block (a := 52000001) (w := 800000) (K := 5138) (by decide) (by decide) (by decide +kernel)
  have rows066 : Covered 52800001 53600001 :=
    block (a := 52800001) (w := 800000) (K := 5176) (by decide) (by decide) (by decide +kernel)
  have rows067 : Covered 53600001 54400001 :=
    block (a := 53600001) (w := 800000) (K := 5215) (by decide) (by decide) (by decide +kernel)
  have rows068 : Covered 54400001 55200001 :=
    block (a := 54400001) (w := 800000) (K := 5253) (by decide) (by decide) (by decide +kernel)
  have rows069 : Covered 55200001 56000001 :=
    block (a := 55200001) (w := 800000) (K := 5291) (by decide) (by decide) (by decide +kernel)
  have rows070 : Covered 56000001 56800001 :=
    block (a := 56000001) (w := 800000) (K := 5329) (by decide) (by decide) (by decide +kernel)
  have rows071 : Covered 56800001 57600001 :=
    block (a := 56800001) (w := 800000) (K := 5366) (by decide) (by decide) (by decide +kernel)
  have rows072 : Covered 57600001 58400001 :=
    block (a := 57600001) (w := 800000) (K := 5403) (by decide) (by decide) (by decide +kernel)
  have rows073 : Covered 58400001 59200001 :=
    block (a := 58400001) (w := 800000) (K := 5440) (by decide) (by decide) (by decide +kernel)
  have rows074 : Covered 59200001 60000001 :=
    block (a := 59200001) (w := 800000) (K := 5477) (by decide) (by decide) (by decide +kernel)
  have rows075 : Covered 60000001 60800001 :=
    block (a := 60000001) (w := 800000) (K := 5513) (by decide) (by decide) (by decide +kernel)
  have rows076 : Covered 60800001 61600001 :=
    block (a := 60800001) (w := 800000) (K := 5549) (by decide) (by decide) (by decide +kernel)
  have rows077 : Covered 61600001 62400001 :=
    block (a := 61600001) (w := 800000) (K := 5585) (by decide) (by decide) (by decide +kernel)
  have rows078 : Covered 62400001 63200001 :=
    block (a := 62400001) (w := 800000) (K := 5621) (by decide) (by decide) (by decide +kernel)
  have rows079 : Covered 63200001 64000001 :=
    block (a := 63200001) (w := 800000) (K := 5656) (by decide) (by decide) (by decide +kernel)
  have rows080 : Covered 64000001 64800001 :=
    block (a := 64000001) (w := 800000) (K := 5692) (by decide) (by decide) (by decide +kernel)
  have rows081 : Covered 64800001 65600001 :=
    block (a := 64800001) (w := 800000) (K := 5727) (by decide) (by decide) (by decide +kernel)
  have rows082 : Covered 65600001 66400001 :=
    block (a := 65600001) (w := 800000) (K := 5761) (by decide) (by decide) (by decide +kernel)
  have rows083 : Covered 66400001 67200001 :=
    block (a := 66400001) (w := 800000) (K := 5796) (by decide) (by decide) (by decide +kernel)
  have rows084 : Covered 67200001 68000001 :=
    block (a := 67200001) (w := 800000) (K := 5830) (by decide) (by decide) (by decide +kernel)
  have rows085 : Covered 68000001 68800001 :=
    block (a := 68000001) (w := 800000) (K := 5865) (by decide) (by decide) (by decide +kernel)
  have rows086 : Covered 68800001 69600001 :=
    block (a := 68800001) (w := 800000) (K := 5899) (by decide) (by decide) (by decide +kernel)
  have rows087 : Covered 69600001 70400001 :=
    block (a := 69600001) (w := 800000) (K := 5932) (by decide) (by decide) (by decide +kernel)
  have rows088 : Covered 70400001 71200001 :=
    block (a := 70400001) (w := 800000) (K := 5966) (by decide) (by decide) (by decide +kernel)
  have rows089 : Covered 71200001 72000001 :=
    block (a := 71200001) (w := 800000) (K := 6000) (by decide) (by decide) (by decide +kernel)
  have rows090 : Covered 72000001 72800001 :=
    block (a := 72000001) (w := 800000) (K := 6033) (by decide) (by decide) (by decide +kernel)
  have rows091 : Covered 72800001 73600001 :=
    block (a := 72800001) (w := 800000) (K := 6066) (by decide) (by decide) (by decide +kernel)
  have rows092 : Covered 73600001 74400001 :=
    block (a := 73600001) (w := 800000) (K := 6099) (by decide) (by decide) (by decide +kernel)
  have rows093 : Covered 74400001 75200001 :=
    block (a := 74400001) (w := 800000) (K := 6131) (by decide) (by decide) (by decide +kernel)
  have rows094 : Covered 75200001 76000001 :=
    block (a := 75200001) (w := 800000) (K := 6164) (by decide) (by decide) (by decide +kernel)
  have rows095 : Covered 76000001 76800001 :=
    block (a := 76000001) (w := 800000) (K := 6196) (by decide) (by decide) (by decide +kernel)
  have rows096 : Covered 76800001 77600001 :=
    block (a := 76800001) (w := 800000) (K := 6228) (by decide) (by decide) (by decide +kernel)
  have rows097 : Covered 77600001 78400001 :=
    block (a := 77600001) (w := 800000) (K := 6260) (by decide) (by decide) (by decide +kernel)
  have rows098 : Covered 78400001 79200001 :=
    block (a := 78400001) (w := 800000) (K := 6292) (by decide) (by decide) (by decide +kernel)
  have rows099 : Covered 79200001 80000001 :=
    block (a := 79200001) (w := 800000) (K := 6324) (by decide) (by decide) (by decide +kernel)
  have rows100 : Covered 80000001 80800001 :=
    block (a := 80000001) (w := 800000) (K := 6356) (by decide) (by decide) (by decide +kernel)
  have rows101 : Covered 80800001 81600001 :=
    block (a := 80800001) (w := 800000) (K := 6387) (by decide) (by decide) (by decide +kernel)
  have rows102 : Covered 81600001 82400001 :=
    block (a := 81600001) (w := 800000) (K := 6418) (by decide) (by decide) (by decide +kernel)
  have rows103 : Covered 82400001 83200001 :=
    block (a := 82400001) (w := 800000) (K := 6449) (by decide) (by decide) (by decide +kernel)
  have rows104 : Covered 83200001 84000001 :=
    block (a := 83200001) (w := 800000) (K := 6480) (by decide) (by decide) (by decide +kernel)
  have rows105 : Covered 84000001 84800001 :=
    block (a := 84000001) (w := 800000) (K := 6511) (by decide) (by decide) (by decide +kernel)
  have rows106 : Covered 84800001 85600001 :=
    block (a := 84800001) (w := 800000) (K := 6542) (by decide) (by decide) (by decide +kernel)
  have rows107 : Covered 85600001 86400001 :=
    block (a := 85600001) (w := 800000) (K := 6572) (by decide) (by decide) (by decide +kernel)
  have rows108 : Covered 86400001 87200001 :=
    block (a := 86400001) (w := 800000) (K := 6603) (by decide) (by decide) (by decide +kernel)
  have rows109 : Covered 87200001 88000001 :=
    block (a := 87200001) (w := 800000) (K := 6633) (by decide) (by decide) (by decide +kernel)
  have rows110 : Covered 88000001 88800001 :=
    block (a := 88000001) (w := 800000) (K := 6663) (by decide) (by decide) (by decide +kernel)
  have rows111 : Covered 88800001 89600001 :=
    block (a := 88800001) (w := 800000) (K := 6693) (by decide) (by decide) (by decide +kernel)
  have rows112 : Covered 89600001 90400001 :=
    block (a := 89600001) (w := 800000) (K := 6723) (by decide) (by decide) (by decide +kernel)
  have rows113 : Covered 90400001 91200001 :=
    block (a := 90400001) (w := 800000) (K := 6752) (by decide) (by decide) (by decide +kernel)
  have rows114 : Covered 91200001 92000001 :=
    block (a := 91200001) (w := 800000) (K := 6782) (by decide) (by decide) (by decide +kernel)
  have rows115 : Covered 92000001 92800001 :=
    block (a := 92000001) (w := 800000) (K := 6811) (by decide) (by decide) (by decide +kernel)
  have rows116 : Covered 92800001 93600001 :=
    block (a := 92800001) (w := 800000) (K := 6841) (by decide) (by decide) (by decide +kernel)
  have rows117 : Covered 93600001 94400001 :=
    block (a := 93600001) (w := 800000) (K := 6870) (by decide) (by decide) (by decide +kernel)
  have rows118 : Covered 94400001 95200001 :=
    block (a := 94400001) (w := 800000) (K := 6899) (by decide) (by decide) (by decide +kernel)
  have rows119 : Covered 95200001 96000001 :=
    block (a := 95200001) (w := 800000) (K := 6928) (by decide) (by decide) (by decide +kernel)
  have rows120 : Covered 96000001 96800001 :=
    block (a := 96000001) (w := 800000) (K := 6957) (by decide) (by decide) (by decide +kernel)
  have rows121 : Covered 96800001 97600001 :=
    block (a := 96800001) (w := 800000) (K := 6985) (by decide) (by decide) (by decide +kernel)
  have rows122 : Covered 97600001 98400001 :=
    block (a := 97600001) (w := 800000) (K := 7014) (by decide) (by decide) (by decide +kernel)
  have rows123 : Covered 98400001 99200001 :=
    block (a := 98400001) (w := 800000) (K := 7042) (by decide) (by decide) (by decide +kernel)
  have rows124 : Covered 99200001 100000001 :=
    block (a := 99200001) (w := 800000) (K := 7071) (by decide) (by decide) (by decide +kernel)
  exact (paste (paste (paste (paste (paste (paste rows000 (paste rows001 rows002)) (paste (paste rows003 rows004) (paste rows005 rows006))) (paste (paste (paste rows007 rows008) (paste rows009 rows010)) (paste (paste rows011 rows012) (paste rows013 rows014)))) (paste (paste (paste (paste rows015 rows016) (paste rows017 rows018)) (paste (paste rows019 rows020) (paste rows021 rows022))) (paste (paste (paste rows023 rows024) (paste rows025 rows026)) (paste (paste rows027 rows028) (paste rows029 rows030))))) (paste (paste (paste (paste rows031 (paste rows032 rows033)) (paste (paste rows034 rows035) (paste rows036 rows037))) (paste (paste (paste rows038 rows039) (paste rows040 rows041)) (paste (paste rows042 rows043) (paste rows044 rows045)))) (paste (paste (paste (paste rows046 rows047) (paste rows048 rows049)) (paste (paste rows050 rows051) (paste rows052 rows053))) (paste (paste (paste rows054 rows055) (paste rows056 rows057)) (paste (paste rows058 rows059) (paste rows060 rows061)))))) (paste (paste (paste (paste (paste rows062 (paste rows063 rows064)) (paste (paste rows065 rows066) (paste rows067 rows068))) (paste (paste (paste rows069 rows070) (paste rows071 rows072)) (paste (paste rows073 rows074) (paste rows075 rows076)))) (paste (paste (paste (paste rows077 rows078) (paste rows079 rows080)) (paste (paste rows081 rows082) (paste rows083 rows084))) (paste (paste (paste rows085 rows086) (paste rows087 rows088)) (paste (paste rows089 rows090) (paste rows091 rows092))))) (paste (paste (paste (paste (paste rows093 rows094) (paste rows095 rows096)) (paste (paste rows097 rows098) (paste rows099 rows100))) (paste (paste (paste rows101 rows102) (paste rows103 rows104)) (paste (paste rows105 rows106) (paste rows107 rows108)))) (paste (paste (paste (paste rows109 rows110) (paste rows111 rows112)) (paste (paste rows113 rows114) (paste rows115 rows116))) (paste (paste (paste rows117 rows118) (paste rows119 rows120)) (paste (paste rows121 rows122) (paste rows123 rows124)))))))

end RowSieve

/-!
Sharpness certificate. For every p from 2 to 1320, one 14-bit field gives
a proper factor of either p or 187852862-p. No assumption about how these
factors were found enters the proof.
-/

namespace RowSieve

def factorCheck (m d : ℕ) : Bool := decide (2 ≤ d ∧ d < m ∧ m % d = 0)

def excluded (N pack : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let d := (pack >>> (14*k)) &&& 16383
    let p := k+2
    if factorCheck p d || factorCheck (N-p) d then excluded N pack k else 0

lemma factorCheck_sound {m d : ℕ} (h : factorCheck m d = true) : ¬m.Prime := by
  obtain ⟨hl, hu, he⟩ := of_decide_eq_true h
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_iff_mod_eq_zero.mpr he) hl hu

lemma excluded_sound {N pack k : ℕ} (he : excluded N pack k = 1)
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hs : p+q=N) : k+1 < p := by
  induction k with
  | zero => have := hp.two_le; omega
  | succ k ih =>
    simp only [excluded] at he
    split at he
    next hc =>
      have hl := ih he
      by_contra ht
      have ep : p = k+2 := by omega
      have eq : q = N-(k+2) := by omega
      rcases (Bool.or_eq_true _ _).mp hc with h | h
      · exact factorCheck_sound h (ep ▸ hp)
      · exact factorCheck_sound h (eq ▸ hq)
    next => contradiction

def packedFactors : ℕ := 0x2000c002000c00200140020034002000c002001c002000c002000c002001c002000c002000c00200140020014002000c0021ab4002000c002000c0020014002000c002000c0020b8c002000c002000c002004c002007c002000c002001c0020014002000c0020034002000c002000c0020014002001c002000c002004c0020074002000c002002c0020044002000c00200140020014002000c002002c002000c002000c0020014002000c002000c002005c002000c002000c0020044002001c002000c00200440020014002000c002007c002002c002000c0020014002000c002000c0020074002000c002000c002001c002000c002000c002002c0020014002000c0024cdc002001c002000c0020014002000c002000c002004c0020034002000c00200a4002000c002000c002007c0020014002000c002001c0020044002000c0020014002002c002000c0020fd4002001c002000c0025f24002004c002000c00200140020014002000c002002c002000c002000c0020014002000c002000c002001c002000c002000c002001c002000c002000c00200140020014002000c002005c0020034002000c00200140020074002000c002196c002002c002000c00201b4002000c002000c002001c0020014002000c002001c002000c002000c0020014002001c002000c002034c0020044002000c002002c002000c002000c00200340020014002000c002004c002000c002000c0020014002000c002000c002001c002004c002000c0020044002001c002000c00200140020014002000c002011c002005c002000c0020014002000c002000c002002c002000c002000c002001c002000c002000c00200140020014002000c002007c002001c002000c0020014002000c002000c0020034002000c002000c002005c002000c002000c00200140020014002000c002001c002000c002000c00200140020034002000c0024ffc002001c002000c002002c002000c002000c00200140020014002000c00200440020074002000c0020014002004c002000c002001c002000c002000c002001c002000c002000c00200140020014002000c0020034002002c002000c0020014002000c002000c002025c002000c002000c002575c002005c002000c002001c0020014002000c0020074002000c002000c0020014002001c002000c002007c002000c002000c0022104002000c002000c002004c0020014002000c002043c002000c002000c0020014002002c002000c0020044002000c002000c0020034002001c002000c00200140020014002000c002002c002004c002000c0020014002000c002000c002002c0020034002000c002001c002000c002000c00200140020014002000c0020074002001c002000c0020014002000c002000c00200f4002002c002000c00202fc0020044002000c00200140020014002000c002001c002000c002000c0020014002005c002000c0020464002001c002000c002004c002000c002000c00200440020014002000c00200340020034002000c0020014002000c002000c002001c002000c002000c002001c002002c002000c002005c0020014002000c002005c002000c002000c0020014002000c002000c002002c002000c002000c002007c002000c002000c002001c0020014002000c002001c0020044002000c0020014002001c002000c0022f3c002000c002000c00200340020034002000c00200140020014002000c0020044002000c002000c0020014002000c002000c002004c002000c002000c002002c002001c002000c00200140020014002000c002002c002000c002000c0020014002000c002000c0020034002000c002000c002001c002004c002000c00200140020014002000c0020f1c002001c002000c00200140020034002000c002005c0020044002000c002005c002000c002000c002002c0020014002000c002001c002000c002000c0020014002000c002000c0020044002001c002000c0020044002000c002000c00200140020014002000c0020034002000c002000c0020014002002c002000c002001c002000c002000c002001c002000c002000c00200140020014002000c002002c002000c002000c0020014002000c002000c002002c002004c002000c0020734002000c002000c002001c0020014002000c002001c002000c002000c0020014002001c002000c00201b4002002c002000c0020034002000c002000c00200140020014002000c0020044002000c002000c0020014002000c002000c002001c0020034002000c002002c002001c002000c00200140020014002000c002004c002000c002000c0020014002000c002000c00233ec002000c002000c002001c002002c002000c00200140020014002000c0025f2c002001c002000c00200140020044002000c002002c002000c002000c002a04c002000c002000c00200140020014002000c002001c0020034002000c0020014002000c002000c0020044002001c002000c0020124002000c002000c00200140020014002000c002007c002000c002000c0020014002000c002000c002001c002000c002000c002002c002000c002000c00200340020014002000c002002c002000c002000c0020014002000c002000c0020074002000c002000c00200340020034002000c002001c0020014002000c002001c002002c002000c0020014002001c002000c0020094002000c002000c0020044002000c002000c002002c0020014002000c00200ac002000c002000c0020014002000c002000c0020034002000c002000c0020314002001c002000c00200140020014002000c0024514002000c002000c0020014002002c002000c00200d4002000c002000c002001c002000c002000c00200140020014002000c002002c002001c002000c0020014002000c002000c002002c002000c002000c002ccac002000c002000c00200140020014002000c002001c002000c002000c0020014002000c002000c002077c002001c002000c002029c002000c002000c00200140020014002000c002022c002000c002000c0020014002000c002000c002001c002000c002000c002001c002000c002000c00200140020014002000c0028894002000c002000c0020014002000c002000c00200bc002000c002000c0021dcc002000c002000c0020014002000c00254dc002

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem no_smaller : excluded 187852862 packedFactors 1319 = 1 := by decide +kernel

theorem sharp (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hs : p+q=2*93926431) :
    1321 ≤ p :=
  excluded_sound no_smaller p q hp hq hs

end RowSieve

namespace RowSieve

theorem finite_strict (n : ℕ) (hn : 4 ≤ n) (hu : n ≤ 100000000) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p+q = 2*n ∧ p ≤ 1321 :=
  bounded n hn (by omega)


def BoundedBy (B : ℕ) : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 100000000 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2*n ∧ p ≤ B

theorem optimal (B : ℕ) : BoundedBy B ↔ 1321 ≤ B := by
  constructor
  · intro h
    obtain ⟨p,q,hp,hq,_,_,he,hB⟩ := h 93926431 (by decide) (by decide)
    exact (sharp p q hp hq he).trans hB
  · intro h n hn hu
    obtain ⟨p,q,hp,hq,hl,hr,he,hB⟩ := finite_strict n hn hu
    exact ⟨p,q,hp,hq,hl,hr,he,hB.trans h⟩

theorem attained :
    Nat.Prime 1321 ∧ Nat.Prime 187851541 ∧ 1321 < 93926431 ∧
    93926431 < 187851541 ∧ 1321 + 187851541 = 2*93926431 := by
  obtain ⟨p,q,hp,hq,hl,hr,he,hB⟩ := finite_strict 93926431 (by decide) (by decide)
  have := sharp p q hp hq he
  have ep : p = 1321 := by omega
  have eq : q = 187851541 := by omega
  exact ⟨ep ▸ hp, eq ▸ hq, by decide⟩

end RowSieve

theorem OMA.solution : OMA.R_oeis_a154727_R1_H2_R2.H1 := by
  intro n hn hu
  exact (RowSieve.optimal 1321).mpr le_rfl n (by omega) hu
